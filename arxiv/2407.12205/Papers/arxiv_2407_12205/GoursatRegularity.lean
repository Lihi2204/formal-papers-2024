module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.Goursat
public import Papers.arxiv_2407_12205.GoursatCharC1
public import Papers.arxiv_2407_12205.GoursatVolterra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# `C²` Regularity, PDE Identities, and Estimates for the Goursat Transformation Kernel

Establishes `C²` regularity of `goursatCharKernel` and `goursatKernel` (`Lemma 1` /
`\label{(3.1)}`), derives the Goursat PDE, first-order derivatives, and boundary/diagonal
identities, and proves the vanishing property `(2.11)` (`\label{XUK}`) and `C¹` stability estimate
`(2.19)` (`\label{lox3}`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.12205».IsC2MatrixOnSet`: entrywise `C²(S)` matrix kernel regularity.
* `Papers.«arxiv-2407.12205».goursatCharKernel_contDiffOn_two`, `goursatKernel_contDiffOn_two`,
  `goursatCharKernel_isC2`, `goursatKernel_isC2`: `C²` regularity for `C¹` potentials.
* `Papers.«arxiv-2407.12205».goursatKernelDx`, `goursatKernelDy`,
  `goursatKernelDx_contDiffOn_one`, `goursatKernelDy_contDiffOn_one`,
  `hasDerivWithinAt_goursatKernel_x`, `hasDerivWithinAt_goursatKernel_y`,
  `goursatKernel_boundary_y_zero`, `goursatKernel_diag_hasDerivWithinAt`,
  `goursatKernelDx_add_goursatKernelDy_diag`, `goursatKernelDy_zero`,
  `goursatKernel_zero_zero`, `goursatKernel_pde`,
  `goursatKernel_boundary_y_zero_entrywise`, `goursatKernel_diag_hasDerivWithinAt_entrywise`,
  `goursatKernel_pde_entrywise`: physical derivatives and Goursat system `(2.1)`.
* `Papers.«arxiv-2407.12205».goursatKernel_eq_zero_of_eqOn`, `goursatKernel_bound_2_19`:
  vanishing property `(2.11)` and `C¹` bound `(2.19)`.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 2, Lemma 1 (`\label{Asol}`, `(2.1)`, lines 728–744): existence, `C²` regularity,
    and PDE/boundary/diagonal equations for `K`.
  - Section 2, lines 930–934 (`\label{XUK}`, `(2.11)`): vanishing of `K` on `Ω_{x₀}` when
    `P = Q` on `[0, x₀]`.
  - Section 2, lines 1047–1052 (`\label{lox3}`, `(2.19)`): `C¹(Ω̄_x)` bound by `‖P - Q‖_{C[0,x]}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. `C²` Matrix Regularity and Operator-Norm Bridge -/

section RegularityDefs

/-- Entrywise `C²(S)` regularity for two-variable matrix-valued kernels on `S ⊆ ℝ × ℝ`. -/
def IsC2MatrixOnSet {N : ℕ} (S : Set (ℝ × ℝ))
    (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) S

theorem isC2MatrixOnSet_def {N : ℕ} (S : Set (ℝ × ℝ))
    (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsC2MatrixOnSet S K =
      ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) S := by rfl

theorem isC2MatrixOnSet_iff {N : ℕ} {S : Set (ℝ × ℝ)}
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ} :
    IsC2MatrixOnSet S K ↔
      ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) S := by rfl

end RegularityDefs

section MatrixNormBridge

open scoped Matrix.Norms.Operator

/-- Under `Matrix.Norms.Operator`, `IsC2MatrixOnSet S K` is equivalent to joint `ContDiffOn ℝ 2`
of `Function.uncurry K`. -/
theorem isC2MatrixOnSet_iff_contDiffOn {N : ℕ} {S : Set (ℝ × ℝ)}
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ} :
    IsC2MatrixOnSet S K ↔ ContDiffOn ℝ 2 (Function.uncurry K) S := by
  rw [isC2MatrixOnSet_def, contDiffOn_matrix_iff]; rfl

end MatrixNormBridge

/-! ### 2. `C²` Regularity on `charDomain ℓ` and `omegaClosed ℓ` -/

section Helpers

private lemma abs_sub_le_of_mem_Icc_min_max {a b t : ℝ}
    (ht : t ∈ Icc (min a b) (max a b)) : |t - a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h)]; linarith [ht.2]
  · rw [min_eq_right h, max_eq_left h] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h)]; linarith [ht.1]

private lemma mvt_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {v : E} {a b ε : ℝ}
    (hderiv : ∀ t ∈ Icc (min a b) (max a b),
      HasDerivWithinAt f (f' t) (Icc (min a b) (max a b)) t)
    (hbound : ∀ t ∈ Icc (min a b) (max a b), ‖f' t - v‖ ≤ ε) :
    ‖f b - f a - (b - a) • v‖ ≤ ε * |b - a| := by
  let g : ℝ → E := f - fun t ↦ t • v
  have hg : ∀ t ∈ Icc (min a b) (max a b),
      HasDerivWithinAt g (f' t - v) (Icc (min a b) (max a b)) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ t • v) v (Icc (min a b) (max a b)) t := by
      simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
    exact (hderiv t ht).sub hlin
  have hmv := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hbound ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have heq : g b - g a = f b - f a - (b - a) • v := by
    simp only [g, Pi.sub_apply, sub_smul]; abel
  simpa [Real.norm_eq_abs, heq] using hmv

private lemma hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    {f' : E} {g' : F} {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (f t, g t)) (f', g') x :=
  (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private def matToFun {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ :=
  fun i j ↦ A i j

section NormedHelpers

open scoped Matrix.Norms.Operator

private def matOfCLM (N : ℕ) : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun A := Matrix.of A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    rw [← continuousOn_univ, continuousOn_matrix_iff]
    intro i j
    exact ((continuous_apply j).comp (continuous_apply i)).continuousOn

private lemma matOfCLM_apply (N : ℕ) (A : Fin N → Fin N → ℂ) (i j : Fin N) :
    matOfCLM N A i j = A i j := rfl

private lemma hasDerivWithinAt_matToFun {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔
      HasDerivWithinAt (fun t ↦ matToFun (f t)) (matToFun f') s x := by
  rw [hasDerivWithinAt_matrix_iff]
  exact ⟨fun h ↦ hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ h i j,
    fun h i j ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h i) j⟩

private lemma hasDerivAt_matToFun {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {x : ℝ} :
    HasDerivAt f f' x ↔ HasDerivAt (fun t ↦ matToFun (f t)) (matToFun f') x := by
  rw [hasDerivAt_matrix_iff]
  exact ⟨fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j,
    fun h i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j⟩

private lemma integral_sub_extendC0 {N : ℕ} (ℓ : ℝ)
    (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) {z : ℝ} (hz : z ∈ Icc 0 ℓ) :
    ∫ r in 0..z, (Q r - P r) = ∫ r in 0..z, (extendC0 ℓ Q r - extendC0 ℓ P r) :=
  intervalIntegral.integral_congr fun r hr ↦ by
    rw [uIcc_of_le hz.1] at hr
    have hrI : r ∈ Icc 0 ℓ := ⟨hr.1, hr.2.trans hz.2⟩
    simp [extendC0_of_mem Q hrI, extendC0_of_mem P hrI]

private lemma matToFun_intervalIntegral {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b)) :
    matToFun (∫ t in a..b, f t) = ∫ t in a..b, matToFun (f t) := by
  let lo := min a b
  let hi := max a b
  let g : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ f (max lo (min t hi))
  have hmem : ∀ t : ℝ, max lo (min t hi) ∈ uIcc a b := fun t ↦ by
    rw [uIcc]; exact ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩
  have heq : ∀ t ∈ uIcc a b, g t = f t := fun t ht ↦ by
    rw [uIcc] at ht; dsimp only [g, lo, hi]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hg_linfty := hg_cont.continuousOn (s := uIcc a b)
  have hf_fun : ContinuousOn (fun t ↦ matToFun (f t)) (uIcc a b) :=
    continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ (continuousOn_matrix_iff.mp hf) r c
  have hint_eq : (∫ t in a..b, f t) = ∫ t in a..b, g t :=
    intervalIntegral.integral_congr fun t ht ↦ (heq t ht).symm
  ext i j
  let proj : (Fin N → Fin N → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin N → ℂ) i)
  have hproj :=
    (proj.intervalIntegral_comp_comm (hf_fun.intervalIntegrable (μ := volume))).symm
  have h1 : matToFun (∫ t in a..b, g t) i j = ∫ t in a..b, matToFun (g t) i j :=
    intervalIntegral_matrix_apply hg_linfty i j
  have h2 : (∫ t in a..b, matToFun (f t)) i j = ∫ t in a..b, matToFun (f t) i j := by
    simpa [proj] using hproj
  rw [hint_eq, h1, h2]
  exact intervalIntegral.integral_congr fun t ht ↦ by simp [heq t ht]

end NormedHelpers

end Helpers

section CharC2

private lemma hasDerivWithinAt_intervalIntegral_of_hasDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ℝ → ℝ → E}
    {a b c d x₀ : ℝ} (hab : a ≤ b) (hx₀ : x₀ ∈ Icc c d)
    (hF_cont : ∀ x ∈ Icc c d, ContinuousOn (F x) (Icc a b))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc c d ×ˢ Icc a b))
    (hderiv : ∀ x ∈ Icc c d, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun y ↦ F y t) (F' x t) (Icc c d) x) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) (Icc c d) x₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε' := ε / (b - a + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have huc := ((isCompact_Icc (a := c) (b := d)).prod
    (isCompact_Icc (a := a) (b := b))).uniformContinuousOn_of_continuous hF'_cont
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun {x} ⟨hx_b, hx⟩ ↦ ?_⟩
  dsimp only
  rw [Metric.mem_ball] at hx_b
  have hmv : ∀ t ∈ Icc a b, ‖F x t - F x₀ t - (x - x₀) • F' x₀ t‖ ≤ ε' * ‖x - x₀‖ := fun t ht ↦ by
    have hsub : Icc (min x₀ x) (max x₀ x) ⊆ Icc c d := fun y hy ↦
      ⟨(le_min hx₀.1 hx.1).trans hy.1, hy.2.trans (max_le hx₀.2 hx.2)⟩
    refine mvt_sub_smul_le (fun y hy ↦ (hderiv y (hsub hy) t ht).mono hsub) fun y hy ↦ ?_
    have hdist : dist (y, t) (x₀, t) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt ((abs_sub_le_of_mem_Icc_min_max hy).trans_lt
        (by simpa [Real.dist_eq] using hx_b)) hδ
    exact (dist_eq_norm (F' y t) (F' x₀ t) ▸ hδ_uc (y, t) ⟨hsub hy, ht⟩ (x₀, t) ⟨hx₀, ht⟩ hdist).le
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hint1 : IntervalIntegrable (F x) volume a b := by
    have h := hF_cont x hx; rw [← huIcc] at h; exact h.intervalIntegrable
  have hint2 : IntervalIntegrable (F x₀) volume a b := by
    have h := hF_cont x₀ hx₀; rw [← huIcc] at h; exact h.intervalIntegrable
  have hint3 : IntervalIntegrable (fun t ↦ F' x₀ t) volume a b := by
    have h := hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hx₀, ht⟩
    rw [← huIcc] at h; exact h.intervalIntegrable
  have hsub12 := intervalIntegral.integral_sub hint1 hint2
  have hsub3 := intervalIntegral.integral_sub (hint1.sub hint2) (hint3.smul (x - x₀))
  dsimp only [Pi.smul_apply] at hsub3
  change ‖((∫ t in a..b, F x t) - ∫ t in a..b, F x₀ t) -
    (x - x₀) • ∫ t in a..b, F' x₀ t‖ ≤ ε * ‖x - x₀‖
  rw [← hsub12, ← intervalIntegral.integral_smul, ← hsub3]
  have hba : (b - a) * ε' ≤ ε := by
    simp only [ε']; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [hε.le]
  calc ‖_‖ ≤ ∫ _t in a..b, (ε' * ‖x - x₀‖) := intervalIntegral.norm_integral_le_of_norm_le hab
          (ae_of_all _ fun t ht ↦ hmv t ⟨ht.1.le, ht.2⟩) intervalIntegrable_const
    _ = (b - a) * ε' * ‖x - x₀‖ := by simp; ring
    _ ≤ ε * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hba (norm_nonneg _)

section CharC2Entrywise

private lemma contDiffOn_one_goursatF_fun {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 q.2))
      (charDomain ℓ) := by
  have hB1 : ∀ i j : Fin N, ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ goursatCharKernel ℓ P Q q.1 q.2 i j) (charDomain ℓ) := by
    open scoped Matrix.Norms.Operator in
    exact contDiffOn_matrix_iff.mp
      (goursatCharKernel_contDiffOn_one hℓ hP.isC0MatrixOn hQ.isC0MatrixOn)
  rw [isC1MatrixOn_def] at hP hQ
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  have heq : (fun q : ℝ × ℝ ↦ matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 q.2) i j) =
      fun q : ℝ × ℝ ↦ ∑ k : Fin N,
        (Q (q.1 + q.2) i k * goursatCharKernel ℓ P Q q.1 q.2 k j -
          goursatCharKernel ℓ P Q q.1 q.2 i k * P (q.1 - q.2) k j) := by
    ext q; simp only [matToFun, goursatF_def, Matrix.sub_apply, Matrix.mul_apply,
      Finset.sum_sub_distrib]
  rw [heq]
  refine ContDiffOn.sum fun k _ ↦ ?_
  have hQadd := (hQ i k).comp ((contDiff_fst.add contDiff_snd).contDiffOn (s := charDomain ℓ))
    fun q hq ↦ by
      have hq' := mem_charDomain_iff.mp hq; exact ⟨by linarith [hq'.1, hq'.2.1], hq'.2.2⟩
  have hPsub := (hP k j).comp ((contDiff_fst.sub contDiff_snd).contDiffOn (s := charDomain ℓ))
    fun q hq ↦ by
      have hq' := mem_charDomain_iff.mp hq
      exact ⟨by linarith [hq'.2.1], by linarith [hq'.1, hq'.2.2]⟩
  exact (hQadd.mul (hB1 k j)).sub ((hB1 i k).mul hPsub)

private lemma hasDerivWithinAt_intI1_eta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℓ : ℝ} {G : ℝ × ℝ → E} (hG_cont : ContinuousOn G (charDomain ℓ))
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    HasDerivWithinAt (fun τ ↦ ∫ t in 0..τ, G (q.1, t))
      (G q) (Icc 0 (min q.1 (ℓ - q.1))) q.2 := by
  have hq' := mem_charDomain_iff.mp hq
  let b := min q.1 (ℓ - q.1)
  let g_ext : ℝ → E := fun t ↦ G (q.1, max 0 (min t b))
  have hg_cont : Continuous g_ext := hG_cont.comp_continuous
    (continuous_const.prodMk (continuous_const.max (continuous_id.min continuous_const))) fun t ↦
      have ht := extendC0_mem_Icc (le_min (hq'.1.trans hq'.2.1) (by linarith [hq'.1, hq'.2.2])) t
      mem_charDomain_iff.mpr ⟨ht.1, ht.2.trans (min_le_left _ _),
        by linarith [ht.2.trans (min_le_right _ _)]⟩
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 q.2)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hq2 : q.2 ∈ Icc 0 b := ⟨hq'.1, le_min hq'.2.1 (by linarith [hq'.2.2])⟩
  have heq_val : g_ext q.2 = G q := by simp [g_ext, min_eq_left hq2.2, max_eq_right hq2.1]
  rw [heq_val] at hderiv
  refine hderiv.hasDerivWithinAt.congr (fun τ hτ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_)
    (intervalIntegral.integral_congr fun t ht ↦ ?_)
  · rw [uIcc_of_le hτ.1] at ht; dsimp only [g_ext]
    rw [min_eq_left (ht.2.trans hτ.2), max_eq_right ht.1]
  · rw [uIcc_of_le hq'.1] at ht; dsimp only [g_ext]
    rw [min_eq_left (ht.2.trans hq2.2), max_eq_right ht.1]

private lemma contDiffOn_one_intI1 {ℓ : ℝ} (hℓ : 0 < ℓ)
    {G Gxi : ℝ × ℝ → ℂ} (hG_cont : ContinuousOn G (charDomain ℓ))
    (hGxi_cont : ContinuousOn Gxi (charDomain ℓ))
    (hGx : ∀ p ∈ charDomain ℓ,
      HasDerivWithinAt (fun r ↦ G (r, p.2)) (Gxi p) (Icc p.2 (ℓ - p.2)) p.1) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ∫ τ in 0..q.2, G (q.1, τ)) (charDomain ℓ) := by
  have h1 : (1 : ℕ∞ω) = ((0 : ℕ) : ℕ∞ω) + 1 := by norm_num
  rw [h1]
  let Gxi_ext : ℝ × ℝ → ℂ := fun p ↦ Gxi (retractChar ℓ p)
  have hGxi_ext := hGxi_cont.comp_continuous (continuous_retractChar ℓ) (retractChar_mem hℓ.le)
  have hfx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ τ in 0..q.2, Gxi (q.1, τ)) (charDomain ℓ) := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ ∫ τ in 0..q.2, Gxi_ext (q.1, τ)) :=
      continuous_parametric_intervalIntegral (G := fun (q : ℝ × ℝ) τ ↦ Gxi_ext (q.1, τ))
        (hGxi_ext.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_const continuous_snd
    refine hc.continuousOn.congr fun q hq ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hq' := mem_charDomain_iff.mp hq
    rw [uIcc_of_le hq'.1] at hτ
    have hmem : (q.1, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩
    exact (congrArg Gxi (retractChar_of_mem hmem)).symm
  refine contDiffOn_succ_charDomain_of_partials hℓ (contDiffOn_zero.mpr hfx_cont)
    (contDiffOn_zero.mpr hG_cont) (fun q hq ↦ ?_) (fun _ hq ↦ hasDerivWithinAt_intI1_eta hG_cont hq)
  have hq' := mem_charDomain_iff.mp hq
  have hsub : Icc q.2 (ℓ - q.2) ×ˢ Icc 0 q.2 ⊆ charDomain ℓ := fun p hp ↦
    mem_charDomain_iff.mpr ⟨hp.2.1, hp.2.2.trans hp.1.1, by linarith [hp.1.2, hp.2.2]⟩
  exact hasDerivWithinAt_intervalIntegral_of_hasDerivWithinAt
    (F := fun r τ ↦ G (r, τ)) (F' := fun r τ ↦ Gxi (r, τ)) hq'.1 ⟨hq'.2.1, by linarith [hq'.2.2]⟩
    (fun r hr ↦ hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun τ hτ ↦ hsub ⟨hr, hτ⟩)
    ((hGxi_cont.mono hsub).congr fun _ _ ↦ rfl) fun r hr τ hτ ↦
      (hGx (r, τ) (hsub ⟨hr, hτ⟩)).mono (Icc_subset_Icc hτ.2 (by linarith [hτ.2]))

private lemma hasDerivWithinAt_intI3_xi {N : ℕ} {ℓ : ℝ}
    {G : ℝ × ℝ → Fin N → Fin N → ℂ} (hG_cont : ContinuousOn G (charDomain ℓ))
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    HasDerivWithinAt (fun r ↦ ∫ s in q.2..r, G (s, q.2))
      (G q) (Icc q.2 (ℓ - q.2)) q.1 := by
  have hq' := mem_charDomain_iff.mp hq
  have hle : q.2 ≤ ℓ - q.2 := hq'.2.1.trans (by linarith [hq'.2.2])
  let g_ext : ℝ → Fin N → Fin N → ℂ := fun s ↦ G (max q.2 (min s (ℓ - q.2)), q.2)
  have hg_cont : Continuous g_ext := hG_cont.comp_continuous
    ((continuous_const.max (continuous_id.min continuous_const)).prodMk continuous_const) fun s ↦
      mem_charDomain_iff.mpr ⟨hq'.1, le_max_left _ _,
        by linarith [max_le hle (min_le_right s (ℓ - q.2))]⟩
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable q.2 q.1)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hq1 : q.1 ∈ Icc q.2 (ℓ - q.2) := ⟨hq'.2.1, by linarith [hq'.2.2]⟩
  have heq_val : g_ext q.1 = G q := by simp [g_ext, min_eq_left hq1.2, max_eq_right hq1.1]
  rw [heq_val] at hderiv
  refine hderiv.hasDerivWithinAt.congr (fun r hr ↦ intervalIntegral.integral_congr fun s hs ↦ ?_)
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  · rw [uIcc_of_le hr.1] at hs; dsimp only [g_ext]
    rw [min_eq_left (hs.2.trans hr.2), max_eq_right hs.1]
  · rw [uIcc_of_le hq'.2.1] at hs; dsimp only [g_ext]
    rw [min_eq_left (hs.2.trans hq1.2), max_eq_right hs.1]

private lemma hasDerivWithinAt_intI3_eta {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {G Geta : ℝ × ℝ → Fin N → Fin N → ℂ} (hG_cont : ContinuousOn G (charDomain ℓ))
    (hGeta_cont : ContinuousOn Geta (charDomain ℓ))
    (hGy : ∀ p ∈ charDomain ℓ,
      HasDerivWithinAt (fun τ ↦ G (p.1, τ)) (Geta p) (Icc 0 (min p.1 (ℓ - p.1))) p.2)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ charDomain ℓ) :
    HasDerivWithinAt (fun η ↦ ∫ r in η..q₀.1, G (r, η))
      (-G (q₀.2, q₀.2) + ∫ r in q₀.2..q₀.1, Geta (r, q₀.2))
      (Icc 0 (min q₀.1 (ℓ - q₀.1))) q₀.2 := by
  have hq₀' := mem_charDomain_iff.mp hq₀
  let s := Icc 0 (min q₀.1 (ℓ - q₀.1))
  obtain ⟨M, hM⟩ := (isCompact_charDomain ℓ).exists_bound_of_continuousOn hGeta_cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM q₀ hq₀)
  have huc_G := (isCompact_charDomain ℓ).uniformContinuousOn_of_continuous hG_cont
  have huc_Geta := (isCompact_charDomain ℓ).uniformContinuousOn_of_continuous hGeta_cont
  let Gtilde : ℝ × ℝ → Fin N → Fin N → ℂ := fun p ↦ G (p.1, min p.1 p.2)
  have hGt_mem : ∀ r ∈ Icc 0 q₀.1, ∀ τ ∈ s, (r, min r τ) ∈ charDomain ℓ := fun r hr τ hτ ↦
    mem_charDomain_iff.mpr ⟨le_min hr.1 hτ.1, min_le_left _ _,
      by linarith [min_le_right r τ, hr.2, hτ.2.trans (min_le_right q₀.1 (ℓ - q₀.1))]⟩
  have hGt_cont : ContinuousOn Gtilde (Icc 0 q₀.1 ×ˢ s) :=
    hG_cont.comp (continuous_fst.prodMk (continuous_fst.min continuous_snd)).continuousOn
      fun p hp ↦ hGt_mem p.1 hp.1 p.2 hp.2
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₁ := ε / (ℓ + 3)
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_G ε₁ hε₁
  obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_Geta ε₁ hε₁
  let δ₃ := ε₁ / (2 * M + 1)
  have hδ₃ : 0 < δ₃ := div_pos hε₁ (by linarith)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun {η} ⟨hη_b, hηs⟩ ↦ ?_⟩
  dsimp only
  rw [Metric.mem_ball, Real.dist_eq] at hη_b
  have hηq₁ : η ≤ q₀.1 := hηs.2.trans (min_le_left _ _)
  have hηl : η + q₀.1 ≤ ℓ := by linarith [hηs.2.trans (min_le_right q₀.1 (ℓ - q₀.1))]
  have hInt_Gt : ∀ a b, a ∈ Icc 0 q₀.1 → b ∈ Icc 0 q₀.1 →
      IntervalIntegrable (fun r ↦ Gtilde (r, η)) volume a b := fun a b ha hb ↦ by
    have hsub : uIcc a b ⊆ Icc 0 q₀.1 := uIcc_subset_Icc ha hb
    exact (hGt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hsub hr, hηs⟩).intervalIntegrable
  have hInt_Gq₀ : IntervalIntegrable (fun r ↦ G (r, q₀.2)) volume q₀.2 q₀.1 := by
    have hc : ContinuousOn (fun r ↦ G (r, q₀.2)) (uIcc q₀.2 q₀.1) := by
      rw [uIcc_of_le hq₀'.2.1]
      exact hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦
        mem_charDomain_iff.mpr ⟨hq₀'.1, hr.1, by linarith [hr.2, hq₀'.2.2]⟩
    exact hc.intervalIntegrable
  have hInt_Geta : IntervalIntegrable (fun r ↦ Geta (r, q₀.2)) volume q₀.2 q₀.1 := by
    have hc : ContinuousOn (fun r ↦ Geta (r, q₀.2)) (uIcc q₀.2 q₀.1) := by
      rw [uIcc_of_le hq₀'.2.1]
      exact hGeta_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦
        mem_charDomain_iff.mpr ⟨hq₀'.1, hr.1, by linarith [hr.2, hq₀'.2.2]⟩
    exact hc.intervalIntegrable
  have hG_eq : ∫ r in η..q₀.1, G (r, η) = ∫ r in η..q₀.1, Gtilde (r, η) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hηq₁] at hr; simp [Gtilde, min_eq_right hr.1]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hInt_Gt η q₀.2 ⟨hηs.1, hηq₁⟩ ⟨hq₀'.1, hq₀'.2.1⟩)
    (hInt_Gt q₀.2 q₀.1 ⟨hq₀'.1, hq₀'.2.1⟩ ⟨hq₀'.1.trans hq₀'.2.1, le_rfl⟩)
  have hc_int : (η - q₀.2) • (-G (q₀.2, q₀.2)) = ∫ _r in η..q₀.2, G (q₀.2, q₀.2) := by
    simp [intervalIntegral.integral_const, sub_smul, smul_neg]
  have heq : (∫ r in η..q₀.1, G (r, η)) - (∫ r in q₀.2..q₀.1, G (r, q₀.2)) -
      (η - q₀.2) • (-G (q₀.2, q₀.2) + ∫ r in q₀.2..q₀.1, Geta (r, q₀.2)) =
      (∫ r in η..q₀.2, (Gtilde (r, η) - G (q₀.2, q₀.2))) +
      ∫ r in q₀.2..q₀.1, (Gtilde (r, η) - G (r, q₀.2) - (η - q₀.2) • Geta (r, q₀.2)) := by
    have hi0 := intervalIntegral.integral_sub
      (hInt_Gt q₀.2 q₀.1 ⟨hq₀'.1, hq₀'.2.1⟩ ⟨hq₀'.1.trans hq₀'.2.1, le_rfl⟩) hInt_Gq₀
    have hi1 := intervalIntegral.integral_sub
      (hInt_Gt η q₀.2 ⟨hηs.1, hηq₁⟩ ⟨hq₀'.1, hq₀'.2.1⟩)
      (intervalIntegrable_const (c := G (q₀.2, q₀.2)))
    have hi2 := intervalIntegral.integral_sub
      ((hInt_Gt q₀.2 q₀.1 ⟨hq₀'.1, hq₀'.2.1⟩ ⟨hq₀'.1.trans hq₀'.2.1, le_rfl⟩).sub hInt_Gq₀)
      (IntervalIntegrable.smul hInt_Geta (η - q₀.2))
    dsimp only [Pi.smul_apply] at hi2
    rw [hG_eq, ← hsplit, hi1, hi2, hi0, intervalIntegral.integral_smul, smul_add, hc_int]; abel
  have h1 : ‖∫ r in η..q₀.2, (Gtilde (r, η) - G (q₀.2, q₀.2))‖ ≤ ε₁ * |η - q₀.2| := by
    have hqq : (q₀.2, q₀.2) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hq₀'.1, le_rfl, by linarith [hq₀'.2.1, hq₀'.2.2]⟩
    have hle : ∀ r ∈ uIoc η q₀.2, ‖Gtilde (r, η) - G (q₀.2, q₀.2)‖ ≤ ε₁ := fun r hr ↦ by
      have hrI : r ∈ Icc (min η q₀.2) (max η q₀.2) := by
        simpa [uIcc] using uIoc_subset_uIcc hr
      have hr01 : r ∈ Icc 0 q₀.1 :=
        ⟨(le_min hηs.1 hq₀'.1).trans hrI.1, hrI.2.trans (max_le hηq₁ hq₀'.2.1)⟩
      have hmin_le : |min r η - q₀.2| ≤ |η - q₀.2| := by
        rcases le_total η q₀.2 with h | h
        · rw [min_eq_right (by linarith [hrI.1, min_eq_left h])]
        · have h1 : q₀.2 ≤ min r η := le_min ((min_eq_right h).symm ▸ hrI.1) h
          have h2 : min r η ≤ η := min_le_right _ _
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h)]; linarith
      have hr_le : |r - q₀.2| ≤ |η - q₀.2| :=
        abs_sub_le_of_mem_Icc_min_max (by simpa [min_comm, max_comm] using hrI)
      have hdist : dist (r, min r η) (q₀.2, q₀.2) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (hr_le.trans_lt (hη_b.trans_le (min_le_left _ _)))
          (hmin_le.trans_lt (hη_b.trans_le (min_le_left _ _)))
      exact (dist_eq_norm (G (r, min r η)) (G (q₀.2, q₀.2)) ▸
        hδ₁_uc (r, min r η) (hGt_mem r hr01 η hηs) (q₀.2, q₀.2) hqq hdist).le
    calc ‖_‖ ≤ ε₁ * |q₀.2 - η| := intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = ε₁ * |η - q₀.2| := by rw [abs_sub_comm]
  have h_mvt : ∀ r ∈ Icc (max η q₀.2) q₀.1,
      ‖G (r, η) - G (r, q₀.2) - (η - q₀.2) • Geta (r, q₀.2)‖ ≤ ε₁ * |η - q₀.2| := fun r hr ↦ by
    have hrq : (r, q₀.2) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hq₀'.1, (le_max_right η q₀.2).trans hr.1,
        by linarith [hr.2, hq₀'.2.2]⟩
    have hsub : Icc (min q₀.2 η) (max q₀.2 η) ⊆ Icc 0 (min r (ℓ - r)) := fun τ hτ ↦
      ⟨(le_min hq₀'.1 hηs.1).trans hτ.1, hτ.2.trans (le_min
        ((max_le (le_max_right η q₀.2) (le_max_left η q₀.2)).trans hr.1)
        (max_le (by linarith [hr.2, hq₀'.2.2]) (by linarith [hr.2, hηl])))⟩
    refine mvt_sub_smul_le (f := fun τ ↦ G (r, τ)) (f' := fun τ ↦ Geta (r, τ))
      (fun τ hτ ↦ (hGy (r, τ) (mem_charDomain_iff.mpr
        ⟨(hsub hτ).1, (hsub hτ).2.trans (min_le_left _ _),
          by linarith [(hsub hτ).2.trans (min_le_right _ _)]⟩)).mono hsub) fun τ hτ ↦ ?_
    have hmem : (r, τ) ∈ charDomain ℓ := mem_charDomain_iff.mpr
      ⟨(hsub hτ).1, (hsub hτ).2.trans (min_le_left _ _),
        by linarith [(hsub hτ).2.trans (min_le_right _ _)]⟩
    have hdist : dist (r, τ) (r, q₀.2) < δ₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ₂ ((abs_sub_le_of_mem_Icc_min_max hτ).trans_lt
        (hη_b.trans_le ((min_le_left _ _).trans' (min_le_right _ _))))
    exact (dist_eq_norm (Geta (r, τ)) (Geta (r, q₀.2)) ▸ hδ₂_uc (r, τ) hmem (r, q₀.2) hrq hdist).le
  have h2 : ‖∫ r in q₀.2..q₀.1, (Gtilde (r, η) - G (r, q₀.2) - (η - q₀.2) • Geta (r, q₀.2))‖ ≤
      (ℓ * ε₁ + ε₁) * |η - q₀.2| := by
    let F : ℝ → Fin N → Fin N → ℂ :=
      fun r ↦ Gtilde (r, η) - G (r, q₀.2) - (η - q₀.2) • Geta (r, q₀.2)
    have htail : ∀ a, max η q₀.2 ≤ a → a ≤ q₀.1 →
        ‖∫ r in a..q₀.1, F r‖ ≤ (ℓ * ε₁) * |η - q₀.2| := fun a ha haq ↦ by
      calc ‖_‖ ≤ ∫ _r in a..q₀.1, (ε₁ * |η - q₀.2|) := intervalIntegral.norm_integral_le_of_norm_le
            haq (ae_of_all _ fun r hr ↦ by
              have hηr : η ≤ r := (le_max_left η q₀.2).trans (ha.trans hr.1.le)
              simpa [F, Gtilde, min_eq_right hηr] using h_mvt r ⟨ha.trans hr.1.le, hr.2⟩)
            intervalIntegrable_const
        _ = (q₀.1 - a) * (ε₁ * |η - q₀.2|) := by simp; ring
        _ ≤ (ℓ * ε₁) * |η - q₀.2| := by
            have ha0 : 0 ≤ a := (le_max_of_le_right hq₀'.1).trans ha
            have hlen : q₀.1 - a ≤ ℓ := by linarith [hq₀'.1, hq₀'.2.2]
            calc (q₀.1 - a) * (ε₁ * |η - q₀.2|)
                ≤ ℓ * (ε₁ * |η - q₀.2|) :=
                  mul_le_mul_of_nonneg_right hlen (mul_nonneg hε₁.le (abs_nonneg _))
              _ = (ℓ * ε₁) * |η - q₀.2| := by ring
    rcases le_total η q₀.2 with hle | hle
    · calc ‖∫ r in q₀.2..q₀.1, F r‖ ≤ (ℓ * ε₁) * |η - q₀.2| :=
            htail q₀.2 (max_le hle le_rfl) hq₀'.2.1
        _ ≤ (ℓ * ε₁ + ε₁) * |η - q₀.2| := by nlinarith [hε₁.le, abs_nonneg (η - q₀.2)]
    · have hF_int : ∀ a b, q₀.2 ≤ a → a ≤ b → b ≤ q₀.1 → IntervalIntegrable F volume a b := by
        intro a b hqa hab hbq
        have hsub : uIcc a b ⊆ uIcc q₀.2 q₀.1 := by
          rw [uIcc_of_le hab, uIcc_of_le hq₀'.2.1]
          exact Icc_subset_Icc hqa hbq
        have h1 := hInt_Gt a b ⟨hq₀'.1.trans hqa, hab.trans hbq⟩ ⟨hq₀'.1.trans (hqa.trans hab), hbq⟩
        have h2 : IntervalIntegrable (fun r ↦ G (r, q₀.2)) volume a b := hInt_Gq₀.mono_set hsub
        have h3 : IntervalIntegrable (fun r ↦ (η - q₀.2) • Geta (r, q₀.2)) volume a b :=
          (hInt_Geta.mono_set hsub).smul (η - q₀.2)
        exact (h1.sub h2).sub h3
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hF_int q₀.2 η le_rfl hle hηq₁) (hF_int η q₀.1 hle hηq₁ le_rfl)
      have hhead : ‖∫ r in q₀.2..η, F r‖ ≤ ε₁ * |η - q₀.2| := by
        have hF_le : ∀ r ∈ Ioc q₀.2 η, ‖F r‖ ≤ 2 * M * |η - q₀.2| := fun r hr ↦ by
          have hrI : r ∈ Icc q₀.2 η := ⟨hr.1.le, hr.2⟩
          have hsub : Icc (min q₀.2 r) (max q₀.2 r) ⊆ Icc 0 (min r (ℓ - r)) := fun τ hτ ↦ by
            rw [min_eq_left hrI.1, max_eq_right hrI.1] at hτ
            exact ⟨hq₀'.1.trans hτ.1, hτ.2.trans (le_min le_rfl (by linarith [hrI.2, hηl]))⟩
          have hmv_r : ‖G (r, r) - G (r, q₀.2)‖ ≤ M * |r - q₀.2| := by
            have h1 :=
              (convex_Icc (min q₀.2 r) (max q₀.2 r)).norm_image_sub_le_of_norm_hasDerivWithin_le
                (f := fun τ ↦ G (r, τ)) (f' := fun τ ↦ Geta (r, τ)) (C := M)
                (fun τ hτ ↦ (hGy (r, τ) (mem_charDomain_iff.mpr ⟨(hsub hτ).1,
                  (hsub hτ).2.trans (min_le_left _ _),
                  by linarith [(hsub hτ).2.trans (min_le_right _ _)]⟩)).mono hsub)
                (fun τ hτ ↦ hM (r, τ) (mem_charDomain_iff.mpr ⟨(hsub hτ).1,
                  (hsub hτ).2.trans (min_le_left _ _),
                  by linarith [(hsub hτ).2.trans (min_le_right _ _)]⟩))
                ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
            simpa [Real.norm_eq_abs] using h1
          have hGeta_r : ‖Geta (r, q₀.2)‖ ≤ M := hM (r, q₀.2)
            (mem_charDomain_iff.mpr ⟨hq₀'.1, hrI.1, by linarith [hrI.2, hηl]⟩)
          have hr_le : |r - q₀.2| ≤ |η - q₀.2| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hrI.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hrI.2]
          calc ‖F r‖ = ‖(G (r, r) - G (r, q₀.2)) - (η - q₀.2) • Geta (r, q₀.2)‖ := by
                simp [F, Gtilde, min_eq_left hrI.2]
            _ ≤ ‖G (r, r) - G (r, q₀.2)‖ + ‖(η - q₀.2) • Geta (r, q₀.2)‖ := norm_sub_le _ _
            _ ≤ M * |r - q₀.2| + |η - q₀.2| * M := by rw [norm_smul, Real.norm_eq_abs]; gcongr
            _ ≤ M * |η - q₀.2| + |η - q₀.2| * M := by gcongr
            _ = 2 * M * |η - q₀.2| := by ring
        have hδ3_le : (η - q₀.2) * (2 * M) ≤ ε₁ := by
          have hsub : η - q₀.2 ≤ δ₃ := by
            have := (hη_b.trans_le ((min_le_right _ _).trans' (min_le_right _ _))).le
            rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
          calc (η - q₀.2) * (2 * M) ≤ δ₃ * (2 * M) := mul_le_mul_of_nonneg_right hsub (by linarith)
            _ ≤ δ₃ * (2 * M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₃.le
            _ = ε₁ := by simp only [δ₃]; field_simp
        calc ‖∫ r in q₀.2..η, F r‖ ≤ ∫ _r in q₀.2..η, (2 * M * |η - q₀.2|) :=
              intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ hF_le)
                intervalIntegrable_const
          _ = (η - q₀.2) * (2 * M) * |η - q₀.2| := by simp; ring
          _ ≤ ε₁ * |η - q₀.2| := mul_le_mul_of_nonneg_right hδ3_le (abs_nonneg _)
      rw [← hsp]
      calc ‖(∫ r in q₀.2..η, F r) + ∫ r in η..q₀.1, F r‖
          ≤ ‖∫ r in q₀.2..η, F r‖ + ‖∫ r in η..q₀.1, F r‖ := norm_add_le _ _
        _ ≤ ε₁ * |η - q₀.2| + (ℓ * ε₁) * |η - q₀.2| :=
            add_le_add hhead (htail η (max_le le_rfl hle) hηq₁)
        _ = (ℓ * ε₁ + ε₁) * |η - q₀.2| := by ring
  change ‖((∫ r in η..q₀.1, G (r, η)) - ∫ r in q₀.2..q₀.1, G (r, q₀.2)) -
      (η - q₀.2) • (-G (q₀.2, q₀.2) + ∫ r in q₀.2..q₀.1, Geta (r, q₀.2))‖ ≤ ε * ‖η - q₀.2‖
  rw [Real.norm_eq_abs, heq]
  calc ‖_‖ ≤ ‖∫ r in η..q₀.2, (Gtilde (r, η) - G (q₀.2, q₀.2))‖ +
        ‖∫ r in q₀.2..q₀.1, (Gtilde (r, η) - G (r, q₀.2) - (η - q₀.2) • Geta (r, q₀.2))‖ :=
        norm_add_le _ _
    _ ≤ ε₁ * |η - q₀.2| + (ℓ * ε₁ + ε₁) * |η - q₀.2| := add_le_add h1 h2
    _ ≤ ε * |η - q₀.2| := by
        have : (ℓ + 2) * ε₁ ≤ ε := by
          simp only [ε₁]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [hε.le]
        nlinarith [abs_nonneg (η - q₀.2)]

private lemma contDiffOn_one_intI3 {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {G Geta : ℝ × ℝ → Fin N → Fin N → ℂ} (hG_cont : ContinuousOn G (charDomain ℓ))
    (hGeta_cont : ContinuousOn Geta (charDomain ℓ))
    (hGy : ∀ p ∈ charDomain ℓ,
      HasDerivWithinAt (fun τ ↦ G (p.1, τ)) (Geta p) (Icc 0 (min p.1 (ℓ - p.1))) p.2) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ∫ r in q.2..q.1, G (r, q.2)) (charDomain ℓ) := by
  have h1 : (1 : ℕ∞ω) = ((0 : ℕ) : ℕ∞ω) + 1 := by norm_num
  rw [h1]
  let Geta_ext : ℝ × ℝ → Fin N → Fin N → ℂ := fun p ↦ Geta (retractChar ℓ p)
  have hGeta_ext := hGeta_cont.comp_continuous (continuous_retractChar ℓ) (retractChar_mem hℓ.le)
  have hfy_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ -G (q.2, q.2) + ∫ r in q.2..q.1, Geta (r, q.2)) (charDomain ℓ) := by
    have hdiag : ContinuousOn (fun q : ℝ × ℝ ↦ -G (q.2, q.2)) (charDomain ℓ) :=
      (hG_cont.comp (continuous_snd.prodMk continuous_snd).continuousOn fun q hq ↦ by
        have hq' := mem_charDomain_iff.mp hq
        exact mem_charDomain_iff.mpr ⟨hq'.1, le_rfl, by linarith [hq'.2.1, hq'.2.2]⟩).neg
    have hint_c : Continuous (fun q : ℝ × ℝ ↦ ∫ r in q.2..q.1, Geta_ext (r, q.2)) :=
      continuous_parametric_intervalIntegral (G := fun (q : ℝ × ℝ) r ↦ Geta_ext (r, q.2))
        (hGeta_ext.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        continuous_snd continuous_fst
    refine hdiag.add (hint_c.continuousOn.congr fun q hq ↦ intervalIntegral.integral_congr
      fun r hr ↦ ?_)
    have hq' := mem_charDomain_iff.mp hq
    rw [uIcc_of_le hq'.2.1] at hr
    have hmem : (r, q.2) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hq'.1, hr.1, by linarith [hr.2, hq'.2.2]⟩
    exact (congrArg Geta (retractChar_of_mem hmem)).symm
  exact contDiffOn_succ_charDomain_of_partials hℓ (contDiffOn_zero.mpr hG_cont)
    (contDiffOn_zero.mpr hfy_cont) (fun _ hq ↦ hasDerivWithinAt_intI3_xi hG_cont hq)
    (fun _ hq ↦ hasDerivWithinAt_intI3_eta hℓ hG_cont hGeta_cont hGy hq)

private lemma matToFun_goursatCharDxi_eq {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    matToFun (goursatCharDxi ℓ P Q q.1 q.2) =
      (1 / 2 : ℝ) • matToFun (Q q.1 - P q.1) +
        ∫ τ in 0..q.2, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ) := by
  have hq' := mem_charDomain_iff.mp hq
  have hG := (contDiffOn_one_goursatF_fun hℓ hP hQ).continuousOn
  open scoped Matrix.Norms.Operator in
  have hGc : ContinuousOn (fun τ ↦ goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ) (uIcc 0 q.2) :=
    continuousOn_matrix_iff.mpr fun i j ↦ (continuousOn_pi.mp ((continuousOn_pi.mp hG) i) j).comp
      (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ by
        rw [uIcc_of_le hq'.1] at hτ
        simp only [id_eq]
        exact mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩
  open scoped Matrix.Norms.Operator in
  have hint := matToFun_intervalIntegral hGc
  rw [goursatCharDxi_eq_goursatF]
  change (1 / 2 : ℝ) • matToFun (Q q.1 - P q.1) +
      matToFun (∫ τ in 0..q.2, goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ) =
    (1 / 2 : ℝ) • matToFun (Q q.1 - P q.1) +
      ∫ τ in 0..q.2, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ)
  rw [hint]

private lemma matToFun_goursatCharDeta_eq {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    matToFun (goursatCharDeta ℓ P Q q.1 q.2) =
      (1 / 2 : ℝ) • matToFun (Q q.2 - P q.2) +
        (∫ τ in 0..q.2, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.2 τ)) +
        ∫ r in q.2..q.1, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) r q.2) := by
  have hq' := mem_charDomain_iff.mp hq
  have hG := (contDiffOn_one_goursatF_fun hℓ hP hQ).continuousOn
  open scoped Matrix.Norms.Operator in
  have hGc1 : ContinuousOn (fun τ ↦ goursatF P Q (goursatCharKernel ℓ P Q) q.2 τ) (uIcc 0 q.2) :=
    continuousOn_matrix_iff.mpr fun i j ↦ (continuousOn_pi.mp ((continuousOn_pi.mp hG) i) j).comp
      (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ by
        rw [uIcc_of_le hq'.1] at hτ
        simp only [id_eq]
        exact mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hτ.2, hq'.2.1, hq'.2.2]⟩
  open scoped Matrix.Norms.Operator in
  have hGc2 : ContinuousOn (fun r ↦ goursatF P Q (goursatCharKernel ℓ P Q) r q.2)
      (uIcc q.2 q.1) :=
    continuousOn_matrix_iff.mpr fun i j ↦ (continuousOn_pi.mp ((continuousOn_pi.mp hG) i) j).comp
      (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ by
        rw [uIcc_of_le hq'.2.1] at hr
        simp only [id_eq]
        exact mem_charDomain_iff.mpr ⟨hq'.1, hr.1, by linarith [hr.2, hq'.2.2]⟩
  open scoped Matrix.Norms.Operator in
  have hint1 := matToFun_intervalIntegral hGc1
  open scoped Matrix.Norms.Operator in
  have hint2 := matToFun_intervalIntegral hGc2
  rw [goursatCharDeta_def]
  change (1 / 2 : ℝ) • matToFun (Q q.2 - P q.2) +
      matToFun (∫ τ in 0..q.2, goursatF P Q (goursatCharKernel ℓ P Q) q.2 τ) +
      matToFun (∫ r in q.2..q.1, goursatF P Q (goursatCharKernel ℓ P Q) r q.2) = _
  rw [hint1, hint2]

private lemma contDiffOn_one_intI1_goursatF {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ ∫ τ in 0..q.2, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ))
      (charDomain ℓ) := by
  have hG1 := contDiffOn_one_goursatF_fun hℓ hP hQ
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  have hGij1 : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 q.2) i j)
      (charDomain ℓ) := (contDiffOn_pi.mp (contDiffOn_pi.mp hG1 i) j)
  have hDG_cont := hGij1.continuousOn_fderivWithin (uniqueDiffOn_charDomain hℓ) le_rfl
  have hcd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
      ∫ τ in 0..q.2, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ) i j)
      (charDomain ℓ) := by
    refine contDiffOn_one_intI1 hℓ
      (Gxi := fun q ↦ fderivWithin ℝ
        (fun q : ℝ × ℝ ↦ matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 q.2) i j)
        (charDomain ℓ) q (1, 0))
      hGij1.continuousOn
      (hDG_cont.clm_apply
        (continuousOn_const : ContinuousOn
          (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))) (charDomain ℓ)))
      fun p hp ↦ ?_
    have hline : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, 0) p.1 :=
      hasDerivAt_prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
    have hmaps : MapsTo (fun r : ℝ ↦ (r, p.2)) (Icc p.2 (ℓ - p.2)) (charDomain ℓ) :=
      fun r hr ↦ mem_charDomain_iff.mpr ⟨(mem_charDomain_iff.mp hp).1, hr.1, by linarith [hr.2]⟩
    exact (((hGij1.differentiableOn one_ne_zero) p hp).hasFDerivWithinAt).comp_hasDerivWithinAt
      p.1 (hline.hasDerivWithinAt (s := Icc p.2 (ℓ - p.2))) hmaps
  refine hcd.congr fun q hq ↦ ?_
  have hq' := mem_charDomain_iff.mp hq
  let proj : (Fin N → Fin N → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin N → ℂ) i)
  have hf_cont : ContinuousOn
      (fun τ ↦ matToFun (goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ)) (uIcc 0 q.2) :=
    continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦
      ((contDiffOn_pi.mp (contDiffOn_pi.mp hG1 r) c).continuousOn).comp
        (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ by
          rw [uIcc_of_le hq'.1] at hτ
          simp only [id_eq]
          exact mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩
  exact (proj.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := volume))).symm

private lemma goursatCharDxi_contDiffOn_one_fun {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ matToFun (goursatCharDxi ℓ P Q q.1 q.2))
      (charDomain ℓ) := by
  have hI1 := contDiffOn_one_intI1_goursatF hℓ hP hQ
  have hQP : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) • matToFun (Q q.1 - P q.1)) (charDomain ℓ) := by
    rw [isC1MatrixOn_def] at hP hQ
    have hq1 : MapsTo Prod.fst (charDomain ℓ) (Icc 0 ℓ) := fun q hq ↦ by
      have hq' := mem_charDomain_iff.mp hq
      exact ⟨hq'.1.trans hq'.2.1, by linarith [hq'.1, hq'.2.2]⟩
    refine (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_).const_smul (1 / 2 : ℝ)
    exact ((hQ i j).comp (contDiff_fst.contDiffOn (s := charDomain ℓ)) hq1).sub
      ((hP i j).comp (contDiff_fst.contDiffOn (s := charDomain ℓ)) hq1)
  exact (hQP.add hI1).congr fun q hq ↦ matToFun_goursatCharDxi_eq hℓ hP hQ hq

private lemma goursatCharDeta_contDiffOn_one_fun {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ matToFun (goursatCharDeta ℓ P Q q.1 q.2))
      (charDomain ℓ) := by
  have hG1 := contDiffOn_one_goursatF_fun hℓ hP hQ
  have hDG_cont := hG1.continuousOn_fderivWithin (uniqueDiffOn_charDomain hℓ) le_rfl
  have hI2 := (contDiffOn_one_intI1_goursatF hℓ hP hQ).comp
    ((contDiff_snd.prodMk contDiff_snd).contDiffOn (s := charDomain ℓ)) fun q hq ↦ by
      have hq' := mem_charDomain_iff.mp hq
      exact mem_charDomain_iff.mpr ⟨hq'.1, le_rfl, by linarith [hq'.2.1, hq'.2.2]⟩
  have hI3 := contDiffOn_one_intI3 hℓ hG1.continuousOn (hDG_cont.clm_apply continuousOn_const)
    fun p hp ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ (p.1, τ)) (0, 1) p.2 :=
        hasDerivAt_prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
      have hmaps : MapsTo (fun τ : ℝ ↦ (p.1, τ)) (Icc 0 (min p.1 (ℓ - p.1))) (charDomain ℓ) :=
        fun τ hτ ↦ mem_charDomain_iff.mpr
          ⟨hτ.1, hτ.2.trans (min_le_left _ _), by linarith [hτ.2.trans (min_le_right _ _)]⟩
      exact (((hG1.differentiableOn one_ne_zero) p hp).hasFDerivWithinAt).comp_hasDerivWithinAt
        p.2 (hline.hasDerivWithinAt (s := Icc 0 (min p.1 (ℓ - p.1)))) hmaps
  have hQP : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) • matToFun (Q q.2 - P q.2)) (charDomain ℓ) := by
    rw [isC1MatrixOn_def] at hP hQ
    have hq2 : MapsTo Prod.snd (charDomain ℓ) (Icc 0 ℓ) := fun q hq ↦ by
      have hq' := mem_charDomain_iff.mp hq
      exact ⟨hq'.1, hq'.2.1.trans (by linarith [hq'.1, hq'.2.2])⟩
    refine (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_).const_smul (1 / 2 : ℝ)
    exact ((hQ i j).comp (contDiff_snd.contDiffOn (s := charDomain ℓ)) hq2).sub
      ((hP i j).comp (contDiff_snd.contDiffOn (s := charDomain ℓ)) hq2)
  exact ((hQP.add hI2).add hI3).congr fun q hq ↦ matToFun_goursatCharDeta_eq hℓ hP hQ hq

end CharC2Entrywise

section CharC2Normed

open scoped Matrix.Norms.Operator

/-- Under `Matrix.Norms.Operator`, `goursatCharKernel ℓ P Q` is `ContDiffOn ℝ 2` on
`charDomain ℓ`. -/
theorem goursatCharKernel_contDiffOn_two {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 2 (Function.uncurry (goursatCharKernel ℓ P Q)) (charDomain ℓ) := by
  have h2 : (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 := by norm_num
  have hfun : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ matToFun (goursatCharKernel ℓ P Q q.1 q.2)) (charDomain ℓ) := by
    rw [h2]
    exact contDiffOn_succ_charDomain_of_partials hℓ
      (goursatCharDxi_contDiffOn_one_fun hℓ hP hQ)
      (goursatCharDeta_contDiffOn_one_fun hℓ hP hQ)
      (fun _ hp ↦ hasDerivWithinAt_matToFun.mp
        (hasDerivWithinAt_goursatCharKernel_xi hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn hp))
      (fun _ hp ↦ hasDerivWithinAt_matToFun.mp
        (hasDerivWithinAt_goursatCharKernel_eta hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn hp))
  exact contDiffOn_matrix_iff.mpr fun i j ↦ (contDiffOn_pi.mp (contDiffOn_pi.mp hfun i) j)

/-- Under `Matrix.Norms.Operator`, `goursatKernel ℓ P Q` is `ContDiffOn ℝ 2` on `omegaClosed ℓ`.
-/
theorem goursatKernel_contDiffOn_two {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 2 (Function.uncurry (goursatKernel ℓ P Q)) (omegaClosed ℓ) := by
  have hto : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) :=
    ((contDiff_fst.add contDiff_snd).div_const (2 : ℝ)).prodMk
      ((contDiff_fst.sub contDiff_snd).div_const (2 : ℝ))
  have hcomp : Function.uncurry (goursatKernel ℓ P Q) =
      fun p : ℝ × ℝ ↦ Function.uncurry (goursatCharKernel ℓ P Q)
        ((p.1 + p.2) / 2, (p.1 - p.2) / 2) := by
    ext ⟨x, y⟩; simp [goursatKernel_def]
  rw [hcomp]
  exact (goursatCharKernel_contDiffOn_two hℓ hP hQ).comp hto.contDiffOn
    fun p hp ↦ by rw [← toChar_apply]; exact toChar_mem_charDomain_iff.mpr hp

end CharC2Normed

/-- `goursatCharKernel ℓ P Q` is entrywise `C²` on `charDomain ℓ` for `P, Q ∈ C¹([0, ℓ])`. -/
theorem goursatCharKernel_isC2 {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    IsC2MatrixOnSet (charDomain ℓ) (goursatCharKernel ℓ P Q) :=
  isC2MatrixOnSet_iff_contDiffOn.mpr (goursatCharKernel_contDiffOn_two hℓ hP hQ)

/-- `goursatKernel ℓ P Q` is entrywise `C²` on `omegaClosed ℓ` for `P, Q ∈ C¹([0, ℓ])`. -/
theorem goursatKernel_isC2 {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    IsC2MatrixOnSet (omegaClosed ℓ) (goursatKernel ℓ P Q) :=
  isC2MatrixOnSet_iff_contDiffOn.mpr (goursatKernel_contDiffOn_two hℓ hP hQ)

end CharC2

/-! ### 5. Physical Derivatives, Goursat PDE `(2.1)`, Vanishing `(2.11)`, and Estimate `(2.19)` -/

section PhysicalAndEstimates

section NonNormedIdentities

/-- Boundary condition `K(0, 0) = 0` from `(2.1)`. -/
theorem goursatKernel_zero_zero {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    goursatKernel ℓ P Q 0 0 = 0 := by
  open scoped Matrix.Norms.Operator in
  have hvol := goursatCharKernel_eq_volterra hℓ hP hQ
    (mem_charDomain_iff.mpr ⟨le_rfl, le_rfl, by simpa using hℓ⟩)
  dsimp only at hvol
  rw [goursatKernel_def]
  simp only [add_zero, sub_self, zero_div, hvol, intervalIntegral.integral_same, smul_zero,
    add_zero]

/-- Vanishing property `(2.11)` (`\label{XUK}`): if `P = Q` on `[0, x₀]`, then `K = 0` on
`Ω_{x₀}`. -/
theorem goursatKernel_eq_zero_of_eqOn {N : ℕ} {ℓ x₀ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    (hx₀ : x₀ ∈ Icc 0 ℓ) (hPQ : ∀ x ∈ Icc 0 x₀, P x = Q x) :
    ∀ p ∈ omegaSub x₀, goursatKernel ℓ P Q p.1 p.2 = 0 := by
  open scoped Matrix.Norms.Operator in
  let B := goursatCharKernel ℓ P Q
  have hB : ContinuousOn (Function.uncurry B) (charDomain x₀) :=
    (continuous_linftyOp_of_continuous (continuous_goursatCharKernel hℓ hP hQ)).continuousOn
  have heq : ∀ q ∈ charDomain x₀, B q.1 q.2 = (0 : Matrix (Fin N) (Fin N) ℂ) +
      (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) +
      ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)) := by
    intro q hq
    have hq' := mem_charDomain_iff.mp hq
    have hvol := goursatCharKernel_eq_volterra hℓ hP hQ (charDomain_mono hx₀.2 hq)
    dsimp only at hvol
    have hz : ∀ z ∈ Icc 0 x₀, ∫ r in 0..z, (Q r - P r) = 0 := fun z hz ↦ by
      have h0 : ∫ r in 0..z, (Q r - P r) = ∫ _r in 0..z, (0 : Matrix (Fin N) (Fin N) ℂ) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hz.1] at hr; rw [hPQ r ⟨hr.1, hr.2.trans hz.2⟩, sub_self]
      simpa using h0
    dsimp only [B]
    rw [hvol, hz q.1 ⟨hq'.1.trans hq'.2.1, by linarith [hq'.1, hq'.2.2]⟩,
      hz q.2 ⟨hq'.1, by linarith [hq'.2.1, hq'.2.2]⟩, smul_zero, add_zero, zero_add]
  have hbound := volterra_char_bound (A₀ := 0) hx₀.1 hx₀.2 hP hQ hB
    (H := fun _ _ ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) (fun _ _ ↦ by rw [norm_zero]) heq
  rintro ⟨x, y⟩ hp
  rw [omegaSub_def] at hp
  have hle := hbound (toChar (x, y)) (toChar_mem_charDomain_iff.mpr hp)
  simp only [mul_zero, zero_mul, toChar_apply] at hle
  rw [goursatKernel_def]
  exact norm_le_zero_iff.mp hle

end NonNormedIdentities

section NormedPDEAndBounds

open scoped Matrix.Norms.Operator

/-- Physical `x`-derivative `∂_x K(x, y) = (1/2)(B_ξ + B_η)((x+y)/2, (x-y)/2)`. -/
def goursatKernelDx {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (x y : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℝ) •
    (goursatCharDxi ℓ P Q ((x + y) / 2) ((x - y) / 2) +
      goursatCharDeta ℓ P Q ((x + y) / 2) ((x - y) / 2))

/-- Physical `y`-derivative `∂_y K(x, y) = (1/2)(B_ξ - B_η)((x+y)/2, (x-y)/2)`. -/
def goursatKernelDy {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (x y : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℝ) •
    (goursatCharDxi ℓ P Q ((x + y) / 2) ((x - y) / 2) -
      goursatCharDeta ℓ P Q ((x + y) / 2) ((x - y) / 2))

theorem goursatKernelDx_def {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (x y : ℝ) :
    goursatKernelDx ℓ P Q x y = (1 / 2 : ℝ) •
      (goursatCharDxi ℓ P Q ((x + y) / 2) ((x - y) / 2) +
        goursatCharDeta ℓ P Q ((x + y) / 2) ((x - y) / 2)) := by rfl

theorem goursatKernelDy_def {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (x y : ℝ) :
    goursatKernelDy ℓ P Q x y = (1 / 2 : ℝ) •
      (goursatCharDxi ℓ P Q ((x + y) / 2) ((x - y) / 2) -
        goursatCharDeta ℓ P Q ((x + y) / 2) ((x - y) / 2)) := by rfl

/-- Horizontal slice derivative `∂_x K(x, y) = goursatKernelDx ℓ P Q x y` on `omegaClosed ℓ`
under `Matrix.Norms.Operator`. -/
theorem hasDerivWithinAt_goursatKernel_x {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {x y : ℝ} (hp : (x, y) ∈ omegaClosed ℓ) :
    HasDerivWithinAt (fun t ↦ goursatKernel ℓ P Q t y)
      (goursatKernelDx ℓ P Q x y) (Icc y ℓ) x := by
  have hp' := mem_omegaClosed_iff.mp hp
  dsimp only at hp'
  have hB := hasFDerivWithinAt_goursatCharKernel hℓ hP hQ (toChar_mem_charDomain_iff.mpr hp)
  rw [toChar_apply] at hB
  dsimp only at hB
  have hline : HasDerivWithinAt (fun t ↦ ((t + y) / 2, (t - y) / 2))
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) (Icc y ℓ) x :=
    (hasDerivAt_prodMk (((hasDerivAt_id x).add_const y).div_const 2)
      (((hasDerivAt_id x).sub_const y).div_const 2)).hasDerivWithinAt
  have hmaps : MapsTo (fun t ↦ ((t + y) / 2, (t - y) / 2)) (Icc y ℓ) (charDomain ℓ) :=
    fun t ht ↦ mem_charDomain_iff.mpr
      ⟨by linarith [ht.1], by linarith [hp'.1], by linarith [ht.2]⟩
  have hcomp := hB.comp_hasDerivWithinAt x hline hmaps
  refine (hcomp.congr (fun _ _ ↦ by simp [goursatKernel_def])
    (by simp [goursatKernel_def])).congr_deriv ?_
  change (1 / 2 : ℝ) • goursatCharDxi ℓ P Q ((x + y) / 2) ((x - y) / 2) +
      (1 / 2 : ℝ) • goursatCharDeta ℓ P Q ((x + y) / 2) ((x - y) / 2) =
    goursatKernelDx ℓ P Q x y
  rw [goursatKernelDx_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- Vertical slice derivative `∂_y K(x, y) = goursatKernelDy ℓ P Q x y` on `omegaClosed ℓ`
under `Matrix.Norms.Operator`. -/
theorem hasDerivWithinAt_goursatKernel_y {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {x y : ℝ} (hp : (x, y) ∈ omegaClosed ℓ) :
    HasDerivWithinAt (fun t ↦ goursatKernel ℓ P Q x t)
      (goursatKernelDy ℓ P Q x y) (Icc 0 x) y := by
  have hp' := mem_omegaClosed_iff.mp hp
  dsimp only at hp'
  have hB := hasFDerivWithinAt_goursatCharKernel hℓ hP hQ (toChar_mem_charDomain_iff.mpr hp)
  rw [toChar_apply] at hB
  dsimp only at hB
  have h1 : HasDerivAt (fun t ↦ (x + t) / 2) (1 / 2 : ℝ) y := by
    simpa using ((hasDerivAt_const y x).add (hasDerivAt_id y)).div_const 2
  have h2 : HasDerivAt (fun t ↦ (x - t) / 2) (-(1 / 2 : ℝ)) y := by
    simpa [neg_div] using ((hasDerivAt_const y x).sub (hasDerivAt_id y)).div_const 2
  have hline := (hasDerivAt_prodMk h1 h2).hasDerivWithinAt (s := Icc 0 x)
  have hmaps : MapsTo (fun t ↦ ((x + t) / 2, (x - t) / 2)) (Icc 0 x) (charDomain ℓ) :=
    fun t ht ↦ mem_charDomain_iff.mpr
      ⟨by linarith [ht.2], by linarith [ht.1], by linarith [hp'.2.2]⟩
  have hcomp := hB.comp_hasDerivWithinAt y hline hmaps
  refine (hcomp.congr (fun _ _ ↦ by simp [goursatKernel_def])
    (by simp [goursatKernel_def])).congr_deriv ?_
  change (1 / 2 : ℝ) • goursatCharDxi ℓ P Q ((x + y) / 2) ((x - y) / 2) +
      (-(1 / 2 : ℝ)) • goursatCharDeta ℓ P Q ((x + y) / 2) ((x - y) / 2) =
    goursatKernelDy ℓ P Q x y
  rw [goursatKernelDy_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- Under `Matrix.Norms.Operator`, `goursatKernelDx ℓ P Q` is `ContDiffOn ℝ 1` on
`omegaClosed ℓ`. -/
theorem goursatKernelDx_contDiffOn_one {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 1 (Function.uncurry (goursatKernelDx ℓ P Q)) (omegaClosed ℓ) := by
  have hxi : ContDiffOn ℝ 1 (Function.uncurry (goursatCharDxi ℓ P Q)) (charDomain ℓ) :=
    ((matOfCLM N).contDiff.comp_contDiffOn (goursatCharDxi_contDiffOn_one_fun hℓ hP hQ)).congr
      fun _ _ ↦ rfl
  have heta : ContDiffOn ℝ 1 (Function.uncurry (goursatCharDeta ℓ P Q)) (charDomain ℓ) :=
    ((matOfCLM N).contDiff.comp_contDiffOn (goursatCharDeta_contDiffOn_one_fun hℓ hP hQ)).congr
      fun _ _ ↦ rfl
  have hto : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) :=
    ((contDiff_fst.add contDiff_snd).div_const (2 : ℝ)).prodMk
      ((contDiff_fst.sub contDiff_snd).div_const (2 : ℝ))
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
      (omegaClosed ℓ) (charDomain ℓ) := fun p hp ↦ by
    dsimp only; rw [← toChar_apply]; exact toChar_mem_charDomain_iff.mpr hp
  have hsum := ((hxi.comp hto.contDiffOn hmaps).add
    (heta.comp hto.contDiffOn hmaps)).const_smul (1 / 2 : ℝ)
  exact hsum.congr fun ⟨x, y⟩ _ ↦ by simp [goursatKernelDx_def, Function.uncurry]

/-- Under `Matrix.Norms.Operator`, `goursatKernelDy ℓ P Q` is `ContDiffOn ℝ 1` on
`omegaClosed ℓ`. -/
theorem goursatKernelDy_contDiffOn_one {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContDiffOn ℝ 1 (Function.uncurry (goursatKernelDy ℓ P Q)) (omegaClosed ℓ) := by
  have hxi : ContDiffOn ℝ 1 (Function.uncurry (goursatCharDxi ℓ P Q)) (charDomain ℓ) :=
    ((matOfCLM N).contDiff.comp_contDiffOn (goursatCharDxi_contDiffOn_one_fun hℓ hP hQ)).congr
      fun _ _ ↦ rfl
  have heta : ContDiffOn ℝ 1 (Function.uncurry (goursatCharDeta ℓ P Q)) (charDomain ℓ) :=
    ((matOfCLM N).contDiff.comp_contDiffOn (goursatCharDeta_contDiffOn_one_fun hℓ hP hQ)).congr
      fun _ _ ↦ rfl
  have hto : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) :=
    ((contDiff_fst.add contDiff_snd).div_const (2 : ℝ)).prodMk
      ((contDiff_fst.sub contDiff_snd).div_const (2 : ℝ))
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
      (omegaClosed ℓ) (charDomain ℓ) := fun p hp ↦ by
    dsimp only; rw [← toChar_apply]; exact toChar_mem_charDomain_iff.mpr hp
  have hdiff := ((hxi.comp hto.contDiffOn hmaps).sub
    (heta.comp hto.contDiffOn hmaps)).const_smul (1 / 2 : ℝ)
  exact hdiff.congr fun ⟨x, y⟩ _ ↦ by simp [goursatKernelDy_def, Function.uncurry]

/-- Boundary identity `∂_y K(x, 0) = 0`. -/
theorem goursatKernelDy_zero {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    goursatKernelDy ℓ P Q x 0 = 0 := by
  simp [goursatKernelDy_def, goursatCharDxi_eq_goursatF, goursatCharDeta_def]

/-- Diagonal derivative identity `∂_x K(x, x) + ∂_y K(x, x) = (1 / 2)(Q(x) - P(x))`. -/
theorem goursatKernelDx_add_goursatKernelDy_diag {N : ℕ} (ℓ : ℝ)
    (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    goursatKernelDx ℓ P Q x x + goursatKernelDy ℓ P Q x x = (1 / 2 : ℝ) • (Q x - P x) := by
  ext i j
  simp only [goursatKernelDx_def, goursatKernelDy_def, goursatCharDxi_eq_goursatF,
    show (x + x) / 2 = x by ring, show (x - x) / 2 = 0 by ring,
    intervalIntegral.integral_same, add_zero, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Complex.real_smul]
  push_cast
  ring

/-- Boundary condition `∂_y K(x, 0) = 0` for `x ∈ [0, ℓ]` under `Matrix.Norms.Operator`. -/
theorem goursatKernel_boundary_y_zero {N : ℕ} {ℓ : ℝ}
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun y ↦ goursatKernel ℓ P Q x y) 0 (Icc 0 x) 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp only [Icc_self]
    exact (hasDerivWithinAt_const 0 ({0} : Set ℝ) (goursatKernel ℓ P Q 0 0)).congr
      (fun y hy ↦ by rw [mem_singleton_iff.mp hy]) rfl
  · have hd := hasDerivWithinAt_goursatKernel_y (hx0.trans_le hx.2) hP hQ
      (mem_omegaClosed_iff.mpr ⟨le_rfl, hx.1, hx.2⟩)
    rwa [goursatKernelDy_zero] at hd

/-- Diagonal condition `d/dx K(x, x) = (1/2)(Q(x) - P(x))` on `[0, ℓ]` under
`Matrix.Norms.Operator`. -/
theorem goursatKernel_diag_hasDerivWithinAt {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun t ↦ goursatKernel ℓ P Q t t)
      ((1 / 2 : ℝ) • (Q x - P x)) (Icc 0 ℓ) x := by
  intro x hx
  have hP₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hP)
  have hQ₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hQ)
  have hQP_c : Continuous (fun r ↦ extendC0 ℓ Q r - extendC0 ℓ P r) :=
    (continuous_linftyOp_of_continuous hQ₀).sub (continuous_linftyOp_of_continuous hP₀)
  have hd_mat : HasDerivAt (fun u ↦ ∫ r in 0..u, (extendC0 ℓ Q r - extendC0 ℓ P r))
      (extendC0 ℓ Q x - extendC0 ℓ P x) x := by
    rw [hasDerivAt_matrix_iff]
    intro i j
    have hfc : Continuous (fun r ↦ (extendC0 ℓ Q r - extendC0 ℓ P r) i j) := by
      have hf₀ := continuous_of_linftyOp hQP_c
      exact continuousOn_univ.mp ((continuousOn_matrix_iff.mp (hf₀.continuousOn (s := univ))) i j)
    have hdi := intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 x)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
    exact hdi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
      intervalIntegral_matrix_apply (hQP_c.continuousOn (s := uIcc 0 u)) i j)
  have hd := hd_mat.const_smul (1 / 2 : ℝ)
  rw [extendC0_of_mem Q hx, extendC0_of_mem P hx] at hd
  have hcongr : ∀ t ∈ Icc 0 ℓ,
      (1 / 2 : ℝ) • ∫ r in 0..t, (extendC0 ℓ Q r - extendC0 ℓ P r) =
        goursatKernel ℓ P Q t t := fun t ht ↦ by
    have hvol := goursatCharKernel_eq_volterra hℓ hP hQ
      (mem_charDomain_iff.mpr ⟨le_rfl, ht.1, by linarith [ht.2]⟩)
    dsimp only at hvol
    simp only [goursatKernel_def, show (t + t) / 2 = t by ring, show (t - t) / 2 = 0 by ring, hvol,
      intervalIntegral.integral_same, smul_zero, intervalIntegral.integral_zero,
      add_zero, integral_sub_extendC0 ℓ P Q ht]
  exact hd.hasDerivWithinAt.congr (fun t ht ↦ (hcongr t ht).symm) (hcongr x hx).symm

private lemma goursatKernel_pde_derivs_aux {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {x y : ℝ} (hp : (x, y) ∈ omegaOpen ℓ) :
    ∃ dxx dyy : Matrix (Fin N) (Fin N) ℂ,
      dxx - dyy = Q x * goursatKernel ℓ P Q x y - goursatKernel ℓ P Q x y * P y ∧
      ∀ i j : Fin N,
        (∀ᶠ s in 𝓝 x, HasDerivAt (fun t ↦ goursatKernel ℓ P Q t y i j)
          (goursatKernelDx ℓ P Q s y i j) s) ∧
        (∀ᶠ s in 𝓝 y, HasDerivAt (fun t ↦ goursatKernel ℓ P Q x t i j)
          (goursatKernelDy ℓ P Q x s i j) s) ∧
        HasDerivAt (fun s ↦ goursatKernelDx ℓ P Q s y i j) (dxx i j) x ∧
        HasDerivAt (fun s ↦ goursatKernelDy ℓ P Q x s i j) (dyy i j) y := by
  have hp' := mem_omegaOpen_iff.mp hp
  dsimp only at hp'
  have hq : ((x + y) / 2, (x - y) / 2) ∈ charDomainOpen ℓ :=
    toChar_apply x y ▸ toChar_mem_charDomainOpen_iff.mpr hp
  have hBxi1 := goursatCharDxi_contDiffOn_one_fun hℓ hP hQ
  have hBeta1 := goursatCharDeta_contDiffOn_one_fun hℓ hP hQ
  let Lxi := fderivWithin ℝ (fun q : ℝ × ℝ ↦ matToFun (goursatCharDxi ℓ P Q q.1 q.2))
    (charDomain ℓ) ((x + y) / 2, (x - y) / 2)
  let Leta := fderivWithin ℝ (fun q : ℝ × ℝ ↦ matToFun (goursatCharDeta ℓ P Q q.1 q.2))
    (charDomain ℓ) ((x + y) / 2, (x - y) / 2)
  have hnhds := mem_of_superset ((isOpen_charDomainOpen ℓ).mem_nhds hq)
    (charDomainOpen_subset_charDomain ℓ)
  have hDxi_f : HasFDerivAt (fun q : ℝ × ℝ ↦ matToFun (goursatCharDxi ℓ P Q q.1 q.2))
      Lxi ((x + y) / 2, (x - y) / 2) :=
    ((hBxi1.differentiableOn one_ne_zero) _
      (charDomainOpen_subset_charDomain ℓ hq)).hasFDerivWithinAt.hasFDerivAt hnhds
  have hDeta_f : HasFDerivAt (fun q : ℝ × ℝ ↦ matToFun (goursatCharDeta ℓ P Q q.1 q.2))
      Leta ((x + y) / 2, (x - y) / 2) :=
    ((hBeta1.differentiableOn one_ne_zero) _
      (charDomainOpen_subset_charDomain ℓ hq)).hasFDerivWithinAt.hasFDerivAt hnhds
  have hG_cont := (contDiffOn_one_goursatF_fun hℓ hP hQ).continuousOn
  let Gval := matToFun (goursatF P Q (goursatCharKernel ℓ P Q) ((x + y) / 2) ((x - y) / 2))
  have hBxi_eta : Lxi (0, 1) = Gval := by
    let ξ := (x + y) / 2
    let η := (x - y) / 2
    have hξ_eq : ξ = (x + y) / 2 := rfl
    have hη_eq : η = (x - y) / 2 := rfl
    let s := Icc 0 (min ξ (ℓ - ξ))
    let c₀ := (1 / 2 : ℝ) • matToFun (Q ξ - P ξ)
    have hslice := hasDerivWithinAt_intI1_eta (q := (ξ, η)) hG_cont
      (charDomainOpen_subset_charDomain ℓ hq)
    have hcongr : ∀ τ ∈ s, matToFun (goursatCharDxi ℓ P Q ξ τ) =
        c₀ + ∫ t in 0..τ, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) ξ t) := fun τ hτ ↦
      matToFun_goursatCharDxi_eq hℓ hP hQ (q := (ξ, τ)) (mem_charDomain_iff.mpr
        ⟨hτ.1, hτ.2.trans (min_le_left _ _), by linarith [hτ.2.trans (min_le_right _ _)]⟩)
    have hBxi_s : HasDerivAt (fun τ ↦ matToFun (goursatCharDxi ℓ P Q ξ τ)) Gval η := by
      have h0 := ((hasDerivAt_const η c₀).hasDerivWithinAt (s := s)).add hslice
      rw [zero_add] at h0
      exact (h0.congr hcongr (hcongr η ⟨by linarith [hp'.1, hp'.2.1, hη_eq],
        le_min (by linarith [hp'.1, hξ_eq, hη_eq])
          (by linarith [hp'.2.2, hξ_eq, hη_eq])⟩)).hasDerivAt
        (Icc_mem_nhds (by linarith [hp'.1, hp'.2.1, hη_eq])
          (lt_min (by linarith [hp'.1, hξ_eq, hη_eq]) (by linarith [hp'.2.2, hξ_eq, hη_eq])))
    dsimp only [ξ, η] at hBxi_s
    exact (hDxi_f.comp_hasDerivAt ((x - y) / 2)
      (hasDerivAt_prodMk (hasDerivAt_const ((x - y) / 2) ((x + y) / 2))
        (hasDerivAt_id ((x - y) / 2)))).unique hBxi_s
  have hBeta_xi : Leta (1, 0) = Gval := by
    let ξ := (x + y) / 2
    let η := (x - y) / 2
    have hξ_eq : ξ = (x + y) / 2 := rfl
    have hη_eq : η = (x - y) / 2 := rfl
    let s := Icc η (ℓ - η)
    let c₀ := (1 / 2 : ℝ) • matToFun (Q η - P η) +
      ∫ τ in 0..η, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) η τ)
    have hslice := hasDerivWithinAt_intI3_xi (q := (ξ, η)) hG_cont
      (charDomainOpen_subset_charDomain ℓ hq)
    have hcongr : ∀ r ∈ s, matToFun (goursatCharDeta ℓ P Q r η) =
        c₀ + ∫ t in η..r, matToFun (goursatF P Q (goursatCharKernel ℓ P Q) t η) := fun r hr ↦
      matToFun_goursatCharDeta_eq hℓ hP hQ (q := (r, η)) (mem_charDomain_iff.mpr
        ⟨by linarith [hp'.1, hp'.2.1, hη_eq], hr.1, by linarith [hr.2]⟩)
    have hBeta_s : HasDerivAt (fun r ↦ matToFun (goursatCharDeta ℓ P Q r η)) Gval ξ := by
      have h0 := ((hasDerivAt_const ξ c₀).hasDerivWithinAt (s := s)).add hslice
      rw [zero_add] at h0
      have hξlo : η ≤ ξ := by linarith [hp'.1, hξ_eq, hη_eq]
      have hξhi : ξ ≤ ℓ - η := by linarith [hp'.2.2, hξ_eq, hη_eq]
      have hltlo : η < ξ := by linarith [hp'.1, hξ_eq, hη_eq]
      have hlthi : ξ < ℓ - η := by linarith [hp'.2.2, hξ_eq, hη_eq]
      exact (h0.congr hcongr (hcongr ξ ⟨hξlo, hξhi⟩)).hasDerivAt (Icc_mem_nhds hltlo hlthi)
    dsimp only [ξ, η] at hBeta_s
    have hBeta_s' :
        HasDerivAt ((fun q : ℝ × ℝ ↦ matToFun (goursatCharDeta ℓ P Q q.1 q.2)) ∘
          fun t ↦ (id t, (x - y) / 2)) Gval ((x + y) / 2) := hBeta_s
    exact (hDeta_f.comp_hasDerivAt ((x + y) / 2)
      (hasDerivAt_prodMk (hasDerivAt_id ((x + y) / 2))
        (hasDerivAt_const ((x + y) / 2) ((x - y) / 2)))).unique hBeta_s'
  have hderiv_x : ∀ᶠ s in 𝓝 x,
      HasDerivAt (fun t ↦ goursatKernel ℓ P Q t y) (goursatKernelDx ℓ P Q s y) s := by
    filter_upwards [(isOpen_Ioo (a := y) (b := ℓ)).mem_nhds ⟨hp'.2.1, hp'.2.2⟩] with s hs
    exact (hasDerivWithinAt_goursatKernel_x hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
      (mem_omegaClosed_iff.mpr ⟨hp'.1.le, hs.1.le, hs.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hderiv_y : ∀ᶠ s in 𝓝 y,
      HasDerivAt (fun t ↦ goursatKernel ℓ P Q x t) (goursatKernelDy ℓ P Q x s) s := by
    filter_upwards [(isOpen_Ioo (a := 0) (b := x)).mem_nhds ⟨hp'.1, hp'.2.1⟩] with s hs
    exact (hasDerivWithinAt_goursatKernel_y hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
      (mem_omegaClosed_iff.mpr ⟨hs.1.le, hs.2.le, hp'.2.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  let dxx := matOfCLM N
    ((1 / 2 : ℝ) • (Lxi ((1 / 2 : ℝ), (1 / 2 : ℝ)) + Leta ((1 / 2 : ℝ), (1 / 2 : ℝ))))
  let dyy := matOfCLM N
    ((1 / 2 : ℝ) • (Lxi ((1 / 2 : ℝ), -(1 / 2 : ℝ)) - Leta ((1 / 2 : ℝ), -(1 / 2 : ℝ))))
  have hDx_deriv : HasDerivAt (fun s ↦ goursatKernelDx ℓ P Q s y) dxx x := by
    have hline := hasDerivAt_prodMk (((hasDerivAt_id x).add_const y).div_const 2)
      (((hasDerivAt_id x).sub_const y).div_const 2)
    have hsum := ((hDxi_f.comp_hasDerivAt x hline).add
      (hDeta_f.comp_hasDerivAt x hline)).const_smul (1 / 2 : ℝ)
    have hfun : (fun s ↦ matToFun (goursatKernelDx ℓ P Q s y)) =
        (1 / 2 : ℝ) • ((fun q : ℝ × ℝ ↦ matToFun (goursatCharDxi ℓ P Q q.1 q.2)) ∘
            (fun s ↦ ((s + y) / 2, (s - y) / 2)) +
          (fun q : ℝ × ℝ ↦ matToFun (goursatCharDeta ℓ P Q q.1 q.2)) ∘
            (fun s ↦ ((s + y) / 2, (s - y) / 2))) := by
      ext s i j; simp [goursatKernelDx_def, matToFun]
    rw [hasDerivAt_matToFun, hfun]
    exact hsum
  have hDy_deriv : HasDerivAt (fun s ↦ goursatKernelDy ℓ P Q x s) dyy y := by
    have h1l : HasDerivAt (fun s ↦ (x + s) / 2) (1 / 2 : ℝ) y := by
      simpa using ((hasDerivAt_const y x).add (hasDerivAt_id y)).div_const 2
    have h2l : HasDerivAt (fun s ↦ (x - s) / 2) (-(1 / 2 : ℝ)) y := by
      simpa [neg_div] using ((hasDerivAt_const y x).sub (hasDerivAt_id y)).div_const 2
    have hline := hasDerivAt_prodMk h1l h2l
    have hdiff := ((hDxi_f.comp_hasDerivAt y hline).sub
      (hDeta_f.comp_hasDerivAt y hline)).const_smul (1 / 2 : ℝ)
    have hfun : (fun s ↦ matToFun (goursatKernelDy ℓ P Q x s)) =
        (1 / 2 : ℝ) • ((fun q : ℝ × ℝ ↦ matToFun (goursatCharDxi ℓ P Q q.1 q.2)) ∘
            (fun s ↦ ((x + s) / 2, (x - s) / 2)) -
          (fun q : ℝ × ℝ ↦ matToFun (goursatCharDeta ℓ P Q q.1 q.2)) ∘
            (fun s ↦ ((x + s) / 2, (x - s) / 2))) := by
      ext s i j; simp [goursatKernelDy_def, matToFun]
    rw [hasDerivAt_matToFun, hfun]
    exact hdiff
  have hlin : ∀ (L : ℝ × ℝ →L[ℝ] Fin N → Fin N → ℂ) (a b : ℝ),
      L (a, b) = a • L (1, 0) + b • L (0, 1) := fun L a b ↦ by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  have hdiff : dxx - dyy = Q x * goursatKernel ℓ P Q x y - goursatKernel ℓ P Q x y * P y := by
    have hG : dxx - dyy = matOfCLM N Gval := by
      simp only [dxx, dyy]
      rw [hlin Lxi (1 / 2) (1 / 2), hlin Lxi (1 / 2) (-(1 / 2)),
        hlin Leta (1 / 2) (1 / 2), hlin Leta (1 / 2) (-(1 / 2)), hBxi_eta, hBeta_xi]
      ext i j
      simp only [matOfCLM_apply, Matrix.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        Complex.real_smul]
      push_cast
      ring
    rw [hG]
    ext i j
    simp only [Gval, matOfCLM_apply, matToFun, Matrix.sub_apply, goursatF_def, goursatKernel_def,
      show (x + y) / 2 + (x - y) / 2 = x by ring, show (x + y) / 2 - (x - y) / 2 = y by ring]
  refine ⟨dxx, dyy, hdiff, fun i j ↦ ⟨?_, ?_,
    (hasDerivAt_matrix_iff.mp hDx_deriv) i j, (hasDerivAt_matrix_iff.mp hDy_deriv) i j⟩⟩
  · exact hderiv_x.mono fun _ hs ↦ (hasDerivAt_matrix_iff.mp hs) i j
  · exact hderiv_y.mono fun _ hs ↦ (hasDerivAt_matrix_iff.mp hs) i j

/-- Stability estimate `(2.19)` (`\label{lox3}`): `‖K‖` and `‖∂_x K‖` on `Ω_x` are bounded by
`C * supNormIcc x (Q - P)` uniformly over `x ∈ [0, ℓ]`. -/
theorem goursatKernel_bound_2_19 {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ∃ C ≥ 0, ∀ x ∈ Icc 0 ℓ,
      (∀ p ∈ omegaSub x, ‖goursatKernel ℓ P Q p.1 p.2‖ ≤ C * supNormIcc x (Q - P)) ∧
      (∀ p ∈ omegaSub x, ‖goursatKernelDx ℓ P Q p.1 p.2‖ ≤ C * supNormIcc x (Q - P)) := by
  let lam := 3 * (supNormIcc ℓ Q + supNormIcc ℓ P) + 1
  let M := supNormIcc ℓ Q + supNormIcc ℓ P
  let C₁ := 2 * ℓ * Real.exp (lam * ℓ)
  let C := max C₁ (1 / 2 + (3 / 2) * ℓ * M * C₁)
  have hM : 0 ≤ M := add_nonneg (supNormIcc_nonneg _ _) (supNormIcc_nonneg _ _)
  have hlam : 0 ≤ lam := by linarith
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by norm_num) hℓ) (Real.exp_pos _).le
  refine ⟨C, le_max_of_le_left hC₁, fun x hx ↦ ?_⟩
  let S := supNormIcc x (Q - P)
  have hS : 0 ≤ S := supNormIcc_nonneg _ _
  have hQP_cont : ContinuousOn (Q - P) (Icc 0 x) :=
    ((isC0MatrixOn_iff_continuousOn.mp hQ).sub (isC0MatrixOn_iff_continuousOn.mp hP)).mono
      (Icc_subset_Icc_right hx.2)
  let B := goursatCharKernel ℓ P Q
  have hB_cont : ContinuousOn (Function.uncurry B) (charDomain x) :=
    (continuous_linftyOp_of_continuous (continuous_goursatCharKernel hℓ hP hQ)).continuousOn
  let H : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun ξ η ↦
    (1 / 2 : ℝ) • (∫ r in 0..ξ, (Q r - P r)) + (1 / 2 : ℝ) • (∫ r in 0..η, (Q r - P r))
  have hH_bound : ∀ q ∈ charDomain x, ‖H q.1 q.2‖ ≤ ℓ * S := fun q hq ↦ by
    have hq' := mem_charDomain_iff.mp hq
    have hint : ∀ z ∈ Icc 0 x, ‖∫ r in 0..z, (Q r - P r)‖ ≤ x * S := fun z hz ↦ by
      calc ‖_‖ ≤ ∫ _r in 0..z, S := intervalIntegral.norm_integral_le_of_norm_le hz.1
            (ae_of_all _ fun r hr ↦ norm_le_supNormIcc (x := x) hQP_cont ⟨hr.1.le, hr.2.trans hz.2⟩)
            intervalIntegrable_const
        _ = z * S := by simp
        _ ≤ x * S := mul_le_mul_of_nonneg_right hz.2 hS
    calc ‖H q.1 q.2‖ ≤ ‖(1 / 2 : ℝ) • ∫ r in 0..q.1, (Q r - P r)‖ +
            ‖(1 / 2 : ℝ) • ∫ r in 0..q.2, (Q r - P r)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖∫ r in 0..q.1, (Q r - P r)‖ +
            (1 / 2 : ℝ) * ‖∫ r in 0..q.2, (Q r - P r)‖ := by simp [norm_smul]
      _ ≤ (1 / 2 : ℝ) * (x * S) + (1 / 2 : ℝ) * (x * S) := by
          gcongr
          · exact hint q.1 ⟨hq'.1.trans hq'.2.1, by linarith [hq'.1, hq'.2.2]⟩
          · exact hint q.2 ⟨hq'.1, by linarith [hq'.2.1, hq'.2.2]⟩
      _ ≤ ℓ * S := by nlinarith [hx.2, hS]
  have heq : ∀ q ∈ charDomain x, B q.1 q.2 = H q.1 q.2 +
      (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) +
      ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)) := fun q hq ↦ by
    have hvol := goursatCharKernel_eq_volterra hℓ hP hQ (charDomain_mono hx.2 hq)
    dsimp only at hvol; dsimp only [B]; rw [hvol]
  have hB_bound : ∀ q ∈ charDomain x, ‖B q.1 q.2‖ ≤ C₁ * S := fun q hq ↦ by
    have hexp : Real.exp (lam * x) ≤ Real.exp (lam * ℓ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hlam)
    calc ‖B q.1 q.2‖ ≤ 2 * (ℓ * S) * Real.exp (lam * x) :=
          volterra_char_bound hx.1 hx.2 hP hQ hB_cont hH_bound heq q hq
      _ ≤ 2 * (ℓ * S) * Real.exp (lam * ℓ) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C₁ * S := by simp only [C₁]; ring
  have hG_bound : ∀ q ∈ charDomain x, ‖goursatF P Q B q.1 q.2‖ ≤ M * (C₁ * S) := fun q hq ↦ by
    have hq' := mem_charDomain_iff.mp hq
    have hQle := norm_le_supNormIcc (x := ℓ) (r := q.1 + q.2)
      (isC0MatrixOn_iff_continuousOn.mp hQ) ⟨by linarith [hq'.1, hq'.2.1], hq'.2.2.trans hx.2⟩
    have hPle := norm_le_supNormIcc (x := ℓ) (r := q.1 - q.2)
      (isC0MatrixOn_iff_continuousOn.mp hP)
      ⟨by linarith [hq'.2.1], by linarith [hq'.1, hq'.2.2, hx.2]⟩
    have hBle := hB_bound q hq
    rw [goursatF_def]
    calc ‖Q (q.1 + q.2) * B q.1 q.2 - B q.1 q.2 * P (q.1 - q.2)‖
        ≤ ‖Q (q.1 + q.2) * B q.1 q.2‖ + ‖B q.1 q.2 * P (q.1 - q.2)‖ := norm_sub_le _ _
      _ ≤ ‖Q (q.1 + q.2)‖ * ‖B q.1 q.2‖ + ‖B q.1 q.2‖ * ‖P (q.1 - q.2)‖ :=
          add_le_add (Matrix.linfty_opNorm_mul _ _) (Matrix.linfty_opNorm_mul _ _)
      _ ≤ supNormIcc ℓ Q * (C₁ * S) + (C₁ * S) * supNormIcc ℓ P := by
          have := mul_nonneg hC₁ hS; have := supNormIcc_nonneg ℓ Q; gcongr
      _ = M * (C₁ * S) := by simp only [M]; ring
  have hInt_bound : ∀ {a b : ℝ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}, a ≤ b → b - a ≤ ℓ →
      (∀ t ∈ Ioc a b, ‖f t‖ ≤ M * (C₁ * S)) → ‖∫ t in a..b, f t‖ ≤ (ℓ * M * C₁) * S :=
    fun {a b f} hab hlen hf ↦ by
      calc ‖_‖ ≤ ∫ _t in a..b, (M * (C₁ * S)) :=
            intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ hf)
              intervalIntegrable_const
        _ = (b - a) * (M * (C₁ * S)) := by simp [intervalIntegral.integral_const]; ring
        _ ≤ ℓ * (M * (C₁ * S)) := mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = (ℓ * M * C₁) * S := by ring
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [omegaSub_def] at hp; rw [goursatKernel_def]
    have hle := hB_bound (toChar p) (toChar_mem_charDomain_iff.mpr hp)
    rw [toChar_apply] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
  · rw [omegaSub_def] at hp
    have hq' := mem_charDomain_iff.mp (toChar_mem_charDomain_iff.mpr hp)
    rw [toChar_apply] at hq'
    dsimp only at hq'
    let ξ := (p.1 + p.2) / 2
    let η := (p.1 - p.2) / 2
    have hξ_eq : ξ = (p.1 + p.2) / 2 := rfl
    have hη_eq : η = (p.1 - p.2) / 2 := rfl
    have hξI : ξ ∈ Icc 0 x := ⟨by linarith [hq'.1, hq'.2.1], by linarith [hq'.1, hq'.2.2]⟩
    have hηI : η ∈ Icc 0 x := ⟨hq'.1, hq'.2.1.trans (by linarith [hq'.1, hq'.2.2])⟩
    have h1 : ∀ z ∈ Icc 0 x, ‖(1 / 2 : ℝ) • (Q z - P z)‖ ≤ (1 / 2 : ℝ) * S := fun z hz ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_le_supNormIcc (x := x) hQP_cont hz) (by norm_num)
    have hBxi : ‖goursatCharDxi ℓ P Q ξ η‖ ≤ (1 / 2 + ℓ * M * C₁) * S := by
      have h2 := hInt_bound (f := fun τ ↦ goursatF P Q B ξ τ) hq'.1
        (by linarith [hηI.2, hx.2]) fun τ hτ ↦ hG_bound (ξ, τ)
          (mem_charDomain_iff.mpr
            ⟨hτ.1.le, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2, hξ_eq, hη_eq]⟩)
      rw [goursatCharDxi_eq_goursatF]
      calc ‖(1 / 2 : ℝ) • (Q ξ - P ξ) + ∫ τ in 0..η, goursatF P Q B ξ τ‖
          ≤ ‖(1 / 2 : ℝ) • (Q ξ - P ξ)‖ + ‖∫ τ in 0..η, goursatF P Q B ξ τ‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * S + (ℓ * M * C₁) * S := add_le_add (h1 ξ hξI) h2
        _ = (1 / 2 + ℓ * M * C₁) * S := by ring
    have hBeta : ‖goursatCharDeta ℓ P Q ξ η‖ ≤ (1 / 2 + 2 * ℓ * M * C₁) * S := by
      have h2 := hInt_bound (f := fun τ ↦ goursatF P Q B η τ) hq'.1
        (by linarith [hηI.2, hx.2]) fun τ hτ ↦ hG_bound (η, τ)
          (mem_charDomain_iff.mpr
            ⟨hτ.1.le, hτ.2, by linarith [hτ.2, hq'.2.1, hq'.2.2, hη_eq]⟩)
      have h3 := hInt_bound (f := fun r ↦ goursatF P Q B r η) hq'.2.1
        (by linarith [hξI.2, hηI.1, hx.2]) fun r hr ↦ hG_bound (r, η)
          (mem_charDomain_iff.mpr
            ⟨hq'.1, hr.1.le, by linarith [hr.2, hq'.2.2, hξ_eq, hη_eq]⟩)
      rw [goursatCharDeta_def]
      calc ‖(1 / 2 : ℝ) • (Q η - P η) + (∫ τ in 0..η, goursatF P Q B η τ) +
              ∫ r in η..ξ, goursatF P Q B r η‖
          ≤ ‖(1 / 2 : ℝ) • (Q η - P η)‖ + ‖∫ τ in 0..η, goursatF P Q B η τ‖ +
              ‖∫ r in η..ξ, goursatF P Q B r η‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (1 / 2 : ℝ) * S + (ℓ * M * C₁) * S + (ℓ * M * C₁) * S :=
            add_le_add (add_le_add (h1 η hηI) h2) h3
        _ = (1 / 2 + 2 * ℓ * M * C₁) * S := by ring
    rw [goursatKernelDx_def]
    calc ‖(1 / 2 : ℝ) • (goursatCharDxi ℓ P Q ξ η + goursatCharDeta ℓ P Q ξ η)‖
        = (1 / 2 : ℝ) * ‖goursatCharDxi ℓ P Q ξ η + goursatCharDeta ℓ P Q ξ η‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖goursatCharDxi ℓ P Q ξ η‖ + ‖goursatCharDeta ℓ P Q ξ η‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 + ℓ * M * C₁) * S + (1 / 2 + 2 * ℓ * M * C₁) * S) := by gcongr
      _ = (1 / 2 + (3 / 2) * ℓ * M * C₁) * S := by ring
      _ ≤ C * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS

/-- Hyperbolic PDE `∂_x^2 K - ∂_y^2 K = Q(x) K(x, y) - K(x, y) P(y)` on `omegaOpen ℓ`
under `Matrix.Norms.Operator`. -/
theorem goursatKernel_pde {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ∀ p ∈ omegaOpen ℓ,
      deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q t p.2) s) p.1 -
        deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q p.1 t) s) p.2 =
      Q p.1 * goursatKernel ℓ P Q p.1 p.2 - goursatKernel ℓ P Q p.1 p.2 * P p.2 := by
  rintro ⟨x, y⟩ hp
  obtain ⟨dxx, dyy, hdiff, h⟩ := goursatKernel_pde_derivs_aux hℓ hP hQ hp
  have hdx : deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q t y) s) x = dxx := by
    have h1 : ∀ᶠ s in 𝓝 x,
        deriv (fun t ↦ goursatKernel ℓ P Q t y) s = goursatKernelDx ℓ P Q s y :=
      (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ (h i j).1).mono
        fun s hs ↦ (hasDerivAt_matrix_iff.mpr hs).deriv
    have h2 : HasDerivAt (fun s ↦ goursatKernelDx ℓ P Q s y) dxx x :=
      hasDerivAt_matrix_iff.mpr fun i j ↦ (h i j).2.2.1
    exact (Filter.EventuallyEq.deriv_eq h1).trans h2.deriv
  have hdy : deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q x t) s) y = dyy := by
    have h1 : ∀ᶠ s in 𝓝 y,
        deriv (fun t ↦ goursatKernel ℓ P Q x t) s = goursatKernelDy ℓ P Q x s :=
      (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ (h i j).2.1).mono
        fun s hs ↦ (hasDerivAt_matrix_iff.mpr hs).deriv
    have h2 : HasDerivAt (fun s ↦ goursatKernelDy ℓ P Q x s) dyy y :=
      hasDerivAt_matrix_iff.mpr fun i j ↦ (h i j).2.2.2
    exact (Filter.EventuallyEq.deriv_eq h1).trans h2.deriv
  rw [hdx, hdy, hdiff]

end NormedPDEAndBounds

section EntrywisePDE

/-- Entrywise horizontal derivative `∂_x K_{ij}(x, y) = (goursatKernelDx ℓ P Q x y)_{ij}`. -/
theorem hasDerivWithinAt_goursatKernel_x_entrywise {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {x y : ℝ} (hp : (x, y) ∈ omegaClosed ℓ) (i j : Fin N) :
    HasDerivWithinAt (fun t ↦ goursatKernel ℓ P Q t y i j)
      (goursatKernelDx ℓ P Q x y i j) (Icc y ℓ) x :=
  open scoped Matrix.Norms.Operator in
  (hasDerivWithinAt_matrix_iff.mp (hasDerivWithinAt_goursatKernel_x hℓ hP hQ hp)) i j

/-- Entrywise vertical derivative `∂_y K_{ij}(x, y) = (goursatKernelDy ℓ P Q x y)_{ij}`. -/
theorem hasDerivWithinAt_goursatKernel_y_entrywise {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {x y : ℝ} (hp : (x, y) ∈ omegaClosed ℓ) (i j : Fin N) :
    HasDerivWithinAt (fun t ↦ goursatKernel ℓ P Q x t i j)
      (goursatKernelDy ℓ P Q x y i j) (Icc 0 x) y :=
  open scoped Matrix.Norms.Operator in
  (hasDerivWithinAt_matrix_iff.mp (hasDerivWithinAt_goursatKernel_y hℓ hP hQ hp)) i j

/-- Entrywise boundary condition `∂_y K_{ij}(x, 0) = 0` for `x ∈ [0, ℓ]` from `(2.1)`. -/
theorem goursatKernel_boundary_y_zero_entrywise {N : ℕ} {ℓ : ℝ}
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ∀ x ∈ Icc 0 ℓ, ∀ i j : Fin N,
      HasDerivWithinAt (fun y ↦ goursatKernel ℓ P Q x y i j) 0 (Icc 0 x) 0 :=
  fun x hx i j ↦ open scoped Matrix.Norms.Operator in
    (hasDerivWithinAt_matrix_iff.mp (goursatKernel_boundary_y_zero hP hQ x hx)) i j

/-- Entrywise diagonal condition `d/dx K_{ij}(x, x) = ((1/2)(Q(x) - P(x)))_{ij}` from `(2.1)`. -/
theorem goursatKernel_diag_hasDerivWithinAt_entrywise {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ∀ x ∈ Icc 0 ℓ, ∀ i j : Fin N,
      HasDerivWithinAt (fun t ↦ goursatKernel ℓ P Q t t i j)
        (((1 / 2 : ℝ) • (Q x - P x)) i j) (Icc 0 ℓ) x :=
  fun x hx i j ↦ open scoped Matrix.Norms.Operator in
    (hasDerivWithinAt_matrix_iff.mp (goursatKernel_diag_hasDerivWithinAt hℓ hP hQ x hx)) i j

/-- Entrywise hyperbolic PDE `∂_x^2 K_{ij} - ∂_y^2 K_{ij} = (Q K - K P)_{ij}` on
`omegaOpen ℓ`. -/
theorem goursatKernel_pde_entrywise {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ∀ p ∈ omegaOpen ℓ, ∀ i j : Fin N,
      deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q t p.2 i j) s) p.1 -
        deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q p.1 t i j) s) p.2 =
      (Q p.1 * goursatKernel ℓ P Q p.1 p.2 - goursatKernel ℓ P Q p.1 p.2 * P p.2) i j := by
  rintro ⟨x, y⟩ hp i j
  obtain ⟨dxx, dyy, hdiff, h⟩ := goursatKernel_pde_derivs_aux hℓ hP hQ hp
  obtain ⟨hx1, hy1, hx2, hy2⟩ := h i j
  have hdx : deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q t y i j) s) x = dxx i j :=
    (Filter.EventuallyEq.deriv_eq (hx1.mono fun _ hs ↦ hs.deriv)).trans hx2.deriv
  have hdy : deriv (fun s ↦ deriv (fun t ↦ goursatKernel ℓ P Q x t i j) s) y = dyy i j :=
    (Filter.EventuallyEq.deriv_eq (hy1.mono fun _ hs ↦ hs.deriv)).trans hy2.deriv
  rw [hdx, hdy, ← hdiff, Matrix.sub_apply]

end EntrywisePDE

end PhysicalAndEstimates

end Papers.arxiv_2407_12205
