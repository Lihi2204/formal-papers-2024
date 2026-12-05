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
public import Papers.arxiv_2407_12205.GoursatVolterra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Partial Derivatives and `C¹` Regularity for the Goursat Kernel

Develops the convex 3-segment MVT differentiability criterion on `charDomain ℓ` and establishes
continuous characteristic partial derivatives `goursatCharDxi`, `goursatCharDeta` and `C¹`
regularity (`ContDiffOn ℝ 1`) of `goursatCharKernel` when `P, Q ∈ C⁰([0, ℓ])`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.12205».hasFDerivWithinAt_charDomain_of_partials`: convex 3-segment MVT
  differentiability criterion on `charDomain ℓ`.
* `Papers.«arxiv-2407.12205».contDiffOn_succ_charDomain_of_partials`: upgrading `C^n` slice
  partials to `ContDiffOn ℝ (n + 1)` on `charDomain ℓ`.
* `Papers.«arxiv-2407.12205».goursatCharDxi`, `goursatCharDeta`: explicit characteristic
  partial derivatives of `goursatCharKernel`.
* `Papers.«arxiv-2407.12205».hasDerivWithinAt_goursatCharKernel_xi`,
  `hasDerivWithinAt_goursatCharKernel_eta`, `hasFDerivWithinAt_goursatCharKernel`,
  `goursatCharKernel_contDiffOn_one`: slice derivatives, Fréchet differentiability, and `C¹`
  regularity of `goursatCharKernel` on `charDomain ℓ`.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 2, Lemma 1 (`\label{Asol}`, `(2.1)`–`(2.3)`): characteristic integral representation
    and first-order characteristic regularity of `B(ξ, η)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Convex 3-Segment Mean Value Theorem on `charDomain ℓ` -/

section CharDomainMVT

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

private lemma mvt_vert_charDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : ℝ} {f fy : ℝ × ℝ → E} {v : E} {x a b ε : ℝ}
    (hdy : ∀ q ∈ charDomain ℓ,
      HasDerivWithinAt (fun τ ↦ f (q.1, τ)) (fy q) (Icc 0 (min q.1 (ℓ - q.1))) q.2)
    (ha : (x, a) ∈ charDomain ℓ) (hb : (x, b) ∈ charDomain ℓ)
    (hbound : ∀ t ∈ Icc (min a b) (max a b), ‖fy (x, t) - v‖ ≤ ε) :
    ‖f (x, b) - f (x, a) - (b - a) • v‖ ≤ ε * |b - a| := by
  have ha' := mem_charDomain_iff.mp ha
  have hb' := mem_charDomain_iff.mp hb
  have hsub : Icc (min a b) (max a b) ⊆ Icc 0 (min x (ℓ - x)) := fun t ht ↦
    ⟨(le_min ha'.1 hb'.1).trans ht.1, ht.2.trans (max_le
      (le_min ha'.2.1 (by linarith [ha'.2.2])) (le_min hb'.2.1 (by linarith [hb'.2.2])))⟩
  exact mvt_sub_smul_le (f := fun τ ↦ f (x, τ)) (f' := fun τ ↦ fy (x, τ))
    (fun t ht ↦ (hdy (x, t) (mem_charDomain_iff.mpr ⟨(hsub ht).1,
      (hsub ht).2.trans (min_le_left _ _),
      by linarith [(hsub ht).2.trans (min_le_right _ _)]⟩)).mono hsub) hbound

/-- On `charDomain ℓ`, continuous slice partial derivatives along the horizontal
(`Icc η (ℓ - η)`) and vertical (`Icc 0 (min ξ (ℓ - ξ))`) slices imply `HasFDerivWithinAt` on
`charDomain ℓ`, proved via `(ξ₀, η₀) → (ξ₀, min η₀ η) → (ξ, min η₀ η) → (ξ, η)`. -/
theorem hasFDerivWithinAt_charDomain_of_partials {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : ℝ}
    {f fx fy : ℝ × ℝ → E} (hfx : ContinuousOn fx (charDomain ℓ))
    (hfy : ContinuousOn fy (charDomain ℓ))
    (hdx : ∀ q ∈ charDomain ℓ,
      HasDerivWithinAt (fun r ↦ f (r, q.2)) (fx q) (Icc q.2 (ℓ - q.2)) q.1)
    (hdy : ∀ q ∈ charDomain ℓ,
      HasDerivWithinAt (fun τ ↦ f (q.1, τ)) (fy q) (Icc 0 (min q.1 (ℓ - q.1))) q.2)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ charDomain ℓ) :
    HasFDerivWithinAt f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx q₀) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fy q₀)) (charDomain ℓ) q₀ := by
  let L : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx q₀) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fy q₀)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hfx_b⟩ := Metric.continuousWithinAt_iff.mp (hfx q₀ hq₀) (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hfy_b⟩ := Metric.continuousWithinAt_iff.mp (hfy q₀ hq₀) (c / 2) (half_pos hc)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {q} ⟨hq_b, hq⟩ ↦ ?_⟩
  dsimp only
  rw [Metric.mem_ball, dist_eq_norm] at hq_b
  have hq₀' := mem_charDomain_iff.mp hq₀
  have hq' := mem_charDomain_iff.mp hq
  let m : ℝ := min q₀.2 q.2
  have hm0 : 0 ≤ m := le_min hq₀'.1 hq'.1
  have hq₀m : (q₀.1, m) ∈ charDomain ℓ := mem_charDomain_iff.mpr
    ⟨hm0, (min_le_left _ _).trans hq₀'.2.1, by linarith [min_le_left q₀.2 q.2, hq₀'.2.2]⟩
  have hqm : (q.1, m) ∈ charDomain ℓ := mem_charDomain_iff.mpr
    ⟨hm0, (min_le_right _ _).trans hq'.2.1, by linarith [min_le_right q₀.2 q.2, hq'.2.2]⟩
  have hq1_le : |q.1 - q₀.1| ≤ ‖q - q₀‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (q - q₀)
  have hq2_le : |q.2 - q₀.2| ≤ ‖q - q₀‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (q - q₀)
  have hfy_b' : ∀ {x t : ℝ}, (x, t) ∈ charDomain ℓ → |x - q₀.1| ≤ ‖q - q₀‖ →
      t ∈ Icc (min q₀.2 q.2) (max q₀.2 q.2) → ‖fy (x, t) - fy q₀‖ ≤ c / 2 := by
    intro x t hmem hx ht
    have hdist : dist (x, t) q₀ < δ₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hx.trans_lt (hq_b.trans_le (min_le_right _ _)))
        ((abs_sub_le_of_mem_Icc_min_max ht).trans_lt
          (hq2_le.trans_lt (hq_b.trans_le (min_le_right _ _))))
    exact (dist_eq_norm (fy (x, t)) (fy q₀) ▸ hfy_b hmem hdist).le
  have hseg1 : ‖f (q₀.1, m) - f q₀ - (m - q₀.2) • fy q₀‖ ≤ (c / 2) * |m - q₀.2| := by
    refine mvt_vert_charDomain hdy hq₀ hq₀m fun t ht ↦ ?_
    rw [min_eq_right (min_le_left _ _), max_eq_left (min_le_left _ _)] at ht
    exact hfy_b' (mem_charDomain_iff.mpr
      ⟨hm0.trans ht.1, ht.2.trans hq₀'.2.1, by linarith [ht.2, hq₀'.2.2]⟩)
      (by simp [norm_nonneg]) ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  have hseg3 : ‖f q - f (q.1, m) - (q.2 - m) • fy q₀‖ ≤ (c / 2) * |q.2 - m| := by
    refine (mvt_vert_charDomain hdy hqm hq fun t ht ↦ ?_).trans_eq rfl
    rw [min_eq_left (min_le_right _ _), max_eq_right (min_le_right _ _)] at ht
    exact hfy_b' (mem_charDomain_iff.mpr
      ⟨hm0.trans ht.1, ht.2.trans hq'.2.1, by linarith [ht.2, hq'.2.2]⟩)
      hq1_le ⟨ht.1, ht.2.trans (le_max_right _ _)⟩
  have hseg2 : ‖f (q.1, m) - f (q₀.1, m) - (q.1 - q₀.1) • fx q₀‖ ≤ (c / 2) * |q.1 - q₀.1| := by
    have hsub : Icc (min q₀.1 q.1) (max q₀.1 q.1) ⊆ Icc m (ℓ - m) := fun s hs ↦
      ⟨(le_min ((min_le_left _ _).trans hq₀'.2.1) ((min_le_right _ _).trans hq'.2.1)).trans hs.1,
        hs.2.trans (max_le (by linarith [min_le_left q₀.2 q.2, hq₀'.2.2])
          (by linarith [min_le_right q₀.2 q.2, hq'.2.2]))⟩
    have hm_le : |m - q₀.2| ≤ |q.2 - q₀.2| := abs_sub_le_of_mem_Icc_min_max
      ⟨le_rfl, (min_le_left q₀.2 q.2).trans (le_max_left _ _)⟩
    refine mvt_sub_smul_le (f := fun r ↦ f (r, m)) (f' := fun r ↦ fx (r, m))
      (fun s hs ↦ (hdx (s, m) (mem_charDomain_iff.mpr
        ⟨hm0, (hsub hs).1, by linarith [(hsub hs).2]⟩)).mono hsub) fun s hs ↦ ?_
    have hmem : (s, m) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hm0, (hsub hs).1, by linarith [(hsub hs).2]⟩
    have hdist : dist (s, m) q₀ < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt ((abs_sub_le_of_mem_Icc_min_max hs).trans_lt
        (hq1_le.trans_lt (hq_b.trans_le (min_le_left _ _))))
        (hm_le.trans_lt (hq2_le.trans_lt (hq_b.trans_le (min_le_left _ _))))
    exact (dist_eq_norm (fx (s, m)) (fx q₀) ▸ hfx_b hmem hdist).le
  have hy_sum : |q.2 - m| + |m - q₀.2| = |q.2 - q₀.2| := by
    rcases le_total q₀.2 q.2 with h | h
    · rw [show m = q₀.2 from min_eq_left h, sub_self, abs_zero, add_zero]
    · rw [show m = q.2 from min_eq_right h, sub_self, abs_zero, zero_add, abs_sub_comm]
  have hdiff_eq : f q - f q₀ - L (q - q₀) = (f q - f (q.1, m) - (q.2 - m) • fy q₀) +
      (f (q.1, m) - f (q₀.1, m) - (q.1 - q₀.1) • fx q₀) +
      (f (q₀.1, m) - f q₀ - (m - q₀.2) • fy q₀) := by
    have hL : L (q - q₀) = (q.1 - q₀.1) • fx q₀ + (q.2 - q₀.2) • fy q₀ := by simp [L]
    rw [hL, show q.2 - q₀.2 = (q.2 - m) + (m - q₀.2) by ring, add_smul]; abel
  change ‖f q - f q₀ - L (q - q₀)‖ ≤ c * ‖q - q₀‖
  rw [hdiff_eq]
  calc ‖_‖ ≤ ‖f q - f (q.1, m) - (q.2 - m) • fy q₀ +
          (f (q.1, m) - f (q₀.1, m) - (q.1 - q₀.1) • fx q₀)‖ +
          ‖f (q₀.1, m) - f q₀ - (m - q₀.2) • fy q₀‖ := norm_add_le _ _
    _ ≤ ‖f q - f (q.1, m) - (q.2 - m) • fy q₀‖ +
          ‖f (q.1, m) - f (q₀.1, m) - (q.1 - q₀.1) • fx q₀‖ +
          ‖f (q₀.1, m) - f q₀ - (m - q₀.2) • fy q₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (c / 2) * |q.2 - m| + (c / 2) * |q.1 - q₀.1| + (c / 2) * |m - q₀.2| := by gcongr
    _ = (c / 2) * |q.1 - q₀.1| + (c / 2) * (|q.2 - m| + |m - q₀.2|) := by ring
    _ ≤ (c / 2) * ‖q - q₀‖ + (c / 2) * ‖q - q₀‖ := by rw [hy_sum]; gcongr
    _ = c * ‖q - q₀‖ := by ring

/-- Upgrading `ContDiffOn ℝ n` slice partials on `charDomain ℓ` to `ContDiffOn ℝ (n + 1)` via
`contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`. -/
theorem contDiffOn_succ_charDomain_of_partials {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ}
    {f fx fy : ℝ × ℝ → E} (hfx : ContDiffOn ℝ n fx (charDomain ℓ))
    (hfy : ContDiffOn ℝ n fy (charDomain ℓ))
    (hdx : ∀ q ∈ charDomain ℓ,
      HasDerivWithinAt (fun r ↦ f (r, q.2)) (fx q) (Icc q.2 (ℓ - q.2)) q.1)
    (hdy : ∀ q ∈ charDomain ℓ,
      HasDerivWithinAt (fun τ ↦ f (q.1, τ)) (fy q) (Icc 0 (min q.1 (ℓ - q.1))) q.2) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (charDomain ℓ) := by
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (uniqueDiffOn_charDomain hℓ)).mpr ⟨fun h ↦ False.elim (by simp at h), ?_⟩
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] E := fun q ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx q) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fy q)
  refine ⟨L, ?_, fun q hq ↦ hasFDerivWithinAt_charDomain_of_partials hfx.continuousOn
    hfy.continuousOn hdx hdy hq⟩
  exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn hfx).add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn hfy)

end CharDomainMVT

/-! ### 2. Characteristic Derivatives and `C¹` Regularity -/

section CharC1

private def matToFun {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ :=
  fun i j ↦ A i j

private def matOfCLM (N : ℕ) : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun A := Matrix.of A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    rw [← continuousOn_univ, continuousOn_matrix_iff]
    intro i j
    exact ((continuous_apply j).comp (continuous_apply i)).continuousOn

section CharDDefs

open scoped Matrix.Norms.Operator

private lemma hasDerivWithinAt_matToFun {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔
      HasDerivWithinAt (fun t ↦ matToFun (f t)) (matToFun f') s x := by
  rw [hasDerivWithinAt_matrix_iff]
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have h1 : ∀ g : ℝ → Fin N → ℂ, ∀ g' : Fin N → ℂ,
      HasFDerivWithinAt g (ContinuousLinearMap.toSpanSingleton ℝ g') s x ↔
        ∀ j, HasFDerivWithinAt (fun t ↦ g t j)
          (ContinuousLinearMap.toSpanSingleton ℝ (g' j)) s x := by
    intro g g'
    have heq : ContinuousLinearMap.toSpanSingleton ℝ g' =
        ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (g' j) := by
      ext j; simp
    rw [heq]; exact hasFDerivWithinAt_pi
  have h2 : HasFDerivWithinAt (fun t ↦ matToFun (f t))
        (ContinuousLinearMap.toSpanSingleton ℝ (matToFun f')) s x ↔
      ∀ i, HasFDerivWithinAt (fun t ↦ matToFun (f t) i)
        (ContinuousLinearMap.toSpanSingleton ℝ (matToFun f' i)) s x := by
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (matToFun f') =
        ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ (matToFun f' i) := by
      ext i; simp
    rw [heq]; exact hasFDerivWithinAt_pi
  rw [h2]
  simp_rw [h1, matToFun]

/-- Explicit characteristic `ξ`-derivative `B_ξ(ξ, η)` of `goursatCharKernel ℓ P Q`. -/
def goursatCharDxi {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (ξ η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let B := goursatCharKernel ℓ P Q
  (1 / 2 : ℝ) • (Q ξ - P ξ) + ∫ τ in 0..η, (Q (ξ + τ) * B ξ τ - B ξ τ * P (ξ - τ))

/-- Explicit characteristic `η`-derivative `B_η(ξ, η)` of `goursatCharKernel ℓ P Q`. -/
def goursatCharDeta {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (ξ η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let B := goursatCharKernel ℓ P Q
  let G := goursatF P Q B
  (1 / 2 : ℝ) • (Q η - P η) + (∫ τ in 0..η, G η τ) + ∫ r in η..ξ, G r η

theorem goursatCharDxi_def {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (ξ η : ℝ) :
    goursatCharDxi ℓ P Q ξ η = (1 / 2 : ℝ) • (Q ξ - P ξ) +
      ∫ τ in 0..η, (Q (ξ + τ) * goursatCharKernel ℓ P Q ξ τ -
        goursatCharKernel ℓ P Q ξ τ * P (ξ - τ)) := by rfl

theorem goursatCharDeta_def {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (ξ η : ℝ) :
    goursatCharDeta ℓ P Q ξ η = (1 / 2 : ℝ) • (Q η - P η) +
      (∫ τ in 0..η, goursatF P Q (goursatCharKernel ℓ P Q) η τ) +
      ∫ r in η..ξ, goursatF P Q (goursatCharKernel ℓ P Q) r η := by rfl

theorem goursatCharDxi_eq_goursatF {N : ℕ} (ℓ : ℝ)
    (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (ξ η : ℝ) :
    goursatCharDxi ℓ P Q ξ η = (1 / 2 : ℝ) • (Q ξ - P ξ) +
      ∫ τ in 0..η, goursatF P Q (goursatCharKernel ℓ P Q) ξ τ := by
  simp only [goursatCharDxi_def, goursatF_def]

private lemma goursatF_extendC0_eq {N : ℕ} (ℓ : ℝ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} {B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r τ : ℝ} (hmem : (r, τ) ∈ charDomain ℓ) :
    goursatF (extendC0 ℓ P) (extendC0 ℓ Q) B r τ = goursatF P Q B r τ := by
  have hrτ := mem_charDomain_iff.mp hmem
  have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hrτ.1, hrτ.2.1], hrτ.2.2⟩
  have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hrτ.2.1], by linarith [hrτ.1, hrτ.2.2]⟩
  simp only [goursatF_def, extendC0_of_mem Q hadd, extendC0_of_mem P hsub]

private lemma hasDerivAt_integral_right_mat {N : ℕ}
    {f : ℝ → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun u ↦ ∫ t in a..u, f t) (f x) x := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hfc : Continuous (fun t ↦ f t i j) := by
    have hf₀ := continuous_of_linftyOp hf
    exact continuousOn_univ.mp ((continuousOn_matrix_iff.mp (hf₀.continuousOn (s := univ))) i j)
  have hd := intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable a x)
    (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
    intervalIntegral_matrix_apply (hf.continuousOn (s := uIcc a u)) i j)

private lemma integral_sub_extendC0 {N : ℕ} (ℓ : ℝ)
    (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) {z : ℝ} (hz : z ∈ Icc 0 ℓ) :
    ∫ r in 0..z, (Q r - P r) = ∫ r in 0..z, (extendC0 ℓ Q r - extendC0 ℓ P r) :=
  intervalIntegral.integral_congr fun r hr ↦ by
    rw [uIcc_of_le hz.1] at hr
    have hrI : r ∈ Icc 0 ℓ := ⟨hr.1, hr.2.trans hz.2⟩
    simp [extendC0_of_mem Q hrI, extendC0_of_mem P hrI]

theorem continuousOn_goursatCharDxi {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ContinuousOn (Function.uncurry (goursatCharDxi ℓ P Q)) (charDomain ℓ) := by
  have hP₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hP)
  have hQ₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hQ)
  have hG := continuous_goursatF hP₀ hQ₀ (continuous_goursatCharKernel hℓ hP hQ)
  let G₀ := goursatF (extendC0 ℓ P) (extendC0 ℓ Q) (goursatCharKernel ℓ P Q)
  have hF : Continuous (fun q : ℝ × ℝ ↦
      (1 / 2 : ℝ) • (extendC0 ℓ Q q.1 - extendC0 ℓ P q.1) + ∫ τ in 0..q.2, G₀ q.1 τ) :=
    (continuous_smul_matrix continuous_const ((hQ₀.sub hP₀).comp continuous_fst)).add
      (continuous_matrix_parametric_intervalIntegral (G := fun (q : ℝ × ℝ) τ ↦ G₀ q.1 τ)
        (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_const continuous_snd)
  refine hF.continuousOn.congr fun q hq ↦ ?_
  have hq' := mem_charDomain_iff.mp hq
  have hξ : q.1 ∈ Icc 0 ℓ := ⟨hq'.1.trans hq'.2.1, by linarith [hq'.1, hq'.2.2]⟩
  have heq : ∫ τ in 0..q.2, G₀ q.1 τ =
      ∫ τ in 0..q.2, goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hq'.1] at hτ
      exact goursatF_extendC0_eq ℓ (mem_charDomain_iff.mpr
        ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩)
  change goursatCharDxi ℓ P Q q.1 q.2 = _
  dsimp only
  rw [goursatCharDxi_eq_goursatF, ← heq, extendC0_of_mem Q hξ, extendC0_of_mem P hξ]

theorem continuousOn_goursatCharDeta {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ContinuousOn (Function.uncurry (goursatCharDeta ℓ P Q)) (charDomain ℓ) := by
  have hP₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hP)
  have hQ₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hQ)
  have hG := continuous_goursatF hP₀ hQ₀ (continuous_goursatCharKernel hℓ hP hQ)
  let G₀ := goursatF (extendC0 ℓ P) (extendC0 ℓ Q) (goursatCharKernel ℓ P Q)
  have hF : Continuous (fun q : ℝ × ℝ ↦
      (1 / 2 : ℝ) • (extendC0 ℓ Q q.2 - extendC0 ℓ P q.2) +
        (∫ τ in 0..q.2, G₀ q.2 τ) + ∫ r in q.2..q.1, G₀ r q.2) :=
    ((continuous_smul_matrix continuous_const ((hQ₀.sub hP₀).comp continuous_snd)).add
      (continuous_matrix_parametric_intervalIntegral (G := fun (q : ℝ × ℝ) τ ↦ G₀ q.2 τ)
        (hG.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        continuous_const continuous_snd)).add
      (continuous_matrix_parametric_intervalIntegral (G := fun (q : ℝ × ℝ) r ↦ G₀ r q.2)
        (hG.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        continuous_snd continuous_fst)
  refine hF.continuousOn.congr fun q hq ↦ ?_
  have hq' := mem_charDomain_iff.mp hq
  have hη : q.2 ∈ Icc 0 ℓ := ⟨hq'.1, hq'.2.1.trans (by linarith [hq'.1, hq'.2.2])⟩
  have heq1 : ∫ τ in 0..q.2, G₀ q.2 τ =
      ∫ τ in 0..q.2, goursatF P Q (goursatCharKernel ℓ P Q) q.2 τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hq'.1] at hτ
      exact goursatF_extendC0_eq ℓ (mem_charDomain_iff.mpr
        ⟨hτ.1, hτ.2, by linarith [hτ.2, hq'.2.1, hq'.2.2]⟩)
  have heq2 : ∫ r in q.2..q.1, G₀ r q.2 =
      ∫ r in q.2..q.1, goursatF P Q (goursatCharKernel ℓ P Q) r q.2 :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hq'.2.1] at hr
      exact goursatF_extendC0_eq ℓ
        (mem_charDomain_iff.mpr ⟨hq'.1, hr.1, by linarith [hr.2, hq'.2.2]⟩)
  change goursatCharDeta ℓ P Q q.1 q.2 = _
  dsimp only
  rw [goursatCharDeta_def, ← heq1, ← heq2, extendC0_of_mem Q hη, extendC0_of_mem P hη]

private lemma continuousOn_matToFun_of {N : ℕ} {f : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {s : Set (ℝ × ℝ)} (hf : ContinuousOn f s) :
    ContinuousOn (fun q ↦ matToFun (f q)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (continuousOn_matrix_iff.mp hf) i j

/-- Horizontal slice derivative `∂_ξ B(ξ, η) = goursatCharDxi ℓ P Q ξ η` on `charDomain ℓ`. -/
theorem hasDerivWithinAt_goursatCharKernel_xi {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    HasDerivWithinAt (fun r ↦ goursatCharKernel ℓ P Q r q.2)
      (goursatCharDxi ℓ P Q q.1 q.2) (Icc q.2 (ℓ - q.2)) q.1 := by
  have hq' := mem_charDomain_iff.mp hq
  have hP₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hP)
  have hQ₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hQ)
  have hG := continuous_goursatF hP₀ hQ₀ (continuous_goursatCharKernel hℓ hP hQ)
  let G₀ := goursatF (extendC0 ℓ P) (extendC0 ℓ Q) (goursatCharKernel ℓ P Q)
  have hinner : Continuous (fun r ↦ ∫ τ in 0..q.2, G₀ r τ) :=
    continuous_matrix_parametric_intervalIntegral hG continuous_const continuous_const
  let c₀ := (1 / 2 : ℝ) • (∫ r in 0..q.2, (Q r - P r)) +
    (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * goursatCharKernel ℓ P Q r τ -
      goursatCharKernel ℓ P Q r τ * P (r - τ)))
  let Φ : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ξ ↦
    c₀ + (1 / 2 : ℝ) • (∫ r in 0..ξ, (extendC0 ℓ Q r - extendC0 ℓ P r)) +
      ∫ r in q.2..ξ, ∫ τ in 0..q.2, G₀ r τ
  have hQP_c : Continuous (fun r ↦ extendC0 ℓ Q r - extendC0 ℓ P r) :=
    (continuous_linftyOp_of_continuous hQ₀).sub (continuous_linftyOp_of_continuous hP₀)
  have hd1 := (hasDerivAt_integral_right_mat hQP_c 0 q.1).const_smul (1 / 2 : ℝ)
  have hd2 := hasDerivAt_integral_right_mat (continuous_linftyOp_of_continuous hinner) q.2 q.1
  have hΦ : HasDerivAt Φ ((1 / 2 : ℝ) • (extendC0 ℓ Q q.1 - extendC0 ℓ P q.1) +
      ∫ τ in 0..q.2, G₀ q.1 τ) q.1 := by
    have h0 := ((hasDerivAt_const q.1 c₀).add hd1).add hd2
    rwa [zero_add] at h0
  have hξ : q.1 ∈ Icc 0 ℓ := ⟨hq'.1.trans hq'.2.1, by linarith [hq'.1, hq'.2.2]⟩
  have heq_G : ∫ τ in 0..q.2, G₀ q.1 τ =
      ∫ τ in 0..q.2, goursatF P Q (goursatCharKernel ℓ P Q) q.1 τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hq'.1] at hτ
      exact goursatF_extendC0_eq ℓ (mem_charDomain_iff.mpr
        ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩)
  rw [extendC0_of_mem Q hξ, extendC0_of_mem P hξ, heq_G, ← goursatCharDxi_eq_goursatF] at hΦ
  have hcongr : ∀ ξ ∈ Icc q.2 (ℓ - q.2), goursatCharKernel ℓ P Q ξ q.2 = Φ ξ := fun ξ hξ' ↦ by
    have hmem : (ξ, q.2) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hq'.1, hξ'.1, by linarith [hξ'.2]⟩
    have hv := goursatCharKernel_eq_volterra hℓ hP hQ hmem
    dsimp only at hv
    have hi := integral_sub_extendC0 ℓ P Q ⟨hq'.1.trans hξ'.1, by linarith [hq'.1, hξ'.2]⟩
    have hj2 : ∫ r in q.2..ξ, ∫ τ in 0..q.2, (Q (r + τ) * goursatCharKernel ℓ P Q r τ -
          goursatCharKernel ℓ P Q r τ * P (r - τ)) = ∫ r in q.2..ξ, ∫ τ in 0..q.2, G₀ r τ :=
      intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hξ'.1] at hr; rw [uIcc_of_le hq'.1] at hτ
        rw [← goursatF_def P Q (goursatCharKernel ℓ P Q) r τ]
        exact (goursatF_extendC0_eq ℓ (mem_charDomain_iff.mpr
          ⟨hτ.1, hτ.2.trans hr.1, by linarith [hr.2, hτ.2, hξ'.2]⟩)).symm
    rw [hv, hi, hj2]; simp only [Φ, c₀]; abel
  exact hΦ.hasDerivWithinAt.congr hcongr (hcongr q.1 ⟨hq'.2.1, by linarith [hq'.2.2]⟩)

/-- Vertical slice derivative `∂_η B(ξ, η) = goursatCharDeta ℓ P Q ξ η` on `charDomain ℓ`. -/
theorem hasDerivWithinAt_goursatCharKernel_eta {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    HasDerivWithinAt (fun τ ↦ goursatCharKernel ℓ P Q q.1 τ)
      (goursatCharDeta ℓ P Q q.1 q.2) (Icc 0 (min q.1 (ℓ - q.1))) q.2 := by
  have hq' := mem_charDomain_iff.mp hq
  have hP₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hP)
  have hQ₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hQ)
  have hG := continuous_goursatF hP₀ hQ₀ (continuous_goursatCharKernel hℓ hP hQ)
  let G₀ := goursatF (extendC0 ℓ P) (extendC0 ℓ Q) (goursatCharKernel ℓ P Q)
  have h1_c := continuous_matrix_parametric_intervalIntegral
    (G := G₀) hG (continuous_const (y := (0 : ℝ))) continuous_id
  have h2_c := continuous_matrix_parametric_intervalIntegral (G := fun r τ ↦ G₀ τ r)
    (hG.comp continuous_swap) continuous_id (continuous_const (y := q.1))
  let c₀ := (1 / 2 : ℝ) • ∫ r in 0..q.1, (Q r - P r)
  let Φ : ℝ → Matrix (Fin N) (Fin N) ℂ := fun η ↦ c₀ +
    (1 / 2 : ℝ) • (∫ r in 0..η, (extendC0 ℓ Q r - extendC0 ℓ P r)) +
    (∫ r in 0..η, ∫ τ in 0..r, G₀ r τ) + ∫ τ in 0..η, ∫ r in τ..q.1, G₀ r τ
  have hQP_c : Continuous (fun r ↦ extendC0 ℓ Q r - extendC0 ℓ P r) :=
    (continuous_linftyOp_of_continuous hQ₀).sub (continuous_linftyOp_of_continuous hP₀)
  have hd1 := (hasDerivAt_integral_right_mat hQP_c 0 q.2).const_smul (1 / 2 : ℝ)
  have hd2 := hasDerivAt_integral_right_mat (continuous_linftyOp_of_continuous h1_c) 0 q.2
  have hd3 := hasDerivAt_integral_right_mat (continuous_linftyOp_of_continuous h2_c) 0 q.2
  have hΦ : HasDerivAt Φ ((1 / 2 : ℝ) • (extendC0 ℓ Q q.2 - extendC0 ℓ P q.2) +
      (∫ τ in 0..q.2, G₀ q.2 τ) + ∫ r in q.2..q.1, G₀ r q.2) q.2 := by
    have h0 := (((hasDerivAt_const q.2 c₀).add hd1).add hd2).add hd3
    rwa [zero_add] at h0
  have hη : q.2 ∈ Icc 0 ℓ := ⟨hq'.1, hq'.2.1.trans (by linarith [hq'.1, hq'.2.2])⟩
  have heq1 : ∫ τ in 0..q.2, G₀ q.2 τ =
      ∫ τ in 0..q.2, goursatF P Q (goursatCharKernel ℓ P Q) q.2 τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hq'.1] at hτ
      exact goursatF_extendC0_eq ℓ (mem_charDomain_iff.mpr
        ⟨hτ.1, hτ.2, by linarith [hτ.2, hq'.2.1, hq'.2.2]⟩)
  have heq2 : ∫ r in q.2..q.1, G₀ r q.2 =
      ∫ r in q.2..q.1, goursatF P Q (goursatCharKernel ℓ P Q) r q.2 :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hq'.2.1] at hr
      exact goursatF_extendC0_eq ℓ
        (mem_charDomain_iff.mpr ⟨hq'.1, hr.1, by linarith [hr.2, hq'.2.2]⟩)
  rw [extendC0_of_mem Q hη, extendC0_of_mem P hη, heq1, heq2, ← goursatCharDeta_def] at hΦ
  have hcongr : ∀ η ∈ Icc 0 (min q.1 (ℓ - q.1)), goursatCharKernel ℓ P Q q.1 η = Φ η :=
    fun η hη' ↦ by
      have hmem : (q.1, η) ∈ charDomain ℓ := mem_charDomain_iff.mpr
        ⟨hη'.1, hη'.2.trans (min_le_left _ _), by linarith [hη'.2.trans (min_le_right _ _)]⟩
      have hη'' := mem_charDomain_iff.mp hmem
      have hj := goursatCharKernel_eq_j1_j2 hℓ hP hQ hmem
      dsimp only at hj
      have hi := integral_sub_extendC0 ℓ P Q ⟨hη''.1, by linarith [hη''.2.1, hη''.2.2]⟩
      have hj1 : ∫ r in 0..η, ∫ τ in 0..r, (Q (r + τ) * goursatCharKernel ℓ P Q r τ -
            goursatCharKernel ℓ P Q r τ * P (r - τ)) = ∫ r in 0..η, ∫ τ in 0..r, G₀ r τ :=
        intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hη''.1] at hr; rw [uIcc_of_le hr.1] at hτ
          rw [← goursatF_def P Q (goursatCharKernel ℓ P Q) r τ]
          exact (goursatF_extendC0_eq ℓ (mem_charDomain_iff.mpr
            ⟨hτ.1, hτ.2, by linarith [hr.2, hτ.2, hη''.2.1, hη''.2.2]⟩)).symm
      have hj2 : ∫ τ in 0..η, ∫ r in τ..q.1, (Q (r + τ) * goursatCharKernel ℓ P Q r τ -
            goursatCharKernel ℓ P Q r τ * P (r - τ)) = ∫ τ in 0..η, ∫ r in τ..q.1, G₀ r τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hη''.1] at hτ; rw [uIcc_of_le (hτ.2.trans hη''.2.1)] at hr
          rw [← goursatF_def P Q (goursatCharKernel ℓ P Q) r τ]
          exact (goursatF_extendC0_eq ℓ (mem_charDomain_iff.mpr
            ⟨hτ.1, hr.1, by linarith [hr.2, hτ.2, hη''.2.2]⟩)).symm
      rw [hj, hi, hj1, hj2]
  exact hΦ.hasDerivWithinAt.congr hcongr
    (hcongr q.2 ⟨hq'.1, le_min hq'.2.1 (by linarith [hq'.2.2])⟩)

/-- `goursatCharKernel ℓ P Q` is Fréchet differentiable within `charDomain ℓ` with explicit
partial derivatives `goursatCharDxi` and `goursatCharDeta` whenever `P, Q ∈ C⁰([0, ℓ])`. -/
theorem hasFDerivWithinAt_goursatCharKernel {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    HasFDerivWithinAt (Function.uncurry (goursatCharKernel ℓ P Q))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (goursatCharDxi ℓ P Q q.1 q.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (goursatCharDeta ℓ P Q q.1 q.2))
      (charDomain ℓ) q := by
  have hf := hasFDerivWithinAt_charDomain_of_partials
    (f := fun p ↦ matToFun (goursatCharKernel ℓ P Q p.1 p.2))
    (continuousOn_matToFun_of (continuousOn_goursatCharDxi hℓ.le hP hQ))
    (continuousOn_matToFun_of (continuousOn_goursatCharDeta hℓ.le hP hQ))
    (fun _ hp ↦ hasDerivWithinAt_matToFun.mp
      (hasDerivWithinAt_goursatCharKernel_xi hℓ.le hP hQ hp))
    (fun _ hp ↦ hasDerivWithinAt_matToFun.mp
      (hasDerivWithinAt_goursatCharKernel_eta hℓ.le hP hQ hp))
    hq
  refine ((matOfCLM N).hasFDerivAt.comp_hasFDerivWithinAt q hf).congr_fderiv ?_
  have hmat : ∀ A : Matrix (Fin N) (Fin N) ℂ, matOfCLM N (matToFun A) = A := fun _ ↦ rfl
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp [Function.uncurry, hmat]

/-- `goursatCharKernel ℓ P Q` is `C¹` on `charDomain ℓ` whenever `0 < ℓ` and
`P, Q ∈ C⁰([0, ℓ])`. -/
theorem goursatCharKernel_contDiffOn_one {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    ContDiffOn ℝ 1 (Function.uncurry (goursatCharKernel ℓ P Q)) (charDomain ℓ) := by
  have h1 : (1 : ℕ∞ω) = ((0 : ℕ) : ℕ∞ω) + 1 := by norm_num
  have hfun : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ matToFun (goursatCharKernel ℓ P Q q.1 q.2)) (charDomain ℓ) := by
    rw [h1]
    exact contDiffOn_succ_charDomain_of_partials hℓ
      (contDiffOn_zero.mpr (continuousOn_matToFun_of (continuousOn_goursatCharDxi hℓ.le hP hQ)))
      (contDiffOn_zero.mpr (continuousOn_matToFun_of (continuousOn_goursatCharDeta hℓ.le hP hQ)))
      (fun _ hp ↦ hasDerivWithinAt_matToFun.mp
        (hasDerivWithinAt_goursatCharKernel_xi hℓ.le hP hQ hp))
      (fun _ hp ↦ hasDerivWithinAt_matToFun.mp
        (hasDerivWithinAt_goursatCharKernel_eta hℓ.le hP hQ hp))
  exact contDiffOn_matrix_iff.mpr fun i j ↦ (contDiffOn_pi.mp (contDiffOn_pi.mp hfun i) j)

end CharDDefs

end CharC1

end Papers.arxiv_2407_12205
