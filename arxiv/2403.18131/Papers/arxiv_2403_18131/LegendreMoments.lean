module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Andre Luiz P. de Lima,
   Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, "Convergence of Iterative Quadratic
   Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems", arXiv:2403.18131 (v1),
   https://arxiv.org/abs/2403.18131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_18131.EnsembleOCP
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import PaperLib.Analysis.Approximation.LegendreProjection
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Legendre Polynomial Moment Reduction for Bilinear Ensembles

This module formalizes Section II-C (`\label{sec:moments}`) of Luke S. Baker,
Andre Luiz P. de Lima, Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, *"Convergence of
Iterative Quadratic Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems"*
(`arXiv:2403.18131v1`), in Lean with standard Lean axioms.

## Main declarations

* **Affine parameter-space scaling** (`\eqref{eq:domain_transformations}`): `paramMidpoint`,
  `paramHalfWidth`, `affineParamMap`, `affineParamMap_neg_one`, `affineParamMap_one`,
  `affineParamMap_mem_Icc`, and `surjOn_affineParamMap`.
* **Normalized Legendre basis & three-term recurrence** (`\eqref{eq:normalized_Legendre}`,
  `\eqref{eq:Legendre_recurrence}`): `normalizedLegendrePoly`, `normalizedLegendreEval`,
  `normalizedLegendreEval_zero`, `integral_normalizedLegendreEval_mul`,
  `legendreRecurrenceCoeff`, `mul_normalizedLegendreEval_zero`,
  `mul_normalizedLegendreEval_succ`, and `mul_normalizedLegendreEval`.
* **2D moment expansion, endpoint projection & infinite moment ODE**
  (`\eqref{eq:truncated_series}`, `\eqref{eq:coefficient_dynamics}`): `legendreMomentCoeff`,
  `legendreTruncatedSeries`, `legendreMomentCoeff_const_zero_zero`,
  `legendreMomentCoeff_const_of_ne`, `momentCoeffOdeRhs`, and
  `hasDerivWithinAt_legendreMomentCoeff`.
* **Jacobi matrices, Kronecker-product system & ODE equivalence** (`\eqref{eq:bilinear_ODE}`,
  `\eqref{eq:bilinear_ODE_A_B}`): `jacobiRecurrenceMatrix`, `transpose_jacobiRecurrenceMatrix`,
  `momentDriftMatrix`, `momentControlMatrix`, `momentIndexEquiv`, `momentFlatDriftMatrix`,
  `momentFlatControlMatrix`, `momentInitialState`, `momentTargetState`,
  `isBilinearTrajectory_momentSystem_iff`, and `existsUnique_momentBilinearTrajectory`.

## Source correspondence

Formalizes Section II-C (`\label{sec:moments}`) of `main.tex`
(`\eqref{eq:domain_transformations}` through `\eqref{eq:bilinear_ODE_A_B}`).

## Formalization notes

None.
-/

public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Matrix Kronecker Polynomial Real Topology Interval
namespace Papers.arxiv_2403_18131
namespace Moments

/-! ### Private Parametric Interval-Integral Calculus Helpers -/

private theorem hasDerivWithinAt_pi_iff {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔ ∀ i, HasDerivWithinAt (fun t ↦ f t i) (f' i) s x := by
  have := Fintype.ofFinite ι
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hpi : ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) =
      ContinuousLinearMap.toSpanSingleton ℝ f' := by ext; simp
  rw [← hpi]
  exact hasFDerivWithinAt_pi (φ := fun i t ↦ f t i)
    (φ' := fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i))

private theorem hasDerivWithinAt_singleton_set {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (f' : E) (x : ℝ) : HasDerivWithinAt f f' {x} x := by
  rw [hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
  simpa using tendsto_pure_nhds (fun x' ↦ |x' - x|⁻¹ * ‖f x' - f x - (x' - x) • f'‖) x

private theorem continuousOn_finset_sum {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → ℝ} {K : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_Icc_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) : IntervalIntegrable f volume (-1) 1 :=
  hf.intervalIntegrable_of_Icc (by norm_num)

private theorem continuousOn_intervalIntegral_Icc {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsCompact K) {F : X → ℝ → ℝ}
    (hF : ContinuousOn (fun p : X × ℝ ↦ F p.1 p.2) (K ×ˢ Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ y in (-1 : ℝ)..1, F x y) K := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hne : (volume : Measure ℝ) (Ioc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).bddAbove_image (continuous_norm.comp_continuousOn hF)
  have hdom : ContinuousOn (fun x ↦ ∫ y in Ioc (-1 : ℝ) 1, F x y) K := by
    refine MeasureTheory.continuousOn_of_dominated (F := F) (s := K)
      (bound := fun _ ↦ max M 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (integrableOn_const hne eNorm_ne_top) ?_
    · have g1 : Continuous (fun y : ℝ ↦ (x, y)) := continuous_const.prodMk continuous_id
      exact ((hF.comp g1.continuousOn (fun _ hy ↦ ⟨hx, hy⟩)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact le_max_of_le_left (hM (mem_image_of_mem (fun p : X × ℝ ↦ ‖F p.1 p.2‖)
        (mk_mem_prod hx (Ioc_subset_Icc_self hy))))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have g2 : Continuous (fun x : X ↦ (x, y)) := continuous_id.prodMk continuous_const
      exact hF.comp g2.continuousOn (fun _ hx ↦ mk_mem_prod hx (Ioc_subset_Icc_self hy))
  simpa only [intervalIntegral.integral_of_le hle] using hdom

private theorem continuousOn_inner_double_Icc {T : ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ G z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :
    ContinuousOn (fun z : ℝ × ℝ ↦ ∫ b in (-1 : ℝ)..1, G z.1 z.2 b)
      (Icc 0 T ×ˢ Icc (-1 : ℝ) 1) := by
  have hassoc : Continuous (fun w : (ℝ × ℝ) × ℝ ↦ (w.1.1, w.1.2, w.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact continuousOn_intervalIntegral_Icc (isCompact_Icc.prod isCompact_Icc)
    (hG.comp hassoc.continuousOn (fun _ hw ↦ ⟨hw.1.1, hw.1.2, hw.2⟩))

private theorem hasDerivWithinAt_intervalIntegral_Icc {T : ℝ} (hT : 0 < T)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc 0 T ×ˢ Icc (-1 : ℝ) 1))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Icc 0 T ×ˢ Icc (-1 : ℝ) 1))
    (hF_deriv : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ F s y) (F' t y) (Icc 0 T) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ y in (-1 : ℝ)..1, F t y)
      (∫ y in (-1 : ℝ)..1, F' t₀ y) (Icc 0 T) t₀ := by
  let Ftilde (t y : ℝ) : ℝ :=
    if t < 0 then F 0 y + t * F' 0 y
    else if t ≤ T then F t y
    else F T y + (t - T) * F' T y
  let F'tilde (t y : ℝ) : ℝ := F' (max 0 (min T t)) y
  have hclamp : Continuous (fun p : ℝ × ℝ ↦ (max 0 (min T p.1), p.2)) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  have hF'tilde_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F'tilde p.1 p.2)
      (univ ×ˢ Icc (-1 : ℝ) 1) :=
    hF'_cont.comp hclamp.continuousOn
      (fun _ hp ↦ ⟨⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩, hp.2⟩)
  have hFtilde_eq : ∀ t ∈ Icc 0 T, ∀ y, Ftilde t y = F t y := fun t ht y ↦ by
    simp only [Ftilde, not_lt.2 ht.1, ↓reduceIte, ht.2]
  have hF'tilde_eq : ∀ t ∈ Icc 0 T, ∀ y, F'tilde t y = F' t y := fun t ht y ↦ by
    simp only [F'tilde, min_eq_right ht.2, max_eq_right ht.1]
  have hFtilde_cont_slice : ∀ t : ℝ, ContinuousOn (Ftilde t) (Icc (-1 : ℝ) 1) := by
    intro t
    have hslice (s : ℝ) (hs : s ∈ Icc 0 T) : ContinuousOn (F s) (Icc (-1 : ℝ) 1) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy ↦ ⟨hs, hy⟩)
    have hslice' (s : ℝ) (hs : s ∈ Icc 0 T) : ContinuousOn (F' s) (Icc (-1 : ℝ) 1) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy ↦ ⟨hs, hy⟩)
    by_cases ht0 : t < 0
    · simpa only [Ftilde, ht0, ↓reduceIte] using
        (hslice 0 (left_mem_Icc.2 hT.le)).fun_add
          ((continuousOn_const (c := t)).fun_mul (hslice' 0 (left_mem_Icc.2 hT.le)))
    · by_cases htT : t ≤ T
      · simpa only [Ftilde, ht0, htT, ↓reduceIte] using hslice t ⟨not_lt.1 ht0, htT⟩
      · simpa only [Ftilde, ht0, htT, ↓reduceIte] using
          (hslice T (right_mem_Icc.2 hT.le)).fun_add
            ((continuousOn_const (c := t - T)).fun_mul (hslice' T (right_mem_Icc.2 hT.le)))
  have hFtilde_deriv : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ,
      HasDerivAt (fun s ↦ Ftilde s y) (F'tilde t y) t := by
    intro y hy t
    have hlin0 (s₀ : ℝ) : HasDerivAt (fun s ↦ F 0 y + s * F' 0 y) (F' 0 y) s₀ := by
      simpa only [id_eq, one_mul, zero_add] using
        (hasDerivAt_const s₀ (F 0 y)).fun_add ((hasDerivAt_id s₀).mul_const (F' 0 y))
    have hlinT (s₀ : ℝ) : HasDerivAt (fun s ↦ F T y + (s - T) * F' T y) (F' T y) s₀ := by
      simpa only [id_eq, one_mul, zero_add] using
        (hasDerivAt_const s₀ (F T y)).fun_add (((hasDerivAt_id s₀).sub_const T).mul_const (F' T y))
    have h0 : HasDerivWithinAt (fun s ↦ Ftilde s y) (F' 0 y) (Iic 0) 0 := by
      refine (hlin0 0).hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [Ftilde, hT.le])
      rcases lt_or_eq_of_le hs with hs0 | rfl
      · simp [Ftilde, hs0]
      · simp [Ftilde, hT.le]
    have hT_right : HasDerivWithinAt (fun s ↦ Ftilde s y) (F' T y) (Ici T) T := by
      refine (hlinT T).hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [Ftilde, not_lt.2 hT.le])
      rcases eq_or_lt_of_le hs with rfl | hsT
      · simp [Ftilde, not_lt.2 hT.le]
      · simp [Ftilde, not_lt.2 (hT.trans hsT).le, not_le.2 hsT]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hF'0 : F'tilde t y = F' 0 y := by
        simp [F'tilde, min_eq_right (ht_neg.le.trans hT.le), max_eq_left ht_neg.le]
      rw [hF'0]
      refine (hlin0 t).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht_neg] with s hs
      have hs0 : s < 0 := hs; simp [Ftilde, hs0]
    · have h0_right : HasDerivWithinAt (fun s ↦ Ftilde s y) (F' 0 y) (Icc 0 T) 0 :=
        (hF_deriv y hy 0 (left_mem_Icc.2 hT.le)).congr
          (fun s hs ↦ hFtilde_eq s hs y) (hFtilde_eq 0 (left_mem_Icc.2 hT.le) y)
      rw [hF'tilde_eq 0 (left_mem_Icc.2 hT.le) y]
      exact ((Iic_union_Icc_eq_Iic hT.le) ▸ h0.union h0_right).hasDerivAt (Iic_mem_nhds hT)
    · rcases lt_trichotomy t T with ht_lt | rfl | ht_gt
      · rw [hF'tilde_eq t ⟨ht_pos.le, ht_lt.le⟩ y]
        exact ((hF_deriv y hy t ⟨ht_pos.le, ht_lt.le⟩).congr
          (fun s hs ↦ hFtilde_eq s hs y) (hFtilde_eq t ⟨ht_pos.le, ht_lt.le⟩ y)).hasDerivAt
          (Icc_mem_nhds ht_pos ht_lt)
      · have hT_left : HasDerivWithinAt (fun s ↦ Ftilde s y) (F' t y) (Icc 0 t) t :=
          (hF_deriv y hy t (right_mem_Icc.2 hT.le)).congr
            (fun s hs ↦ hFtilde_eq s hs y) (hFtilde_eq t (right_mem_Icc.2 hT.le) y)
        rw [hF'tilde_eq t (right_mem_Icc.2 hT.le) y]
        exact ((Icc_union_Ici_eq_Ici hT.le) ▸ hT_left.union hT_right).hasDerivAt (Ici_mem_nhds hT)
      · have hF'T : F'tilde t y = F' T y := by
          simp [F'tilde, min_eq_left ht_gt.le, max_eq_right hT.le]
        rw [hF'T]
        refine (hlinT t).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht_gt] with s hs
        have hsT : T < s := hs; simp [Ftilde, not_lt.2 (hT.trans hsT).le, not_le.2 hsT]
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have huIoc : Ι (-1 : ℝ) 1 = Ioc (-1 : ℝ) 1 := uIoc_of_le hle
  obtain ⟨M, hM⟩ := ((isCompact_Icc : IsCompact (Icc (t₀ - 1) (t₀ + 1))).prod
    isCompact_Icc).bddAbove_image
    (continuous_norm.comp_continuousOn (hF'tilde_cont.mono (prod_mono_left (subset_univ _))))
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1 : ℝ)) (b := 1) (x₀ := t₀) (s := Ioo (t₀ - 1) (t₀ + 1))
    (F := Ftilde) (F' := F'tilde) (bound := fun _ ↦ max M 0)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t ↦ (hFtilde_cont_slice t |>.mono
      (huIoc ▸ Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    (intervalIntegrable_Icc_of_continuousOn (hFtilde_cont_slice t₀))
    ((hF'tilde_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ ⟨mem_univ _, Ioc_subset_Icc_self (huIoc ▸ hy)⟩)).aestronglyMeasurable
      measurableSet_uIoc)
    (Eventually.of_forall fun y hy t ht ↦ le_max_of_le_left
      (hM ⟨⟨t, y⟩, ⟨Ioo_subset_Icc_self ht, Ioc_subset_Icc_self (huIoc ▸ hy)⟩, rfl⟩))
    (intervalIntegrable_const)
    (Eventually.of_forall fun y hy t _ ↦
      hFtilde_deriv y (Ioc_subset_Icc_self (huIoc ▸ hy)) t)).2
  exact ((hdom.hasDerivWithinAt.congr
    (fun t ht ↦ intervalIntegral.integral_congr fun y _ ↦ (hFtilde_eq t ht y).symm)
    (intervalIntegral.integral_congr fun y _ ↦ (hFtilde_eq t₀ ht₀ y).symm)).congr_deriv
    (intervalIntegral.integral_congr fun y _ ↦ hF'tilde_eq t₀ ht₀ y))

/-! ### Affine Parameter-Space Scaling -/

section AffineParameterMap

/-- Midpoint $\overline{\gamma} = (\gamma_{\max} + \gamma_{\min}) / 2$ of `[γ_min, γ_max]`. -/
@[expose] def paramMidpoint (γ_min γ_max : ℝ) : ℝ := (γ_max + γ_min) / 2

/-- Definitional unfolding of `paramMidpoint`. -/
theorem paramMidpoint_def (γ_min γ_max : ℝ) : paramMidpoint γ_min γ_max = (γ_max + γ_min) / 2 := rfl

/-- Half-width $\underline{\gamma} = (\gamma_{\max} - \gamma_{\min}) / 2$ of `[γ_min, γ_max]`. -/
@[expose] def paramHalfWidth (γ_min γ_max : ℝ) : ℝ := (γ_max - γ_min) / 2

/-- Definitional unfolding of `paramHalfWidth`. -/
theorem paramHalfWidth_def (γ_min γ_max : ℝ) :
    paramHalfWidth γ_min γ_max = (γ_max - γ_min) / 2 := rfl

/-- Affine map $\gamma(s) = \underline{\gamma} s + \overline{\gamma}$ on `[-1, 1]`. -/
@[expose] def affineParamMap (γ_min γ_max s : ℝ) : ℝ :=
  paramHalfWidth γ_min γ_max * s + paramMidpoint γ_min γ_max

/-- Definitional unfolding of `affineParamMap`. -/
theorem affineParamMap_def (γ_min γ_max s : ℝ) :
    affineParamMap γ_min γ_max s = paramHalfWidth γ_min γ_max * s + paramMidpoint γ_min γ_max := rfl

/-- Left endpoint evaluation $\gamma(-1) = \gamma_{\min}$. -/
@[simp, grind =]
theorem affineParamMap_neg_one (γ_min γ_max : ℝ) : affineParamMap γ_min γ_max (-1) = γ_min := by
  simp only [affineParamMap_def, paramHalfWidth_def, paramMidpoint_def]; ring

/-- Right endpoint evaluation $\gamma(1) = \gamma_{\max}$. -/
@[simp, grind =]
theorem affineParamMap_one (γ_min γ_max : ℝ) : affineParamMap γ_min γ_max 1 = γ_max := by
  simp only [affineParamMap_def, paramHalfWidth_def, paramMidpoint_def]; ring

/-- Center evaluation $\gamma(0) = \overline{\gamma}$. -/
@[simp, grind =]
theorem affineParamMap_zero (γ_min γ_max : ℝ) :
    affineParamMap γ_min γ_max 0 = paramMidpoint γ_min γ_max := by simp [affineParamMap_def]

/-- Continuity of `affineParamMap γ_min γ_max`. -/
@[fun_prop]
theorem continuous_affineParamMap (γ_min γ_max : ℝ) : Continuous (affineParamMap γ_min γ_max) := by
  rw [show affineParamMap γ_min γ_max =
    fun s ↦ paramHalfWidth γ_min γ_max * s + paramMidpoint γ_min γ_max from
    funext (affineParamMap_def γ_min γ_max)]; fun_prop

/-- Whenever `γ_min ≤ γ_max` and `s ∈ [-1, 1]`, `affineParamMap γ_min γ_max s ∈ [γ_min, γ_max]`. -/
theorem affineParamMap_mem_Icc {γ_min γ_max s : ℝ} (hγ : γ_min ≤ γ_max)
    (hs : s ∈ Icc (-1 : ℝ) 1) : affineParamMap γ_min γ_max s ∈ Icc γ_min γ_max := by
  rw [affineParamMap_def, paramHalfWidth_def, paramMidpoint_def]
  have hw : 0 ≤ (γ_max - γ_min) / 2 := by linarith
  constructor <;> nlinarith [hs.1, hs.2]

/-- Every point in `[γ_min, γ_max]` (`γ_min ≤ γ_max`) lies in the image of `[-1, 1]`. -/
theorem exists_mem_Icc_affineParamMap_eq {γ_min γ_max γ : ℝ} (hγ : γ_min ≤ γ_max)
    (hγ_mem : γ ∈ Icc γ_min γ_max) : ∃ s ∈ Icc (-1 : ℝ) 1, affineParamMap γ_min γ_max s = γ := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · obtain rfl : γ = γ_min := le_antisymm hγ_mem.2 hγ_mem.1
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [affineParamMap_zero, paramMidpoint_def]⟩
  · have hw : 0 < paramHalfWidth γ_min γ_max := by rw [paramHalfWidth_def]; linarith
    refine ⟨(γ - paramMidpoint γ_min γ_max) / paramHalfWidth γ_min γ_max, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hw, paramHalfWidth_def, paramMidpoint_def]; linarith [hγ_mem.1]
    · rw [div_le_iff₀ hw, paramHalfWidth_def, paramMidpoint_def]; linarith [hγ_mem.2]
    · rw [affineParamMap_def, mul_div_cancel₀ _ hw.ne', sub_add_cancel]

/-- Surjectivity of `affineParamMap γ_min γ_max` from `[-1, 1]` onto `[γ_min, γ_max]`. -/
theorem surjOn_affineParamMap {γ_min γ_max : ℝ} (hγ : γ_min ≤ γ_max) :
    SurjOn (affineParamMap γ_min γ_max) (Icc (-1 : ℝ) 1) (Icc γ_min γ_max) :=
  fun _ h ↦ exists_mem_Icc_affineParamMap_eq hγ h

end AffineParameterMap

/-! ### Normalized Legendre Polynomials and Three-Term Recurrence -/

section NormalizedLegendre

/-- $L^2([-1, 1])$-normalized Legendre polynomial $L_k = \sqrt{(2k + 1) / 2}\, P_k$. -/
@[expose] def normalizedLegendrePoly (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / 2)) * Polynomial.legendre k

/-- Definitional unfolding of `normalizedLegendrePoly`. -/
theorem normalizedLegendrePoly_def (k : ℕ) :
    normalizedLegendrePoly k =
      Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / 2)) * Polynomial.legendre k := rfl

/-- Evaluation $L_k(x) = \sqrt{(2k + 1) / 2}\, P_k(x)$ of the normalized Legendre polynomial. -/
@[expose] def normalizedLegendreEval (k : ℕ) (x : ℝ) : ℝ := (normalizedLegendrePoly k).eval x

/-- Definitional unfolding of `normalizedLegendreEval`. -/
theorem normalizedLegendreEval_def (k : ℕ) (x : ℝ) :
    normalizedLegendreEval k x = (normalizedLegendrePoly k).eval x := rfl

/-- Explicit scalar-product evaluation formula for `normalizedLegendreEval`. -/
@[simp, grind =]
theorem normalizedLegendreEval_apply (k : ℕ) (x : ℝ) :
    normalizedLegendreEval k x =
      Real.sqrt ((2 * (k : ℝ) + 1) / 2) * (Polynomial.legendre k).eval x := by
  simp [normalizedLegendreEval_def, normalizedLegendrePoly_def]

/-- Degree-$0$ normalized Legendre polynomial $L_0(x) = 1 / \sqrt{2}$. -/
@[grind =]
theorem normalizedLegendreEval_zero (x : ℝ) : normalizedLegendreEval 0 x = 1 / Real.sqrt 2 := by
  rw [normalizedLegendreEval_apply, Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
  norm_num [Real.sqrt_div]

/-- Degree-$1$ normalized Legendre polynomial $L_1(x) = \sqrt{3 / 2}\, x$. -/
@[grind =]
theorem normalizedLegendreEval_one (x : ℝ) :
    normalizedLegendreEval 1 x = Real.sqrt (3 / 2) * x := by
  rw [normalizedLegendreEval_apply, Polynomial.legendre_one, Polynomial.eval_X]; norm_num

/-- Continuity of `normalizedLegendreEval k`. -/
@[fun_prop]
theorem continuous_normalizedLegendreEval (k : ℕ) : Continuous (normalizedLegendreEval k) := by
  have heval : Continuous (fun x : ℝ ↦ (Polynomial.legendre k).eval x) := by
    induction Polynomial.legendre k using Polynomial.induction_on' with
    | add p q ihp ihq => simpa only [Polynomial.eval_add] using ihp.fun_add ihq
    | monomial m a =>
      simpa only [Polynomial.eval_monomial] using continuous_const.fun_mul (continuous_pow m)
  rw [show normalizedLegendreEval k =
    fun x ↦ Real.sqrt ((2 * (k : ℝ) + 1) / 2) * (Polynomial.legendre k).eval x from
    funext (normalizedLegendreEval_apply k)]
  exact continuous_const.mul heval

/-- Pointwise uniform bound $|L_k(x)| \le \sqrt{(2k + 1) / 2}$ for $x \in [-1, 1]$. -/
theorem abs_normalizedLegendreEval_le (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |normalizedLegendreEval k x| ≤ Real.sqrt ((2 * (k : ℝ) + 1) / 2) := by
  rw [normalizedLegendreEval_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Polynomial.abs_legendre_eval_le_one k hx)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- $L^2([-1, 1])$-orthonormality $\int_{-1}^1 L_p(x) L_q(x)\,dx = \delta_{p,q}$. -/
theorem integral_normalizedLegendreEval_mul (p q : ℕ) :
    ∫ x in (-1 : ℝ)..1, normalizedLegendreEval p x * normalizedLegendreEval q x =
      if p = q then 1 else 0 := by
  rw [show (fun x : ℝ ↦ normalizedLegendreEval p x * normalizedLegendreEval q x) =
      fun x ↦ (Real.sqrt ((2 * (p : ℝ) + 1) / 2) * Real.sqrt ((2 * (q : ℝ) + 1) / 2)) *
        ((Polynomial.legendre p).eval x * (Polynomial.legendre q).eval x) by
      ext x; rw [normalizedLegendreEval_apply, normalizedLegendreEval_apply]; ring,
    intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hpq
  · subst hpq
    rw [Real.mul_self_sqrt (by positivity), div_mul_div_comm, mul_comm (2 * (p : ℝ) + 1) 2,
      div_self (by positivity)]
  · simp

/-- Integral of a single normalized Legendre polynomial:
$\int_{-1}^1 L_k(x)\,dx = \sqrt{2}\, \delta_{k,0}$. -/
theorem integral_normalizedLegendreEval (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, normalizedLegendreEval k x = if k = 0 then Real.sqrt 2 else 0 := by
  have h1 : (fun x : ℝ ↦ normalizedLegendreEval k x) =
      fun x ↦ Real.sqrt 2 * (normalizedLegendreEval k x * normalizedLegendreEval 0 x) := by
    ext x; rw [normalizedLegendreEval_zero]
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
  rw [h1, intervalIntegral.integral_const_mul, integral_normalizedLegendreEval_mul]
  split_ifs <;> simp

/-- Three-term recurrence coefficient $c_k = (k + 1) / \sqrt{(2k + 3)(2k + 1)}$. -/
@[expose] def legendreRecurrenceCoeff (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1))

/-- Definitional unfolding of `legendreRecurrenceCoeff`. -/
theorem legendreRecurrenceCoeff_def (k : ℕ) :
    legendreRecurrenceCoeff k =
      ((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1)) := rfl

/-- Positivity of `legendreRecurrenceCoeff k` for every `k : ℕ`. -/
theorem legendreRecurrenceCoeff_pos (k : ℕ) : 0 < legendreRecurrenceCoeff k := by
  rw [legendreRecurrenceCoeff_def]; positivity

/-- Boundary (`k = 0`) three-term recurrence $x L_0(x) = c_0 L_1(x)$. -/
theorem mul_normalizedLegendreEval_zero (x : ℝ) :
    x * normalizedLegendreEval 0 x = legendreRecurrenceCoeff 0 * normalizedLegendreEval 1 x := by
  rw [normalizedLegendreEval_zero, normalizedLegendreEval_one, legendreRecurrenceCoeff_def]
  simp only [Nat.cast_zero, zero_add, mul_zero]; rw [Real.sqrt_div (by norm_num)]
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hsq3, hsq2]

/-- Step (`k + 1`) three-term recurrence for normalized Legendre polynomials:
$x L_{k+1}(x) = c_k L_k(x) + c_{k+1} L_{k+2}(x)$. -/
theorem mul_normalizedLegendreEval_succ (k : ℕ) (x : ℝ) :
    x * normalizedLegendreEval (k + 1) x =
      legendreRecurrenceCoeff k * normalizedLegendreEval k x +
        legendreRecurrenceCoeff (k + 1) * normalizedLegendreEval (k + 2) x := by
  have hbon := congr_arg (Polynomial.eval x) (Polynomial.legendre_three_term_recurrence k)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hbon
  have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  have h5 : (0 : ℝ) < 2 * (k : ℝ) + 5 := by positivity
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hsq1 : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := Real.sqrt_ne_zero'.2 h1
  have hsq3 : Real.sqrt (2 * (k : ℝ) + 3) ≠ 0 := Real.sqrt_ne_zero'.2 h3
  have hsq5 : Real.sqrt (2 * (k : ℝ) + 5) ≠ 0 := Real.sqrt_ne_zero'.2 h5
  rw [normalizedLegendreEval_apply, normalizedLegendreEval_apply, normalizedLegendreEval_apply,
    legendreRecurrenceCoeff_def, legendreRecurrenceCoeff_def]
  push_cast
  have hc1 : 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 := by ring
  have hc2 : 2 * ((k : ℝ) + 2) + 1 = 2 * (k : ℝ) + 5 := by ring
  have hc3 : 2 * ((k : ℝ) + 1) + 3 = 2 * (k : ℝ) + 5 := by ring
  rw [hc1, hc2, hc3, Real.sqrt_div h1.le, Real.sqrt_div h3.le, Real.sqrt_div h5.le,
    Real.sqrt_mul h3.le, Real.sqrt_mul h5.le]
  have hscale :
      ((2 * (k : ℝ) + 3) * x * (Polynomial.legendre (k + 1)).eval x -
        ((k : ℝ) + 1) * (Polynomial.legendre k).eval x -
        ((k : ℝ) + 2) * (Polynomial.legendre (k + 2)).eval x) /
        (Real.sqrt (2 * (k : ℝ) + 3) * Real.sqrt 2) = 0 := by
    have hnum : (2 * (k : ℝ) + 3) * x * (Polynomial.legendre (k + 1)).eval x -
        ((k : ℝ) + 1) * (Polynomial.legendre k).eval x -
        ((k : ℝ) + 2) * (Polynomial.legendre (k + 2)).eval x = 0 := by linarith
    rw [hnum, zero_div]
  have h_eq :
      x * (Real.sqrt (2 * (k : ℝ) + 3) / Real.sqrt 2 * (Polynomial.legendre (k + 1)).eval x) -
      (((k : ℝ) + 1) / (Real.sqrt (2 * (k : ℝ) + 3) * Real.sqrt (2 * (k : ℝ) + 1)) *
          (Real.sqrt (2 * (k : ℝ) + 1) / Real.sqrt 2 * (Polynomial.legendre k).eval x) +
        ((k : ℝ) + 1 + 1) / (Real.sqrt (2 * (k : ℝ) + 5) * Real.sqrt (2 * (k : ℝ) + 3)) *
          (Real.sqrt (2 * (k : ℝ) + 5) / Real.sqrt 2 * (Polynomial.legendre (k + 2)).eval x)) =
      ((2 * (k : ℝ) + 3) * x * (Polynomial.legendre (k + 1)).eval x -
        ((k : ℝ) + 1) * (Polynomial.legendre k).eval x -
        ((k : ℝ) + 2) * (Polynomial.legendre (k + 2)).eval x) /
        (Real.sqrt (2 * (k : ℝ) + 3) * Real.sqrt 2) := by
    field_simp [hsq1, hsq2, hsq3, hsq5]; rw [Real.sq_sqrt h3.le]; ring
  linarith [h_eq, hscale]

/-- General three-term recurrence for `k ≥ 1`: $x L_k(x) = c_{k-1} L_{k-1}(x) + c_k L_{k+1}(x)$. -/
theorem mul_normalizedLegendreEval {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    x * normalizedLegendreEval k x =
      legendreRecurrenceCoeff (k - 1) * normalizedLegendreEval (k - 1) x +
        legendreRecurrenceCoeff k * normalizedLegendreEval (k + 1) x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact mul_normalizedLegendreEval_succ n x

/-- Unified affine multiplication identity valid for every degree `k : ℕ`:
$\gamma(s) L_k(s) = \mathbf{1}_{k > 0} c_{k-1}\underline{\gamma} L_{k-1}(s) +
\overline{\gamma} L_k(s) + c_k \underline{\gamma} L_{k+1}(s)$. -/
theorem affineParamMap_mul_normalizedLegendreEval (γ_min γ_max : ℝ) (k : ℕ) (s : ℝ) :
    affineParamMap γ_min γ_max s * normalizedLegendreEval k s =
      (if 0 < k then
        legendreRecurrenceCoeff (k - 1) * paramHalfWidth γ_min γ_max *
          normalizedLegendreEval (k - 1) s
      else 0) +
      paramMidpoint γ_min γ_max * normalizedLegendreEval k s +
      legendreRecurrenceCoeff k * paramHalfWidth γ_min γ_max *
        normalizedLegendreEval (k + 1) s := by
  rw [affineParamMap_def, add_mul, mul_assoc (paramHalfWidth γ_min γ_max)]
  rcases k with _ | n
  · simp only [lt_irrefl, ↓reduceIte, zero_add, mul_normalizedLegendreEval_zero]; ring
  · simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel, mul_normalizedLegendreEval_succ]; ring

end NormalizedLegendre

/-! ### 2D Legendre Moment Expansion, Endpoint Projection, and Infinite Moment ODE -/

section MomentExpansion

/-- Two-dimensional Legendre moment coefficient
$x_{p,q}(t) = \int_{-1}^1 \int_{-1}^1 X(t; \alpha(a), \beta(b)) L_p(a) L_q(b)\,db\,da$. -/
@[expose] def legendreMomentCoeff {n : ℕ} (α_min α_max β_min β_max : ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) (p q : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun j ↦ ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
    X t (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) j *
      normalizedLegendreEval p a * normalizedLegendreEval q b

/-- Definitional unfolding of `legendreMomentCoeff`. -/
theorem legendreMomentCoeff_def {n : ℕ} (α_min α_max β_min β_max : ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ)
    (p q : ℕ) (t : ℝ) : legendreMomentCoeff α_min α_max β_min β_max X p q t =
      fun j ↦ ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        X t (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) j *
          normalizedLegendreEval p a * normalizedLegendreEval q b := rfl

/-- Coordinatewise evaluation of `legendreMomentCoeff`. -/
@[simp, grind =]
theorem legendreMomentCoeff_apply {n : ℕ} (α_min α_max β_min β_max : ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) (p q : ℕ) (t : ℝ) (j : Fin n) :
    legendreMomentCoeff α_min α_max β_min β_max X p q t j =
      ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        X t (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) j *
          normalizedLegendreEval p a * normalizedLegendreEval q b := rfl

/-- Truncated 2D Legendre polynomial series (`\eqref{eq:truncated_series}`). -/
@[expose] def legendreTruncatedSeries {n : ℕ} (N_α N_β : ℕ)
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ) (a b : ℝ) : Fin n → ℝ :=
  ∑ p : Fin (N_α + 1), ∑ q : Fin (N_β + 1),
    (normalizedLegendreEval p a * normalizedLegendreEval q b) • x p q

/-- Definitional unfolding of `legendreTruncatedSeries`. -/
theorem legendreTruncatedSeries_def {n : ℕ} (N_α N_β : ℕ)
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ) (a b : ℝ) :
    legendreTruncatedSeries N_α N_β x a b = ∑ p : Fin (N_α + 1), ∑ q : Fin (N_β + 1),
      (normalizedLegendreEval p a * normalizedLegendreEval q b) • x p q := rfl

/-- Coordinatewise evaluation of `legendreTruncatedSeries`. -/
@[simp, grind =]
theorem legendreTruncatedSeries_apply {n : ℕ} (N_α N_β : ℕ)
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ) (a b : ℝ) (j : Fin n) :
    legendreTruncatedSeries N_α N_β x a b j = ∑ p : Fin (N_α + 1), ∑ q : Fin (N_β + 1),
      normalizedLegendreEval p a * normalizedLegendreEval q b * x p q j := by
  simp [legendreTruncatedSeries_def, Finset.sum_apply, mul_assoc]

/-- Exact moment recovery on `[-1, 1]²` for `legendreTruncatedSeries`. -/
theorem legendreMomentCoeff_truncatedSeries {n : ℕ} (N_α N_β : ℕ)
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ)
    {p₀ q₀ : ℕ} (hp₀ : p₀ ≤ N_α) (hq₀ : q₀ ≤ N_β) (t : ℝ) :
    legendreMomentCoeff (-1) 1 (-1) 1
      (fun _ a b ↦ legendreTruncatedSeries N_α N_β x a b) p₀ q₀ t =
      x ⟨p₀, Nat.lt_succ_of_le hp₀⟩ ⟨q₀, Nat.lt_succ_of_le hq₀⟩ := by
  ext j
  have haff (s : ℝ) : affineParamMap (-1) 1 s = s := by
    rw [affineParamMap_def, paramHalfWidth_def, paramMidpoint_def]; ring
  simp only [legendreMomentCoeff_apply, haff, legendreTruncatedSeries_apply]
  have hinner (a : ℝ) :
      (∫ b in (-1 : ℝ)..1,
        (∑ p : Fin (N_α + 1), ∑ q : Fin (N_β + 1),
          normalizedLegendreEval p a * normalizedLegendreEval q b * x p q j) *
        normalizedLegendreEval p₀ a * normalizedLegendreEval q₀ b) =
      ∑ p : Fin (N_α + 1),
        (normalizedLegendreEval p a * normalizedLegendreEval p₀ a) *
          x p ⟨q₀, Nat.lt_succ_of_le hq₀⟩ j := by
    rw [show (fun b : ℝ ↦
        (∑ p : Fin (N_α + 1), ∑ q : Fin (N_β + 1),
          normalizedLegendreEval p a * normalizedLegendreEval q b * x p q j) *
        normalizedLegendreEval p₀ a * normalizedLegendreEval q₀ b) =
        fun b ↦ ∑ p : Fin (N_α + 1), ∑ q : Fin (N_β + 1),
          (normalizedLegendreEval p a * normalizedLegendreEval p₀ a * x p q j) *
            (normalizedLegendreEval q b * normalizedLegendreEval q₀ b) by
        ext b; simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun p _ ↦
        (by fun_prop : Continuous fun b ↦ _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun b ↦ _).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, integral_normalizedLegendreEval_mul]
    rw [Finset.sum_eq_single ⟨q₀, Nat.lt_succ_of_le hq₀⟩
      (fun q _ hq ↦ by have hne : (q : ℕ) ≠ q₀ := fun h ↦ hq (Fin.ext h); simp [hne])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦
    (by fun_prop : Continuous fun a ↦ _).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_mul_const, integral_normalizedLegendreEval_mul]
  rw [Finset.sum_eq_single ⟨p₀, Nat.lt_succ_of_le hp₀⟩
    (fun p _ hp ↦ by have hne : (p : ℕ) ≠ p₀ := fun h ↦ hp (Fin.ext h); simp [hne])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp

/-- General evaluation of `legendreMomentCoeff` on a parameter-independent state `X₀`. -/
theorem legendreMomentCoeff_const {n : ℕ} (α_min α_max β_min β_max : ℝ)
    (X₀ : Fin n → ℝ) (p q : ℕ) (t : ℝ) :
    legendreMomentCoeff α_min α_max β_min β_max (fun _ _ _ ↦ X₀) p q t =
      if p = 0 ∧ q = 0 then (2 : ℝ) • X₀ else 0 := by
  ext j; simp only [legendreMomentCoeff_apply]
  have hinner (a : ℝ) :
      (∫ b in (-1 : ℝ)..1, X₀ j * normalizedLegendreEval p a * normalizedLegendreEval q b) =
        (X₀ j * normalizedLegendreEval p a) * (if q = 0 then Real.sqrt 2 else 0) := by
    rw [intervalIntegral.integral_const_mul, integral_normalizedLegendreEval]
  simp_rw [hinner, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_normalizedLegendreEval]
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp only [hp, hq, and_self, and_true, and_false,
    ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_mul]
  rw [mul_assoc, Real.mul_self_sqrt (by norm_num), mul_comm]

/-- Zeroth moment of a parameter-independent state `X₀`: `x_{0,0}(t) = 2 X₀`. -/
@[simp]
theorem legendreMomentCoeff_const_zero_zero {n : ℕ} (α_min α_max β_min β_max : ℝ)
    (X₀ : Fin n → ℝ) (t : ℝ) :
    legendreMomentCoeff α_min α_max β_min β_max (fun _ _ _ ↦ X₀) 0 0 t = (2 : ℝ) • X₀ := by
  simp [legendreMomentCoeff_const]

/-- Higher moments (`(p, q) ≠ (0, 0)`) of a parameter-independent state vanish identically. -/
theorem legendreMomentCoeff_const_of_ne {n : ℕ} (α_min α_max β_min β_max : ℝ)
    (X₀ : Fin n → ℝ) {p q : ℕ} (hpq : (p, q) ≠ (0, 0)) (t : ℝ) :
    legendreMomentCoeff α_min α_max β_min β_max (fun _ _ _ ↦ X₀) p q t = 0 := by
  have h : ¬ (p = 0 ∧ q = 0) := fun ⟨hp, hq⟩ ↦ hpq (Prod.ext hp hq)
  simp [legendreMomentCoeff_const, h]

private theorem legendreMomentCoeff_congr_Icc {n : ℕ}
    {α_min α_max β_min β_max : ℝ} (hα : α_min ≤ α_max) (hβ : β_min ≤ β_max)
    {X Y : ℝ → ℝ → ℝ → Fin n → ℝ} {t : ℝ}
    (hXY : ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X t α β = Y t α β) (p q : ℕ) :
    legendreMomentCoeff α_min α_max β_min β_max X p q t =
      legendreMomentCoeff α_min α_max β_min β_max Y p q t := by
  ext j; simp only [legendreMomentCoeff_apply]
  refine intervalIntegral.integral_congr fun a ha ↦ intervalIntegral.integral_congr fun b hb ↦ ?_
  have ha' : a ∈ Icc (-1 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)] at ha
  have hb' : b ∈ Icc (-1 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)] at hb
  rw [hXY _ (affineParamMap_mem_Icc hα ha') _ (affineParamMap_mem_Icc hβ hb')]

/-- If `X t α β = X₀` across `[α_min, α_max] × [β_min, β_max]`, then `x_{0,0}(t) = 2 X₀`. -/
theorem legendreMomentCoeff_eq_two_smul_of_constOn {n : ℕ}
    {α_min α_max β_min β_max : ℝ} (hα : α_min ≤ α_max) (hβ : β_min ≤ β_max)
    {X : ℝ → ℝ → ℝ → Fin n → ℝ} {X₀ : Fin n → ℝ} {t : ℝ}
    (hX : ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X t α β = X₀) :
    legendreMomentCoeff α_min α_max β_min β_max X 0 0 t = (2 : ℝ) • X₀ := by
  rw [legendreMomentCoeff_congr_Icc hα hβ (Y := fun _ _ _ ↦ X₀) hX,
    legendreMomentCoeff_const_zero_zero]

/-- If `X t α β = X₀` across `[α_min, α_max] × [β_min, β_max]` and `(p, q) ≠ (0, 0)`, then
`legendreMomentCoeff ... X p q t = 0`. -/
theorem legendreMomentCoeff_eq_zero_of_constOn {n : ℕ}
    {α_min α_max β_min β_max : ℝ} (hα : α_min ≤ α_max) (hβ : β_min ≤ β_max)
    {X : ℝ → ℝ → ℝ → Fin n → ℝ} {X₀ : Fin n → ℝ} {t : ℝ}
    (hX : ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X t α β = X₀)
    {p q : ℕ} (hpq : (p, q) ≠ (0, 0)) :
    legendreMomentCoeff α_min α_max β_min β_max X p q t = 0 := by
  rw [legendreMomentCoeff_congr_Icc hα hβ (Y := fun _ _ _ ↦ X₀) hX,
    legendreMomentCoeff_const_of_ne _ _ _ _ _ hpq]

/-- Right-hand side of the coupled Legendre moment ODE (`\eqref{eq:coefficient_dynamics}`). -/
@[expose] def momentCoeffOdeRhs {n m : ℕ} (α_min α_max β_min β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → Fin m → ℝ) (x : ℕ → ℕ → ℝ → Fin n → ℝ) (p q : ℕ) (t : ℝ) : Fin n → ℝ :=
  A.mulVec
    ((if 0 < p then
        (legendreRecurrenceCoeff (p - 1) * paramHalfWidth α_min α_max) • x (p - 1) q t
      else 0) +
      paramMidpoint α_min α_max • x p q t +
      (legendreRecurrenceCoeff p * paramHalfWidth α_min α_max) • x (p + 1) q t) +
  ∑ i : Fin m, U t i • (B i).mulVec
    ((if 0 < q then
        (legendreRecurrenceCoeff (q - 1) * paramHalfWidth β_min β_max) • x p (q - 1) t
      else 0) +
      paramMidpoint β_min β_max • x p q t +
      (legendreRecurrenceCoeff q * paramHalfWidth β_min β_max) • x p (q + 1) t)

/-- Definitional unfolding of `momentCoeffOdeRhs`. -/
theorem momentCoeffOdeRhs_def {n m : ℕ} (α_min α_max β_min β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → Fin m → ℝ) (x : ℕ → ℕ → ℝ → Fin n → ℝ) (p q : ℕ) (t : ℝ) :
    momentCoeffOdeRhs α_min α_max β_min β_max A B U x p q t =
      A.mulVec
        ((if 0 < p then
            (legendreRecurrenceCoeff (p - 1) * paramHalfWidth α_min α_max) • x (p - 1) q t
          else 0) +
          paramMidpoint α_min α_max • x p q t +
          (legendreRecurrenceCoeff p * paramHalfWidth α_min α_max) • x (p + 1) q t) +
      ∑ i : Fin m, U t i • (B i).mulVec
        ((if 0 < q then
            (legendreRecurrenceCoeff (q - 1) * paramHalfWidth β_min β_max) • x p (q - 1) t
          else 0) +
          paramMidpoint β_min β_max • x p q t +
          (legendreRecurrenceCoeff q * paramHalfWidth β_min β_max) • x p (q + 1) t) := rfl

private theorem intervalIntegrable_double_outer {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun a : ℝ ↦ ∫ b in (-1 : ℝ)..1, f a b) volume (-1) 1 :=
  intervalIntegrable_Icc_of_continuousOn (continuousOn_intervalIntegral_Icc isCompact_Icc hf)

private theorem intervalIntegrable_double_inner {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun b : ℝ ↦ f a b) volume (-1) 1 :=
  intervalIntegrable_Icc_of_continuousOn
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hb ↦ ⟨ha, hb⟩))

private theorem integral_double_add {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hg : ContinuousOn (fun z : ℝ × ℝ ↦ g z.1 z.2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, f a b + g a b) =
      (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, f a b) +
        (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, g a b) := by
  have h1 : ∀ a ∈ uIcc (-1 : ℝ) 1,
      (∫ b in (-1 : ℝ)..1, f a b + g a b) =
        (∫ b in (-1 : ℝ)..1, f a b) + ∫ b in (-1 : ℝ)..1, g a b := fun a ha ↦ by
    have ha' : a ∈ Icc (-1 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)] at ha
    exact intervalIntegral.integral_add
      (intervalIntegrable_double_inner hf ha') (intervalIntegrable_double_inner hg ha')
  rw [intervalIntegral.integral_congr h1,
    intervalIntegral.integral_add
      (intervalIntegrable_double_outer hf) (intervalIntegrable_double_outer hg)]

private theorem integral_double_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, c * f a b) =
      c * (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, f a b) := by
  simp_rw [intervalIntegral.integral_const_mul]

private theorem integral_double_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (fun z : ℝ × ℝ ↦ f i z.1 z.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∑ i ∈ s, f i a b) =
      ∑ i ∈ s, ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, f i a b := by
  have h1 : ∀ a ∈ uIcc (-1 : ℝ) 1,
      (∫ b in (-1 : ℝ)..1, ∑ i ∈ s, f i a b) = ∑ i ∈ s, ∫ b in (-1 : ℝ)..1, f i a b := by
    intro a ha
    have ha' : a ∈ Icc (-1 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)] at ha
    exact intervalIntegral.integral_finsetSum fun i hi ↦
      intervalIntegrable_double_inner (hf i hi) ha'
  rw [intervalIntegral.integral_congr h1,
    intervalIntegral.integral_finsetSum fun i hi ↦ intervalIntegrable_double_outer (hf i hi)]

private theorem integral_moment_mul_affine_alpha (α_min α_max : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × ℝ ↦ φ z.1 z.2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (p q : ℕ) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
      affineParamMap α_min α_max a * φ a b *
        normalizedLegendreEval p a * normalizedLegendreEval q b) =
    (if 0 < p then legendreRecurrenceCoeff (p - 1) * paramHalfWidth α_min α_max else 0) *
      (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        φ a b * normalizedLegendreEval (p - 1) a * normalizedLegendreEval q b) +
    paramMidpoint α_min α_max *
      (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        φ a b * normalizedLegendreEval p a * normalizedLegendreEval q b) +
    (legendreRecurrenceCoeff p * paramHalfWidth α_min α_max) *
      (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        φ a b * normalizedLegendreEval (p + 1) a * normalizedLegendreEval q b) := by
  let c₁ : ℝ := if 0 < p then legendreRecurrenceCoeff (p - 1) * paramHalfWidth α_min α_max else 0
  let c₂ : ℝ := paramMidpoint α_min α_max
  let c₃ : ℝ := legendreRecurrenceCoeff p * paramHalfWidth α_min α_max
  have hmode (r : ℕ) : ContinuousOn
      (fun z : ℝ × ℝ ↦ φ z.1 z.2 * normalizedLegendreEval r z.1 * normalizedLegendreEval q z.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (hφ.mul
      ((continuous_normalizedLegendreEval r).comp_continuousOn continuous_fst.continuousOn)).mul
      ((continuous_normalizedLegendreEval q).comp_continuousOn continuous_snd.continuousOn)
  have hsplit (a b : ℝ) : affineParamMap α_min α_max a * φ a b *
        normalizedLegendreEval p a * normalizedLegendreEval q b =
      (c₁ * (φ a b * normalizedLegendreEval (p - 1) a * normalizedLegendreEval q b) +
        c₂ * (φ a b * normalizedLegendreEval p a * normalizedLegendreEval q b)) +
        c₃ * (φ a b * normalizedLegendreEval (p + 1) a * normalizedLegendreEval q b) := by
    have hrec := affineParamMap_mul_normalizedLegendreEval α_min α_max p a
    dsimp only [c₁, c₂, c₃]; split_ifs at hrec ⊢ <;>
      linear_combination φ a b * normalizedLegendreEval q b * hrec
  simp_rw [hsplit]
  rw [integral_double_add ((continuousOn_const.mul (hmode (p - 1))).add
      (continuousOn_const.mul (hmode p))) (continuousOn_const.mul (hmode (p + 1))),
    integral_double_add (continuousOn_const.mul (hmode (p - 1))) (continuousOn_const.mul (hmode p)),
    integral_double_const_mul, integral_double_const_mul, integral_double_const_mul]

private theorem integral_moment_mul_affine_beta (β_min β_max : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × ℝ ↦ φ z.1 z.2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (p q : ℕ) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
      affineParamMap β_min β_max b * φ a b *
        normalizedLegendreEval p a * normalizedLegendreEval q b) =
    (if 0 < q then legendreRecurrenceCoeff (q - 1) * paramHalfWidth β_min β_max else 0) *
      (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        φ a b * normalizedLegendreEval p a * normalizedLegendreEval (q - 1) b) +
    paramMidpoint β_min β_max *
      (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        φ a b * normalizedLegendreEval p a * normalizedLegendreEval q b) +
    (legendreRecurrenceCoeff q * paramHalfWidth β_min β_max) *
      (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
        φ a b * normalizedLegendreEval p a * normalizedLegendreEval (q + 1) b) := by
  let d₁ : ℝ := if 0 < q then legendreRecurrenceCoeff (q - 1) * paramHalfWidth β_min β_max else 0
  let d₂ : ℝ := paramMidpoint β_min β_max
  let d₃ : ℝ := legendreRecurrenceCoeff q * paramHalfWidth β_min β_max
  have hmode (s : ℕ) : ContinuousOn
      (fun z : ℝ × ℝ ↦ φ z.1 z.2 * normalizedLegendreEval p z.1 * normalizedLegendreEval s z.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (hφ.mul
      ((continuous_normalizedLegendreEval p).comp_continuousOn continuous_fst.continuousOn)).mul
      ((continuous_normalizedLegendreEval s).comp_continuousOn continuous_snd.continuousOn)
  have hsplit (a b : ℝ) : affineParamMap β_min β_max b * φ a b *
        normalizedLegendreEval p a * normalizedLegendreEval q b =
      (d₁ * (φ a b * normalizedLegendreEval p a * normalizedLegendreEval (q - 1) b) +
        d₂ * (φ a b * normalizedLegendreEval p a * normalizedLegendreEval q b)) +
        d₃ * (φ a b * normalizedLegendreEval p a * normalizedLegendreEval (q + 1) b) := by
    have hrec := affineParamMap_mul_normalizedLegendreEval β_min β_max q b
    dsimp only [d₁, d₂, d₃]; split_ifs at hrec ⊢ <;>
      linear_combination φ a b * normalizedLegendreEval p a * hrec
  simp_rw [hsplit]
  rw [integral_double_add ((continuousOn_const.mul (hmode (q - 1))).add
      (continuousOn_const.mul (hmode q))) (continuousOn_const.mul (hmode (q + 1))),
    integral_double_add (continuousOn_const.mul (hmode (q - 1))) (continuousOn_const.mul (hmode q)),
    integral_double_const_mul, integral_double_const_mul, integral_double_const_mul]

private theorem integral_moment_integrand_rhs {n m : ℕ} (α_min α_max β_min β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → Fin m → ℝ) {X : ℝ → ℝ → ℝ → Fin n → ℝ} {t : ℝ}
    (hX_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ X t (affineParamMap α_min α_max q.1) (affineParamMap β_min β_max q.2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (p q : ℕ) (j : Fin n) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
      ((OptimalControl.bilinearEnsembleGen A B U
        (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) t).mulVec
          (X t (affineParamMap α_min α_max a) (affineParamMap β_min β_max b))) j *
        normalizedLegendreEval p a * normalizedLegendreEval q b) =
    momentCoeffOdeRhs α_min α_max β_min β_max A B U
      (fun p' q' s ↦ legendreMomentCoeff α_min α_max β_min β_max X p' q' s) p q t j := by
  let φ (k : Fin n) (a b : ℝ) : ℝ :=
    X t (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) k
  have hφ (k : Fin n) : ContinuousOn (fun z : ℝ × ℝ ↦ φ k z.1 z.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (continuous_apply k).comp_continuousOn hX_cont
  have hp_cont : ContinuousOn (fun z : ℝ × ℝ ↦ normalizedLegendreEval p z.1)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (continuous_normalizedLegendreEval p).comp_continuousOn continuous_fst.continuousOn
  have hq_cont : ContinuousOn (fun z : ℝ × ℝ ↦ normalizedLegendreEval q z.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (continuous_normalizedLegendreEval q).comp_continuousOn continuous_snd.continuousOn
  have htermA (k : Fin n) : ContinuousOn
      (fun z : ℝ × ℝ ↦ A j k * (affineParamMap α_min α_max z.1 * φ k z.1 z.2 *
        normalizedLegendreEval p z.1 * normalizedLegendreEval q z.2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul
      ((((continuous_affineParamMap α_min α_max).comp_continuousOn continuous_fst.continuousOn).mul
        (hφ k)).mul hp_cont |>.mul hq_cont)
  have htermB (i : Fin m) (k : Fin n) : ContinuousOn
      (fun z : ℝ × ℝ ↦ (U t i * B i j k) * (affineParamMap β_min β_max z.2 * φ k z.1 z.2 *
        normalizedLegendreEval p z.1 * normalizedLegendreEval q z.2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul
      ((((continuous_affineParamMap β_min β_max).comp_continuousOn continuous_snd.continuousOn).mul
        (hφ k)).mul hp_cont |>.mul hq_cont)
  have hexpand (a b : ℝ) :
      ((OptimalControl.bilinearEnsembleGen A B U
        (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) t).mulVec
          (X t (affineParamMap α_min α_max a) (affineParamMap β_min β_max b))) j *
        normalizedLegendreEval p a * normalizedLegendreEval q b =
      (∑ k : Fin n, A j k * (affineParamMap α_min α_max a * φ k a b *
        normalizedLegendreEval p a * normalizedLegendreEval q b)) +
      ∑ i : Fin m, ∑ k : Fin n, (U t i * B i j k) * (affineParamMap β_min β_max b * φ k a b *
        normalizedLegendreEval p a * normalizedLegendreEval q b) := by
    simp only [φ, Matrix.mulVec, dotProduct, OptimalControl.bilinearEnsembleGen_apply,
      add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_double_add
      (continuousOn_finset_sum fun k _ ↦ htermA k)
      (continuousOn_finset_sum fun i _ ↦ continuousOn_finset_sum fun k _ ↦ htermB i k),
    integral_double_finset_sum _ fun k _ ↦ htermA k,
    integral_double_finset_sum _ fun i _ ↦ continuousOn_finset_sum fun k _ ↦ htermB i k]
  simp_rw [integral_double_const_mul, integral_moment_mul_affine_alpha α_min α_max (hφ _) p q]
  have hB_part :
      (∑ i : Fin m, ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∑ k : Fin n,
        (U t i * B i j k) * (affineParamMap β_min β_max b * φ k a b *
          normalizedLegendreEval p a * normalizedLegendreEval q b)) =
      ∑ i : Fin m, U t i * ((B i).mulVec
        ((if 0 < q then
            (legendreRecurrenceCoeff (q - 1) * paramHalfWidth β_min β_max) •
              legendreMomentCoeff α_min α_max β_min β_max X p (q - 1) t
          else 0) +
          paramMidpoint β_min β_max •
            legendreMomentCoeff α_min α_max β_min β_max X p q t +
          (legendreRecurrenceCoeff q * paramHalfWidth β_min β_max) •
            legendreMomentCoeff α_min α_max β_min β_max X p (q + 1) t)) j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_double_finset_sum _ fun k _ ↦ htermB i k]
    simp_rw [integral_double_const_mul, integral_moment_mul_affine_beta β_min β_max (hφ _) p q,
      mul_assoc (U t i), ← Finset.mul_sum]
    congr 1
    by_cases hq : 0 < q <;>
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, hq, ↓reduceIte, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, zero_mul, legendreMomentCoeff_apply, φ]
  rw [hB_part]
  by_cases hp : 0 < p <;>
    simp only [momentCoeffOdeRhs_def, Matrix.mulVec, dotProduct, Pi.add_apply, hp, ↓reduceIte,
      Pi.smul_apply, Pi.zero_apply, Finset.sum_apply, smul_eq_mul, zero_mul,
      legendreMomentCoeff_apply, φ]

private theorem continuousOn_moment_integrand_deriv {n m : ℕ}
    (α_min α_max β_min β_max T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ}
    {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (hX_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        X q.1 (affineParamMap α_min α_max q.2.1) (affineParamMap β_min β_max q.2.2))
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (hU_cont : ContinuousOn U (Icc 0 T)) (p q : ℕ) (j : Fin n) :
    ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦
        ((OptimalControl.bilinearEnsembleGen A B U
          (affineParamMap α_min α_max z.2.1) (affineParamMap β_min β_max z.2.2) z.1).mulVec
            (X z.1 (affineParamMap α_min α_max z.2.1) (affineParamMap β_min β_max z.2.2))) j *
          normalizedLegendreEval p z.2.1 * normalizedLegendreEval q z.2.2)
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  have hgen_entry (k : Fin n) : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦
      OptimalControl.bilinearEnsembleGen A B U
        (affineParamMap α_min α_max z.2.1) (affineParamMap β_min β_max z.2.2) z.1 j k)
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    simp only [OptimalControl.bilinearEnsembleGen_apply]
    refine (((continuous_affineParamMap α_min α_max).comp_continuousOn
      (continuous_fst.comp continuous_snd).continuousOn).mul continuousOn_const).add
      (((continuous_affineParamMap β_min β_max).comp_continuousOn
        (continuous_snd.comp continuous_snd).continuousOn).mul
        (continuousOn_finset_sum fun i _ ↦
          (((continuous_apply i).comp_continuousOn hU_cont).comp
            continuous_fst.continuousOn (fun _ hz ↦ (mem_prod.1 hz).1)).mul continuousOn_const))
  have hmulVec_j : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦
      ((OptimalControl.bilinearEnsembleGen A B U
        (affineParamMap α_min α_max z.2.1) (affineParamMap β_min β_max z.2.2) z.1).mulVec
          (X z.1 (affineParamMap α_min α_max z.2.1) (affineParamMap β_min β_max z.2.2))) j)
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum fun k _ ↦
      (hgen_entry k).mul ((continuous_apply k).comp_continuousOn hX_cont)
  exact (hmulVec_j.mul ((continuous_normalizedLegendreEval p).comp_continuousOn
      (continuous_fst.comp continuous_snd).continuousOn)).mul
    ((continuous_normalizedLegendreEval q).comp_continuousOn
      (continuous_snd.comp continuous_snd).continuousOn)

/-- Exact differentiation-under-the-integral derivation of the infinite coupled Legendre moment
differential equation (`\eqref{eq:coefficient_dynamics}`) from
`OptimalControl.IsBilinearEnsembleTrajectory`. -/
theorem hasDerivWithinAt_legendreMomentCoeff {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {U : ℝ → Fin m → ℝ} {α_min α_max β_min β_max T : ℝ}
    (hα : α_min ≤ α_max) (hβ : β_min ≤ β_max) (hT : 0 ≤ T)
    {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (hX : OptimalControl.IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X)
    (hX_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        X q.1 (affineParamMap α_min α_max q.2.1) (affineParamMap β_min β_max q.2.2))
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (hU_cont : ContinuousOn U (Icc 0 T)) (p q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ legendreMomentCoeff α_min α_max β_min β_max X p q s)
      (momentCoeffOdeRhs α_min α_max β_min β_max A B U
        (fun p' q' s ↦ legendreMomentCoeff α_min α_max β_min β_max X p' q' s) p q t)
      (Icc 0 T) t := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [Icc_self]; exact hasDerivWithinAt_singleton_set _ _ _
  rw [hasDerivWithinAt_pi_iff]; intro j
  let F (s a b : ℝ) : ℝ :=
    X s (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) j *
      normalizedLegendreEval p a * normalizedLegendreEval q b
  let F' (s a b : ℝ) : ℝ :=
    ((OptimalControl.bilinearEnsembleGen A B U
      (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) s).mulVec
        (X s (affineParamMap α_min α_max a) (affineParamMap β_min β_max b))) j *
      normalizedLegendreEval p a * normalizedLegendreEval q b
  have hF_joint : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ F z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (((continuous_apply j).comp_continuousOn hX_cont).mul
      ((continuous_normalizedLegendreEval p).comp_continuousOn
        (continuous_fst.comp continuous_snd).continuousOn)).mul
      ((continuous_normalizedLegendreEval q).comp_continuousOn
        (continuous_snd.comp continuous_snd).continuousOn)
  have hF'_joint : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ F' z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    continuousOn_moment_integrand_deriv α_min α_max β_min β_max T A B hX_cont hU_cont p q j
  have hF_deriv : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F τ a b) (F' s a b) (Icc 0 T) s := by
    intro a ha b hb s hs
    have hX_all :=
      (OptimalControl.isBilinearEnsembleTrajectory_iff A B U α_min α_max β_min β_max T X).1 hX
    have hX_s := hX_all _ (affineParamMap_mem_Icc hα ha) _ (affineParamMap_mem_Icc hβ hb) s hs
    have hX_sj : HasDerivWithinAt
        (fun τ ↦ X τ (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) j)
        (((OptimalControl.bilinearEnsembleGen A B U
          (affineParamMap α_min α_max a) (affineParamMap β_min β_max b) s).mulVec
            (X s (affineParamMap α_min α_max a) (affineParamMap β_min β_max b))) j)
        (Icc 0 T) s :=
      ((hasDerivWithinAt_const s (Icc 0 T)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)).clm_apply
          hX_s).congr_deriv (by simp)
    exact (hX_sj.mul_const _).mul_const _
  have h_inner_deriv : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ ∫ b in (-1 : ℝ)..1, F τ a b)
        (∫ b in (-1 : ℝ)..1, F' s a b) (Icc 0 T) s := by
    intro a ha s hs
    have hemb : Continuous (fun z : ℝ × ℝ ↦ (z.1, a, z.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    refine hasDerivWithinAt_intervalIntegral_Icc hT_pos
      (hF_joint.comp hemb.continuousOn
        (fun _ hz ↦ mem_prod.2 ⟨(mem_prod.1 hz).1, mem_prod.2 ⟨ha, (mem_prod.1 hz).2⟩⟩))
      (hF'_joint.comp hemb.continuousOn
        (fun _ hz ↦ mem_prod.2 ⟨(mem_prod.1 hz).1, mem_prod.2 ⟨ha, (mem_prod.1 hz).2⟩⟩))
      (hF_deriv a ha) hs
  have h_outer_deriv := hasDerivWithinAt_intervalIntegral_Icc hT_pos
    (continuousOn_inner_double_Icc hF_joint)
    (continuousOn_inner_double_Icc hF'_joint) h_inner_deriv ht
  have hX_t_slice : ContinuousOn
      (fun z : ℝ × ℝ ↦ X t (affineParamMap α_min α_max z.1) (affineParamMap β_min β_max z.2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hX_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz ↦ ⟨ht, hz⟩)
  rw [integral_moment_integrand_rhs α_min α_max β_min β_max A B U hX_t_slice p q j] at h_outer_deriv
  exact h_outer_deriv

end MomentExpansion

/-! ### Symmetric Jacobi Matrices, Kronecker-Product System, and ODE Equivalence -/

section KroneckerMomentSystem

/-- Symmetric tridiagonal `(N + 1) × (N + 1)` Jacobi recurrence matrix $C_\gamma$
representing multiplication by $\gamma(s) = \underline{\gamma} s + \overline{\gamma}$ in the
truncated normalized Legendre basis (`\label{sec:moments}`). -/
@[expose] def jacobiRecurrenceMatrix (N : ℕ) (γ_min γ_max : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun (r s : Fin (N + 1)) ↦
    if r = s then paramMidpoint γ_min γ_max
    else if (r : ℕ) + 1 = (s : ℕ) then
      legendreRecurrenceCoeff (r : ℕ) * paramHalfWidth γ_min γ_max
    else if (s : ℕ) + 1 = (r : ℕ) then
      legendreRecurrenceCoeff (s : ℕ) * paramHalfWidth γ_min γ_max
    else 0

/-- Definitional unfolding of `jacobiRecurrenceMatrix`. -/
theorem jacobiRecurrenceMatrix_def (N : ℕ) (γ_min γ_max : ℝ) :
    jacobiRecurrenceMatrix N γ_min γ_max =
      Matrix.of fun (r s : Fin (N + 1)) ↦
        if r = s then paramMidpoint γ_min γ_max
        else if (r : ℕ) + 1 = (s : ℕ) then
          legendreRecurrenceCoeff (r : ℕ) * paramHalfWidth γ_min γ_max
        else if (s : ℕ) + 1 = (r : ℕ) then
          legendreRecurrenceCoeff (s : ℕ) * paramHalfWidth γ_min γ_max
        else 0 := rfl

/-- Entrywise evaluation of `jacobiRecurrenceMatrix`. -/
@[simp, grind =]
theorem jacobiRecurrenceMatrix_apply (N : ℕ) (γ_min γ_max : ℝ) (r s : Fin (N + 1)) :
    jacobiRecurrenceMatrix N γ_min γ_max r s =
      if r = s then paramMidpoint γ_min γ_max
      else if (r : ℕ) + 1 = (s : ℕ) then
        legendreRecurrenceCoeff (r : ℕ) * paramHalfWidth γ_min γ_max
      else if (s : ℕ) + 1 = (r : ℕ) then
        legendreRecurrenceCoeff (s : ℕ) * paramHalfWidth γ_min γ_max
      else 0 := by
  simp [jacobiRecurrenceMatrix_def]

/-- Symmetry of the tridiagonal Jacobi recurrence matrix: `C_γᵀ = C_γ`. -/
theorem transpose_jacobiRecurrenceMatrix (N : ℕ) (γ_min γ_max : ℝ) :
    (jacobiRecurrenceMatrix N γ_min γ_max)ᵀ = jacobiRecurrenceMatrix N γ_min γ_max := by
  ext r s
  simp only [Matrix.transpose_apply, jacobiRecurrenceMatrix_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : s ≠ r := Ne.symm hrs
    simp only [hrs, hsr, ↓reduceIte]
    by_cases h1 : (s : ℕ) + 1 = (r : ℕ)
    · have h2 : ¬ ((r : ℕ) + 1 = (s : ℕ)) := by omega
      simp [h1, h2]
    · by_cases h2 : (r : ℕ) + 1 = (s : ℕ) <;> simp [h1, h2]

/-- Matrix-vector action of `jacobiRecurrenceMatrix N γ_min γ_max` on `v : Fin (N + 1) → ℝ`:
extracts the subdiagonal, diagonal, and superdiagonal three-term recurrence combination. -/
theorem jacobiRecurrenceMatrix_mulVec_apply (N : ℕ) (γ_min γ_max : ℝ)
    (v : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    (jacobiRecurrenceMatrix N γ_min γ_max).mulVec v r =
      (if hr : 0 < (r : ℕ) then
        legendreRecurrenceCoeff ((r : ℕ) - 1) * paramHalfWidth γ_min γ_max *
          v ⟨(r : ℕ) - 1, by omega⟩
      else 0) +
      paramMidpoint γ_min γ_max * v r +
      (if hr : (r : ℕ) < N then
        legendreRecurrenceCoeff (r : ℕ) * paramHalfWidth γ_min γ_max *
          v ⟨(r : ℕ) + 1, by omega⟩
      else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hdiag :
      jacobiRecurrenceMatrix N γ_min γ_max r r * v r = paramMidpoint γ_min γ_max * v r := by
    simp [jacobiRecurrenceMatrix_apply]
  rw [hdiag]
  have herase_r :
      (∑ s ∈ Finset.univ.erase r, jacobiRecurrenceMatrix N γ_min γ_max r s * v s) =
      (if hr : 0 < (r : ℕ) then
        legendreRecurrenceCoeff ((r : ℕ) - 1) * paramHalfWidth γ_min γ_max *
          v ⟨(r : ℕ) - 1, by omega⟩
      else 0) +
      (if hr : (r : ℕ) < N then
        legendreRecurrenceCoeff (r : ℕ) * paramHalfWidth γ_min γ_max *
          v ⟨(r : ℕ) + 1, by omega⟩
      else 0) := by
    have hsup_part (S : Finset (Fin (N + 1))) (hr_not_S : r ∉ S)
        (hS_sub : ∀ s ∈ S, ¬ ((s : ℕ) + 1 = (r : ℕ)))
        (hS_sup : ∀ s : Fin (N + 1), (r : ℕ) + 1 = (s : ℕ) → s ∈ S) :
        (∑ s ∈ S, jacobiRecurrenceMatrix N γ_min γ_max r s * v s) =
          if hr : (r : ℕ) < N then
            legendreRecurrenceCoeff (r : ℕ) * paramHalfWidth γ_min γ_max *
              v ⟨(r : ℕ) + 1, by omega⟩
          else 0 := by
      by_cases hrN : (r : ℕ) < N
      · let rn : Fin (N + 1) := ⟨(r : ℕ) + 1, by omega⟩
        have hrn_ne_r : rn ≠ r := fun h ↦ by have h' := congr_arg Fin.val h; dsimp [rn] at h'; omega
        rw [← Finset.add_sum_erase _ _ (hS_sup rn rfl), dite_eq_left hrN]
        have hsup : jacobiRecurrenceMatrix N γ_min γ_max r rn * v rn =
            legendreRecurrenceCoeff (r : ℕ) * paramHalfWidth γ_min γ_max * v rn := by
          have h1 : (r : ℕ) + 1 = (rn : ℕ) := rfl
          simp only [jacobiRecurrenceMatrix_apply, hrn_ne_r.symm, h1, ↓reduceIte]
        have hrest : (∑ s ∈ S.erase rn, jacobiRecurrenceMatrix N γ_min γ_max r s * v s) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_erase] at hs
          have hsr : s ≠ r := fun h ↦ hr_not_S (h ▸ hs.2)
          have h1 : ¬ ((r : ℕ) + 1 = (s : ℕ)) := fun h ↦ hs.1 (Fin.ext (by dsimp [rn]; omega))
          simp only [jacobiRecurrenceMatrix_apply, hsr.symm, h1, hS_sub s hs.2, ↓reduceIte,
            zero_mul]
        rw [hsup, hrest, add_zero]
      · rw [dite_eq_right hrN]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsr : s ≠ r := fun h ↦ hr_not_S (h ▸ hs)
        have h1 : ¬ ((r : ℕ) + 1 = (s : ℕ)) := by omega
        simp only [jacobiRecurrenceMatrix_apply, hsr.symm, h1, hS_sub s hs, ↓reduceIte, zero_mul]
    by_cases hr0 : 0 < (r : ℕ)
    · let rp : Fin (N + 1) := ⟨(r : ℕ) - 1, by omega⟩
      have hrp_val : (rp : ℕ) = (r : ℕ) - 1 := rfl
      have hrp_ne : rp ≠ r := fun h ↦ by have h' := congr_arg Fin.val h; dsimp [rp] at h'; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hrp_ne, Finset.mem_univ _⟩),
        dite_eq_left hr0]
      have hsub : jacobiRecurrenceMatrix N γ_min γ_max r rp * v rp =
          legendreRecurrenceCoeff ((r : ℕ) - 1) * paramHalfWidth γ_min γ_max * v rp := by
        have h1 : ¬ ((r : ℕ) + 1 = (rp : ℕ)) := by omega
        have h2 : (rp : ℕ) + 1 = (r : ℕ) := by omega
        simp only [jacobiRecurrenceMatrix_apply, hrp_ne.symm, h1, h2, ↓reduceIte]; rw [hrp_val]
      rw [hsub]; congr 1
      refine hsup_part ((Finset.univ.erase r).erase rp)
        (fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl)
        (fun s hs h2 ↦ (Finset.mem_erase.1 hs).1 (Fin.ext (by dsimp [rp]; omega)))
        (fun s h1 ↦ Finset.mem_erase.2 ⟨fun h ↦ by have h' := congr_arg Fin.val h; omega,
          Finset.mem_erase.2 ⟨fun h ↦ by have h' := congr_arg Fin.val h; omega, Finset.mem_univ _⟩⟩)
    · rw [dite_eq_right hr0, zero_add]
      refine hsup_part (Finset.univ.erase r) (Finset.notMem_erase r _)
        (fun s hs h2 ↦ (Finset.mem_erase.1 hs).1 (Fin.ext (by omega)))
        (fun s h1 ↦ Finset.mem_erase.2
          ⟨fun h ↦ by have h' := congr_arg Fin.val h; omega, Finset.mem_univ _⟩)
  rw [herase_r]; ring

/-- Reduced Kronecker-product drift matrix
$A = C_\alpha \otimes I_{N_\beta + 1} \otimes \mathcal{A}$ (`\eqref{eq:bilinear_ODE_A_B}`). -/
@[expose] def momentDriftMatrix {n : ℕ} (N_α N_β : ℕ) (α_min α_max _β_min _β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ((Fin (N_α + 1) × Fin (N_β + 1)) × Fin n)
      ((Fin (N_α + 1) × Fin (N_β + 1)) × Fin n) ℝ :=
  (jacobiRecurrenceMatrix N_α α_min α_max ⊗ₖ
    (1 : Matrix (Fin (N_β + 1)) (Fin (N_β + 1)) ℝ)) ⊗ₖ A

/-- Definitional unfolding of `momentDriftMatrix`. -/
theorem momentDriftMatrix_def {n : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    momentDriftMatrix N_α N_β α_min α_max β_min β_max A =
      (jacobiRecurrenceMatrix N_α α_min α_max ⊗ₖ
        (1 : Matrix (Fin (N_β + 1)) (Fin (N_β + 1)) ℝ)) ⊗ₖ A := rfl

/-- Entrywise evaluation of `momentDriftMatrix`. -/
@[simp, grind =]
theorem momentDriftMatrix_apply {n : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p p' : Fin (N_α + 1)) (q q' : Fin (N_β + 1)) (j k : Fin n) :
    momentDriftMatrix N_α N_β α_min α_max β_min β_max A ((p, q), j) ((p', q'), k) =
      jacobiRecurrenceMatrix N_α α_min α_max p p' * (if q = q' then 1 else 0) * A j k := by
  simp [momentDriftMatrix_def, Matrix.one_apply]

/-- Transpose of `momentDriftMatrix` in terms of `Aᵀ`. -/
theorem transpose_momentDriftMatrix {n : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (momentDriftMatrix N_α N_β α_min α_max β_min β_max A)ᵀ =
      momentDriftMatrix N_α N_β α_min α_max β_min β_max Aᵀ := by
  ext ⟨⟨p, q⟩, j⟩ ⟨⟨p', q'⟩, k⟩
  simp only [Matrix.transpose_apply, momentDriftMatrix_apply]
  have hsym := congr_fun (congr_fun (transpose_jacobiRecurrenceMatrix N_α α_min α_max) p) p'
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]
  by_cases hq : q = q' <;> simp [hq, eq_comm]

/-- Reduced Kronecker-product control matrix
$B_i = I_{N_\alpha + 1} \otimes C_\beta \otimes \mathcal{B}_i$ (`\eqref{eq:bilinear_ODE_A_B}`). -/
@[expose] def momentControlMatrix {n m : ℕ} (N_α N_β : ℕ) (_α_min _α_max β_min β_max : ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    Matrix ((Fin (N_α + 1) × Fin (N_β + 1)) × Fin n)
      ((Fin (N_α + 1) × Fin (N_β + 1)) × Fin n) ℝ :=
  ((1 : Matrix (Fin (N_α + 1)) (Fin (N_α + 1)) ℝ) ⊗ₖ
    jacobiRecurrenceMatrix N_β β_min β_max) ⊗ₖ B i

/-- Definitional unfolding of `momentControlMatrix`. -/
theorem momentControlMatrix_def {n m : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    momentControlMatrix N_α N_β α_min α_max β_min β_max B i =
      ((1 : Matrix (Fin (N_α + 1)) (Fin (N_α + 1)) ℝ) ⊗ₖ
        jacobiRecurrenceMatrix N_β β_min β_max) ⊗ₖ B i := rfl

/-- Entrywise evaluation of `momentControlMatrix`. -/
@[simp, grind =]
theorem momentControlMatrix_apply {n m : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m)
    (p p' : Fin (N_α + 1)) (q q' : Fin (N_β + 1)) (j k : Fin n) :
    momentControlMatrix N_α N_β α_min α_max β_min β_max B i ((p, q), j) ((p', q'), k) =
      (if p = p' then 1 else 0) * jacobiRecurrenceMatrix N_β β_min β_max q q' * B i j k := by
  simp [momentControlMatrix_def, Matrix.one_apply]

/-- Transpose of `momentControlMatrix` in terms of `(B i)ᵀ`. -/
theorem transpose_momentControlMatrix {n m : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    (momentControlMatrix N_α N_β α_min α_max β_min β_max B i)ᵀ =
      momentControlMatrix N_α N_β α_min α_max β_min β_max (fun l ↦ (B l)ᵀ) i := by
  ext ⟨⟨p, q⟩, j⟩ ⟨⟨p', q'⟩, k⟩
  simp only [Matrix.transpose_apply, momentControlMatrix_apply]
  have hsym := congr_fun (congr_fun (transpose_jacobiRecurrenceMatrix N_β β_min β_max) q) q'
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]
  by_cases hp : p = p' <;> simp [hp, eq_comm]

/-- Row-major lexicographic index equivalence
`(Fin (N_α + 1) × Fin (N_β + 1)) × Fin n ≃ Fin ((N_α + 1) * (N_β + 1) * n)` matching
$x = [x_{0,0}', \dots, x_{0, N_\beta}', \dots, x_{N_\alpha, N_\beta}']'$. -/
@[expose] def momentIndexEquiv (N_α N_β n : ℕ) :
    (Fin (N_α + 1) × Fin (N_β + 1)) × Fin n ≃ Fin ((N_α + 1) * (N_β + 1) * n) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv

/-- Reindexed flat drift matrix on `Fin ((N_α + 1) * (N_β + 1) * n)`. -/
@[expose] def momentFlatDriftMatrix {n : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin ((N_α + 1) * (N_β + 1) * n)) (Fin ((N_α + 1) * (N_β + 1) * n)) ℝ :=
  Matrix.reindex (momentIndexEquiv N_α N_β n) (momentIndexEquiv N_α N_β n)
    (momentDriftMatrix N_α N_β α_min α_max β_min β_max A)

/-- Reindexed flat control matrix on `Fin ((N_α + 1) * (N_β + 1) * n)`. -/
@[expose] def momentFlatControlMatrix {n m : ℕ} (N_α N_β : ℕ) (α_min α_max β_min β_max : ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    Matrix (Fin ((N_α + 1) * (N_β + 1) * n)) (Fin ((N_α + 1) * (N_β + 1) * n)) ℝ :=
  Matrix.reindex (momentIndexEquiv N_α N_β n) (momentIndexEquiv N_α N_β n)
    (momentControlMatrix N_α N_β α_min α_max β_min β_max B i)

/-- Pack `x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ` into a flat moment vector. -/
@[expose] def packMomentState {n N_α N_β : ℕ}
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ) :
    Fin ((N_α + 1) * (N_β + 1) * n) → ℝ :=
  fun r ↦ let idx := (momentIndexEquiv N_α N_β n).symm r; x idx.1.1 idx.1.2 idx.2

/-- Unpack `z : Fin ((N_α + 1) * (N_β + 1) * n) → ℝ` into mode components. -/
@[expose] def unpackMomentState {n N_α N_β : ℕ}
    (z : Fin ((N_α + 1) * (N_β + 1) * n) → ℝ) :
    Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ :=
  fun p q j ↦ z (momentIndexEquiv N_α N_β n ((p, q), j))

/-- Unpacking a packed moment state recovers every entry. -/
@[simp, grind =]
theorem unpackMomentState_packMomentState {n N_α N_β : ℕ}
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ) (p : Fin (N_α + 1)) (q : Fin (N_β + 1))
    (j : Fin n) : unpackMomentState (packMomentState x) p q j = x p q j := by
  simp [unpackMomentState, packMomentState]

/-- Packing an unpacked moment state recovers the flat vector. -/
@[simp, grind =]
theorem packMomentState_unpackMomentState {n N_α N_β : ℕ}
    (z : Fin ((N_α + 1) * (N_β + 1) * n) → ℝ) : packMomentState (unpackMomentState z) = z := by
  ext r; simp [packMomentState, unpackMomentState]

/-- Initial reduced moment vector $x_0 = [2 X_0', 0, \dots, 0]'$. -/
@[expose] def momentInitialState {n : ℕ} (N_α N_β : ℕ) (X₀ : Fin n → ℝ) :
    Fin ((N_α + 1) * (N_β + 1) * n) → ℝ :=
  packMomentState fun p q ↦ if p = 0 ∧ q = 0 then (2 : ℝ) • X₀ else 0

/-- Target reduced moment vector $x_T = [2 X_T', 0, \dots, 0]'$. -/
@[expose] def momentTargetState {n : ℕ} (N_α N_β : ℕ) (X_T : Fin n → ℝ) :
    Fin ((N_α + 1) * (N_β + 1) * n) → ℝ :=
  packMomentState fun p q ↦ if p = 0 ∧ q = 0 then (2 : ℝ) • X_T else 0

/-- Projected moments of the constant initial state `X₀` pack to `momentInitialState`. -/
theorem packMomentState_legendreMomentCoeff_const_eq_initial {n : ℕ} (N_α N_β : ℕ)
    (α_min α_max β_min β_max : ℝ) (X₀ : Fin n → ℝ) (t : ℝ) :
    packMomentState (fun (p : Fin (N_α + 1)) (q : Fin (N_β + 1)) ↦
      legendreMomentCoeff α_min α_max β_min β_max (fun _ _ _ ↦ X₀) p q t) =
      momentInitialState N_α N_β X₀ := by
  ext r; simp only [momentInitialState, packMomentState]; rw [legendreMomentCoeff_const]
  have hp : ((momentIndexEquiv N_α N_β n).symm r).1.1 = 0 ↔
      (((momentIndexEquiv N_α N_β n).symm r).1.1 : ℕ) = 0 := Fin.ext_iff
  have hq : ((momentIndexEquiv N_α N_β n).symm r).1.2 = 0 ↔
      (((momentIndexEquiv N_α N_β n).symm r).1.2 : ℕ) = 0 := Fin.ext_iff
  simp only [hp, hq]

/-- Projected moments of the constant target state `X_T` pack to `momentTargetState`. -/
theorem packMomentState_legendreMomentCoeff_const_eq_target {n : ℕ} (N_α N_β : ℕ)
    (α_min α_max β_min β_max : ℝ) (X_T : Fin n → ℝ) (t : ℝ) :
    packMomentState (fun (p : Fin (N_α + 1)) (q : Fin (N_β + 1)) ↦
      legendreMomentCoeff α_min α_max β_min β_max (fun _ _ _ ↦ X_T) p q t) =
      momentTargetState N_α N_β X_T :=
  packMomentState_legendreMomentCoeff_const_eq_initial N_α N_β α_min α_max β_min β_max X_T t

private theorem momentFlatDriftMatrix_mulVec_pack {n : ℕ} (N_α N_β : ℕ)
    (α_min α_max β_min β_max : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ)
    (p : Fin (N_α + 1)) (q : Fin (N_β + 1)) (j : Fin n) :
    (momentFlatDriftMatrix N_α N_β α_min α_max β_min β_max A).mulVec (packMomentState x)
      (momentIndexEquiv N_α N_β n ((p, q), j)) =
      (A.mulVec
        ((if hp : 0 < (p : ℕ) then
            (legendreRecurrenceCoeff ((p : ℕ) - 1) * paramHalfWidth α_min α_max) •
              x ⟨(p : ℕ) - 1, by omega⟩ q
          else 0) +
          paramMidpoint α_min α_max • x p q +
          (if hp : (p : ℕ) < N_α then
            (legendreRecurrenceCoeff (p : ℕ) * paramHalfWidth α_min α_max) •
              x ⟨(p : ℕ) + 1, by omega⟩ q
          else 0))) j := by
  have h1 :
      (momentFlatDriftMatrix N_α N_β α_min α_max β_min β_max A).mulVec (packMomentState x)
        (momentIndexEquiv N_α N_β n ((p, q), j)) =
      ∑ r : Fin ((N_α + 1) * (N_β + 1) * n),
        momentDriftMatrix N_α N_β α_min α_max β_min β_max A
          ((p, q), j) ((momentIndexEquiv N_α N_β n).symm r) * packMomentState x r := by
    simp only [Matrix.mulVec, dotProduct, momentFlatDriftMatrix, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [h1, ← Equiv.sum_comp (momentIndexEquiv N_α N_β n)]
  simp only [packMomentState, Fintype.sum_prod_type, Equiv.symm_apply_apply,
    momentDriftMatrix_apply]
  have hq_collapse (p' : Fin (N_α + 1)) :
      (∑ q' : Fin (N_β + 1), ∑ k : Fin n,
        jacobiRecurrenceMatrix N_α α_min α_max p p' * (if q = q' then 1 else 0) *
          A j k * x p' q' k) =
      jacobiRecurrenceMatrix N_α α_min α_max p p' * (∑ k : Fin n, A j k * x p' q k) := by
    rw [Finset.sum_eq_single q (fun q' _ hq' ↦ by simp [Ne.symm hq'])
      (fun hmem ↦ absurd (Finset.mem_univ q) hmem)]
    simp only [↓reduceIte, mul_one, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl fun p' _ ↦ hq_collapse p']
  have hjac := jacobiRecurrenceMatrix_mulVec_apply N_α α_min α_max
    (fun p' ↦ ∑ k : Fin n, A j k * x p' q k) p
  simp only [Matrix.mulVec, dotProduct] at hjac; rw [hjac]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;>
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, add_zero, zero_add, mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem momentFlatControlMatrix_mulVec_pack {n m : ℕ} (N_α N_β : ℕ)
    (α_min α_max β_min β_max : ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m)
    (x : Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ)
    (p : Fin (N_α + 1)) (q : Fin (N_β + 1)) (j : Fin n) :
    (momentFlatControlMatrix N_α N_β α_min α_max β_min β_max B i).mulVec (packMomentState x)
      (momentIndexEquiv N_α N_β n ((p, q), j)) =
      ((B i).mulVec
        ((if hq : 0 < (q : ℕ) then
            (legendreRecurrenceCoeff ((q : ℕ) - 1) * paramHalfWidth β_min β_max) •
              x p ⟨(q : ℕ) - 1, by omega⟩
          else 0) +
          paramMidpoint β_min β_max • x p q +
          (if hq : (q : ℕ) < N_β then
            (legendreRecurrenceCoeff (q : ℕ) * paramHalfWidth β_min β_max) •
              x p ⟨(q : ℕ) + 1, by omega⟩
          else 0))) j := by
  have h1 :
      (momentFlatControlMatrix N_α N_β α_min α_max β_min β_max B i).mulVec (packMomentState x)
        (momentIndexEquiv N_α N_β n ((p, q), j)) =
      ∑ r : Fin ((N_α + 1) * (N_β + 1) * n),
        momentControlMatrix N_α N_β α_min α_max β_min β_max B i
          ((p, q), j) ((momentIndexEquiv N_α N_β n).symm r) * packMomentState x r := by
    simp only [Matrix.mulVec, dotProduct, momentFlatControlMatrix, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [h1, ← Equiv.sum_comp (momentIndexEquiv N_α N_β n)]
  simp only [packMomentState, Fintype.sum_prod_type, Equiv.symm_apply_apply,
    momentControlMatrix_apply]
  rw [Finset.sum_eq_single p (fun p' _ hp' ↦ by simp [Ne.symm hp'])
    (fun hmem ↦ absurd (Finset.mem_univ p) hmem)]
  simp only [↓reduceIte, one_mul]
  have hq_factor (q' : Fin (N_β + 1)) :
      (∑ k : Fin n, jacobiRecurrenceMatrix N_β β_min β_max q q' * B i j k * x p q' k) =
      jacobiRecurrenceMatrix N_β β_min β_max q q' * (∑ k : Fin n, B i j k * x p q' k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl fun q' _ ↦ hq_factor q']
  have hjac := jacobiRecurrenceMatrix_mulVec_apply N_β β_min β_max
    (fun q' ↦ ∑ k : Fin n, B i j k * x p q' k) q
  simp only [Matrix.mulVec, dotProduct] at hjac; rw [hjac]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;>
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, add_zero, zero_add, mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact equivalence (`\eqref{eq:bilinear_ODE}`–`\eqref{eq:bilinear_ODE_A_B}`): a mode-truncated
array `x : ℝ → Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ` packs into a finite-dimensional
bilinear trajectory `OptimalControl.IsBilinearTrajectory` for
`(momentFlatDriftMatrix ..., momentFlatControlMatrix ...)` iff its mode components satisfy the
truncated coupled moment differential equation (`\eqref{eq:coefficient_dynamics}`) on `[0, T]`. -/
theorem isBilinearTrajectory_momentSystem_iff {n m : ℕ} (N_α N_β : ℕ)
    (α_min α_max β_min β_max : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (T : ℝ)
    (x : ℝ → Fin (N_α + 1) → Fin (N_β + 1) → Fin n → ℝ) :
    OptimalControl.IsBilinearTrajectory
      (momentFlatDriftMatrix N_α N_β α_min α_max β_min β_max A)
      (momentFlatControlMatrix N_α N_β α_min α_max β_min β_max B)
      U T (fun t ↦ packMomentState (x t)) ↔
    ∀ (p : Fin (N_α + 1)) (q : Fin (N_β + 1)) (t : ℝ), t ∈ Icc 0 T →
      HasDerivWithinAt (fun s ↦ x s p q)
        (A.mulVec
          ((if hp : 0 < (p : ℕ) then
              (legendreRecurrenceCoeff ((p : ℕ) - 1) * paramHalfWidth α_min α_max) •
                x t ⟨(p : ℕ) - 1, by omega⟩ q else 0) +
            paramMidpoint α_min α_max • x t p q +
            (if hp : (p : ℕ) < N_α then
              (legendreRecurrenceCoeff (p : ℕ) * paramHalfWidth α_min α_max) •
                x t ⟨(p : ℕ) + 1, by omega⟩ q else 0)) +
        ∑ i : Fin m, U t i • (B i).mulVec
          ((if hq : 0 < (q : ℕ) then
              (legendreRecurrenceCoeff ((q : ℕ) - 1) * paramHalfWidth β_min β_max) •
                x t p ⟨(q : ℕ) - 1, by omega⟩ else 0) +
            paramMidpoint β_min β_max • x t p q +
            (if hq : (q : ℕ) < N_β then
              (legendreRecurrenceCoeff (q : ℕ) * paramHalfWidth β_min β_max) •
                x t p ⟨(q : ℕ) + 1, by omega⟩ else 0)))
        (Icc 0 T) t := by
  rw [OptimalControl.isBilinearTrajectory_iff]
  have hrhs (t : ℝ) (p : Fin (N_α + 1)) (q : Fin (N_β + 1)) (j : Fin n) :
      ((OptimalControl.bilinearGen
        (momentFlatDriftMatrix N_α N_β α_min α_max β_min β_max A)
        (momentFlatControlMatrix N_α N_β α_min α_max β_min β_max B)
        (U t)).mulVec (packMomentState (x t)))
        (momentIndexEquiv N_α N_β n ((p, q), j)) =
      (A.mulVec ((if hp : 0 < (p : ℕ) then
          (legendreRecurrenceCoeff ((p : ℕ) - 1) * paramHalfWidth α_min α_max) •
            x t ⟨(p : ℕ) - 1, by omega⟩ q else 0) + paramMidpoint α_min α_max • x t p q +
        (if hp : (p : ℕ) < N_α then
          (legendreRecurrenceCoeff (p : ℕ) * paramHalfWidth α_min α_max) •
            x t ⟨(p : ℕ) + 1, by omega⟩ q else 0)) +
      ∑ i : Fin m, U t i • (B i).mulVec ((if hq : 0 < (q : ℕ) then
          (legendreRecurrenceCoeff ((q : ℕ) - 1) * paramHalfWidth β_min β_max) •
            x t p ⟨(q : ℕ) - 1, by omega⟩ else 0) + paramMidpoint β_min β_max • x t p q +
        (if hq : (q : ℕ) < N_β then
          (legendreRecurrenceCoeff (q : ℕ) * paramHalfWidth β_min β_max) •
            x t p ⟨(q : ℕ) + 1, by omega⟩ else 0))) j := by
    rw [OptimalControl.bilinearGen_mulVec]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [momentFlatDriftMatrix_mulVec_pack]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [momentFlatControlMatrix_mulVec_pack]
  constructor
  · intro htraj p q t ht
    rw [hasDerivWithinAt_pi_iff]; intro j
    have hcoord := (hasDerivWithinAt_pi_iff.1 (htraj t ht)) (momentIndexEquiv N_α N_β n ((p, q), j))
    rw [hrhs t p q j] at hcoord; simpa only [packMomentState, Equiv.symm_apply_apply] using hcoord
  · intro hcomp t ht
    rw [hasDerivWithinAt_pi_iff]; intro r
    obtain ⟨⟨⟨p, q⟩, j⟩, rfl⟩ := (momentIndexEquiv N_α N_β n).surjective r
    have hj := (hasDerivWithinAt_pi_iff.1 (hcomp p q t ht)) j
    rw [← hrhs t p q j] at hj; simpa only [packMomentState, Equiv.symm_apply_apply] using hj

/-- Existence and uniqueness on `[0, T]` (`0 < T`) for the reduced finite-dimensional Legendre
moment bilinear system (`\eqref{eq:bilinear_ODE}`–`\eqref{eq:bilinear_ODE_A_B}`) starting from
`momentInitialState N_α N_β X₀` under a continuous open-loop control `U`. -/
theorem existsUnique_momentBilinearTrajectory {n m : ℕ} (N_α N_β : ℕ)
    (α_min α_max β_min β_max : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    {T : ℝ} (hT : 0 < T) (X₀ : Fin n → ℝ) :
    ∃ x : ℝ → Fin ((N_α + 1) * (N_β + 1) * n) → ℝ,
      OptimalControl.IsBilinearTrajectory
        (momentFlatDriftMatrix N_α N_β α_min α_max β_min β_max A)
        (momentFlatControlMatrix N_α N_β α_min α_max β_min β_max B) U T x ∧
      x 0 = momentInitialState N_α N_β X₀ ∧
      ∀ y : ℝ → Fin ((N_α + 1) * (N_β + 1) * n) → ℝ,
        OptimalControl.IsBilinearTrajectory
          (momentFlatDriftMatrix N_α N_β α_min α_max β_min β_max A)
          (momentFlatControlMatrix N_α N_β α_min α_max β_min β_max B) U T y →
        y 0 = momentInitialState N_α N_β X₀ → ∀ t ∈ Icc 0 T, y t = x t :=
  OptimalControl.existsUnique_bilinearTrajectory
    (momentFlatDriftMatrix N_α N_β α_min α_max β_min β_max A)
    (momentFlatControlMatrix N_α N_β α_min α_max β_min β_max B)
    hU hT (momentInitialState N_α N_β X₀)

end KroneckerMomentSystem

end Moments

end Papers.arxiv_2403_18131
