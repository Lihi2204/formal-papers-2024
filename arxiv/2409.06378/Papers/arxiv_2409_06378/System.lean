module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Takiko Sasaki, Hiroyuki
   Takamura, "Note on the existence of classical solutions of derivative semilinear models for
   one dimensional wave equation", arXiv:2409.06378, https://arxiv.org/abs/2409.06378. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06378.Operators

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Integral System Equivalence for the Derivative Semilinear Wave Equation

This module formalizes Proposition 2.1 of `arXiv:2409.06378`, establishing:
1. `C^1` regularity and spatial partial derivative formulas for the power nonlinearity
   `|v|^p |w|^q` when `p, q > 1`.
2. `C^1` Hestenes odd-reflection extension from the closed strip `\mathbb{R} \times [0, T]` to
   `\mathbb{R} \times \mathbb{R}`.
3. Equivalence between `C^1` solutions `(v, w)` of the integral system
   `v = \varepsilon u_t^0 + L'(|v|^p |w|^q)`, `w = \varepsilon u_x^0 + \overline{L'}(|v|^p |w|^q)`
   on `\mathbb{R} \times [0, T]` and classical `C^2` solutions `u` of the Cauchy problem
   `u_{tt} - u_{xx} = |u_t|^p |u_x|^q`.

## Main declarations

* `Papers.arxiv_2409_06378.hasDerivAt_abs_rpow`,
  `Papers.arxiv_2409_06378.contDiff_abs_rpow`,
  `Papers.arxiv_2409_06378.contDiff_nonlinTerm`,
  `Papers.arxiv_2409_06378.partialFst_nonlinTerm`: `C^1` differentiability and chain rule for
  `|v|^p |w|^q` (`p, q > 1`).
* `Papers.arxiv_2409_06378.exists_contDiff_extend_strip`: `C^1` odd-reflection extension from
  `ℝ × [0, T]` to `ℝ × ℝ`.
* `Papers.arxiv_2409_06378.isClassicalWaveSol_of_integralSystem_global`,
  `Papers.arxiv_2409_06378.isClassicalWaveSol_of_integralSystem`: Proposition 2.1.

## Source correspondence

* `main.tex` (Section 2, `arXiv:2409.06378`):
  * Proposition 2.1:
    `isClassicalWaveSol_of_integralSystem_global`, `isClassicalWaveSol_of_integralSystem`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_06378

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### `C^1` regularity of `x ↦ |x| ^ p` and `|v|^p |w|^q` -/

/-- For `1 < p`, the map `y ↦ |y| ^ p` is differentiable at every `x : ℝ` with derivative
`p * |x| ^ (p - 2) * x`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ (p - 2) * x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) ((-1) * p * (-x) ^ (p - 1)) x :=
      ((hasDerivAt_id x).neg).rpow_const (Or.inr hp.le)
    have h2 : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] fun y : ℝ ↦ (-y) ^ p := by
      filter_upwards [Iio_mem_nhds hx] with y hy; rw [abs_of_neg hy]
    have hval : (-1 : ℝ) * p * (-x) ^ (p - 1) = p * |x| ^ (p - 2) * x := by
      rw [abs_of_neg hx]
      have hr : (-x) ^ (p - 1) = (-x) ^ (p - 2) * (-x) := by
        convert Real.rpow_add_one (neg_ne_zero.mpr (ne_of_lt hx)) (p - 2) using 2; ring
      rw [hr]; ring
    exact (h1.congr_of_eventuallyEq h2).congr_deriv hval
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hval : p * |(0 : ℝ)| ^ (p - 2) * 0 = 0 := by ring
    rw [hval, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
      have htend := hcont.tendsto 0
      rw [h0] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have h0p : |(0 : ℝ)| ^ p = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
    rw [zero_add, h0p, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p), inv_mul_eq_div,
      Real.rpow_sub_one (abs_ne_zero.mpr ht) p]
  · have h1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * x ^ (p - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inr hp.le)
    have h2 : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ p := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; rw [abs_of_pos hy]
    have hval : (1 : ℝ) * p * x ^ (p - 1) = p * |x| ^ (p - 2) * x := by
      rw [abs_of_pos hx]
      have hr : x ^ (p - 1) = x ^ (p - 2) * x := by
        convert Real.rpow_add_one (ne_of_gt hx) (p - 2) using 2; ring
      rw [hr]; ring
    exact (h1.congr_of_eventuallyEq h2).congr_deriv hval

/-- For `1 < p`, the map `x ↦ |x| ^ p` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_abs_rpow {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (fun x : ℝ ↦ |x| ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_abs_rpow hp x).differentiableAt, ?_⟩
  have hderiv : deriv (fun y : ℝ ↦ |y| ^ p) = fun x : ℝ ↦ p * |x| ^ (p - 2) * x :=
    funext fun x ↦ (hasDerivAt_abs_rpow hp x).deriv
  rw [hderiv, continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : p * |(0 : ℝ)| ^ (p - 2) * 0 = 0 := by ring
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ ↦ |p| * |y| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ ↦ |p| * |y| ^ (p - 1)) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
      have h0' : |p| * |(0 : ℝ)| ^ (p - 1) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]
      have htend := hcont.tendsto 0
      rw [h0'] at htend
      exact htend
    refine hlim.congr fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
      mul_assoc]
    congr 1
    by_cases hy : y = 0
    · subst hy; simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have hr : |y| ^ (p - 2) * |y| = |y| ^ (p - 2 + 1) :=
        (Real.rpow_add_one (abs_ne_zero.mpr hy) (p - 2)).symm
      rw [hr]; congr 1; ring
  · exact ((continuousAt_const.mul
        ((continuous_abs.continuousAt).rpow_const (Or.inl (abs_ne_zero.mpr hx)))).mul
      continuousAt_id)

/-- For `1 < p`, `1 < q`, and `v, w ∈ C^1(ℝ × ℝ)`, the product `|v|^p |w|^q` is `C^1(ℝ × ℝ)`. -/
theorem contDiff_nonlinTerm {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {v w : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun z ↦ |v z| ^ p * |w z| ^ q) :=
  ((contDiff_abs_rpow hp).comp hv).mul ((contDiff_abs_rpow hq).comp hw)

/-- First spatial partial derivative of `|v|^p |w|^q` for `p, q > 1` and `v, w ∈ C^1(ℝ × ℝ)`. -/
theorem partialFst_nonlinTerm {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {v w : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (z : ℝ × ℝ) :
    partialFst (fun z ↦ |v z| ^ p * |w z| ^ q) z =
      p * |v z| ^ (p - 2) * v z * partialFst v z * |w z| ^ q +
        q * |w z| ^ (q - 2) * w z * partialFst w z * |v z| ^ p := by
  have hv_diff : DifferentiableAt ℝ (fun x ↦ v (x, z.2)) z.1 :=
    (hv.differentiable one_ne_zero (z.1, z.2)).hasFDerivAt.hasDerivAt_fst.differentiableAt
  have hw_diff : DifferentiableAt ℝ (fun x ↦ w (x, z.2)) z.1 :=
    (hw.differentiable one_ne_zero (z.1, z.2)).hasFDerivAt.hasDerivAt_fst.differentiableAt
  have hvp_at := hasDerivAt_abs_rpow hp (v z)
  have hwq_at := hasDerivAt_abs_rpow hq (w z)
  have hvp_diff : DifferentiableAt ℝ (fun x ↦ |v (x, z.2)| ^ p) z.1 := by
    simpa [Function.comp_def] using (hvp_at.comp z.1 hv_diff.hasDerivAt).differentiableAt
  have hwq_diff : DifferentiableAt ℝ (fun x ↦ |w (x, z.2)| ^ q) z.1 := by
    simpa [Function.comp_def] using (hwq_at.comp z.1 hw_diff.hasDerivAt).differentiableAt
  rw [partialFst_mul hvp_diff hwq_diff,
    partialFst_comp_scalar hvp_at.differentiableAt hv_diff,
    partialFst_comp_scalar hwq_at.differentiableAt hw_diff,
    hvp_at.deriv, hwq_at.deriv]
  ring

/-! ### `C^1` Hestenes odd-reflection extension from `ℝ × [0, T]` to `ℝ × ℝ` -/

private lemma continuousOn_if_snd_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Ω ∩ {p | p.2 ≤ 0}))
    (hg : ContinuousOn g (Ω ∩ {p | 0 ≤ p.2}))
    (heq : ∀ p ∈ Ω, p.2 = 0 → f p = g p) :
    ContinuousOn (fun p ↦ if p.2 ≤ 0 then f p else g p) Ω := by
  intro p hp
  have hcontAt : ContinuousAt (fun p ↦ if p.2 ≤ 0 then f p else g p) p := by
    rw [← continuousWithinAt_univ,
      show (Set.univ : Set (ℝ × ℝ)) = {q | q.2 ≤ 0} ∪ {q | 0 ≤ q.2} from
        (by ext q; simp [le_total])]
    refine ContinuousWithinAt.union ?_ ?_
    · rcases le_or_gt p.2 0 with hle | hgt
      · have hmem : Ω ∩ {q | q.2 ≤ 0} ∈ 𝓝[{q | q.2 ≤ 0}] p :=
          Set.inter_comm {q | q.2 ≤ 0} Ω ▸ inter_mem_nhdsWithin {q | q.2 ≤ 0} (hΩ.mem_nhds hp)
        exact ((hf p ⟨hp, hle⟩).mono_of_mem_nhdsWithin hmem).congr
          (fun q (hq : q.2 ≤ 0) ↦ ite_eq_left_iff.mpr fun nh ↦ absurd hq nh)
          (ite_eq_left_iff.mpr fun nh ↦ absurd hle nh)
      · exact continuousWithinAt_of_notMem_closure fun hcl ↦
          not_le.mpr hgt ((isClosed_le continuous_snd continuous_const).closure_subset hcl)
    · rcases le_or_gt 0 p.2 with hge | hlt
      · have hmem : Ω ∩ {q | 0 ≤ q.2} ∈ 𝓝[{q | 0 ≤ q.2}] p :=
          Set.inter_comm {q | 0 ≤ q.2} Ω ▸ inter_mem_nhdsWithin {q | 0 ≤ q.2} (hΩ.mem_nhds hp)
        refine ((hg p ⟨hp, hge⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hmem] with q hq
          by_cases hq0 : q.2 ≤ 0
          · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hq0 nh, heq q hq.1 (le_antisymm hq0 hq.2)]
          · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hq0
        · by_cases hp0 : p.2 ≤ 0
          · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hp0 nh, heq p hp (le_antisymm hp0 hge)]
          · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hp0
      · exact continuousWithinAt_of_notMem_closure fun hcl ↦
          not_le.mpr hlt ((isClosed_le continuous_const continuous_snd).closure_subset hcl)
  exact hcontAt.continuousWithinAt

private lemma contDiffOn_oddReflect_zero {T : ℝ} (hT : 0 < T) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Set.univ ×ˢ Set.Icc 0 T)) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ if p.2 ≤ 0 then 2 * v (p.1, 0) - v (p.1, -p.2) else v (p.1, p.2))
      (Set.univ ×ˢ Set.Ioo (-T) T) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-T) T
  have hΩ_open : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hfd_cont : ContinuousOn (fderivWithin ℝ v S) S := hv.continuousOn_fderivWithin hS_ud le_rfl
  let Vx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ v S p (1, 0)
  let Vt : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ v S p (0, 1)
  have hVx_cont : ContinuousOn Vx S := hfd_cont.clm_apply continuousOn_const
  have hVt_cont : ContinuousOn Vt S := hfd_cont.clm_apply continuousOn_const
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hVx_deriv : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y ↦ v (y, t)) (Vx (x, t)) x := by
    intro x t ht
    have hfd := (hv (x, t) ⟨trivial, ht⟩).differentiableWithinAt one_ne_zero |>.hasFDerivWithinAt
    have hcurve : HasFDerivWithinAt (fun y : ℝ ↦ (y, t))
        ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) Set.univ x :=
      ((hasDerivAt_id x).hasFDerivAt.prodMk (hasDerivAt_const x t).hasFDerivAt).hasFDerivWithinAt
    have hcomp := (hfd.comp x hcurve
      (fun y _ ↦ (⟨trivial, ht⟩ : (y, t) ∈ S))).hasDerivWithinAt.hasDerivAt Filter.univ_mem
    simpa [Vx, Function.comp_def] using hcomp
  have hVt_deriv : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ v (x, s)) (Vt (x, t)) (Set.Icc 0 T) t := by
    intro x t ht
    have hfd := (hv (x, t) ⟨trivial, ht⟩).differentiableWithinAt one_ne_zero |>.hasFDerivWithinAt
    have hcurve : HasFDerivWithinAt (fun s : ℝ ↦ (x, s))
        ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) (Set.Icc 0 T) t :=
      ((hasDerivAt_const t x).hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt).hasFDerivWithinAt
    have hcomp := (hfd.comp t hcurve
      (fun s (hs : s ∈ Set.Icc 0 T) ↦ (⟨trivial, hs⟩ : (x, s) ∈ S))).hasDerivWithinAt
    simpa [Vt, Function.comp_def] using hcomp
  let v₀ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 0 then 2 * v (p.1, 0) - v (p.1, -p.2) else v (p.1, p.2)
  let P₀ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 0 then 2 * Vx (p.1, 0) - Vx (p.1, -p.2) else Vx (p.1, p.2)
  let Q₀ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 0 then Vt (p.1, -p.2) else Vt (p.1, p.2)
  have hP₀_cont : ContinuousOn P₀ Ω :=
    continuousOn_if_snd_le hΩ_open
      ((continuousOn_const.mul (hVx_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨trivial, h0T⟩))).sub
        (hVx_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
          (fun p hp ↦ ⟨trivial,
            by dsimp only; have hle : p.2 ≤ 0 := hp.2; linarith,
            by dsimp only; have hgt : -T < p.2 := hp.1.2.1; linarith⟩)))
      (hVx_cont.mono fun p hp ↦ ⟨trivial, hp.2, hp.1.2.2.le⟩)
      (fun p _ hp0 ↦ by simp [hp0]; ring)
  have hQ₀_cont : ContinuousOn Q₀ Ω :=
    continuousOn_if_snd_le hΩ_open
      (hVt_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
        (fun p hp ↦ ⟨trivial,
          by dsimp only; have hle : p.2 ≤ 0 := hp.2; linarith,
          by dsimp only; have hgt : -T < p.2 := hp.1.2.1; linarith⟩))
      (hVt_cont.mono fun p hp ↦ ⟨trivial, hp.2, hp.1.2.2.le⟩)
      (fun p _ hp0 ↦ by simp [hp0])
  refine TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach
    hΩ_open (contDiffOn_zero.mpr hP₀_cont) (contDiffOn_zero.mpr hQ₀_cont) ?_ ?_
  · rintro ⟨x, t⟩ ⟨_, ht1, ht2⟩
    by_cases hle : t ≤ 0
    · have hfun : (fun y ↦ v₀ (y, t)) = fun y ↦ 2 * v (y, 0) - v (y, -t) := by
        ext y; simp [v₀, hle]
      rw [hfun, show P₀ (x, t) = 2 * Vx (x, 0) - Vx (x, -t) from
        ite_eq_left_iff.mpr fun nh ↦ absurd hle nh]
      exact ((hVx_deriv x 0 h0T).const_mul 2).sub (hVx_deriv x (-t) ⟨by linarith, by linarith⟩)
    · have hfun : (fun y ↦ v₀ (y, t)) = fun y ↦ v (y, t) := by ext y; simp [v₀, hle]
      rw [hfun, show P₀ (x, t) = Vx (x, t) from ite_eq_right_iff.mpr fun hc ↦ absurd hc hle]
      exact hVx_deriv x t ⟨by linarith, ht2.le⟩
  · rintro ⟨x, t⟩ ⟨_, ht1, ht2⟩
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hev : (fun s ↦ v₀ (x, s)) =ᶠ[𝓝 t] fun s ↦ 2 * v (x, 0) - v (x, -s) := by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 0); simp [v₀, hs.le]
      have hcomp := (hVt_deriv x (-t) ⟨by linarith, by linarith⟩).comp t
        (hasDerivAt_neg t).hasDerivWithinAt
        (fun s (hs : s ∈ Ioo (-T) 0) ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hd0 : HasDerivAt (fun s ↦ 2 * v (x, 0) - v (x, -s)) (0 - Vt (x, -t) * -1) t :=
        (hasDerivAt_const t (2 * v (x, 0))).sub
          (hcomp.hasDerivAt (isOpen_Ioo.mem_nhds ⟨ht1, hlt⟩))
      have hd : HasDerivAt (fun s ↦ 2 * v (x, 0) - v (x, -s)) (Vt (x, -t)) t := by
        simpa only [zero_sub, mul_neg, mul_one, neg_neg] using hd0
      rw [show Q₀ (x, t) = Vt (x, -t) from ite_eq_left_iff.mpr fun nh ↦ absurd hlt.le nh]
      exact hd.congr_of_eventuallyEq hev
    · have hQ0 : Q₀ (x, 0) = Vt (x, 0) := by
        dsimp [Q₀]; rw [ite_eq_left_iff.mpr fun nh ↦ absurd le_rfl nh, neg_zero]
      rw [hQ0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have hcomp := (hVt_deriv x (-0) (by simpa using h0T)).comp 0
          (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
          (fun s (hs : s ∈ Icc (-T) 0) ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        have hd0 : HasDerivWithinAt (fun s ↦ 2 * v (x, 0) - v (x, -s))
            (0 - Vt (x, -0) * -1) (Icc (-T) 0) 0 :=
          (hasDerivWithinAt_const 0 (Icc (-T) 0) (2 * v (x, 0))).sub hcomp
        have hd : HasDerivWithinAt (fun s ↦ 2 * v (x, 0) - v (x, -s))
            (Vt (x, 0)) (Icc (-T) 0) 0 := by simpa using hd0
        have hmem : Icc (-T) 0 ∈ 𝓝[≤] (0 : ℝ) :=
          Filter.mem_of_superset (inter_mem_nhdsWithin (Iic 0) (Ioi_mem_nhds (by linarith)))
            fun s hs ↦ ⟨hs.2.le, hs.1⟩
        exact (hd.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun s (hs : s ≤ 0) ↦
            ite_eq_left_iff.mpr fun nh ↦ absurd hs nh)
          (by dsimp [v₀]; rw [ite_eq_left_iff.mpr fun nh ↦ absurd le_rfl nh])
      · have hev : (fun s ↦ v₀ (x, s)) =ᶠ[𝓝[≥] 0] fun s ↦ v (x, s) := by
          filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hT)] with s hs
          dsimp [v₀]
          by_cases hs0 : s ≤ 0
          · have h0 : s = 0 := le_antisymm hs0 hs.1
            rw [ite_eq_left_iff.mpr fun nh ↦ absurd hs0 nh, h0, neg_zero]; ring
          · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hs0
        have hmem : Icc 0 T ∈ 𝓝[≥] (0 : ℝ) :=
          Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hT))
            fun s hs ↦ ⟨hs.1, hs.2.le⟩
        exact ((hVt_deriv x 0 h0T).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
          (by dsimp [v₀]; rw [ite_eq_left_iff.mpr fun nh ↦ absurd le_rfl nh, neg_zero]; ring)
    · have hev : (fun s ↦ v₀ (x, s)) =ᶠ[𝓝 t] fun s ↦ v (x, s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, ht2⟩] with s hs
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs.1)
      rw [show Q₀ (x, t) = Vt (x, t) from
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)]
      exact ((hVt_deriv x t ⟨hgt.le, ht2.le⟩).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hgt, ht2⟩)
          Ioo_subset_Icc_self)).congr_of_eventuallyEq hev

/-- Any `C^1` function on the closed strip `ℝ × [0, T]` (`0 < T`) extends to a globally `C^1`
function on `ℝ × ℝ` via odd reflection across `t = 0` and `t = T` followed by smooth cutoff. -/
theorem exists_contDiff_extend_strip {T : ℝ} (hT : 0 < T) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Set.univ ×ˢ Set.Icc 0 T)) :
    ∃ vExt : ℝ × ℝ → ℝ, ContDiff ℝ 1 vExt ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, vExt (x, t) = v (x, t) := by
  let v₀ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 0 then 2 * v (p.1, 0) - v (p.1, -p.2) else v (p.1, p.2)
  have hv₀ : ContDiffOn ℝ 1 v₀ (Set.univ ×ˢ Set.Ioo (-T) T) := contDiffOn_oddReflect_zero hT hv
  let w : ℝ × ℝ → ℝ := fun p ↦ v (p.1, T - p.2)
  have hw : ContDiffOn ℝ 1 w (Set.univ ×ˢ Set.Icc 0 T) :=
    hv.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
      fun p hp ↦ ⟨trivial, by dsimp only; linarith [hp.2.2], by dsimp only; linarith [hp.2.1]⟩
  let w₀ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ 0 then 2 * w (p.1, 0) - w (p.1, -p.2) else w (p.1, p.2)
  have hw₀ : ContDiffOn ℝ 1 w₀ (Set.univ ×ˢ Set.Ioo (-T) T) := contDiffOn_oddReflect_zero hT hw
  let v₁ : ℝ × ℝ → ℝ := fun p ↦ w₀ (p.1, T - p.2)
  have hv₁ : ContDiffOn ℝ 1 v₁ (Set.univ ×ˢ Set.Ioo 0 (2 * T)) :=
    hw₀.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
      fun p hp ↦ ⟨trivial, by dsimp only; linarith [hp.2.2], by dsimp only; linarith [hp.2.1]⟩
  have h01_eq : ∀ p : ℝ × ℝ, p.2 ∈ Set.Ioo 0 T → v₁ p = v₀ p := by
    intro p ⟨hp1, hp2⟩; dsimp [v₁, w₀, w, v₀]
    rw [ite_eq_right_iff.mpr fun hle ↦ by linarith,
      ite_eq_right_iff.mpr fun hle ↦ by linarith, sub_sub_cancel]
  let v₂ : ℝ × ℝ → ℝ := fun p ↦ if p.2 < T / 2 then v₀ p else v₁ p
  let W₁ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-T) (3 * T / 4)
  let W₂ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (T / 4) (2 * T)
  have hv₂_W₁ : ContDiffOn ℝ 1 v₂ W₁ :=
    (hv₀.mono fun p (hp : p ∈ Set.univ ×ˢ Set.Ioo (-T) (3 * T / 4)) ↦
      ⟨trivial, hp.2.1, by linarith [hp.2.2]⟩).congr
      fun p (hp : p ∈ Set.univ ×ˢ Set.Ioo (-T) (3 * T / 4)) ↦ by
        dsimp [v₂]
        by_cases hlt : p.2 < T / 2
        · exact ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt]
          exact h01_eq p ⟨by linarith, by linarith [hp.2.2]⟩
  have hv₂_W₂ : ContDiffOn ℝ 1 v₂ W₂ :=
    (hv₁.mono fun p (hp : p ∈ Set.univ ×ˢ Set.Ioo (T / 4) (2 * T)) ↦
      ⟨trivial, by linarith [hp.2.1], hp.2.2⟩).congr
      fun p (hp : p ∈ Set.univ ×ˢ Set.Ioo (T / 4) (2 * T)) ↦ by
        dsimp [v₂]
        by_cases hlt : p.2 < T / 2
        · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh]
          exact (h01_eq p ⟨by linarith [hp.2.1], by linarith⟩).symm
        · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-T / 2) (3 * T / 2)
  have hv₂ : ContDiffOn ℝ 1 v₂ Ω :=
    (hv₂_W₁.union_of_isOpen hv₂_W₂ (isOpen_univ.prod isOpen_Ioo)
      (isOpen_univ.prod isOpen_Ioo)).mono
      fun p (hp : p ∈ Set.univ ×ˢ Set.Ioo (-T / 2) (3 * T / 2)) ↦ by
        rcases lt_or_ge p.2 (T / 2) with hlt | hge
        · exact Or.inl ⟨trivial, by linarith [hp.2.1], by linarith⟩
        · exact Or.inr ⟨trivial, by linarith, by linarith [hp.2.2]⟩
  let χ : ℝ → ℝ := fun t ↦
    Real.smoothTransition ((t + T / 4) / (T / 4)) *
      Real.smoothTransition ((T + T / 4 - t) / (T / 4))
  have hχ_c1 : ContDiff ℝ 1 χ :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.add contDiff_const).div_const _)).mul
      ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.sub contDiff_id).div_const _))
  let vExt : ℝ × ℝ → ℝ := fun p ↦ if p.2 ∈ Set.Ioo (-T / 2) (3 * T / 2) then χ p.2 * v₂ p else 0
  refine ⟨vExt, ?_, ?_⟩
  · let U₂ : Set (ℝ × ℝ) := Set.univ ×ˢ (Set.Iio (-T / 4) ∪ Set.Ioi (T + T / 4))
    have hΩ_c1 : ContDiffOn ℝ 1 vExt Ω :=
      ((hχ_c1.comp contDiff_snd).contDiffOn.mul hv₂).congr
        fun p (hp : p ∈ Set.univ ×ˢ Set.Ioo (-T / 2) (3 * T / 2)) ↦ by
          dsimp [vExt]; exact ite_eq_left_iff.mpr fun nh ↦ absurd hp.2 nh
    have hU₂_c1 : ContDiffOn ℝ 1 vExt U₂ := by
      refine (contDiffOn_const (c := (0 : ℝ))).congr
        fun p (hp : p ∈ Set.univ ×ˢ (Set.Iio (-T / 4) ∪ Set.Ioi (T + T / 4))) ↦ ?_
      dsimp [vExt]
      by_cases hmem : p.2 ∈ Set.Ioo (-T / 2) (3 * T / 2)
      · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hmem nh]
        have hχ0 : χ p.2 = 0 := by
          dsimp [χ]
          rcases hp.2 with hlt | hgt
          · have hlt' : p.2 < -T / 4 := hlt
            rw [Real.smoothTransition.zero_of_nonpos (x := (p.2 + T / 4) / (T / 4))
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
          · have hgt' : T + T / 4 < p.2 := hgt
            rw [Real.smoothTransition.zero_of_nonpos (x := (T + T / 4 - p.2) / (T / 4))
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
        rw [hχ0, zero_mul]
      · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hmem
    rw [← contDiffOn_univ, show (Set.univ : Set (ℝ × ℝ)) = Ω ∪ U₂ from by
      ext ⟨x, t⟩; constructor
      · intro _
        by_cases h1 : t < -T / 4
        · exact Or.inr ⟨trivial, Or.inl h1⟩
        · by_cases h2 : T + T / 4 < t
          · exact Or.inr ⟨trivial, Or.inr h2⟩
          · exact Or.inl ⟨trivial, by linarith, by linarith⟩
      · intro _; trivial]
    exact hΩ_c1.union_of_isOpen hU₂_c1 (isOpen_univ.prod isOpen_Ioo)
      (isOpen_univ.prod (isOpen_Iio.union isOpen_Ioi))
  · intro x t ht
    have hmem : t ∈ Set.Ioo (-T / 2) (3 * T / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hχ1 : χ t = 1 := by
      dsimp [χ]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith [ht.1])),
        Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith [ht.2])),
        mul_one]
    dsimp [vExt, v₂]
    rw [ite_eq_left_iff.mpr fun nh ↦ absurd hmem nh, hχ1, one_mul]
    by_cases hhalf : t < T / 2
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hhalf nh]; dsimp [v₀]
      rcases lt_or_eq_of_le ht.1 with hlt0 | heq0
      · exact ite_eq_right_iff.mpr fun hle ↦ by linarith
      · rw [← heq0, ite_eq_left_iff.mpr fun nh ↦ absurd le_rfl nh, neg_zero]; ring
    · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hhalf]; dsimp [v₁, w₀, w]
      rcases lt_or_eq_of_le ht.2 with hltT | heqT
      · rw [ite_eq_right_iff.mpr fun hle ↦ by linarith, sub_sub_cancel]
      · rw [heqT, sub_self, ite_eq_left_iff.mpr fun nh ↦ absurd le_rfl nh, neg_zero]
        simp only [sub_zero, two_mul, add_sub_cancel_right]

/-! ### Proposition 2.1: Integral system implies classical wave solution -/

private lemma duhamelOp_congr_strip {T : ℝ} {U₁ U₂ : ℝ × ℝ → ℝ}
    (heq : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, U₁ (y, s) = U₂ (y, s))
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) : duhamelOp U₁ (x, t) = duhamelOp U₂ (x, t) := by
  simp only [duhamelOp_def]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  exact intervalIntegral.integral_congr fun y _ ↦ heq y s ⟨hs.1, hs.2.trans ht.2⟩

private lemma duhamelDerivOp_congr_strip {T : ℝ} {U₁ U₂ : ℝ × ℝ → ℝ}
    (heq : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, U₁ (y, s) = U₂ (y, s))
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) : duhamelDerivOp U₁ (x, t) = duhamelDerivOp U₂ (x, t) := by
  simp only [duhamelDerivOp_def]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [heq _ s hsT, heq _ s hsT]

private lemma duhamelConjDerivOp_congr_strip {T : ℝ} {U₁ U₂ : ℝ × ℝ → ℝ}
    (heq : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, U₁ (y, s) = U₂ (y, s))
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    duhamelConjDerivOp U₁ (x, t) = duhamelConjDerivOp U₂ (x, t) := by
  simp only [duhamelConjDerivOp_def]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [heq _ s hsT, heq _ s hsT]

/-- Proposition 2.1, global-`C^1` form: if `(v, w) ∈ C^1(ℝ × ℝ)^2` solves
the Duhamel integral system on `ℝ × [0, T]`, then `u = ε u^0 + L(|v|^p |w|^q)` is a classical
`C^2` solution of the Cauchy problem with `∂_t u = v` and `∂_x u = w` on `ℝ × [0, T]`. -/
theorem isClassicalWaveSol_of_integralSystem_global {p q ε T : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hT : 0 < T) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {v w : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hv_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      v (x, t) = ε * uZeroT f g (x, t) + duhamelDerivOp (fun z ↦ |v z| ^ p * |w z| ^ q) (x, t))
    (hw_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      w (x, t) =
        ε * uZeroX f g (x, t) + duhamelConjDerivOp (fun z ↦ |v z| ^ p * |w z| ^ q) (x, t)) :
    IsClassicalWaveSol p q ε T f g
        (fun z ↦ ε * uZero f g z + duhamelOp (fun z ↦ |v z| ^ p * |w z| ^ q) z) ∧
      ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        partialSnd (fun z ↦ ε * uZero f g z + duhamelOp (fun z ↦ |v z| ^ p * |w z| ^ q) z)
          (x, t) = v (x, t) ∧
        partialFst (fun z ↦ ε * uZero f g z + duhamelOp (fun z ↦ |v z| ^ p * |w z| ^ q) z)
          (x, t) = w (x, t) := by
  let N : ℝ × ℝ → ℝ := fun z ↦ |v z| ^ p * |w z| ^ q
  let u : ℝ × ℝ → ℝ := fun z ↦ ε * uZero f g z + duhamelOp N z
  have hN : ContDiff ℝ 1 N := contDiff_nonlinTerm hp hq hv hw
  have hu0_c2 : ContDiff ℝ 2 (uZero f g) := contDiff_uZero hf hg
  have hu_c2 : ContDiff ℝ 2 u := (contDiff_const.mul hu0_c2).add (contDiff_duhamelOp hN)
  have hu_t_eq : partialSnd u = fun z ↦ ε * uZeroT f g z + duhamelDerivOp N z := by
    ext z
    have hd1 : DifferentiableAt ℝ (fun s ↦ ε * uZero f g (z.1, s)) z.2 :=
      ((hu0_c2.differentiable two_ne_zero (z.1, z.2)).hasFDerivAt.hasDerivAt_snd.const_mul
        ε).differentiableAt
    dsimp [u]
    rw [partialSnd_add hd1 (hasDerivAt_duhamelOp_snd hN.continuous z).differentiableAt,
      show (fun z ↦ ε * uZero f g z) = fun z ↦ ε • uZero f g z from rfl,
      partialSnd_const_smul, partialSnd_uZero (hf.differentiable two_ne_zero) hg.continuous,
      partialSnd_duhamelOp hN.continuous]
    rfl
  have hu_x_eq : partialFst u = fun z ↦ ε * uZeroX f g z + duhamelConjDerivOp N z := by
    ext z
    have hd1 : DifferentiableAt ℝ (fun x ↦ ε * uZero f g (x, z.2)) z.1 :=
      ((hu0_c2.differentiable two_ne_zero (z.1, z.2)).hasFDerivAt.hasDerivAt_fst.const_mul
        ε).differentiableAt
    dsimp [u]
    rw [partialFst_add hd1 (hasDerivAt_duhamelOp_fst hN.continuous z).differentiableAt,
      show (fun z ↦ ε * uZero f g z) = fun z ↦ ε • uZero f g z from rfl,
      partialFst_const_smul, partialFst_uZero (hf.differentiable two_ne_zero) hg.continuous,
      partialFst_duhamelOp hN.continuous]
    rfl
  have hpart : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, partialSnd u (x, t) = v (x, t) ∧
      partialFst u (x, t) = w (x, t) := fun x t ht ↦
    ⟨by rw [hu_t_eq, hv_eq x t ht], by rw [hu_x_eq, hw_eq x t ht]⟩
  refine ⟨⟨hu_c2.contDiffOn, ?_, ?_⟩, hpart⟩
  · intro x t ht
    have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hd_tt1 : DifferentiableAt ℝ (fun s ↦ ε * uZeroT f g (x, s)) t :=
      (((contDiff_uZeroT hf hg).differentiable one_ne_zero
        (x, t)).hasFDerivAt.hasDerivAt_snd.const_mul ε).differentiableAt
    have hd_xx1 : DifferentiableAt ℝ (fun y ↦ ε * uZeroX f g (y, t)) x :=
      (((contDiff_uZeroX hf hg).differentiable one_ne_zero
        (x, t)).hasFDerivAt.hasDerivAt_fst.const_mul ε).differentiableAt
    rw [hu_t_eq, hu_x_eq,
      partialSnd_add hd_tt1 (hasDerivAt_duhamelDerivOp_snd hN (x, t)).differentiableAt,
      partialFst_add hd_xx1 (hasDerivAt_duhamelConjDerivOp_fst hN (x, t)).differentiableAt,
      show (fun z ↦ ε * uZeroT f g z) = fun z ↦ ε • uZeroT f g z from rfl,
      show (fun z ↦ ε * uZeroX f g z) = fun z ↦ ε • uZeroX f g z from rfl,
      partialSnd_const_smul, partialFst_const_smul,
      partialSnd_uZeroT hf hg, partialFst_uZeroX hf hg, uZeroXX_eq_uZeroTT,
      partialSnd_duhamelDerivOp hN, partialFst_duhamelConjDerivOp hN]
    have hwave : ε • uZeroTT f g (x, t) + (N (x, t) + duhamelConjDerivOp (partialFst N) (x, t)) -
        (ε • uZeroTT f g (x, t) + duhamelConjDerivOp (partialFst N) (x, t)) = N (x, t) := by ring
    rw [hwave, ← hu_t_eq, ← hu_x_eq, (hpart x t ht').1, (hpart x t ht').2]
  · intro x
    refine ⟨by dsimp only [u]; simp only [uZero_time_zero, duhamelOp_time_zero, add_zero], ?_⟩
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hfd := (hu_c2.differentiable two_ne_zero (x, 0)).hasFDerivAt
    have hd : HasDerivAt (fun s ↦ u (x, s)) (partialSnd u (x, 0)) 0 := by
      simpa [hfd.partialSnd_eq] using hfd.hasDerivAt_snd
    rw [(hpart x 0 h0).1, hv_eq x 0 h0, uZeroT_time_zero, duhamelDerivOp_time_zero, add_zero] at hd
    exact hd.hasDerivWithinAt

/-- Proposition 2.1: if `(v, w)` is `C^1` on the closed strip
`ℝ × [0, T]` (`0 < T`) and solves the integral system on `ℝ × [0, T]`, then
`u = ε u^0 + L(|v|^p |w|^q)` is a classical `C^2` solution of the Cauchy problem on `ℝ × [0, T]`,
with `∂_t u = v` on `ℝ × (0, T)` (and as right/left strip derivative on `ℝ × [0, T]`) and
`∂_x u = w` on `ℝ × [0, T]`. -/
theorem isClassicalWaveSol_of_integralSystem {p q ε T : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hT : 0 < T) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {v w : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.univ ×ˢ Set.Icc 0 T))
    (hw : ContDiffOn ℝ 1 w (Set.univ ×ˢ Set.Icc 0 T))
    (hv_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      v (x, t) = ε * uZeroT f g (x, t) + duhamelDerivOp (fun z ↦ |v z| ^ p * |w z| ^ q) (x, t))
    (hw_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      w (x, t) =
        ε * uZeroX f g (x, t) + duhamelConjDerivOp (fun z ↦ |v z| ^ p * |w z| ^ q) (x, t)) :
    IsClassicalWaveSol p q ε T f g
        (fun z ↦ ε * uZero f g z + duhamelOp (fun z ↦ |v z| ^ p * |w z| ^ q) z) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
        partialSnd (fun z ↦ ε * uZero f g z + duhamelOp (fun z ↦ |v z| ^ p * |w z| ^ q) z)
          (x, t) = v (x, t)) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt
          (fun s ↦ ε * uZero f g (x, s) + duhamelOp (fun z ↦ |v z| ^ p * |w z| ^ q) (x, s))
          (v (x, t)) (Set.Icc 0 T) t ∧
        partialFst (fun z ↦ ε * uZero f g z + duhamelOp (fun z ↦ |v z| ^ p * |w z| ^ q) z)
          (x, t) = w (x, t)) := by
  obtain ⟨vExt, hvExt_c1, hvExt_eq⟩ := exists_contDiff_extend_strip hT hv
  obtain ⟨wExt, hwExt_c1, hwExt_eq⟩ := exists_contDiff_extend_strip hT hw
  let N : ℝ × ℝ → ℝ := fun z ↦ |v z| ^ p * |w z| ^ q
  let NExt : ℝ × ℝ → ℝ := fun z ↦ |vExt z| ^ p * |wExt z| ^ q
  let u : ℝ × ℝ → ℝ := fun z ↦ ε * uZero f g z + duhamelOp N z
  let uExt : ℝ × ℝ → ℝ := fun z ↦ ε * uZero f g z + duhamelOp NExt z
  have hN_eq : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, NExt (y, s) = N (y, s) := fun y s hs ↦ by
    dsimp [NExt, N]; rw [hvExt_eq y s hs, hwExt_eq y s hs]
  have hu_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, uExt (x, t) = u (x, t) := fun x t ht ↦ by
    dsimp [uExt, u]; rw [duhamelOp_congr_strip hN_eq ht]
  obtain ⟨huExt_sol, huExt_part⟩ := isClassicalWaveSol_of_integralSystem_global hp hq hT hf hg
    hvExt_c1 hwExt_c1
    (fun x t ht ↦ by rw [hvExt_eq x t ht, hv_eq x t ht, duhamelDerivOp_congr_strip hN_eq ht])
    (fun x t ht ↦ by rw [hwExt_eq x t ht, hw_eq x t ht, duhamelConjDerivOp_congr_strip hN_eq ht])
  have hΩ_open : IsOpen (Set.univ ×ˢ Set.Ioo 0 T : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hEqOn_open : EqOn uExt u (Set.univ ×ˢ Set.Ioo 0 T) := fun p hp ↦
    hu_eq p.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hpart_fst : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, partialFst u (x, t) = w (x, t) := by
    intro x t ht
    have hfun : (fun y ↦ u (y, t)) = fun y ↦ uExt (y, t) := funext fun y ↦ (hu_eq y t ht).symm
    have heq1 : partialFst u (x, t) = partialFst uExt (x, t) := by
      simp only [partialFst_def, hfun]
    rw [heq1, (huExt_part x t ht).2, hwExt_eq x t ht]
  have hpart_snd_open : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, partialSnd u (x, t) = v (x, t) := by
    intro x t ht
    rw [← partialSnd_congrOn hΩ_open ⟨trivial, ht⟩ hEqOn_open,
      (huExt_part x t ⟨ht.1.le, ht.2.le⟩).1, hvExt_eq x t ⟨ht.1.le, ht.2.le⟩]
  have hpart_snd_within : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ u (x, s)) (v (x, t)) (Set.Icc 0 T) t := by
    intro x t ht
    have huExt_c2 : ContDiff ℝ 2 uExt :=
      (contDiff_const.mul (contDiff_uZero hf hg)).add
        (contDiff_duhamelOp (contDiff_nonlinTerm hp hq hvExt_c1 hwExt_c1))
    have hfd := (huExt_c2.differentiable two_ne_zero (x, t)).hasFDerivAt
    have hd : HasDerivWithinAt (fun s ↦ uExt (x, s)) (partialSnd uExt (x, t)) (Set.Icc 0 T) t := by
      simpa [hfd.partialSnd_eq] using hfd.hasDerivAt_snd.hasDerivWithinAt
    rw [(huExt_part x t ht).1, hvExt_eq x t ht] at hd
    exact hd.congr (fun s (hs : s ∈ Set.Icc 0 T) ↦ (hu_eq x s hs).symm) (hu_eq x t ht).symm
  refine ⟨⟨huExt_sol.1.congr fun p hp ↦ (hu_eq p.1 p.2 hp.2).symm, ?_, ?_⟩,
    hpart_snd_open, fun x t ht ↦ ⟨hpart_snd_within x t ht, hpart_fst x t ht⟩⟩
  · intro x t ht
    have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    rw [← partialSnd_congrOn hΩ_open ⟨trivial, ht⟩
          (fun p hp ↦ partialSnd_congrOn hΩ_open hp hEqOn_open),
      ← partialFst_congrOn hΩ_open ⟨trivial, ht⟩
          (fun p hp ↦ partialFst_congrOn hΩ_open hp hEqOn_open),
      hpart_snd_open x t ht, hpart_fst x t ht',
      ← hvExt_eq x t ht', ← hwExt_eq x t ht',
      ← (huExt_part x t ht').1, ← (huExt_part x t ht').2]
    exact huExt_sol.2.1 x t ht
  · intro x
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    refine ⟨?_, ?_⟩
    · change u (x, 0) = ε * f x
      rw [← hu_eq x 0 h0]
      exact (huExt_sol.2.2 x).1
    · have hmem : Set.Icc 0 T ∈ 𝓝[≥] (0 : ℝ) :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hT))
          fun s hs ↦ ⟨hs.1, hs.2.le⟩
      have hd := (hpart_snd_within x 0 h0).mono_of_mem_nhdsWithin hmem
      rw [hv_eq x 0 h0, uZeroT_time_zero, duhamelDerivOp_time_zero, add_zero] at hd
      exact hd

end Papers.arxiv_2409_06378
