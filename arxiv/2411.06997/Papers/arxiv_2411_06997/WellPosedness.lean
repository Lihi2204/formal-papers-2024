module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v2, https://arxiv.org/abs/2411.06997v2, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06997.ContinuousModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Global Well-Posedness, Prefix Barrier Localization, and Parameter Comparisons

Picard iteration, global existence and uniqueness, superficial barrier depth localization, and
quasimonotone parameter comparison theorems for the dimensionless cadmium yellow photodegradation
model from Sections 2.1, 3, 4, and 5 of Maurizio Ceseri, Roberto Natalini, and Mario Pezzella,
*An Integro-differential Model of Cadmium Yellow Photodegradation* (`arXiv:2411.06997`,
`Ceseri_Natalini_Pezzella_Preprint.tex`).

## Main declarations

- **Picard iteration, global well-posedness, and prefix barrier**: `picardStep`, `picardIter`,
  `continuousSol`, `continuousOn_picardIter`, `picardIter_pos`, `tendstoUniformlyOn_picardIter`,
  `tendsto_picardIter`, `isVIESolution_continuousSol`, `isContinuousSolution_continuousSol`,
  `exists_isVIESolution`, `exists_isContinuousSolution`, `IsVIESolutionOn.eq_on_prefix`,
  `IsVIESolution.eq_on_prefix`, `IsVIESolution.eq_on_Icc`, `IsContinuousSolution.eq_on_Icc`,
  `IsVIESolution.eq_continuousSol`, `barrierConc`, `IsVIESolution.barrierConc_vie`.
- **Time scaling and parameter comparison**: `IsVIESolution.time_scale`, `IsVIESolution.anti_xi`,
  `wavelengthRate_anti_optical`, `IsVIESolution.comparison`, `IsVIESolution.anti_water`,
  `IsVIESolution.mono_mu`, `IsVIESolution.mono_absorpDiff`.

## Source correspondence

- Subsection 2.1 (`\label{subsec:Adim_Model}`, `lines 206–215`) and Section 3
  (`\label{sec:Num_Method}`, `lines 219–224`): global existence and uniqueness of classical PDE and
  Volterra solutions (`isContinuousSolution_continuousSol`, `IsContinuousSolution.eq_on_Icc`).
- Section 4 (`\label{defn: APT}`, `lines 448–465`; `\label{defn: WPT}`, `lines 557–566`) and
  Section 5 (`\label{sec:Sensitivity}`, `lines 598–668`): barrier depth localization (`barrierConc`,
  `IsVIESolution.barrierConc_vie`, `IsVIESolution.eq_on_prefix`) and monotonicity with respect to
  `w`, `μ`, `ε_ν`, and `ξ` (`IsVIESolution.anti_water`, `IsVIESolution.mono_mu`,
  `IsVIESolution.mono_absorpDiff`, `IsVIESolution.anti_xi`).

-/

@[expose] public section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2411_06997

noncomputable section

private def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampUnit_eq_self {x : ℝ} (hx : x ∈ Icc 0 1) : clampUnit x = x := by
  simp only [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuousOn_extBox {L_s : ℝ} (hL : 0 ≤ L_s) {c : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry c) (Icc 0 L_s ×ˢ Icc 0 1)) :
    Continuous (fun p : ℝ × ℝ ↦ c (max 0 (min L_s p.1)) (clampUnit p.2)) :=
  hc.comp_continuous
    (((continuous_const.max (continuous_const.min continuous_fst))).prodMk
      (continuous_clampUnit.comp continuous_snd))
    (fun p ↦ ⟨⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩, clampUnit_mem_Icc p.2⟩)

private lemma abs_exp_sub_exp_le {u v B : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  have hderiv : ∀ x ∈ Icc (-B) B, HasDerivWithinAt Real.exp (Real.exp x) (Icc (-B) B) x :=
    fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc (-B) B, ‖Real.exp x‖ ≤ Real.exp B := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  have hmvt := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (abs_le.mp hv) (abs_le.mp hu)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma exists_abs_le_on_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.abs
  exact ⟨|f x₀|, abs_nonneg _, fun x hx ↦ hmax hx⟩

private lemma continuous_upper_integral {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in a..p.2, F (p.1, s)) := by
  have hsub : ∀ p : ℝ × ℝ,
      (∫ s in a..p.2, F (p.1, s)) = (p.2 - a) * ∫ u in (0 : ℝ)..1, F (p.1, a + (p.2 - a) * u) := by
    intro p
    have hcomp := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ F (p.1, s)) (p.2 - a) a
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
    exact hcomp.symm
  simp_rw [hsub]
  have hinner : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1, a + (q.1.2 - a) * q.2)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_const.add (((continuous_snd.comp continuous_fst).sub continuous_const).mul
        continuous_snd)))
  have hparam : ContDiff ℝ (0 : ℕ∞)
      (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, F (p.1, a + (p.2 - a) * u)) :=
    (contDiff_zero.mpr hinner).parametric_intervalIntegral
  exact (continuous_snd.sub continuous_const).mul (contDiff_zero.mp hparam)

/-! ### Picard Iteration, Global Existence, Uniqueness, and Prefix Agreement -/

/-- One nonlinear Volterra Picard step mapping a trial space-time profile `u` to
$(z, t) \mapsto \exp(-\xi w(z) \int_0^t \mathrm{wavelengthRate}(\mu, I, \varepsilon_\nu,
\varepsilon_g, z, \int_0^z u(\zeta, \tau)\,d\zeta)\,d\tau)$. -/
def picardStep (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
    wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, u ζ τ))

theorem picardStep_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (z t : ℝ) :
    picardStep ξ μ w I ε_ν ε_g u z t =
      Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t,
        wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, u ζ τ)) := rfl

/-- Sequence of Volterra Picard iterates starting from the unit initial concentration
$u_0(z, t) = 1$. -/
def picardIter (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ _ ↦ 1
  | k + 1 => picardStep ξ μ w I ε_ν ε_g (picardIter ξ μ w I ε_ν ε_g k)

@[simp, grind =]
theorem picardIter_zero (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) :
    picardIter ξ μ w I ε_ν ε_g 0 = fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem picardIter_succ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (k : ℕ) :
    picardIter ξ μ w I ε_ν ε_g (k + 1) =
      picardStep ξ μ w I ε_ν ε_g (picardIter ξ μ w I ε_ν ε_g k) := rfl

private lemma continuousOn_rate_comp_mass (μ : ℝ) {L_s : ℝ} (hL : 0 ≤ L_s) {I ε_ν ε_g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 L_s ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wavelengthRate μ I ε_ν ε_g p.1 (∫ ζ in (0 : ℝ)..p.1, u ζ p.2))
      (Icc 0 L_s ×ˢ Icc 0 1) := by
  let u_ext : ℝ × ℝ → ℝ := fun q ↦ u (max 0 (min L_s q.1)) (clampUnit q.2)
  have hu_ext : Continuous u_ext := continuousOn_extBox hL hu
  have hswap : Continuous (fun q : ℝ × ℝ ↦ u_ext (q.2, q.1)) :=
    hu_ext.comp (continuous_snd.prodMk continuous_fst)
  have hM : Continuous (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.1, u_ext (ζ, p.2)) :=
    (continuous_upper_integral hswap 0).comp (continuous_snd.prodMk continuous_fst)
  refine ((continuous_wavelengthRate μ hI hε_ν hε_g).comp
    (continuous_fst.prodMk hM)).continuousOn.congr fun p ⟨hz, ht⟩ ↦ ?_
  dsimp only [Function.comp_apply, Function.uncurry]
  congr 1
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  rw [uIcc_of_le hz.1] at hζ
  dsimp only [u_ext]
  rw [min_eq_right (hζ.2.trans hz.2), max_eq_right hζ.1, clampUnit_eq_self ht]

private lemma continuousOn_picardStep {L_s ξ μ : ℝ} (hL : 0 ≤ L_s) {w I ε_ν ε_g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hw : ContinuousOn w (Icc 0 L_s))
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 L_s ×ˢ Icc 0 1)) :
    ContinuousOn (Function.uncurry (picardStep ξ μ w I ε_ν ε_g u)) (Icc 0 L_s ×ˢ Icc 0 1) := by
  let u_ext : ℝ × ℝ → ℝ := fun q ↦ u (max 0 (min L_s q.1)) (clampUnit q.2)
  have hu_ext : Continuous u_ext := continuousOn_extBox hL hu
  have hswap : Continuous (fun q : ℝ × ℝ ↦ u_ext (q.2, q.1)) :=
    hu_ext.comp (continuous_snd.prodMk continuous_fst)
  have hM : Continuous (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.1, u_ext (ζ, p.2)) :=
    (continuous_upper_integral hswap 0).comp (continuous_snd.prodMk continuous_fst)
  have hG : Continuous (fun p : ℝ × ℝ ↦
      wavelengthRate μ I ε_ν ε_g p.1 (∫ ζ in (0 : ℝ)..p.1, u_ext (ζ, p.2))) :=
    (continuous_wavelengthRate μ hI hε_ν hε_g).comp (continuous_fst.prodMk hM)
  have hI_time : Continuous (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2,
      wavelengthRate μ I ε_ν ε_g p.1 (∫ ζ in (0 : ℝ)..p.1, u_ext (ζ, τ))) :=
    continuous_upper_integral hG 0
  have hw_fst : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Icc 0 L_s ×ˢ Icc 0 1) :=
    hw.comp continuousOn_fst (fun _ hp ↦ hp.1)
  have hexp : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-ξ * w p.1 * ∫ τ in (0 : ℝ)..p.2,
      wavelengthRate μ I ε_ν ε_g p.1 (∫ ζ in (0 : ℝ)..p.1, u_ext (ζ, τ))))
      (Icc 0 L_s ×ˢ Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hw_fst).mul hI_time.continuousOn)
  refine hexp.congr fun p ⟨hz, ht⟩ ↦ ?_
  dsimp only [Function.uncurry]
  rw [picardStep_def]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  congr 1
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  rw [uIcc_of_le hz.1] at hζ
  dsimp only [u_ext]
  rw [min_eq_right (hζ.2.trans hz.2), max_eq_right hζ.1, clampUnit_eq_self ⟨hτ.1, hτ.2.trans ht.2⟩]

private lemma continuousOn_rate_slice (μ L_s : ℝ) (hL : 0 ≤ L_s) {I ε_ν ε_g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 L_s ×ˢ Icc 0 1))
    {z : ℝ} (hz : z ∈ Icc 0 L_s) :
    ContinuousOn (fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, u ζ τ)) (Icc 0 1) := by
  let u_ext : ℝ × ℝ → ℝ := fun q ↦ u (max 0 (min L_s q.1)) (clampUnit q.2)
  have hu_ext : Continuous u_ext := continuousOn_extBox hL hu
  have hswap : Continuous (fun q : ℝ × ℝ ↦ u_ext (q.2, q.1)) :=
    hu_ext.comp (continuous_snd.prodMk continuous_fst)
  have hM : Continuous (fun τ ↦ ∫ ζ in (0 : ℝ)..z, u_ext (ζ, τ)) :=
    (continuous_upper_integral hswap 0).comp (continuous_id.prodMk continuous_const)
  have hG : Continuous (fun τ ↦
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, u_ext (ζ, τ))) := by
    exact (continuous_wavelengthRate μ hI hε_ν hε_g).comp (continuous_const.prodMk hM)
  refine hG.continuousOn.congr fun τ hτ ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  rw [uIcc_of_le hz.1] at hζ
  dsimp only [u_ext]
  rw [min_eq_right (hζ.2.trans hz.2), max_eq_right hζ.1, clampUnit_eq_self hτ]

private lemma abs_picardStep_sub_le_pow {L_s ξ μ W R_u R_m L_m C : ℝ} {k : ℕ}
    (hL : 0 ≤ L_s) (hW_nn : 0 ≤ W) (hRu_nn : 0 ≤ R_u) (hRm : L_s * R_u ≤ R_m)
    (hLm_nn : 0 ≤ L_m) (hC_nn : 0 ≤ C) {w I ε_ν ε_g : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hw : ∀ z ∈ Icc 0 L_s, |ξ * w z| ≤ W)
    (hlip : ∀ z ∈ Icc 0 L_s, ∀ m₁ ∈ Icc (-R_m) R_m, ∀ m₂ ∈ Icc (-R_m) R_m,
      |wavelengthRate μ I ε_ν ε_g z m₁ - wavelengthRate μ I ε_ν ε_g z m₂| ≤ L_m * |m₁ - m₂|)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 L_s ×ˢ Icc 0 1))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 L_s ×ˢ Icc 0 1))
    (hu₁_bdd : ∀ z ∈ Icc 0 L_s, ∀ t ∈ Icc 0 1, |u₁ z t| ≤ R_u)
    (hu₂_bdd : ∀ z ∈ Icc 0 L_s, ∀ t ∈ Icc 0 1, |u₂ z t| ≤ R_u)
    (hdiff : ∀ z ∈ Icc 0 L_s, ∀ t ∈ Icc 0 1, |u₁ z t - u₂ z t| ≤ C * t ^ k)
    {z t : ℝ} (hz : z ∈ Icc 0 L_s) (ht : t ∈ Icc 0 1) :
    |picardStep ξ μ w I ε_ν ε_g u₁ z t - picardStep ξ μ w I ε_ν ε_g u₂ z t| ≤
      (Real.exp W * W * L_m * L_s) * C * (t ^ (k + 1) / (k + 1 : ℝ)) := by
  let g₁ : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, u₁ ζ τ)
  let g₂ : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, u₂ ζ τ)
  have hg₁_cont : ContinuousOn g₁ (Icc 0 1) :=
    continuousOn_rate_slice μ L_s hL hI hε_ν hε_g hu₁_cont hz
  have hg₂_cont : ContinuousOn g₂ (Icc 0 1) :=
    continuousOn_rate_slice μ L_s hL hI hε_ν hε_g hu₂_cont hz
  have hg₁_int : IntervalIntegrable g₁ volume 0 t :=
    (hg₁_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hg₂_int : IntervalIntegrable g₂ volume 0 t :=
    (hg₂_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hexp_arg : ∀ g : ℝ → ℝ, (∀ τ, |g τ| ≤ 1) →
      |-ξ * w z * ∫ τ in (0 : ℝ)..t, g τ| ≤ W := fun g hg ↦ by
    have hint : |∫ τ in (0 : ℝ)..t, g τ| ≤ t := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := 1)
        (f := g) (fun τ _ ↦ by simpa only [Real.norm_eq_abs] using hg τ)
      simpa [abs_of_nonneg ht.1] using h
    rw [show -ξ * w z = -(ξ * w z) by ring, neg_mul, abs_neg, abs_mul]
    calc |ξ * w z| * |∫ τ in (0 : ℝ)..t, g τ|
        ≤ W * t := mul_le_mul (hw z hz) hint (abs_nonneg _) hW_nn
      _ ≤ W * 1 := mul_le_mul_of_nonneg_left ht.2 hW_nn
      _ = W := mul_one W
  have hm_mem : ∀ u : ℝ → ℝ → ℝ, (∀ ζ ∈ Icc 0 L_s, ∀ τ ∈ Icc 0 1, |u ζ τ| ≤ R_u) →
      ∀ τ ∈ Icc 0 t, (∫ ζ in (0 : ℝ)..z, u ζ τ) ∈ Icc (-R_m) R_m := fun u hu τ hτ ↦ by
    have hτ_cc : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := z) (C := R_u)
      (f := fun ζ ↦ u ζ τ) (fun ζ hζ ↦ by
        have hζ' : ζ ∈ Icc 0 z := by
          have h1 := uIoc_subset_uIcc hζ
          rwa [uIcc_of_le hz.1] at h1
        simpa only [Real.norm_eq_abs] using hu ζ ⟨hζ'.1, hζ'.2.trans hz.2⟩ τ hτ_cc)
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hz.1] at h
    exact abs_le.mp (h.trans ((mul_le_mul_of_nonneg_left hz.2 hRu_nn).trans (by linarith)))
  have hg_diff : ∀ τ ∈ Icc 0 t, |g₁ τ - g₂ τ| ≤ (L_m * L_s * C) * τ ^ k := fun τ hτ ↦ by
    have hτ_cc : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hu₁_int : IntervalIntegrable (fun ζ ↦ u₁ ζ τ) volume 0 z :=
      (hu₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun ζ (hζ : ζ ∈ Icc 0 z) ↦ ⟨⟨hζ.1, hζ.2.trans hz.2⟩, hτ_cc⟩)).intervalIntegrable_of_Icc
        hz.1
    have hu₂_int : IntervalIntegrable (fun ζ ↦ u₂ ζ τ) volume 0 z :=
      (hu₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun ζ (hζ : ζ ∈ Icc 0 z) ↦ ⟨⟨hζ.1, hζ.2.trans hz.2⟩, hτ_cc⟩)).intervalIntegrable_of_Icc
        hz.1
    have hm_diff : |(∫ ζ in (0 : ℝ)..z, u₁ ζ τ) - ∫ ζ in (0 : ℝ)..z, u₂ ζ τ| ≤
        L_s * (C * τ ^ k) := by
      rw [← intervalIntegral.integral_sub hu₁_int hu₂_int]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := z)
        (C := C * τ ^ k) (f := fun ζ ↦ u₁ ζ τ - u₂ ζ τ) (fun ζ hζ ↦ by
          have hζ' : ζ ∈ Icc 0 z := by
            have h1 := uIoc_subset_uIcc hζ
            rwa [uIcc_of_le hz.1] at h1
          simpa only [Real.norm_eq_abs] using hdiff ζ ⟨hζ'.1, hζ'.2.trans hz.2⟩ τ hτ_cc)
      simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hz.1] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hz.2
        (mul_nonneg hC_nn (pow_nonneg hτ.1 k))).trans_eq (mul_comm _ _))
    calc |g₁ τ - g₂ τ|
        ≤ L_m * |(∫ ζ in (0 : ℝ)..z, u₁ ζ τ) - ∫ ζ in (0 : ℝ)..z, u₂ ζ τ| :=
          hlip z hz _ (hm_mem u₁ hu₁_bdd τ hτ) _ (hm_mem u₂ hu₂_bdd τ hτ)
      _ ≤ L_m * (L_s * (C * τ ^ k)) := mul_le_mul_of_nonneg_left hm_diff hLm_nn
      _ = (L_m * L_s * C) * τ ^ k := by ring
  have hint_diff : |∫ τ in (0 : ℝ)..t, (g₁ τ - g₂ τ)| ≤
      (L_m * L_s * C) * (t ^ (k + 1) / (k + 1 : ℝ)) := by
    have hpow : (∫ τ in (0 : ℝ)..t, (L_m * L_s * C) * τ ^ k) =
        (L_m * L_s * C) * (t ^ (k + 1) / (k + 1 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero]
    calc |∫ τ in (0 : ℝ)..t, (g₁ τ - g₂ τ)|
        ≤ ∫ τ in (0 : ℝ)..t, |g₁ τ - g₂ τ| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ τ in (0 : ℝ)..t, (L_m * L_s * C) * τ ^ k :=
          intervalIntegral.integral_mono_on ht.1 (hg₁_int.sub hg₂_int).abs
            ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 t) hg_diff
      _ = (L_m * L_s * C) * (t ^ (k + 1) / (k + 1 : ℝ)) := hpow
  rw [picardStep_def, picardStep_def]
  have hexp := abs_exp_sub_exp_le (hexp_arg g₁ (fun _ ↦ abs_wavelengthRate_le_one _ _ _ _ _ _))
    (hexp_arg g₂ (fun _ ↦ abs_wavelengthRate_le_one _ _ _ _ _ _))
  have harg : |(-ξ * w z * ∫ τ in (0 : ℝ)..t, g₁ τ) -
        (-ξ * w z * ∫ τ in (0 : ℝ)..t, g₂ τ)| ≤
      W * ((L_m * L_s * C) * (t ^ (k + 1) / (k + 1 : ℝ))) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hg₁_int hg₂_int,
      show -ξ * w z = -(ξ * w z) by ring, neg_mul, abs_neg, abs_mul]
    exact mul_le_mul (hw z hz) hint_diff (abs_nonneg _) hW_nn
  calc |Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t, g₁ τ) -
        Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..t, g₂ τ)|
      ≤ Real.exp W *
          |(-ξ * w z * ∫ τ in (0 : ℝ)..t, g₁ τ) - (-ξ * w z * ∫ τ in (0 : ℝ)..t, g₂ τ)| := hexp
    _ ≤ Real.exp W * (W * ((L_m * L_s * C) * (t ^ (k + 1) / (k + 1 : ℝ)))) :=
        mul_le_mul_of_nonneg_left harg (Real.exp_pos W).le
    _ = (Real.exp W * W * L_m * L_s) * C * (t ^ (k + 1) / (k + 1 : ℝ)) := by ring

private lemma exists_abs_le_on_prod {L_s : ℝ} (hL : 0 ≤ L_s) {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 L_s ×ˢ Icc 0 1)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ Icc 0 L_s, ∀ t ∈ Icc 0 1, |u z t| ≤ R := by
  have hcomp : IsCompact (Icc 0 L_s ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 L_s ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr hL).prod (nonempty_Icc.mpr zero_le_one)
  have hu_abs : ContinuousOn (fun p : ℝ × ℝ ↦ |Function.uncurry u p|) (Icc 0 L_s ×ˢ Icc 0 1) :=
    hu.abs
  obtain ⟨p₀, hp₀_mem, hp₀⟩ := hcomp.exists_isMaxOn hne hu_abs
  have hp₀_bdd : ∀ p ∈ Icc 0 L_s ×ˢ Icc (0 : ℝ) 1, |Function.uncurry u p| ≤ |u p₀.1 p₀.2| := hp₀
  exact ⟨|u p₀.1 p₀.2|, abs_nonneg _, fun z hz t ht ↦ hp₀_bdd (z, t) ⟨hz, ht⟩⟩

/-- **Prefix uniqueness**: any two localized Volterra solutions on $[0, L_s] \times [0, 1]$ with
matching water profiles on $[0, L_s]$ agree everywhere on $[0, L_s] \times [0, 1]$. -/
theorem IsVIESolutionOn.eq_on_prefix {L_s ξ μ : ℝ} {w₁ w₂ I ε_ν ε_g : ℝ → ℝ}
    {c₁ c₂ : ℝ → ℝ → ℝ} (hw₁ : ContinuousOn w₁ (Icc 0 L_s))
    (hw_eq : ∀ z ∈ Icc 0 L_s, w₁ z = w₂ z)
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hc₁ : IsVIESolutionOn L_s ξ μ w₁ I ε_ν ε_g c₁)
    (hc₂ : IsVIESolutionOn L_s ξ μ w₂ I ε_ν ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 L_s) (ht : t ∈ Icc 0 1) :
    c₁ z t = c₂ z t := by
  have hL : 0 ≤ L_s := hz.1.trans hz.2
  obtain ⟨W₀, hW₀_nn, hW₀⟩ := exists_abs_le_on_Icc hL hw₁
  set W := |ξ| * W₀
  have hW_nn : 0 ≤ W := mul_nonneg (abs_nonneg ξ) hW₀_nn
  have hw_bdd : ∀ ζ ∈ Icc 0 L_s, |ξ * w₁ ζ| ≤ W := fun ζ hζ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW₀ ζ hζ) (abs_nonneg ξ)
  obtain ⟨R₁, hR₁_nn, hR₁⟩ := exists_abs_le_on_prod hL hc₁.continuousOn
  obtain ⟨R₂, hR₂_nn, hR₂⟩ := exists_abs_le_on_prod hL hc₂.continuousOn
  set R_u := max R₁ R₂
  have hRu_nn : 0 ≤ R_u := le_max_of_le_left hR₁_nn
  set R_m := L_s * R_u
  obtain ⟨L_m, hLm_nn, hLm⟩ := exists_wavelengthRate_lipschitz_m_on μ L_s R_m hI hε_ν hε_g
  set K := Real.exp W * W * L_m * L_s
  have hK_nn : 0 ≤ K := by positivity
  set M₀ := 2 * R_u
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hc₁_step : ∀ ζ ∈ Icc 0 L_s, ∀ τ ∈ Icc 0 1,
      c₁ ζ τ = picardStep ξ μ w₁ I ε_ν ε_g c₁ ζ τ := fun ζ hζ τ hτ ↦ hc₁.eq_exp hζ hτ
  have hc₂_step : ∀ ζ ∈ Icc 0 L_s, ∀ τ ∈ Icc 0 1,
      c₂ ζ τ = picardStep ξ μ w₁ I ε_ν ε_g c₂ ζ τ := fun ζ hζ τ hτ ↦ by
    rw [hc₂.eq_exp hζ hτ, picardStep_def, hw_eq ζ hζ]
  have hind : ∀ k : ℕ, ∀ ζ ∈ Icc 0 L_s, ∀ τ ∈ Icc 0 1,
      |c₁ ζ τ - c₂ ζ τ| ≤ M₀ * (K * τ) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro ζ hζ τ hτ
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      calc |c₁ ζ τ - c₂ ζ τ| ≤ |c₁ ζ τ| + |c₂ ζ τ| := abs_sub _ _
        _ ≤ R_u + R_u := add_le_add ((hR₁ ζ hζ τ hτ).trans (le_max_left _ _))
            ((hR₂ ζ hζ τ hτ).trans (le_max_right _ _))
        _ = M₀ := by ring
    | succ k ih =>
      intro ζ hζ τ hτ
      rw [hc₁_step ζ hζ τ hτ, hc₂_step ζ hζ τ hτ]
      have hstep := abs_picardStep_sub_le_pow (k := k) (C := M₀ * K ^ k / (k.factorial : ℝ))
        hL hW_nn hRu_nn le_rfl hLm_nn (by positivity) hI hε_ν hε_g hw_bdd hLm
        hc₁.continuousOn hc₂.continuousOn
        (fun u hu s hs ↦ (hR₁ u hu s hs).trans (le_max_left _ _))
        (fun u hu s hs ↦ (hR₂ u hu s hs).trans (le_max_right _ _))
        (fun u hu s hs ↦ by
          refine (ih u hu s hs).trans_eq ?_
          rw [mul_pow]; ring)
        hζ hτ
      refine hstep.trans_eq ?_
      have hK_eq : Real.exp W * W * L_m * L_s = K := rfl
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hK_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        show K * (M₀ * K ^ k / (k.factorial : ℝ)) * (τ ^ (k + 1) / ((k : ℝ) + 1)) =
          M₀ * ((K * K ^ k) * τ ^ (k + 1)) / (((k : ℝ) + 1) * (k.factorial : ℝ)) by
          field_simp [hk1, hkf],
        ← pow_succ' K k, ← mul_pow]
  have htend : Tendsto (fun k : ℕ ↦ M₀ * (K * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    have h0 := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul M₀
    rw [mul_zero] at h0
    exact h0.congr fun k ↦ by ring
  have hle_zero : |c₁ z t - c₂ z t| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun k ↦ hind k z hz t ht)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero)

/-- **Prefix agreement for `IsVIESolution`**: if two Volterra solutions on $[0, 1]^2$ have water
profiles that are continuous and equal on $[0, L_s]$ ($L_s \le 1$), they coincide on
$[0, L_s] \times [0, 1]$ regardless of behavior on $(L_s, 1]$. -/
theorem IsVIESolution.eq_on_prefix {L_s ξ μ : ℝ} {w₁ w₂ I ε_ν ε_g : ℝ → ℝ}
    {c₁ c₂ : ℝ → ℝ → ℝ} (hL : L_s ≤ 1) (hw₁ : ContinuousOn w₁ (Icc 0 L_s))
    (hw_eq : ∀ z ∈ Icc 0 L_s, w₁ z = w₂ z)
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hc₁ : IsVIESolution ξ μ w₁ I ε_ν ε_g c₁)
    (hc₂ : IsVIESolution ξ μ w₂ I ε_ν ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 L_s) (ht : t ∈ Icc 0 1) :
    c₁ z t = c₂ z t :=
  (hc₁.isVIESolutionOn hL).eq_on_prefix hw₁ hw_eq hI hε_ν hε_g (hc₂.isVIESolutionOn hL) hz ht

/-- **Global uniqueness for `IsVIESolution`**: any two Volterra solutions on $[0, 1]^2$ for
continuous data coincide at every $(z, t) \in [0, 1]^2$. -/
theorem IsVIESolution.eq_on_Icc {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hc₁ : IsVIESolution ξ μ w I ε_ν ε_g c₁)
    (hc₂ : IsVIESolution ξ μ w I ε_ν ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c₁ z t = c₂ z t :=
  hc₁.eq_on_prefix le_rfl hw (fun _ _ ↦ rfl) hI hε_ν hε_g hc₂ hz ht

/-- **Global uniqueness for `IsContinuousSolution`**: any two classical PDE solutions on
$[0, 1]^2$ for continuous data coincide at every $(z, t) \in [0, 1]^2$. -/
theorem IsContinuousSolution.eq_on_Icc {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hc₁ : IsContinuousSolution ξ μ w I ε_ν ε_g c₁)
    (hc₂ : IsContinuousSolution ξ μ w I ε_ν ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c₁ z t = c₂ z t :=
  ((isContinuousSolution_iff_isVIESolution hI hε_ν hε_g).mp hc₁).eq_on_Icc hw hI hε_ν hε_g
    ((isContinuousSolution_iff_isVIESolution hI hε_ν hε_g).mp hc₂) hz ht

/-- Piecewise concentration profile for a superficial water penetration barrier at depth `L_s`,
equal to `c z t` on $(-\infty, L_s]$ and to $1$ on $(L_s, \infty)$. -/
def barrierConc (L_s : ℝ) (c : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  if z ≤ L_s then c z t else 1

theorem barrierConc_def (L_s : ℝ) (c : ℝ → ℝ → ℝ) (z t : ℝ) :
    barrierConc L_s c z t = if z ≤ L_s then c z t else 1 := rfl

@[simp, grind =]
theorem barrierConc_of_le {L_s z t : ℝ} (c : ℝ → ℝ → ℝ) (hz : z ≤ L_s) :
    barrierConc L_s c z t = c z t := by simp [barrierConc_def, hz]

@[simp, grind =]
theorem barrierConc_of_gt {L_s z t : ℝ} (c : ℝ → ℝ → ℝ) (hz : L_s < z) :
    barrierConc L_s c z t = 1 := by simp [barrierConc_def, not_le.mpr hz]

/-- For a barrier water profile matching `w` on $[0, L_s]$ ($L_s \le 1$) and vanishing on
$(L_s, 1]$, `barrierConc L_s c` solves `IsVIESolutionOn L_s` and satisfies the pointwise Volterra
integral equation on all of $[0, 1]^2$. -/
theorem IsVIESolution.barrierConc_vie {L_s ξ μ : ℝ} {w w_s I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) (hL : L_s ≤ 1)
    (hw_le : ∀ z ∈ Icc 0 L_s, w_s z = w z) (hw_gt : ∀ z ∈ Ioc L_s 1, w_s z = 0) :
    IsVIESolutionOn L_s ξ μ w_s I ε_ν ε_g (barrierConc L_s c) ∧
      ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
        barrierConc L_s c z t = Real.exp (-ξ * w_s z * ∫ τ in (0 : ℝ)..t,
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, barrierConc L_s c ζ τ)) := by
  have hmass_le : ∀ z ∈ Icc 0 L_s, ∀ τ,
      (∫ ζ in (0 : ℝ)..z, barrierConc L_s c ζ τ) = ∫ ζ in (0 : ℝ)..z, c ζ τ := fun z hz τ ↦ by
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [uIcc_of_le hz.1] at hζ
    exact barrierConc_of_le c (hζ.2.trans hz.2)
  have hvie_all : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      barrierConc L_s c z t = Real.exp (-ξ * w_s z * ∫ τ in (0 : ℝ)..t,
        wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, barrierConc L_s c ζ τ)) := by
    intro z hz t ht
    by_cases hzs : z ≤ L_s
    · rw [barrierConc_of_le c hzs, hw_le z ⟨hz.1, hzs⟩, hc.eq_exp hz ht]
      simp_rw [hmass_le z ⟨hz.1, hzs⟩]
    · have hz_gt : L_s < z := lt_of_not_ge hzs
      rw [barrierConc_of_gt c hz_gt, hw_gt z ⟨hz_gt, hz.2⟩, mul_zero, zero_mul, Real.exp_zero]
  refine ⟨⟨?_, fun z hz t ht ↦ hvie_all z ⟨hz.1, hz.2.trans hL⟩ t ht⟩, hvie_all⟩
  refine ((hc.isVIESolutionOn hL).continuousOn).congr fun p hp ↦ ?_
  exact barrierConc_of_le c hp.1.2

/-- Joint continuity of every Picard iterate `picardIter` on $[0, 1]^2$. -/
theorem continuousOn_picardIter {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) (k : ℕ) :
    ContinuousOn (Function.uncurry (picardIter ξ μ w I ε_ν ε_g k)) (Icc 0 1 ×ˢ Icc 0 1) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih => exact continuousOn_picardStep zero_le_one hw hI hε_ν hε_g ih

/-- Unconditional strict positivity of every Picard iterate `picardIter`. -/
theorem picardIter_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (k : ℕ) (z t : ℝ) :
    0 < picardIter ξ μ w I ε_ν ε_g k z t := by
  cases k with
  | zero => exact zero_lt_one
  | succ k => exact Real.exp_pos _

private lemma picardIter_le_exp_bound {ξ μ W : ℝ} {w I ε_ν ε_g : ℝ → ℝ} (hW_nn : 0 ≤ W)
    (hw : ∀ z ∈ Icc 0 1, |ξ * w z| ≤ W) (k : ℕ) {z t : ℝ}
    (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    |picardIter ξ μ w I ε_ν ε_g k z t| ≤ Real.exp W := by
  rw [abs_of_pos (picardIter_pos ξ μ w I ε_ν ε_g k z t)]
  cases k with
  | zero => exact Real.one_le_exp hW_nn
  | succ k =>
    rw [picardIter_succ, picardStep_def, Real.exp_le_exp]
    have hint : |∫ τ in (0 : ℝ)..t,
        wavelengthRate μ I ε_ν ε_g z
          (∫ ζ in (0 : ℝ)..z, picardIter ξ μ w I ε_ν ε_g k ζ τ)| ≤ t := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := 1)
        (f := fun τ ↦ wavelengthRate μ I ε_ν ε_g z
          (∫ ζ in (0 : ℝ)..z, picardIter ξ μ w I ε_ν ε_g k ζ τ))
        (fun τ _ ↦ by simpa only [Real.norm_eq_abs] using abs_wavelengthRate_le_one _ _ _ _ _ _)
      simpa [abs_of_nonneg ht.1] using h
    calc -ξ * w z * ∫ τ in (0 : ℝ)..t,
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, picardIter ξ μ w I ε_ν ε_g k ζ τ)
        ≤ |-ξ * w z * ∫ τ in (0 : ℝ)..t,
            wavelengthRate μ I ε_ν ε_g z
              (∫ ζ in (0 : ℝ)..z, picardIter ξ μ w I ε_ν ε_g k ζ τ)| := le_abs_self _
      _ = |ξ * w z| * |∫ τ in (0 : ℝ)..t,
            wavelengthRate μ I ε_ν ε_g z
              (∫ ζ in (0 : ℝ)..z, picardIter ξ μ w I ε_ν ε_g k ζ τ)| := by
          rw [show -ξ * w z = -(ξ * w z) by ring, neg_mul, abs_neg, abs_mul]
      _ ≤ W * t := mul_le_mul (hw z hz) hint (abs_nonneg _) hW_nn
      _ ≤ W * 1 := mul_le_mul_of_nonneg_left ht.2 hW_nn
      _ = W := mul_one W

/-- Canonical dimensionless concentration profile defined via the telescoping series of Volterra
Picard iterates. -/
def continuousSol (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (z t : ℝ) : ℝ :=
  1 + ∑' j : ℕ, (picardIter ξ μ w I ε_ν ε_g (j + 1) z t - picardIter ξ μ w I ε_ν ε_g j z t)

theorem continuousSol_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (z t : ℝ) :
    continuousSol ξ μ w I ε_ν ε_g z t =
      1 + ∑' j : ℕ, (picardIter ξ μ w I ε_ν ε_g (j + 1) z t - picardIter ξ μ w I ε_ν ε_g j z t) :=
  rfl

private lemma picardIter_eq_one_add_sum (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (k : ℕ) (z t : ℝ) :
    picardIter ξ μ w I ε_ν ε_g k z t =
      1 + ∑ j ∈ Finset.range k,
        (picardIter ξ μ w I ε_ν ε_g (j + 1) z t - picardIter ξ μ w I ε_ν ε_g j z t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    ring

/-- **Uniform convergence of Picard iterates**: for continuous profiles `w`, `I`, `ε_ν`, `ε_g` on
$[0, 1]$, `picardIter` converges uniformly on $[0, 1]^2$ to `continuousSol`. -/
theorem tendstoUniformlyOn_picardIter {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    TendstoUniformlyOn (fun k ↦ Function.uncurry (picardIter ξ μ w I ε_ν ε_g k))
      (Function.uncurry (continuousSol ξ μ w I ε_ν ε_g)) atTop (Icc 0 1 ×ˢ Icc 0 1) := by
  obtain ⟨W₀, hW₀_nn, hW₀⟩ := exists_abs_le_on_Icc zero_le_one hw
  set W := |ξ| * W₀
  have hW_nn : 0 ≤ W := mul_nonneg (abs_nonneg ξ) hW₀_nn
  have hw_bdd : ∀ z ∈ Icc 0 1, |ξ * w z| ≤ W := fun z hz ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW₀ z hz) (abs_nonneg ξ)
  set R_u := Real.exp W
  have hRu_nn : 0 ≤ R_u := (Real.exp_pos W).le
  obtain ⟨L_m, hLm_nn, hLm⟩ := exists_wavelengthRate_lipschitz_m μ R_u hI hε_ν hε_g
  set K := Real.exp W * W * L_m
  have hK_nn : 0 ≤ K := by positivity
  set M₀ := 2 * R_u
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hind : ∀ j : ℕ, ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      |picardIter ξ μ w I ε_ν ε_g (j + 1) z t - picardIter ξ μ w I ε_ν ε_g j z t| ≤
        M₀ * (K * t) ^ j / (j.factorial : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro z hz t ht
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      calc |picardIter ξ μ w I ε_ν ε_g 1 z t - picardIter ξ μ w I ε_ν ε_g 0 z t|
          ≤ |picardIter ξ μ w I ε_ν ε_g 1 z t| + |picardIter ξ μ w I ε_ν ε_g 0 z t| := abs_sub _ _
        _ ≤ R_u + R_u := add_le_add (picardIter_le_exp_bound hW_nn hw_bdd 1 hz ht)
            (picardIter_le_exp_bound hW_nn hw_bdd 0 hz ht)
        _ = M₀ := by ring
    | succ j ih =>
      intro z hz t ht
      rw [picardIter_succ _ _ _ _ _ _ (j + 1), picardIter_succ _ _ _ _ _ _ j]
      have hstep := abs_picardStep_sub_le_pow (L_s := 1) (k := j)
        (C := M₀ * K ^ j / (j.factorial : ℝ)) (R_m := R_u)
        zero_le_one hW_nn hRu_nn (by linarith) hLm_nn (by positivity) hI hε_ν hε_g hw_bdd hLm
        (continuousOn_picardIter hw hI hε_ν hε_g (j + 1))
        (continuousOn_picardIter hw hI hε_ν hε_g j)
        (fun u hu s hs ↦ picardIter_le_exp_bound hW_nn hw_bdd (j + 1) hu hs)
        (fun u hu s hs ↦ picardIter_le_exp_bound hW_nn hw_bdd j hu hs)
        (fun u hu s hs ↦ by
          refine (ih u hu s hs).trans_eq ?_
          rw [mul_pow]; ring)
        hz ht
      refine hstep.trans_eq ?_
      have hK_eq : Real.exp W * W * L_m = K := rfl
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [mul_one, hK_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        show K * (M₀ * K ^ j / (j.factorial : ℝ)) * (t ^ (j + 1) / ((j : ℝ) + 1)) =
          M₀ * ((K * K ^ j) * t ^ (j + 1)) / (((j : ℝ) + 1) * (j.factorial : ℝ)) by
          field_simp [hj1, hjf],
        ← pow_succ' K j, ← mul_pow]
  let d : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    picardIter ξ μ w I ε_ν ε_g (j + 1) p.1 p.2 - picardIter ξ μ w I ε_ν ε_g j p.1 p.2
  have hsum : Summable (fun j : ℕ ↦ M₀ * (K ^ j / (j.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial K).mul_left M₀
  have hbound : ∀ j : ℕ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖d j p‖ ≤ M₀ * (K ^ j / (j.factorial : ℝ)) := fun j p ⟨hz, ht⟩ ↦ by
    rw [Real.norm_eq_abs]
    have hpow : (K * p.2) ^ j ≤ K ^ j := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg hK_nn j) (pow_le_one₀ ht.1 ht.2)
    calc |d j p| ≤ M₀ * (K * p.2) ^ j / (j.factorial : ℝ) := hind j p.1 hz p.2 ht
      _ ≤ M₀ * K ^ j / (j.factorial : ℝ) := by gcongr
      _ = M₀ * (K ^ j / (j.factorial : ℝ)) := by ring
  have hunif := tendstoUniformlyOn_tsum_nat hsum hbound
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with k hk p hp
  have htel := picardIter_eq_one_add_sum ξ μ w I ε_ν ε_g k p.1 p.2
  dsimp only [Function.uncurry]
  rw [continuousSol_def, htel]
  simpa [d, Real.dist_eq] using hk p hp

/-- Pointwise convergence of `picardIter` to `continuousSol` on $[0, 1]^2$. -/
theorem tendsto_picardIter {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1))
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    Tendsto (fun k ↦ picardIter ξ μ w I ε_ν ε_g k z t) atTop
      (𝓝 (continuousSol ξ μ w I ε_ν ε_g z t)) :=
  (tendstoUniformlyOn_picardIter hw hI hε_ν hε_g).tendsto_at (x := (z, t)) ⟨hz, ht⟩

/-- **Global existence for `IsVIESolution`**: the canonical Picard limit `continuousSol` solves
`IsVIESolution` for any continuous profiles `w`, `I`, `ε_ν`, `ε_g` on $[0, 1]$. -/
theorem isVIESolution_continuousSol {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    IsVIESolution ξ μ w I ε_ν ε_g (continuousSol ξ μ w I ε_ν ε_g) := by
  have hunif := tendstoUniformlyOn_picardIter (ξ := ξ) (μ := μ) hw hI hε_ν hε_g
  have hcont : ContinuousOn (Function.uncurry (continuousSol ξ μ w I ε_ν ε_g))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hunif.continuousOn (Frequently.of_forall fun k ↦ continuousOn_picardIter hw hI hε_ν hε_g k)
  refine ⟨hcont, fun z hz t ht ↦ ?_⟩
  obtain ⟨W₀, hW₀_nn, hW₀⟩ := exists_abs_le_on_Icc zero_le_one hw
  set W := |ξ| * W₀
  have hW_nn : 0 ≤ W := mul_nonneg (abs_nonneg ξ) hW₀_nn
  have hw_bdd : ∀ ζ ∈ Icc 0 1, |ξ * w ζ| ≤ W := fun ζ hζ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW₀ ζ hζ) (abs_nonneg ξ)
  set R_u := Real.exp W
  have hRu_nn : 0 ≤ R_u := (Real.exp_pos W).le
  have hsol_bdd : ∀ ζ ∈ Icc 0 1, ∀ τ ∈ Icc 0 1,
      |continuousSol ξ μ w I ε_ν ε_g ζ τ| ≤ R_u := fun ζ hζ τ hτ ↦
    le_of_tendsto ((tendsto_picardIter hw hI hε_ν hε_g hζ hτ).abs)
      (Filter.Eventually.of_forall fun k ↦ picardIter_le_exp_bound hW_nn hw_bdd k hζ hτ)
  obtain ⟨L_m, hLm_nn, hLm⟩ := exists_wavelengthRate_lipschitz_m μ R_u hI hε_ν hε_g
  set K := Real.exp W * W * L_m
  have hstep_tendsto : Tendsto (fun k ↦ picardStep ξ μ w I ε_ν ε_g
      (picardIter ξ μ w I ε_ν ε_g k) z t) atTop
      (𝓝 (picardStep ξ μ w I ε_ν ε_g (continuousSol ξ μ w I ε_ν ε_g) z t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK1_pos : 0 < K + 1 := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / (K + 1)) (div_pos hε hK1_pos))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdiff : ∀ ζ ∈ Icc 0 1, ∀ τ ∈ Icc 0 1,
        |picardIter ξ μ w I ε_ν ε_g k ζ τ - continuousSol ξ μ w I ε_ν ε_g ζ τ| ≤
          (ε / (K + 1)) * τ ^ 0 := fun ζ hζ τ hτ ↦ by
      rw [pow_zero, mul_one, abs_sub_comm]
      exact (hN k hk (ζ, τ) ⟨hζ, hτ⟩).le
    have hle := abs_picardStep_sub_le_pow (L_s := 1) (k := 0) (C := ε / (K + 1)) (R_m := R_u)
      zero_le_one hW_nn hRu_nn (by linarith) hLm_nn (div_pos hε hK1_pos).le hI hε_ν hε_g hw_bdd hLm
      (continuousOn_picardIter hw hI hε_ν hε_g k) hcont
      (fun u hu s hs ↦ picardIter_le_exp_bound hW_nn hw_bdd k hu hs) hsol_bdd hdiff hz ht
    rw [Real.dist_eq]
    have hle' : |picardStep ξ μ w I ε_ν ε_g (picardIter ξ μ w I ε_ν ε_g k) z t -
        picardStep ξ μ w I ε_ν ε_g (continuousSol ξ μ w I ε_ν ε_g) z t| ≤
        K * (ε / (K + 1)) := by
      refine hle.trans ?_
      simp only [mul_one, pow_one, Nat.cast_zero, zero_add, div_one]
      have ht_le : K * (ε / (K + 1)) * t ≤ K * (ε / (K + 1)) * 1 :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      linarith
    have hstrict : K * (ε / (K + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hK1_pos]
      linarith
    exact lt_of_le_of_lt hle' hstrict
  have hshift : Tendsto (fun k ↦ picardIter ξ μ w I ε_ν ε_g (k + 1) z t) atTop
      (𝓝 (continuousSol ξ μ w I ε_ν ε_g z t)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_picardIter hw hI hε_ν hε_g hz ht)
  exact tendsto_nhds_unique hshift hstep_tendsto

/-- **Global existence for `IsContinuousSolution`**: `continuousSol` solves the dimensionless
photodegradation PDE on $[0, 1]^2$ for any continuous profiles `w`, `I`, `ε_ν`, `ε_g`. -/
theorem isContinuousSolution_continuousSol {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    IsContinuousSolution ξ μ w I ε_ν ε_g (continuousSol ξ μ w I ε_ν ε_g) :=
  (isContinuousSolution_iff_isVIESolution hI hε_ν hε_g).mpr
    (isVIESolution_continuousSol hw hI hε_ν hε_g)

/-- Global existence of a Volterra solution on $[0, 1]^2$ for continuous profiles. -/
theorem exists_isVIESolution {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ c : ℝ → ℝ → ℝ, IsVIESolution ξ μ w I ε_ν ε_g c :=
  ⟨continuousSol ξ μ w I ε_ν ε_g, isVIESolution_continuousSol hw hI hε_ν hε_g⟩

/-- Global existence of a classical PDE solution on $[0, 1]^2$ for continuous profiles. -/
theorem exists_isContinuousSolution {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ c : ℝ → ℝ → ℝ, IsContinuousSolution ξ μ w I ε_ν ε_g c :=
  ⟨continuousSol ξ μ w I ε_ν ε_g, isContinuousSolution_continuousSol hw hI hε_ν hε_g⟩

/-- Every `IsVIESolution` coincides on $[0, 1]^2$ with the canonical Picard limit `continuousSol`.
-/
theorem IsVIESolution.eq_continuousSol {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1))
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c z t = continuousSol ξ μ w I ε_ν ε_g z t :=
  hc.eq_on_Icc hw hI hε_ν hε_g (isVIESolution_continuousSol hw hI hε_ν hε_g) hz ht

/-! ### Exact Time-Scaling, Unconditional `ξ`-Antitonicity, and Parameter Comparison -/

/-- **Exact time-scaling symmetry**: if `c` solves `IsVIESolution` with kinetic factor `ξ` and
$\kappa \in [0, 1]$, then $(z, t) \mapsto c(z, \kappa t)$ solves `IsVIESolution` with kinetic
factor $\kappa \xi$. -/
theorem IsVIESolution.time_scale {ξ μ κ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) (hκ : κ ∈ Icc 0 1) :
    IsVIESolution (κ * ξ) μ w I ε_ν ε_g (fun z t ↦ c z (κ * t)) := by
  have hmκ : ∀ {t : ℝ}, t ∈ Icc 0 1 → κ * t ∈ Icc 0 1 := fun ht ↦
    ⟨mul_nonneg hκ.1 ht.1, (mul_le_mul_of_nonneg_right hκ.2 ht.1).trans (by linarith [ht.2])⟩
  refine ⟨?_, fun z hz t ht ↦ ?_⟩
  · have hφ : Continuous (fun p : ℝ × ℝ ↦ (p.1, κ * p.2)) :=
      continuous_fst.prodMk (continuous_const.mul continuous_snd)
    exact hc.continuousOn.comp hφ.continuousOn (fun _ hp ↦ ⟨hp.1, hmκ hp.2⟩)
  · dsimp only
    rw [hc.eq_exp hz (hmκ ht)]
    have hsub := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := t)
      (f := fun u ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ u)) κ
    simp only [smul_eq_mul, mul_zero] at hsub
    rw [← hsub]
    congr 1
    ring

/-- **Unconditional `ξ`-antitonicity**: for $0 \le \xi_1 \le \xi_2$, nonnegative water profile `w`,
and nonnegative irradiance `I`, increasing the kinetic factor `ξ` decreases the concentration
everywhere on $[0, 1]^2$ (with no upper bound on `I` and no sign restriction on `ε_ν` or `ε_g`). -/
theorem IsVIESolution.anti_xi {ξ₁ ξ₂ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ}
    (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1))
    (hw_nn : ∀ z ∈ Icc 0 1, 0 ≤ w z) (hI_nn : ∀ l ∈ Icc 0 1, 0 ≤ I l)
    (hc₁ : IsVIESolution ξ₁ μ w I ε_ν ε_g c₁)
    (hc₂ : IsVIESolution ξ₂ μ w I ε_ν ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c₂ z t ≤ c₁ z t := by
  have hξ₂_nn : 0 ≤ ξ₂ := hξ₁.trans hξ
  rcases eq_or_lt_of_le hξ₂_nn with hξ₂_zero | hξ₂_pos
  · have hξ₁_zero : ξ₁ = 0 := le_antisymm (hξ.trans hξ₂_zero.symm.le) hξ₁
    subst hξ₁_zero
    rw [← hξ₂_zero] at hc₂
    exact (hc₂.eq_on_Icc hw hI hε_ν hε_g hc₁ hz ht).le
  · set κ := ξ₁ / ξ₂
    have hκ : κ ∈ Icc 0 1 := ⟨div_nonneg hξ₁ hξ₂_pos.le, (div_le_one hξ₂_pos).mpr hξ⟩
    have hκξ : κ * ξ₂ = ξ₁ := div_mul_cancel₀ ξ₁ hξ₂_pos.ne'
    have hscaled : IsVIESolution ξ₁ μ w I ε_ν ε_g (fun ζ τ ↦ c₂ ζ (κ * τ)) :=
      hκξ ▸ hc₂.time_scale hκ
    have heq : c₁ z t = c₂ z (κ * t) :=
      hc₁.eq_on_Icc hw hI hε_ν hε_g hscaled hz ht
    rw [heq]
    have hκt_mem : κ * t ∈ Icc 0 1 :=
      ⟨mul_nonneg hκ.1 ht.1, (mul_le_mul_of_nonneg_right hκ.2 ht.1).trans (by linarith [ht.2])⟩
    have hκt_le : κ * t ≤ t := mul_le_of_le_one_left ht.1 hκ.2
    exact hc₂.anti_time hI hε_ν hε_g hI_nn hz hκt_mem ht (mul_nonneg hξ₂_pos.le (hw_nn z hz)) hκt_le

/-- Optical antitonicity of `wavelengthRate`: in the non-photoinhibiting regime
$I(\lambda) \in [0, 1]$, greater nonnegative Beer–Lambert optical depth decreases
`wavelengthRate`. -/
theorem wavelengthRate_anti_optical {μ₁ μ₂ z m₁ m₂ : ℝ} {I ε_ν₁ ε_ν₂ ε_g₁ ε_g₂ : ℝ → ℝ}
    (hI_cont : ContinuousOn I (Icc 0 1))
    (hν₁_cont : ContinuousOn ε_ν₁ (Icc 0 1)) (hν₂_cont : ContinuousOn ε_ν₂ (Icc 0 1))
    (hg₁_cont : ContinuousOn ε_g₁ (Icc 0 1)) (hg₂_cont : ContinuousOn ε_g₂ (Icc 0 1))
    (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hopt_nn : ∀ l ∈ Icc 0 1, 0 ≤ μ₁ * (ε_ν₁ l * m₁ + z * ε_g₁ l))
    (hopt_le : ∀ l ∈ Icc 0 1,
      μ₁ * (ε_ν₁ l * m₁ + z * ε_g₁ l) ≤ μ₂ * (ε_ν₂ l * m₂ + z * ε_g₂ l)) :
    wavelengthRate μ₂ I ε_ν₂ ε_g₂ z m₂ ≤ wavelengthRate μ₁ I ε_ν₁ ε_g₁ z m₁ := by
  have hint : ∀ (μ : ℝ) (ε_ν ε_g : ℝ → ℝ) (m : ℝ),
      ContinuousOn ε_ν (Icc 0 1) → ContinuousOn ε_g (Icc 0 1) →
      IntervalIntegrable (fun l ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g l z m)) volume 0 1 := by
    intro μ ε_ν ε_g m hν hg
    refine (continuous_eilersPeeters.comp_continuousOn ?_).intervalIntegrable_of_Icc zero_le_one
    simp_rw [adimIntensity_def]
    exact hI_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((hν.mul continuousOn_const).add (continuousOn_const.mul hg))))
  rw [wavelengthRate_def, wavelengthRate_def]
  refine intervalIntegral.integral_mono_on zero_le_one
    (hint μ₂ ε_ν₂ ε_g₂ m₂ hν₂_cont hg₂_cont) (hint μ₁ ε_ν₁ ε_g₁ m₁ hν₁_cont hg₁_cont)
    fun l hl ↦ ?_
  have hI_l := hI_mem l hl
  have hexp_le : Real.exp (-μ₂ * (ε_ν₂ l * m₂ + z * ε_g₂ l)) ≤
      Real.exp (-μ₁ * (ε_ν₁ l * m₁ + z * ε_g₁ l)) := by
    rw [Real.exp_le_exp]; linarith [hopt_le l hl]
  have hexp₁_le_one : Real.exp (-μ₁ * (ε_ν₁ l * m₁ + z * ε_g₁ l)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [hopt_nn l hl]
  have hadim₂_nn : 0 ≤ adimIntensity μ₂ I ε_ν₂ ε_g₂ l z m₂ := adimIntensity_nonneg hI_l.1
  have hadim_le : adimIntensity μ₂ I ε_ν₂ ε_g₂ l z m₂ ≤ adimIntensity μ₁ I ε_ν₁ ε_g₁ l z m₁ := by
    rw [adimIntensity_def, adimIntensity_def]
    exact mul_le_mul_of_nonneg_left hexp_le hI_l.1
  have hadim₁_le_one : adimIntensity μ₁ I ε_ν₁ ε_g₁ l z m₁ ≤ 1 := by
    rw [adimIntensity_def]
    exact (mul_le_mul_of_nonneg_left hexp₁_le_one hI_l.1).trans (by linarith [hI_l.2])
  exact monotoneOn_eilersPeeters_Icc ⟨hadim₂_nn, hadim_le.trans hadim₁_le_one⟩
    ⟨hadim₂_nn.trans hadim_le, hadim₁_le_one⟩ hadim_le

private lemma picardStep_comparison {ξ₁ ξ₂ μ₁ μ₂ : ℝ} {w₁ w₂ I ε_ν₁ ε_ν₂ ε_g₁ ε_g₂ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hI_cont : ContinuousOn I (Icc 0 1))
    (hν₁_cont : ContinuousOn ε_ν₁ (Icc 0 1)) (hν₂_cont : ContinuousOn ε_ν₂ (Icc 0 1))
    (hg₁_cont : ContinuousOn ε_g₁ (Icc 0 1)) (hg₂_cont : ContinuousOn ε_g₂ (Icc 0 1))
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 1 ×ˢ Icc 0 1))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 1 ×ˢ Icc 0 1))
    (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hξw_nn : ∀ z ∈ Icc 0 1, 0 ≤ ξ₁ * w₁ z)
    (hξw_le : ∀ z ∈ Icc 0 1, ξ₁ * w₁ z ≤ ξ₂ * w₂ z)
    (hμ₂_nn : 0 ≤ μ₂) (hμ_le : μ₂ ≤ μ₁)
    (hν₂_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_ν₂ l) (hν_le : ∀ l ∈ Icc 0 1, ε_ν₂ l ≤ ε_ν₁ l)
    (hg₂_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g₂ l) (hg_le : ∀ l ∈ Icc 0 1, ε_g₂ l ≤ ε_g₁ l)
    (hu₂_nn : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, 0 ≤ u₂ z t)
    (hu_le : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, u₂ z t ≤ u₁ z t)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    picardStep ξ₂ μ₂ w₂ I ε_ν₂ ε_g₂ u₂ z t ≤ picardStep ξ₁ μ₁ w₁ I ε_ν₁ ε_g₁ u₁ z t := by
  let g₁ : ℝ → ℝ := fun τ ↦ wavelengthRate μ₁ I ε_ν₁ ε_g₁ z (∫ ζ in (0 : ℝ)..z, u₁ ζ τ)
  let g₂ : ℝ → ℝ := fun τ ↦ wavelengthRate μ₂ I ε_ν₂ ε_g₂ z (∫ ζ in (0 : ℝ)..z, u₂ ζ τ)
  have hg₁_int : IntervalIntegrable g₁ volume 0 t := by
    have h1 := continuousOn_rate_comp_mass μ₁ zero_le_one hI_cont hν₁_cont hg₁_cont hu₁_cont
    exact ((h1.comp (continuousOn_const.prodMk continuousOn_id) (fun τ hτ ↦ ⟨hz, hτ⟩)).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hg₂_int : IntervalIntegrable g₂ volume 0 t := by
    have h2 := continuousOn_rate_comp_mass μ₂ zero_le_one hI_cont hν₂_cont hg₂_cont hu₂_cont
    exact ((h2.comp (continuousOn_const.prodMk continuousOn_id) (fun τ hτ ↦ ⟨hz, hτ⟩)).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hg_le_on : ∀ τ ∈ Icc 0 t, g₁ τ ≤ g₂ τ := fun τ hτ ↦ by
    have hτ_cc : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hu₁_int : IntervalIntegrable (fun ζ ↦ u₁ ζ τ) volume 0 z :=
      (hu₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun ζ (hζ : ζ ∈ Icc 0 z) ↦ ⟨⟨hζ.1, hζ.2.trans hz.2⟩, hτ_cc⟩)).intervalIntegrable_of_Icc
        hz.1
    have hu₂_int : IntervalIntegrable (fun ζ ↦ u₂ ζ τ) volume 0 z :=
      (hu₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun ζ (hζ : ζ ∈ Icc 0 z) ↦ ⟨⟨hζ.1, hζ.2.trans hz.2⟩, hτ_cc⟩)).intervalIntegrable_of_Icc
        hz.1
    have hm₂_nn : 0 ≤ ∫ ζ in (0 : ℝ)..z, u₂ ζ τ :=
      intervalIntegral.integral_nonneg hz.1 fun ζ hζ ↦ hu₂_nn ζ ⟨hζ.1, hζ.2.trans hz.2⟩ τ hτ_cc
    have hm_le : (∫ ζ in (0 : ℝ)..z, u₂ ζ τ) ≤ ∫ ζ in (0 : ℝ)..z, u₁ ζ τ :=
      intervalIntegral.integral_mono_on hz.1 hu₂_int hu₁_int fun ζ hζ ↦
        hu_le ζ ⟨hζ.1, hζ.2.trans hz.2⟩ τ hτ_cc
    refine wavelengthRate_anti_optical hI_cont hν₂_cont hν₁_cont hg₂_cont hg₁_cont hI_mem
      (fun l hl ↦ mul_nonneg hμ₂_nn (add_nonneg (mul_nonneg (hν₂_nn l hl) hm₂_nn)
        (mul_nonneg hz.1 (hg₂_nn l hl))))
      (fun l hl ↦ mul_le_mul hμ_le (add_le_add
        (mul_le_mul (hν_le l hl) hm_le hm₂_nn ((hν₂_nn l hl).trans (hν_le l hl)))
        (mul_le_mul_of_nonneg_left (hg_le l hl) hz.1))
        (add_nonneg (mul_nonneg (hν₂_nn l hl) hm₂_nn) (mul_nonneg hz.1 (hg₂_nn l hl)))
        (hμ₂_nn.trans hμ_le))
  have hint₁_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, g₁ τ :=
    intervalIntegral.integral_nonneg ht.1 fun τ _ ↦
      wavelengthRate_nonneg (fun l hl ↦ (hI_mem l hl).1) _ _
  have hint_le : (∫ τ in (0 : ℝ)..t, g₁ τ) ≤ ∫ τ in (0 : ℝ)..t, g₂ τ :=
    intervalIntegral.integral_mono_on ht.1 hg₁_int hg₂_int hg_le_on
  rw [picardStep_def, picardStep_def, Real.exp_le_exp]
  change -ξ₂ * w₂ z * ∫ τ in (0 : ℝ)..t, g₂ τ ≤ -ξ₁ * w₁ z * ∫ τ in (0 : ℝ)..t, g₁ τ
  have hprod : (ξ₁ * w₁ z) * ∫ τ in (0 : ℝ)..t, g₁ τ ≤ (ξ₂ * w₂ z) * ∫ τ in (0 : ℝ)..t, g₂ τ :=
    mul_le_mul (hξw_le z hz) hint_le hint₁_nn ((hξw_nn z hz).trans (hξw_le z hz))
  linarith

/-- **Quasimonotone parameter comparison for `IsVIESolution`**: in the non-photoinhibiting regime
$I(\lambda) \in [0, 1]$ with nonnegative absorptivity profiles, higher kinetic/water factor
$\xi w(z)$ or lower optical attenuation $(\mu, \varepsilon_\nu, \varepsilon_g)$ yields smaller
concentration everywhere on $[0, 1]^2$. -/
theorem IsVIESolution.comparison {ξ₁ ξ₂ μ₁ μ₂ : ℝ} {w₁ w₂ I ε_ν₁ ε_ν₂ ε_g₁ ε_g₂ : ℝ → ℝ}
    {c₁ c₂ : ℝ → ℝ → ℝ}
    (hw₁ : ContinuousOn w₁ (Icc 0 1)) (hw₂ : ContinuousOn w₂ (Icc 0 1))
    (hI : ContinuousOn I (Icc 0 1))
    (hν₁ : ContinuousOn ε_ν₁ (Icc 0 1)) (hν₂ : ContinuousOn ε_ν₂ (Icc 0 1))
    (hg₁ : ContinuousOn ε_g₁ (Icc 0 1)) (hg₂ : ContinuousOn ε_g₂ (Icc 0 1))
    (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hξw_nn : ∀ z ∈ Icc 0 1, 0 ≤ ξ₁ * w₁ z)
    (hξw_le : ∀ z ∈ Icc 0 1, ξ₁ * w₁ z ≤ ξ₂ * w₂ z)
    (hμ₂_nn : 0 ≤ μ₂) (hμ_le : μ₂ ≤ μ₁)
    (hν₂_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_ν₂ l) (hν_le : ∀ l ∈ Icc 0 1, ε_ν₂ l ≤ ε_ν₁ l)
    (hg₂_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g₂ l) (hg_le : ∀ l ∈ Icc 0 1, ε_g₂ l ≤ ε_g₁ l)
    (hc₁ : IsVIESolution ξ₁ μ₁ w₁ I ε_ν₁ ε_g₁ c₁)
    (hc₂ : IsVIESolution ξ₂ μ₂ w₂ I ε_ν₂ ε_g₂ c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c₂ z t ≤ c₁ z t := by
  rw [hc₂.eq_continuousSol hw₂ hI hν₂ hg₂ hz ht, hc₁.eq_continuousSol hw₁ hI hν₁ hg₁ hz ht]
  have hind : ∀ k : ℕ, ∀ ζ ∈ Icc 0 1, ∀ τ ∈ Icc 0 1,
      picardIter ξ₂ μ₂ w₂ I ε_ν₂ ε_g₂ k ζ τ ≤ picardIter ξ₁ μ₁ w₁ I ε_ν₁ ε_g₁ k ζ τ := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact le_rfl
    | succ k ih =>
      intro ζ hζ τ hτ
      exact picardStep_comparison hI hν₁ hν₂ hg₁ hg₂
        (continuousOn_picardIter hw₁ hI hν₁ hg₁ k) (continuousOn_picardIter hw₂ hI hν₂ hg₂ k)
        hI_mem hξw_nn hξw_le hμ₂_nn hμ_le hν₂_nn hν_le hg₂_nn hg_le
        (fun u _ s _ ↦ (picardIter_pos ξ₂ μ₂ w₂ I ε_ν₂ ε_g₂ k u s).le) ih hζ hτ
  exact le_of_tendsto_of_tendsto (tendsto_picardIter hw₂ hI hν₂ hg₂ hz ht)
    (tendsto_picardIter hw₁ hI hν₁ hg₁ hz ht)
    (Filter.Eventually.of_forall fun k ↦ hind k z hz t ht)

/-- **Water-profile antitonicity**: for $0 \le \xi$, $0 \le \mu$, $I \in [0, 1]$,
$0 \le \varepsilon_\nu$, $0 \le \varepsilon_g$, and $0 \le w_1 \le w_2$ on $[0, 1]$, higher water
content produces lower concentration ($c_2 \le c_1$). -/
theorem IsVIESolution.anti_water {ξ μ : ℝ} {w₁ w₂ I ε_ν ε_g : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hμ : 0 ≤ μ)
    (hw₁ : ContinuousOn w₁ (Icc 0 1)) (hw₂ : ContinuousOn w₂ (Icc 0 1))
    (hI : ContinuousOn I (Icc 0 1)) (hν : ContinuousOn ε_ν (Icc 0 1))
    (hg : ContinuousOn ε_g (Icc 0 1))
    (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1)
    (hw₁_nn : ∀ z ∈ Icc 0 1, 0 ≤ w₁ z) (hw_le : ∀ z ∈ Icc 0 1, w₁ z ≤ w₂ z)
    (hν_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_ν l) (hg_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g l)
    (hc₁ : IsVIESolution ξ μ w₁ I ε_ν ε_g c₁) (hc₂ : IsVIESolution ξ μ w₂ I ε_ν ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c₂ z t ≤ c₁ z t :=
  hc₁.comparison hw₁ hw₂ hI hν hν hg hg hI_mem
    (fun ζ hζ ↦ mul_nonneg hξ (hw₁_nn ζ hζ))
    (fun ζ hζ ↦ mul_le_mul_of_nonneg_left (hw_le ζ hζ) hξ)
    hμ le_rfl hν_nn (fun _ _ ↦ le_rfl) hg_nn (fun _ _ ↦ le_rfl) hc₂ hz ht

/-- **Optical attenuation (`μ`) monotonicity**: for $0 \le \xi$, $0 \le w$, $I \in [0, 1]$,
$0 \le \varepsilon_\nu$, $0 \le \varepsilon_g$, and $0 \le \mu_1 \le \mu_2$, stronger optical
attenuation preserves higher concentration ($c_1 \le c_2$). -/
theorem IsVIESolution.mono_mu {ξ μ₁ μ₂ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c₁ c₂ : ℝ → ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hν : ContinuousOn ε_ν (Icc 0 1)) (hg : ContinuousOn ε_g (Icc 0 1))
    (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1) (hw_nn : ∀ z ∈ Icc 0 1, 0 ≤ w z)
    (hν_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_ν l) (hg_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g l)
    (hc₁ : IsVIESolution ξ μ₁ w I ε_ν ε_g c₁) (hc₂ : IsVIESolution ξ μ₂ w I ε_ν ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c₁ z t ≤ c₂ z t :=
  hc₂.comparison hw hw hI hν hν hg hg hI_mem
    (fun ζ hζ ↦ mul_nonneg hξ (hw_nn ζ hζ)) (fun _ _ ↦ le_rfl)
    hμ₁ hμ hν_nn (fun _ _ ↦ le_rfl) hg_nn (fun _ _ ↦ le_rfl) hc₁ hz ht

/-- **Weighted absorptivity (`ε_ν`) monotonicity**: for $0 \le \xi$, $0 \le \mu$, $0 \le w$,
$I \in [0, 1]$, $0 \le \varepsilon_g$, and $0 \le \varepsilon_{\nu, 1} \le \varepsilon_{\nu, 2}$ on
$[0, 1]$, higher `ε_ν` preserves higher concentration ($c_1 \le c_2$). -/
theorem IsVIESolution.mono_absorpDiff {ξ μ : ℝ} {w I ε_ν₁ ε_ν₂ ε_g : ℝ → ℝ}
    {c₁ c₂ : ℝ → ℝ → ℝ} (hξ : 0 ≤ ξ) (hμ : 0 ≤ μ)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hν₁ : ContinuousOn ε_ν₁ (Icc 0 1)) (hν₂ : ContinuousOn ε_ν₂ (Icc 0 1))
    (hg : ContinuousOn ε_g (Icc 0 1))
    (hI_mem : ∀ l ∈ Icc 0 1, I l ∈ Icc 0 1) (hw_nn : ∀ z ∈ Icc 0 1, 0 ≤ w z)
    (hν₁_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_ν₁ l) (hν_le : ∀ l ∈ Icc 0 1, ε_ν₁ l ≤ ε_ν₂ l)
    (hg_nn : ∀ l ∈ Icc 0 1, 0 ≤ ε_g l)
    (hc₁ : IsVIESolution ξ μ w I ε_ν₁ ε_g c₁) (hc₂ : IsVIESolution ξ μ w I ε_ν₂ ε_g c₂)
    {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    c₁ z t ≤ c₂ z t :=
  hc₂.comparison hw hw hI hν₂ hν₁ hg hg hI_mem
    (fun ζ hζ ↦ mul_nonneg hξ (hw_nn ζ hζ)) (fun _ _ ↦ le_rfl)
    hμ le_rfl hν₁_nn hν_le hg_nn (fun _ _ ↦ le_rfl) hc₁ hz ht

end

end Papers.arxiv_2411_06997
