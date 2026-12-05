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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Forward Light-Cone Support Preservation and Finite Speed of Propagation

This module formalizes forward light-cone support preservation for the free wave solution `u^0`
and the Duhamel operators `L`, `L'`, `\overline{L'}`, together with finite speed of propagation
(`\label{support_sol}`, Section 2 of `arXiv:2409.06378`) for classical `C^2` solutions of
`u_{tt} - u_{xx} = |u_t|^p |u_x|^q` on `ℝ × (0, T)` (`p, q > 1`) via John's backward light-cone
energy estimate.

## Main declarations

* `Papers.arxiv_2409_06378.HasConeSupport`, `hasConeSupport_def`, `hasConeSupport_iff`:
  forward light-cone support predicate `∀ x t, 0 ≤ t → t + R < |x| → U (x, t) = 0`.
* `Papers.arxiv_2409_06378.hasConeSupport_partialFst`: spatial derivatives preserve cone support.
* `Papers.arxiv_2409_06378.hasConeSupport_uZero`, `hasConeSupport_uZeroT`,
  `hasConeSupport_uZeroX`, `hasConeSupport_uZeroTX`, `hasConeSupport_uZeroTT`,
  `hasConeSupport_uZeroXX`: cone support preservation for `u^0` and its derivatives.
* `Papers.arxiv_2409_06378.hasConeSupport_duhamelOp`, `hasConeSupport_duhamelDerivOp`,
  `hasConeSupport_duhamelConjDerivOp`: cone support preservation for `L`, `L'`, `\overline{L'}`.
* `eq_zero_of_isClassicalWaveSol_of_lt_abs`: finite speed of propagation for classical `C^2`
  solutions.

## Source correspondence

* `main.tex` (Section 2).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_06378

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### Forward light-cone support predicate -/

/-- A planar function `U : ℝ × ℝ → ℝ` has forward light-cone support of radius `R` if `U (x, t) = 0`
whenever `0 ≤ t` and `t + R < |x|`. -/
def HasConeSupport (R : ℝ) (U : ℝ × ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 ≤ t → t + R < |x| → U (x, t) = 0

/-- Definitional unfolding of `HasConeSupport`. -/
theorem hasConeSupport_def (R : ℝ) (U : ℝ × ℝ → ℝ) :
    HasConeSupport R U = ∀ x t : ℝ, 0 ≤ t → t + R < |x| → U (x, t) = 0 :=
  rfl

/-- Characterization of `HasConeSupport`. -/
@[simp, grind =]
theorem hasConeSupport_iff {R : ℝ} {U : ℝ × ℝ → ℝ} :
    HasConeSupport R U ↔ ∀ x t : ℝ, 0 ≤ t → t + R < |x| → U (x, t) = 0 :=
  Iff.rfl

/-- Spatial differentiation preserves forward light-cone support because `{x | t + R < |x|}` is
open in `ℝ`. -/
theorem hasConeSupport_partialFst {R : ℝ} {U : ℝ × ℝ → ℝ} (hU : HasConeSupport R U) :
    HasConeSupport R (partialFst U) := by
  intro x t ht hx
  have hev : (fun y ↦ U (y, t)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact hU y t ht hy
  rw [partialFst_def, hev.deriv_eq, deriv_const]

/-! ### Cone support preservation for the free wave solution `u^0` -/

private lemma deriv_eq_zero_of_lt_abs {R : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, R < |x| → f x = 0) {x : ℝ} (hx : R < |x|) :
    deriv f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact hf y hy
  rw [hev.deriv_eq, deriv_const]

private lemma lt_abs_pm_of_lt_abs {R x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|) :
    R < |x + t| ∧ R < |x - t| := by
  have h1 : |x| ≤ |x + t| + t := by simpa [abs_of_nonneg ht] using abs_sub (x + t) t
  have h2 : |x| ≤ |x - t| + t := by simpa [abs_of_nonneg ht] using abs_add_le (x - t) t
  exact ⟨by linarith, by linarith⟩

private lemma lt_abs_mem_uIcc_of_lt_abs {R x t y : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hy : y ∈ Set.uIcc (x - t) (x + t)) :
    R < |y| := by
  rw [Set.uIcc_of_le (by linarith)] at hy
  have hdist : |y - x| ≤ t := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have htri : |x| ≤ |y| + |y - x| := by simpa using abs_sub y (y - x)
  linarith

/-- Forward light-cone support preservation for the free wave solution `u^0`. -/
theorem hasConeSupport_uZero {R : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, R < |x| → f x = 0) (hg : ∀ x : ℝ, R < |x| → g x = 0) :
    HasConeSupport R (uZero f g) := by
  intro x t ht hx
  obtain ⟨hp, hm⟩ := lt_abs_pm_of_lt_abs ht hx
  rw [uZero_apply, hf (x + t) hp, hf (x - t) hm,
    intervalIntegral.integral_congr fun y hy ↦ hg y (lt_abs_mem_uIcc_of_lt_abs ht hx hy),
    intervalIntegral.integral_zero]; ring

/-- Forward light-cone support preservation for `u_t^0`. -/
theorem hasConeSupport_uZeroT {R : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, R < |x| → f x = 0) (hg : ∀ x : ℝ, R < |x| → g x = 0) :
    HasConeSupport R (uZeroT f g) := by
  intro x t ht hx; obtain ⟨hp, hm⟩ := lt_abs_pm_of_lt_abs ht hx
  rw [uZeroT_def, deriv_eq_zero_of_lt_abs hf hp, deriv_eq_zero_of_lt_abs hf hm,
    hg (x + t) hp, hg (x - t) hm]; ring

/-- Forward light-cone support preservation for `u_x^0`. -/
theorem hasConeSupport_uZeroX {R : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, R < |x| → f x = 0) (hg : ∀ x : ℝ, R < |x| → g x = 0) :
    HasConeSupport R (uZeroX f g) := by
  intro x t ht hx; obtain ⟨hp, hm⟩ := lt_abs_pm_of_lt_abs ht hx
  rw [uZeroX_def, deriv_eq_zero_of_lt_abs hf hp, deriv_eq_zero_of_lt_abs hf hm,
    hg (x + t) hp, hg (x - t) hm]; ring

/-- Forward light-cone support preservation for `u_{tx}^0`. -/
theorem hasConeSupport_uZeroTX {R : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, R < |x| → f x = 0) (hg : ∀ x : ℝ, R < |x| → g x = 0) :
    HasConeSupport R (uZeroTX f g) := by
  intro x t ht hx; obtain ⟨hp, hm⟩ := lt_abs_pm_of_lt_abs ht hx
  have hf' : ∀ y : ℝ, R < |y| → deriv f y = 0 := fun _ hy ↦ deriv_eq_zero_of_lt_abs hf hy
  rw [uZeroTX_def, deriv_eq_zero_of_lt_abs hf' hp, deriv_eq_zero_of_lt_abs hf' hm,
    deriv_eq_zero_of_lt_abs hg hp, deriv_eq_zero_of_lt_abs hg hm]; ring

/-- Forward light-cone support preservation for `u_{tt}^0`. -/
theorem hasConeSupport_uZeroTT {R : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, R < |x| → f x = 0) (hg : ∀ x : ℝ, R < |x| → g x = 0) :
    HasConeSupport R (uZeroTT f g) := by
  intro x t ht hx; obtain ⟨hp, hm⟩ := lt_abs_pm_of_lt_abs ht hx
  have hf' : ∀ y : ℝ, R < |y| → deriv f y = 0 := fun _ hy ↦ deriv_eq_zero_of_lt_abs hf hy
  rw [uZeroTT_def, deriv_eq_zero_of_lt_abs hf' hp, deriv_eq_zero_of_lt_abs hf' hm,
    deriv_eq_zero_of_lt_abs hg hp, deriv_eq_zero_of_lt_abs hg hm]; ring

/-- Forward light-cone support preservation for `u_{xx}^0`. -/
theorem hasConeSupport_uZeroXX {R : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, R < |x| → f x = 0) (hg : ∀ x : ℝ, R < |x| → g x = 0) :
    HasConeSupport R (uZeroXX f g) := by
  intro x t ht hx; rw [uZeroXX_eq_uZeroTT]; exact hasConeSupport_uZeroTT hf hg x t ht hx

/-! ### Cone support preservation for Duhamel operators `L`, `L'`, and `\overline{L'}` -/

private lemma cone_mem_of_mem_uIcc {R x t s y : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hs : s ∈ Set.uIcc (0 : ℝ) t) (hy : y ∈ Set.uIcc (x - t + s) (x + t - s)) :
    0 ≤ s ∧ s + R < |y| := by
  rw [Set.uIcc_of_le ht] at hs; rw [Set.uIcc_of_le (by linarith [hs.2])] at hy
  have hdist : |y - x| ≤ t - s := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have htri : |x| ≤ |y| + |y - x| := by simpa using abs_sub y (y - x)
  exact ⟨hs.1, by linarith⟩

/-- Forward light-cone support preservation for the Duhamel operator `L`. -/
theorem hasConeSupport_duhamelOp {R : ℝ} {U : ℝ × ℝ → ℝ} (hU : HasConeSupport R U) :
    HasConeSupport R (duhamelOp U) := by
  intro x t ht hx
  rw [duhamelOp_def, intervalIntegral.integral_congr fun s hs ↦ ?_,
    intervalIntegral.integral_zero, mul_zero]
  rw [intervalIntegral.integral_congr fun y hy ↦
    hU y s (cone_mem_of_mem_uIcc ht hx hs hy).1 (cone_mem_of_mem_uIcc ht hx hs hy).2,
    intervalIntegral.integral_zero]

/-- Forward light-cone support preservation for the time-derivative Duhamel operator `L'`. -/
theorem hasConeSupport_duhamelDerivOp {R : ℝ} {U : ℝ × ℝ → ℝ} (hU : HasConeSupport R U) :
    HasConeSupport R (duhamelDerivOp U) := by
  intro x t ht hx
  rw [duhamelDerivOp_def, intervalIntegral.integral_congr fun s hs ↦ ?_,
    intervalIntegral.integral_zero, mul_zero]
  have hp := cone_mem_of_mem_uIcc ht hx hs Set.right_mem_uIcc
  have hm := cone_mem_of_mem_uIcc ht hx hs Set.left_mem_uIcc
  rw [hU (x + t - s) s hp.1 hp.2, hU (x - t + s) s hm.1 hm.2, add_zero]

/-- Forward light-cone support preservation for the space-derivative Duhamel operator
`\overline{L'}`. -/
theorem hasConeSupport_duhamelConjDerivOp {R : ℝ} {U : ℝ × ℝ → ℝ} (hU : HasConeSupport R U) :
    HasConeSupport R (duhamelConjDerivOp U) := by
  intro x t ht hx
  rw [duhamelConjDerivOp_def, intervalIntegral.integral_congr fun s hs ↦ ?_,
    intervalIntegral.integral_zero, mul_zero]
  have hp := cone_mem_of_mem_uIcc ht hx hs Set.right_mem_uIcc
  have hm := cone_mem_of_mem_uIcc ht hx hs Set.left_mem_uIcc
  rw [hU (x + t - s) s hp.1 hp.2, hU (x - t + s) s hm.1 hm.2, sub_self]

/-! ### Backward light-cone energy estimate and finite speed of propagation -/

private lemma within_partials_eq_zero_at_zero {p q ε T R : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf_supp : ∀ x : ℝ, R < |x| → f x = 0) (hg_supp : ∀ x : ℝ, R < |x| → g x = 0)
    {u : ℝ × ℝ → ℝ} (hu : IsClassicalWaveSol p q ε T f g u) {y : ℝ} (hy : R < |y|) :
    fderivWithin ℝ u (Set.univ ×ˢ Set.Icc 0 T) (y, 0) (0, 1) = 0 ∧
      fderivWithin ℝ u (Set.univ ×ˢ Set.Icc 0 T) (y, 0) (1, 0) = 0 := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have huf : HasFDerivWithinAt u (fderivWithin ℝ u S (y, 0)) S (y, 0) :=
    ((hu.1 (y, 0) ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩).differentiableWithinAt
      two_ne_zero).hasFDerivWithinAt
  refine ⟨?_, ?_⟩
  · have hvert : HasDerivWithinAt (fun τ ↦ u (y, τ))
        (fderivWithin ℝ u S (y, 0) (0, 1)) (Set.Icc 0 T) 0 := by
      have hcurve : HasDerivWithinAt (fun τ : ℝ ↦ (y, τ)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 T) 0 :=
        (hasDerivWithinAt_const 0 (Set.Icc 0 T) y).prodMk (hasDerivWithinAt_id 0 (Set.Icc 0 T))
      simpa [Function.comp_def] using
        huf.comp_hasDerivWithinAt 0 hcurve (fun _ hτ ↦ ⟨trivial, hτ⟩)
    have hici := hvert.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
    rw [← hici.derivWithin (uniqueDiffWithinAt_Ici 0),
      (hu.2.2 y).2.derivWithin (uniqueDiffWithinAt_Ici 0), hg_supp y hy, mul_zero]
  · have hhoriz : HasDerivAt (fun z ↦ u (z, 0)) (fderivWithin ℝ u S (y, 0) (1, 0)) y := by
      have hcurve : HasDerivWithinAt (fun z : ℝ ↦ (z, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) Set.univ y :=
        (hasDerivWithinAt_id y Set.univ).prodMk (hasDerivWithinAt_const y Set.univ (0 : ℝ))
      have hmaps : Set.MapsTo (fun z : ℝ ↦ (z, (0 : ℝ))) Set.univ S :=
        fun _ _ ↦ ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩
      exact hasDerivWithinAt_univ.mp (huf.comp_hasDerivWithinAt y hcurve hmaps)
    have hev : (fun z ↦ u (z, 0)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      rw [(hu.2.2 z).1, hf_supp z hz, mul_zero]
    rw [← hhoriz.deriv, hev.deriv_eq, deriv_const]

private lemma contDiffOn_partialFst_one {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G Ω) : ContDiffOn ℝ 0 (partialFst G) Ω :=
  (by simpa using hG : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) G Ω).partialFst hΩ

private lemma contDiffOn_partialSnd_one {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G Ω) : ContDiffOn ℝ 0 (partialSnd G) Ω :=
  (by simpa using hG : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) G Ω).partialSnd hΩ

private lemma energy_flux_identity {p q ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalWaveSol p q ε T f g u) {y s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    partialSnd (fun q' ↦ partialSnd u q' ^ 2 + partialFst u q' ^ 2) (y, s) -
      partialFst (fun q' ↦ 2 * partialSnd u q' * partialFst u q') (y, s) =
      2 * partialSnd u (y, s) * (|partialSnd u (y, s)| ^ p * |partialFst u (y, s)| ^ q) := by
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 T
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have huΩ : ContDiffOn ℝ 2 u Ω := hu.1.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)
  have hp_mem : (y, s) ∈ Ω := ⟨trivial, hs⟩
  have hut_y := (huΩ.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hp_mem
  have hut_s := (huΩ.partialSnd hΩ).differentiableAt_snd hΩ le_rfl hp_mem
  have hux_y := (huΩ.partialFst hΩ).differentiableAt_fst hΩ le_rfl hp_mem
  have hux_s := (huΩ.partialFst hΩ).differentiableAt_snd hΩ le_rfl hp_mem
  have h1 : partialSnd (fun q' ↦ partialSnd u q' ^ 2 + partialFst u q' ^ 2) (y, s) =
      2 * partialSnd u (y, s) * partialSnd (partialSnd u) (y, s) +
        2 * partialFst u (y, s) * partialSnd (partialFst u) (y, s) := by
    rw [partialSnd_add (hut_s.pow 2) (hux_s.pow 2), partialSnd_pow 2 hut_s,
      partialSnd_pow 2 hux_s]; norm_num
  have h2 : partialFst (fun q' ↦ 2 * partialSnd u q' * partialFst u q') (y, s) =
      (2 * partialFst (partialSnd u) (y, s)) * partialFst u (y, s) +
        (2 * partialSnd u (y, s)) * partialFst (partialFst u) (y, s) := by
    rw [partialFst_mul (hut_y.const_mul 2) hux_y,
      partialFst_def (fun q' ↦ 2 * partialSnd u q'), deriv_const_mul 2 hut_y]; rfl
  rw [h1, h2, partialFst_partialSnd_eq_partialSnd_partialFst hΩ huΩ hp_mem, ← hu.2.1 y s hs]; ring

private lemma nonlinear_energy_bound {p q M a b : ℝ} (hp : 1 < p) (hq : 1 < q)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    2 * a * (|a| ^ p * |b| ^ q) ≤ 2 * (M ^ (p - 1) * M ^ q) * (a ^ 2 + b ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hpow_a : |a| * |a| ^ p = |a| ^ (p - 1) * a ^ 2 := by
    rcases eq_or_lt_of_le (abs_nonneg a) with h0 | hpos
    · have ha0 : a = 0 := abs_eq_zero.mp h0.symm
      simp [ha0, Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow hp1.ne']
    · rw [← sq_abs, sq, ← mul_assoc, ← Real.rpow_add_one hpos.ne' (p - 1),
        sub_add_cancel, mul_comm]
  have hprod_le : |a| ^ (p - 1) * |b| ^ q ≤ M ^ (p - 1) * M ^ q :=
    mul_le_mul (Real.rpow_le_rpow (abs_nonneg a) ha hp1.le)
      (Real.rpow_le_rpow (abs_nonneg b) hb hq0.le)
      (Real.rpow_nonneg (abs_nonneg b) q) (Real.rpow_nonneg hM (p - 1))
  have habs_le : 2 * a * (|a| ^ p * |b| ^ q) ≤ 2 * ((|a| * |a| ^ p) * |b| ^ q) := by
    nlinarith [le_abs_self a,
      mul_nonneg (Real.rpow_nonneg (abs_nonneg a) p) (Real.rpow_nonneg (abs_nonneg b) q)]
  rw [hpow_a] at habs_le
  nlinarith [sq_nonneg a, le_add_of_nonneg_right (sq_nonneg b) (a := a ^ 2),
    mul_nonneg (Real.rpow_nonneg (abs_nonneg a) (p - 1)) (Real.rpow_nonneg (abs_nonneg b) q),
    mul_nonneg (Real.rpow_nonneg hM (p - 1)) (Real.rpow_nonneg hM q)]

private lemma eqOn_Ioo_zero_of_ae_restrict_Ioc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hae : f =ᵐ[volume.restrict (Set.Ioc a b)] 0) :
    EqOn f 0 (Set.Ioo a b) := by
  intro y hy; by_contra hne
  have hU_pos : 0 < volume ({z : ℝ | f z ≠ 0} ∩ Set.Ioo a b) :=
    ((isOpen_ne_fun hf continuous_const).inter isOpen_Ioo).measure_pos volume ⟨y, hne, hy⟩
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae
  exact (ne_of_gt (lt_of_lt_of_le hU_pos (measure_mono (t := {z : ℝ | f z ≠ 0} ∩ Set.Ioc a b)
    fun z hz ↦ ⟨hz.1, Set.Ioo_subset_Ioc_self hz.2⟩))) hae

private lemma eqOn_Icc_const_of_eqOn_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (heq : ∀ s ∈ Set.Ioo a b, f s = c) :
    ∀ s ∈ Set.Icc a b, f s = c := by
  have hclos : closure (Set.Ioo a b) ⊆ Set.Icc a b ∩ f ⁻¹' {c} :=
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).closure_subset_iff.mpr
      fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, heq s hs⟩
  rw [closure_Ioo hab.ne] at hclos; exact fun s hs ↦ (hclos hs).2

private lemma coneEnergy_continuousOn_Icc {x t a b : ℝ} (ht0 : 0 < t)
    (ha : 0 ≤ a) (hb : b ≤ t) {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : ContinuousOn K₀ (Set.Icc (x - t) (x + t) ×ˢ Set.Icc a b)) :
    ContinuousOn (fun q' : ℝ × ℝ ↦ ∫ y in x - (t - q'.1)..x + (t - q'.1), K₀ (y, q'.2))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  have hJ := TauCeti.PDE.continuousOn_horizontalIntegral_rect_banach
    (hr₀ := ⟨le_rfl, by linarith⟩) hK₀
  have hbd : ∀ q' ∈ Set.Icc a b ×ˢ Set.Icc a b,
      (x + (t - q'.1), q'.2) ∈ Set.Icc (x - t) (x + t) ×ˢ Set.Icc a b ∧
      (x - (t - q'.1), q'.2) ∈ Set.Icc (x - t) (x + t) ×ˢ Set.Icc a b := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    have hr0 : 0 ≤ r := ha.trans hr.1; have hrt : r ≤ t := hr.2.trans hb
    exact ⟨⟨⟨by linarith, by linarith⟩, hs⟩, ⟨⟨by linarith, by linarith⟩, hs⟩⟩
  have heq : EqOn (fun q' : ℝ × ℝ ↦ ∫ y in x - (t - q'.1)..x + (t - q'.1), K₀ (y, q'.2))
      (fun q' ↦ (∫ y in x - t..x + (t - q'.1), K₀ (y, q'.2)) -
        ∫ y in x - t..x - (t - q'.1), K₀ (y, q'.2)) (Set.Icc a b ×ˢ Set.Icc a b) := by
    rintro ⟨r, s⟩ hq'
    obtain ⟨hp_mem, hm_mem⟩ := hbd (r, s) hq'
    have hHy : ContinuousOn (fun y ↦ K₀ (y, s)) (Set.Icc (x - t) (x + t)) :=
      hK₀.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy, hp_mem.2⟩
    have hconv : Convex ℝ (Set.Icc (x - t) (x + t)) := convex_Icc (x - t) (x + t)
    have hx_rect : x - t ∈ Set.Icc (x - t) (x + t) := ⟨le_rfl, by linarith⟩
    exact (intervalIntegral.integral_interval_sub_left
      ((hHy.mono (hconv.ordConnected.uIcc_subset hx_rect hp_mem.1)).intervalIntegrable)
      ((hHy.mono (hconv.ordConnected.uIcc_subset hx_rect hm_mem.1)).intervalIntegrable)).symm
  exact ((hJ.comp (((continuous_const (y := x)).add ((continuous_const (y := t)).sub
      continuous_fst)).prodMk continuous_snd).continuousOn fun q' hq' ↦ (hbd q' hq').1).sub
    (hJ.comp (((continuous_const (y := x)).sub ((continuous_const (y := t)).sub
      continuous_fst)).prodMk continuous_snd).continuousOn fun q' hq' ↦ (hbd q' hq').2)).congr heq

private lemma hasDerivAt_coneEnergy {p q ε T x t s₀ : ℝ} {f g : ℝ → ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    {u : ℝ × ℝ → ℝ} (hu : IsClassicalWaveSol p q ε T f g u) (hs₀ : s₀ ∈ Set.Ioo 0 t) :
    let H : ℝ × ℝ → ℝ := fun q' ↦ partialSnd u q' ^ 2 + partialFst u q' ^ 2
    HasDerivAt (fun s ↦ ∫ y in x - (t - s)..x + (t - s), H (y, s))
      (-(H (x + (t - s₀), s₀) + H (x - (t - s₀), s₀)) +
        ∫ y in x - (t - s₀)..x + (t - s₀), partialSnd H (y, s₀)) s₀ := by
  intro H
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 T
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have huΩ : ContDiffOn ℝ 2 u Ω := hu.1.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)
  have hH_c1 : ContDiffOn ℝ 1 H Ω := ((huΩ.partialSnd hΩ).pow 2).add ((huΩ.partialFst hΩ).pow 2)
  let δ : ℝ := min s₀ (t - s₀)
  have hδ : 0 < δ := lt_min hs₀.1 (sub_pos.mpr hs₀.2)
  let I : Set ℝ := Set.Ioo (s₀ - δ) (s₀ + δ)
  have hI_sub : I ⊆ Set.Ioo 0 t := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left s₀ (t - s₀)], by linarith [hs.2, min_le_right s₀ (t - s₀)]⟩
  let J : Set ℝ := Set.Ioo (x - t - 1) (x + t + 1)
  have hJ_conv : Convex ℝ J := convex_Ioo _ _
  have hH_JI : ContDiffOn ℝ 1 H (J ×ˢ I) :=
    hH_c1.mono fun q' hq' ↦ ⟨trivial, ⟨(hI_sub hq'.2).1, (hI_sub hq'.2).2.trans_le htT⟩⟩
  let Φ : ℝ × ℝ → ℝ := fun q' ↦ ∫ y in x - (t - q'.1)..x + (t - q'.1), H (y, q'.2)
  let P : ℝ × ℝ → ℝ := fun q' ↦ -(H (x + (t - q'.1), q'.2) + H (x - (t - q'.1), q'.2))
  let Q : ℝ × ℝ → ℝ := fun q' ↦ ∫ y in x - (t - q'.1)..x + (t - q'.1), partialSnd H (y, q'.2)
  have hbd_mem : ∀ r ∈ I, x - (t - r) ∈ J ∧ x + (t - r) ∈ J := fun r hr ↦
    ⟨⟨by linarith [(hI_sub hr).1, (hI_sub hr).2], by linarith [(hI_sub hr).1, (hI_sub hr).2]⟩,
     ⟨by linarith [(hI_sub hr).1, (hI_sub hr).2], by linarith [(hI_sub hr).1, (hI_sub hr).2]⟩⟩
  have hx_mem : x ∈ J := ⟨by linarith [ht0], by linarith [ht0]⟩
  have hΦ_fst : ∀ q' ∈ I ×ˢ I, HasDerivAt (fun r ↦ Φ (r, q'.2)) (P q') q'.1 := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    have hHy : ContinuousOn (fun y ↦ H (y, s)) J :=
      hH_JI.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, hs⟩
    have heq : (fun r' ↦ Φ (r', s)) =ᶠ[𝓝 r]
        fun r' ↦ (∫ y in x..x + (t - r'), H (y, s)) - ∫ y in x..x - (t - r'), H (y, s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with r' hr'
      obtain ⟨hm', hp'⟩ := hbd_mem r' hr'
      exact (intervalIntegral.integral_interval_sub_left
        ((hHy.mono (hJ_conv.ordConnected.uIcc_subset hx_mem hp')).intervalIntegrable)
        ((hHy.mono (hJ_conv.ordConnected.uIcc_subset hx_mem hm')).intervalIntegrable)).symm
    obtain ⟨hm, hp⟩ := hbd_mem r hr
    have hd : ∀ z ∈ J, HasDerivAt (fun y ↦ ∫ w in x..y, H (w, s)) (H (z, s)) z := fun z hz ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hHy.mono (hJ_conv.ordConnected.uIcc_subset hx_mem hz)).intervalIntegrable)
        (hHy.stronglyMeasurableAtFilter isOpen_Ioo z hz) (hHy.continuousAt (isOpen_Ioo.mem_nhds hz))
    refine (((hd _ hp).comp r (((hasDerivAt_id r).const_sub t).const_add x)).sub
      ((hd _ hm).comp r (((hasDerivAt_id r).const_sub t).const_sub x))).congr_of_eventuallyEq
      heq |>.congr_deriv ?_
    dsimp [P]; ring
  have hΦ_snd : ∀ q' ∈ I ×ˢ I, HasDerivAt (fun s ↦ Φ (q'.1, s)) (Q q') q'.2 := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    obtain ⟨hm, hp⟩ := hbd_mem r hr
    have hsub : {s} ×ˢ Set.uIcc (x - (t - r)) (x + (t - r)) ⊆ I ×ˢ J := by
      rintro ⟨s', y⟩ ⟨hs', hy⟩
      rw [Set.mem_singleton_iff] at hs'
      exact ⟨hs' ▸ hs, hJ_conv.ordConnected.uIcc_subset hm hp hy⟩
    have hG : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ H (z.2, z.1)) (I ×ˢ J) :=
      hH_JI.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun z hz ↦ ⟨hz.2, hz.1⟩
    refine (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
      (isOpen_Ioo.prod isOpen_Ioo) hG hsub).2.congr_deriv
      (intervalIntegral.integral_congr fun y hy ↦ ?_)
    have hyJI : (y, s) ∈ J ×ˢ I := ⟨hJ_conv.ordConnected.uIcc_subset hm hp hy, hs⟩
    have hGs : HasFDerivAt (fun z : ℝ × ℝ ↦ H (z.2, z.1))
        ((fderiv ℝ H (y, s)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) (s, y) := by
      simpa [Function.comp_def] using
        ((hH_JI.differentiableOn one_ne_zero (y, s) hyJI).differentiableAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hyJI)).hasFDerivAt.comp (s, y)
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, y))).prodMk
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, y))))
    rw [hGs.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ← hH_JI.partialSnd_eq_fderiv (isOpen_Ioo.prod isOpen_Ioo) le_rfl hyJI]
  let I' : Set ℝ := Set.Ioo (s₀ - δ / 2) (s₀ + δ / 2)
  have hI'_sub : I' ⊆ I := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hP_cont : ContinuousOn P (I' ×ˢ I') :=
    ((hH_JI.continuousOn.comp ((continuous_const.add (continuous_const.sub continuous_fst)).prodMk
      continuous_snd).continuousOn
      (by rintro ⟨r, s⟩ ⟨hr, hs⟩; exact ⟨(hbd_mem r (hI'_sub hr)).2, hI'_sub hs⟩)).add
      (hH_JI.continuousOn.comp ((continuous_const.sub (continuous_const.sub continuous_fst)).prodMk
        continuous_snd).continuousOn
        (by rintro ⟨r, s⟩ ⟨hr, hs⟩; exact ⟨(hbd_mem r (hI'_sub hr)).1, hI'_sub hs⟩))).neg
  have hQ_cont : ContinuousOn Q (I' ×ˢ I') :=
    (coneEnergy_continuousOn_Icc ht0 (by linarith [min_le_left s₀ (t - s₀)])
      (by linarith [min_le_right s₀ (t - s₀)])
      ((contDiffOn_partialSnd_one (isOpen_Ioo.prod isOpen_Ioo) hH_JI).continuousOn.mono
        fun q' hq' ↦ ⟨⟨by linarith [hq'.1.1], by linarith [hq'.1.2]⟩,
          ⟨by linarith [hq'.2.1], by linarith [hq'.2.2]⟩⟩)).mono
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hΦ_c1 : ContDiffOn ℝ 1 Φ (I' ×ˢ I') :=
    TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach (isOpen_Ioo.prod isOpen_Ioo)
      (contDiffOn_zero.mpr hP_cont) (contDiffOn_zero.mpr hQ_cont)
      (fun (q' : ℝ × ℝ) hq' ↦ hΦ_fst q' ⟨hI'_sub hq'.1, hI'_sub hq'.2⟩)
      (fun (q' : ℝ × ℝ) hq' ↦ hΦ_snd q' ⟨hI'_sub hq'.1, hI'_sub hq'.2⟩)
  have hs₀I' : s₀ ∈ I' := ⟨by linarith, by linarith⟩
  have hcomp := hasDerivAt_comp_curve (isOpen_Ioo.prod isOpen_Ioo) hΦ_c1
    (x := fun s ↦ s) (y := fun s ↦ s) ⟨hs₀I', hs₀I'⟩ (hasDerivAt_id s₀) (hasDerivAt_id s₀)
  rw [one_smul, one_smul, partialFst_def, partialSnd_def,
    (hΦ_fst (s₀, s₀) ⟨hI'_sub hs₀I', hI'_sub hs₀I'⟩).deriv,
    (hΦ_snd (s₀, s₀) ⟨hI'_sub hs₀I', hI'_sub hs₀I'⟩).deriv] at hcomp
  exact hcomp

private lemma continuous_slice_fst_of_continuousOn {T s : ℝ} (hs : s ∈ Set.Ioo 0 T)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (Set.univ ×ˢ Set.Ioo 0 T)) :
    Continuous (fun y ↦ G (y, s)) :=
  continuousOn_univ.mp (hG.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ _ ↦ ⟨trivial, hs⟩)

private lemma deriv_coneEnergy_le {p q ε T x t M s : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    {u : ℝ × ℝ → ℝ} (hu : IsClassicalWaveSol p q ε T f g u) (hs : s ∈ Set.Ioo 0 t)
    (hbd : ∀ y ∈ Set.Icc (x - (t - s)) (x + (t - s)),
      |partialSnd u (y, s)| ≤ M ∧ |partialFst u (y, s)| ≤ M) :
    let H : ℝ × ℝ → ℝ := fun q' ↦ partialSnd u q' ^ 2 + partialFst u q' ^ 2
    let E_int : ℝ → ℝ := fun s' ↦ ∫ y in x - (t - s')..x + (t - s'), H (y, s')
    HasDerivAt E_int
      (-(H (x + (t - s), s) + H (x - (t - s), s)) +
        ∫ y in x - (t - s)..x + (t - s), partialSnd H (y, s)) s ∧
      deriv E_int s ≤ (2 * (M ^ (p - 1) * M ^ q)) * E_int s := by
  intro H E_int
  have hsΩ : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le htT⟩
  have hd := hasDerivAt_coneEnergy (x := x) ht0 htT hu hs
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 T
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have huΩ : ContDiffOn ℝ 2 u Ω := hu.1.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)
  have hut_c1 : ContDiffOn ℝ 1 (partialSnd u) Ω := huΩ.partialSnd hΩ
  have hux_c1 : ContDiffOn ℝ 1 (partialFst u) Ω := huΩ.partialFst hΩ
  have hH_c1 : ContDiffOn ℝ 1 H Ω := (hut_c1.pow 2).add (hux_c1.pow 2)
  let a : ℝ := x - (t - s)
  let b : ℝ := x + (t - s)
  have hab : a ≤ b := by dsimp [a, b]; linarith [hs.2]
  let Φ_flux : ℝ → ℝ := fun y ↦ 2 * partialSnd u (y, s) * partialFst u (y, s)
  let dΦ_flux : ℝ → ℝ := fun y ↦
    2 * partialFst (partialSnd u) (y, s) * partialFst u (y, s) +
      2 * partialSnd u (y, s) * partialFst (partialFst u) (y, s)
  have hd_ut := fun y : ℝ ↦ hut_c1.differentiableAt_fst hΩ le_rfl (p := (y, s)) ⟨trivial, hsΩ⟩
  have hd_ux := fun y : ℝ ↦ hux_c1.differentiableAt_fst hΩ le_rfl (p := (y, s)) ⟨trivial, hsΩ⟩
  have hflux_eq : ∀ y : ℝ,
      partialFst (fun q' ↦ 2 * partialSnd u q' * partialFst u q') (y, s) = dΦ_flux y := fun y ↦ by
    rw [partialFst_mul ((hd_ut y).const_mul 2) (hd_ux y),
      partialFst_def (fun q' ↦ 2 * partialSnd u q'), deriv_const_mul 2 (hd_ut y)]; rfl
  have hflux_deriv : ∀ y ∈ Set.uIcc a b, HasDerivAt Φ_flux (dΦ_flux y) y := fun y _ ↦ by
    convert ((hd_ut y).hasDerivAt.const_mul 2).mul (hd_ux y).hasDerivAt using 1
    simp [dΦ_flux, partialFst_def]
  have hflux_int : IntervalIntegrable dΦ_flux volume a b :=
    (((continuous_const.mul (continuous_slice_fst_of_continuousOn hsΩ
      (contDiffOn_partialFst_one hΩ hut_c1).continuousOn)).mul
      (continuous_slice_fst_of_continuousOn hsΩ hux_c1.continuousOn)).add
      ((continuous_const.mul (continuous_slice_fst_of_continuousOn hsΩ hut_c1.continuousOn)).mul
        (continuous_slice_fst_of_continuousOn hsΩ
          (contDiffOn_partialFst_one hΩ hux_c1).continuousOn))).intervalIntegrable a b
  let N : ℝ → ℝ := fun y ↦
    2 * partialSnd u (y, s) * (|partialSnd u (y, s)| ^ p * |partialFst u (y, s)| ^ q)
  have hN_eq : ∀ y : ℝ, N y = partialSnd H (y, s) - dΦ_flux y := fun y ↦ by
    have hid := energy_flux_identity hu hsΩ (y := y)
    rw [hflux_eq] at hid; dsimp [N]; linarith
  have hN_int : IntervalIntegrable N volume a b := by
    rw [funext hN_eq]
    exact ((continuous_slice_fst_of_continuousOn hsΩ
      (contDiffOn_partialSnd_one hΩ hH_c1).continuousOn).intervalIntegrable a b).sub hflux_int
  have hsplit : (∫ y in a..b, partialSnd H (y, s)) =
      (Φ_flux b - Φ_flux a) + ∫ y in a..b, N y := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hflux_int,
      ← intervalIntegral.integral_add hflux_int hN_int]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [hN_eq]; ring
  have hN_le : ∫ y in a..b, N y ≤ (2 * (M ^ (p - 1) * M ^ q)) * E_int s := by
    dsimp [E_int]; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hN_int
      (((continuous_slice_fst_of_continuousOn hsΩ hH_c1.continuousOn).intervalIntegrable a
        b).const_mul (2 * (M ^ (p - 1) * M ^ q)))
      fun y hy ↦ nonlinear_energy_bound hp hq (hbd y hy).1 (hbd y hy).2
  change -(H (b, s) + H (a, s)) + ∫ y in a..b, partialSnd H (y, s) ≤
    (2 * (M ^ (p - 1) * M ^ q)) * E_int s
  rw [hsplit]; dsimp [H, Φ_flux]
  nlinarith [sq_nonneg (partialSnd u (b, s) - partialFst u (b, s)),
    sq_nonneg (partialSnd u (a, s) + partialFst u (a, s))]

/-- **Finite speed of propagation**: if `u` is a classical `C^2` solution
of `u_{tt} - u_{xx} = |u_t|^p |u_x|^q` on `ℝ × (0, T)` (`p, q > 1`) whose initial data `f, g` vanish
for `|x| > R`, then `u(x, t) = 0` for all `(x, t) ∈ ℝ × [0, T]` with `|x| > t + R`. -/
theorem eq_zero_of_isClassicalWaveSol_of_lt_abs {p q ε T R : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hT : 0 < T) {f g : ℝ → ℝ}
    (hf_supp : ∀ x : ℝ, R < |x| → f x = 0) (hg_supp : ∀ x : ℝ, R < |x| → g x = 0)
    {u : ℝ × ℝ → ℝ} (hu : IsClassicalWaveSol p q ε T f g u)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : t + R < |x|) :
    u (x, t) = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(hu.2.2 x).1, hf_supp x (by linarith), mul_zero]
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 T
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hΩS : Ω ⊆ S := Set.prod_mono_right Set.Ioo_subset_Icc_self
  have huΩ : ContDiffOn ℝ 2 u Ω := hu.1.mono hΩS
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let v₁ : ℝ × ℝ → ℝ := fun q' ↦ fderivWithin ℝ u S q' (0, 1)
  let w₁ : ℝ × ℝ → ℝ := fun q' ↦ fderivWithin ℝ u S q' (1, 0)
  let H₀ : ℝ × ℝ → ℝ := fun q' ↦ v₁ q' ^ 2 + w₁ q' ^ 2
  let H : ℝ × ℝ → ℝ := fun q' ↦ partialSnd u q' ^ 2 + partialFst u q' ^ 2
  let E : ℝ → ℝ := fun s ↦ ∫ y in x - (t - s)..x + (t - s), H₀ (y, s)
  have hv₁_cont : ContinuousOn v₁ S :=
    ((hu.1.continuousOn_fderivWithin hS_ud (by norm_num)).clm_apply continuousOn_const)
  have hw₁_cont : ContinuousOn w₁ S :=
    ((hu.1.continuousOn_fderivWithin hS_ud (by norm_num)).clm_apply continuousOn_const)
  have hfd : ∀ q' ∈ Ω, fderivWithin ℝ u S q' = fderiv ℝ u q' := fun q' hq' ↦
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩ.mem_nhds hq') hΩS)
  have hv_eq : ∀ q' ∈ Ω, v₁ q' = partialSnd u q' := fun q' hq' ↦ by
    dsimp [v₁]; rw [hfd q' hq', ← huΩ.partialSnd_eq_fderiv hΩ (by norm_num) hq']
  have hw_eq : ∀ q' ∈ Ω, w₁ q' = partialFst u q' := fun q' hq' ↦ by
    dsimp [w₁]; rw [hfd q' hq', ← huΩ.partialFst_eq_fderiv hΩ (by norm_num) hq']
  have hΩ_eq : EqOn H₀ H Ω := fun q' hq' ↦ by dsimp [H₀, H]; rw [hv_eq q' hq', hw_eq q' hq']
  let K : Set (ℝ × ℝ) := Set.Icc (x - t) (x + t) ×ˢ Set.Icc 0 t
  have hKS : K ⊆ S := fun q' hq' ↦ ⟨trivial, ⟨hq'.2.1, hq'.2.2.trans ht.2⟩⟩
  obtain ⟨Mv, hMv⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hv₁_cont.mono hKS)
  obtain ⟨Mw, hMw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hw₁_cont.mono hKS)
  let M : ℝ := max Mv (max Mw 0)
  let C : ℝ := 2 * (M ^ (p - 1) * M ^ q)
  have hE_cont : ContinuousOn E (Set.Icc 0 t) :=
    (coneEnergy_continuousOn_Icc ht0 le_rfl le_rfl
      (((hv₁_cont.pow 2).add (hw₁_cont.pow 2)).mono hKS)).comp
      (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs, hs⟩
  have hE0 : E 0 = 0 := by
    dsimp [E]; rw [sub_zero]
    refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
    obtain ⟨hv0, hw0⟩ := within_partials_eq_zero_at_zero hT hf_supp hg_supp hu
      (lt_abs_mem_uIcc_of_lt_abs ht0.le hx hy)
    dsimp [H₀, v₁, w₁]; rw [hv0, hw0]; ring
  have hE_deriv : ∀ s ∈ Set.Ioo 0 t, DifferentiableAt ℝ E s ∧ deriv E s ≤ C * E s := by
    intro s hs
    have hsΩ : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hev : E =ᶠ[𝓝 s] fun s' ↦ ∫ y in x - (t - s')..x + (t - s'), H (y, s') := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
      exact intervalIntegral.integral_congr fun y _ ↦
        hΩ_eq ⟨trivial, ⟨hs'.1, hs'.2.trans_le ht.2⟩⟩
    have hbd : ∀ y ∈ Set.Icc (x - (t - s)) (x + (t - s)),
        |partialSnd u (y, s)| ≤ M ∧ |partialFst u (y, s)| ≤ M := by
      intro y hy
      have hyK : (y, s) ∈ K :=
        ⟨⟨by linarith [hy.1, hs.1], by linarith [hy.2, hs.1]⟩, ⟨hs.1.le, hs.2.le⟩⟩
      rw [← hv_eq _ ⟨trivial, hsΩ⟩, ← hw_eq _ ⟨trivial, hsΩ⟩, ← Real.norm_eq_abs,
        ← Real.norm_eq_abs]
      exact ⟨(hMv (y, s) hyK).trans (le_max_left _ _),
        (hMw (y, s) hyK).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    obtain ⟨hd_int, hle_int⟩ := deriv_coneEnergy_le hp hq ht0 ht.2 hu hs hbd
    have hEsH_eq : E s = ∫ y in x - (t - s)..x + (t - s), H (y, s) :=
      intervalIntegral.integral_congr fun y _ ↦ hΩ_eq ⟨trivial, hsΩ⟩
    refine ⟨(hd_int.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
    rw [hev.deriv_eq, hEsH_eq]; exact hle_int
  let F : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * E s
  have hexp_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ Real.exp (-C * τ)) (Real.exp (-C * s) * (-C)) s := fun s ↦ by
    convert (Real.hasDerivAt_exp (-C * s)).comp s ((hasDerivAt_id s).const_mul (-C)) using 1
    · ext τ; simp
    · ring
  have hF_anti : AntitoneOn F (Set.Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont)
    (by
      rw [interior_Icc]
      exact fun s hs ↦ ((hexp_deriv s).mul
        (hE_deriv s hs).1.hasDerivAt).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]; intro s hs
      have hmul := (hexp_deriv s).mul (hE_deriv s hs).1.hasDerivAt
      have hFeq : F = (fun τ ↦ Real.exp (-C * τ)) * E := rfl
      rw [hFeq, hmul.deriv, ← (hE_deriv s hs).1.hasDerivAt.deriv]
      have h1 : deriv E s ≤ C * E s := (hE_deriv s hs).2
      have hexp_pos : 0 < Real.exp (-C * s) := Real.exp_pos _
      nlinarith)
  have hEs_zero : ∀ s ∈ Set.Ioo 0 t, E s = 0 := fun s hs ↦ by
    have hFs_le : F s ≤ F 0 := hF_anti (Set.left_mem_Icc.mpr ht0.le) ⟨hs.1.le, hs.2.le⟩ hs.1.le
    rw [(show F 0 = 0 from by dsimp [F]; rw [hE0, mul_zero])] at hFs_le
    have hEs_ge : 0 ≤ E s := intervalIntegral.integral_nonneg (by linarith [hs.2]) fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [nonpos_of_mul_nonpos_right hFs_le (Real.exp_pos _)]
  have hut_zero : ∀ s ∈ Set.Ioo 0 t, partialSnd u (x, s) = 0 := fun s hs ↦ by
    have hsΩ : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hEsH : ∫ y in x - (t - s)..x + (t - s), H (y, s) = 0 :=
      (intervalIntegral.integral_congr fun y _ ↦ (hΩ_eq ⟨trivial, hsΩ⟩).symm).trans
        (hEs_zero s hs)
    have hH_c1 : ContDiffOn ℝ 1 H Ω := ((huΩ.partialSnd hΩ).pow 2).add ((huΩ.partialFst hΩ).pow 2)
    have hHy_cont : Continuous (fun y ↦ H (y, s)) :=
      continuous_slice_fst_of_continuousOn hsΩ hH_c1.continuousOn
    have hHx : H (x, s) = 0 := eqOn_Ioo_zero_of_ae_restrict_Ioc hHy_cont
      ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith [hs.2])
        (Filter.Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (hHy_cont.intervalIntegrable _ _)).mp hEsH) ⟨by linarith [hs.2], by linarith [hs.2]⟩
    dsimp [H] at hHx; nlinarith [sq_nonneg (partialSnd u (x, s)), sq_nonneg (partialFst u (x, s))]
  have hcurve_cont : ContinuousOn (fun s ↦ u (x, s)) (Set.Icc 0 t) :=
    hu.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨trivial, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hcurve_const : ∀ s ∈ Set.Ioo 0 t, u (x, s) = u (x, t / 2) := fun s hs ↦
    (isOpen_Ioo (a := (0 : ℝ)) (b := t)).is_const_of_deriv_eq_zero
      (f := fun τ ↦ u (x, τ)) (convex_Ioo (0 : ℝ) t).isPreconnected
      (fun τ hτ ↦ (huΩ.differentiableAt_snd hΩ (by norm_num) (p := (x, τ))
        ⟨trivial, ⟨hτ.1, hτ.2.trans_le ht.2⟩⟩).differentiableWithinAt)
      (fun τ hτ ↦ hut_zero τ hτ) hs ⟨by linarith [ht0], by linarith [ht0]⟩
  have hcurve_icc := eqOn_Icc_const_of_eqOn_Ioo ht0 hcurve_cont hcurve_const
  rw [hcurve_icc t (Set.right_mem_Icc.mpr ht0.le), ← hcurve_icc 0 (Set.left_mem_Icc.mpr ht0.le),
    (hu.2.2 x).1, hf_supp x (by linarith [ht0]), mul_zero]

end Papers.arxiv_2409_06378
