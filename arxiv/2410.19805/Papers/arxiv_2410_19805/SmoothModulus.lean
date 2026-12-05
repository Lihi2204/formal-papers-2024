/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang Liu, "The Distance Between the
   Perturbation of a Convex Function and its $\Gamma$-regularization", arXiv:2410.19805 (v1),
   https://arxiv.org/abs/2410.19805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modulus Regularization and Smooth Even Dyadic Weight

Formalizes Step 1 and the smooth even weight construction in Step 2 of Theorem 2.1 in Zichang Liu,
*The Distance Between the Perturbation of a Convex Function and its $\Gamma$-regularization*
(`arXiv:2410.19805v1`):

1. **Modulus regularization (`smoothModulus`, `modulusInv`)**: given any monotone vanishing modulus
   $\phi : [0, \delta] \to \R$ ($\phi(0) = 0$, $\phi(t) > 0$ on $(0, \delta]$,
   $\phi(t) \searrow 0$ as $t \searrow 0$), the integral-averaged shift
   $\tilde{\phi}(t) = \int_1^2 \phi_1(t r)\,dr$ is continuous and strictly increasing on
   $[0, \infty)$ with $\tilde{\phi}(0) = 0$ and $\tilde{\phi}(t) \ge \phi(t)$ on $(0, \delta]$,
   and its right inverse $\tilde{\phi}^{-1}$ satisfies $\tilde{\phi}^{-1}(\tilde{\phi}(t)) = t$,
   $\tilde{\phi}^{-1}(x) > 0$ for $x > 0$, and monotonicity on $[0, \infty)$.
2. **Smooth even weight (`smoothEvenWeight`)**: using a dyadic series of smooth bump functions
   constructed from `expNegInvGlue`, we obtain a $C^\infty$ even function $\psi : \R \to \R$
   satisfying $\psi(0) = 0$, $\psi(x) > 0$ for all $x \neq 0$, and
   $\psi(x) \le 3 x \tilde{\phi}^{-1}(x)$ for all sufficiently small $x > 0$.

## Main declarations

* `Papers.arxiv_2410_19805.smoothModulus`: continuous strictly increasing upper bound
  $\tilde{\phi} \ge \phi$.
* `Papers.arxiv_2410_19805.modulusInv`: right inverse $\tilde{\phi}^{-1}$ on $[0, \infty)$.
* `Papers.arxiv_2410_19805.contDiff_tsum_of_uniform_iteratedDeriv`,
  `Papers.arxiv_2410_19805.iteratedDeriv_tsum_of_uniform_iteratedDeriv`: smoothness and termwise
  differentiation of uniformly $C^\infty$-summable function series on `ℝ`.
* `Papers.arxiv_2410_19805.smoothEvenWeight`: $C^\infty$ even positive weight $\psi$ with
  $\psi(x) \le 3 x \tilde{\phi}^{-1}(x)$ for small $x > 0$ and all derivatives vanishing at $0$.

## Source correspondence

* `main.tex` (line 209, Section 2): `smoothModulus`, `modulusInv`.
* `main.tex` (lines 210–211, Section 2): `smoothEvenWeight`,
  `contDiff_smoothEvenWeight`, `smoothEvenWeight_neg`, `smoothEvenWeight_zero`,
  `iteratedDeriv_smoothEvenWeight_zero`, `smoothEvenWeight_pos_of_ne_zero`,
  `smoothEvenWeight_le_three_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19805

open Set Filter MeasureTheory
open scoped Topology

section ModulusRegularization

/-- Strictly monotone extension of `φ` from `[0, δ]` to `ℝ` defined by `φ(s) + s` on `(0, δ]`
and `φ(δ) + s` on `(δ, ∞)`. -/
noncomputable def strictModulusAux (φ : ℝ → ℝ) (δ s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ δ then φ s + s else φ δ + s

/-- Definitional expansion of `strictModulusAux`. -/
theorem strictModulusAux_def (φ : ℝ → ℝ) (δ s : ℝ) :
    strictModulusAux φ δ s =
      if s ≤ 0 then 0 else if s ≤ δ then φ s + s else φ δ + s := rfl

private theorem strictModulusAux_zero (φ : ℝ → ℝ) (δ : ℝ) : strictModulusAux φ δ 0 = 0 := by
  simp [strictModulusAux]

private theorem strictModulusAux_nonneg {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (s : ℝ) : 0 ≤ strictModulusAux φ δ s := by
  dsimp only [strictModulusAux]
  split_ifs with hs0 hsδ
  · exact le_rfl
  · linarith [hφpos s ⟨not_le.mp hs0, hsδ⟩]
  · linarith [hφpos δ ⟨hδ, le_rfl⟩]

private theorem id_le_strictModulusAux {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) {s : ℝ} (hs : 0 ≤ s) : s ≤ strictModulusAux φ δ s := by
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simp [strictModulusAux_zero]
  · simp only [strictModulusAux, not_le.mpr hspos, ↓reduceIte]
    split_ifs with hsδ
    · linarith [hφpos s ⟨hspos, hsδ⟩]
    · linarith [hφpos δ ⟨hδ, le_rfl⟩]

private theorem strictModulusAux_strictMonoOn {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ)) :
    StrictMonoOn (strictModulusAux φ δ) (Ici 0) := by
  intro a ha b hb hab
  dsimp only [strictModulusAux]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp only [le_rfl, ↓reduceIte, not_le.mpr hab]
    split_ifs with hbδ
    · linarith [hφpos b ⟨hab, hbδ⟩]
    · linarith [hφpos δ ⟨hδ, le_rfl⟩]
  · simp only [not_le.mpr hapos, not_le.mpr (hapos.trans hab), ↓reduceIte]
    split_ifs with haδ hbδ hbδ
    · linarith [hφmono ⟨hapos.le, haδ⟩ ⟨(hapos.trans hab).le, hbδ⟩ hab.le]
    · linarith [hφmono ⟨hapos.le, haδ⟩ ⟨hδ.le, le_rfl⟩ haδ]
    · linarith
    · linarith

private theorem strictModulusAux_monotone {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ)) :
    Monotone (strictModulusAux φ δ) := by
  intro a b hab
  rcases le_or_gt b 0 with hb0 | hbpos
  · simp [strictModulusAux, hab.trans hb0, hb0]
  · rcases le_or_gt a 0 with ha0 | hapos
    · simp only [strictModulusAux, ha0, ↓reduceIte]
      exact strictModulusAux_nonneg hδ hφpos b
    · exact (strictModulusAux_strictMonoOn hδ hφpos hφmono).monotoneOn hapos.le hbpos.le hab

private theorem tendsto_strictModulusAux_zero {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφlim : Tendsto φ (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (strictModulusAux φ δ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h0 : Tendsto (fun s ↦ φ s + s) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hφlim.add (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  simp [strictModulusAux, not_le.mpr hs.1, hs.2.le]

/-- Continuous, strictly increasing upper bound $\tilde{\phi}(t) = \int_1^2 \phi_1(t r)\,dr$
regularizing a monotone vanishing modulus $\phi$ on $[0, \delta]$. -/
noncomputable def smoothModulus (φ : ℝ → ℝ) (δ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else ∫ r in (1 : ℝ)..2, strictModulusAux φ δ (t * r)

/-- Definitional expansion of `smoothModulus`. -/
theorem smoothModulus_def (φ : ℝ → ℝ) (δ t : ℝ) :
    smoothModulus φ δ t =
      if t ≤ 0 then 0 else ∫ r in (1 : ℝ)..2, strictModulusAux φ δ (t * r) :=
  rfl

/-- Value of `smoothModulus φ δ` at `0`. -/
@[simp]
theorem smoothModulus_zero (φ : ℝ → ℝ) (δ : ℝ) : smoothModulus φ δ 0 = 0 := by
  simp [smoothModulus]

/-- For `t ∈ Ioc 0 δ`, `smoothModulus φ δ` dominates `φ`. -/
theorem le_smoothModulus {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ))
    {t : ℝ} (ht : t ∈ Ioc 0 δ) : φ t ≤ smoothModulus φ δ t := by
  have hmon : Monotone (strictModulusAux φ δ) := strictModulusAux_monotone hδ hφpos hφmono
  have hint : IntervalIntegrable (fun r ↦ strictModulusAux φ δ (t * r)) volume 1 2 :=
    Monotone.intervalIntegrable fun _ _ hab ↦ hmon (mul_le_mul_of_nonneg_left hab ht.1.le)
  simp only [smoothModulus, not_le.mpr ht.1, ↓reduceIte]
  have hle : φ t ≤ strictModulusAux φ δ t := by
    simp only [strictModulusAux, not_le.mpr ht.1, ↓reduceIte, ht.2]
    linarith [ht.1]
  have hconst : ∫ _ in (1 : ℝ)..2, strictModulusAux φ δ t = strictModulusAux φ δ t := by
    rw [intervalIntegral.integral_const]
    norm_num
  refine hle.trans (hconst ▸ intervalIntegral.integral_mono_on (by norm_num)
    intervalIntegrable_const hint fun r hr ↦ hmon ?_)
  nlinarith [ht.1, hr.1]

/-- Lower bound `t ≤ smoothModulus φ δ t` for `0 ≤ t`. -/
theorem id_le_smoothModulus {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ))
    {t : ℝ} (ht : 0 ≤ t) : t ≤ smoothModulus φ δ t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · have hmon : Monotone (strictModulusAux φ δ) := strictModulusAux_monotone hδ hφpos hφmono
    have hint : IntervalIntegrable (fun r ↦ strictModulusAux φ δ (t * r)) volume 1 2 :=
      Monotone.intervalIntegrable fun _ _ hab ↦ hmon (mul_le_mul_of_nonneg_left hab htpos.le)
    simp only [smoothModulus, not_le.mpr htpos, ↓reduceIte]
    have hconst : ∫ _ in (1 : ℝ)..2, strictModulusAux φ δ t = strictModulusAux φ δ t := by
      rw [intervalIntegral.integral_const]
      norm_num
    refine (id_le_strictModulusAux hδ hφpos htpos.le).trans (hconst ▸
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint
        fun r hr ↦ hmon ?_)
    nlinarith [htpos, hr.1]

private theorem smoothModulus_le_two_mul {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ))
    {t : ℝ} (ht : 0 ≤ t) : smoothModulus φ δ t ≤ strictModulusAux φ δ (2 * t) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [strictModulusAux_zero]
  · have hmon : Monotone (strictModulusAux φ δ) := strictModulusAux_monotone hδ hφpos hφmono
    have hint : IntervalIntegrable (fun r ↦ strictModulusAux φ δ (t * r)) volume 1 2 :=
      Monotone.intervalIntegrable fun _ _ hab ↦ hmon (mul_le_mul_of_nonneg_left hab htpos.le)
    simp only [smoothModulus, not_le.mpr htpos, ↓reduceIte]
    have hconst : ∫ _ in (1 : ℝ)..2, strictModulusAux φ δ (2 * t) =
        strictModulusAux φ δ (2 * t) := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const
      fun r hr ↦ ?_
    exact hmon (by nlinarith [htpos, hr.2])

/-- Positivity of `smoothModulus φ δ t` for `0 < t`. -/
theorem smoothModulus_pos {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ))
    {t : ℝ} (ht : 0 < t) : 0 < smoothModulus φ δ t :=
  ht.trans_le (id_le_smoothModulus hδ hφpos hφmono ht.le)

/-- Strict monotonicity of `smoothModulus φ δ` on `Ici 0`. -/
theorem strictMonoOn_smoothModulus {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ)) :
    StrictMonoOn (smoothModulus φ δ) (Ici 0) := by
  have hmon : Monotone (strictModulusAux φ δ) := strictModulusAux_monotone hδ hφpos hφmono
  have hsmon : StrictMonoOn (strictModulusAux φ δ) (Ici 0) :=
    strictModulusAux_strictMonoOn hδ hφpos hφmono
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [smoothModulus_zero]
    exact smoothModulus_pos hδ hφpos hφmono hab
  · have hbpos : 0 < b := hapos.trans hab
    simp only [smoothModulus, not_le.mpr hapos, not_le.mpr hbpos, ↓reduceIte]
    have hinta : IntervalIntegrable (fun r ↦ strictModulusAux φ δ (a * r)) volume 1 2 :=
      Monotone.intervalIntegrable fun _ _ hxy ↦ hmon (mul_le_mul_of_nonneg_left hxy hapos.le)
    have hintb : IntervalIntegrable (fun r ↦ strictModulusAux φ δ (b * r)) volume 1 2 :=
      Monotone.intervalIntegrable fun _ _ hxy ↦ hmon (mul_le_mul_of_nonneg_left hxy hbpos.le)
    rw [← sub_pos, ← intervalIntegral.integral_sub hintb hinta,
      intervalIntegral.integral_of_le (by norm_num)]
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ sub_nonneg.mpr
        (hmon (mul_le_mul_of_nonneg_right hab.le (by linarith [hr.1]))))
      (hintb.sub hinta).1]
    have hsupp : Ioc (1 : ℝ) 2 ⊆
        Function.support (fun r ↦ strictModulusAux φ δ (b * r) - strictModulusAux φ δ (a * r)) ∩
          Ioc 1 2 := by
      intro r hr
      refine ⟨?_, hr⟩
      have hlt : strictModulusAux φ δ (a * r) < strictModulusAux φ δ (b * r) :=
        hsmon (mul_nonneg hapos.le (by linarith [hr.1]))
          (mul_nonneg hbpos.le (by linarith [hr.1]))
          (mul_lt_mul_of_pos_right hab (by linarith [hr.1]))
      exact ne_of_gt (sub_pos.mpr hlt)
    exact lt_of_lt_of_le (by simp) (measure_mono hsupp)

/-- Continuity of `smoothModulus φ δ` on `Ici 0`. -/
theorem continuousOn_smoothModulus {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ))
    (hφlim : Tendsto φ (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContinuousOn (smoothModulus φ δ) (Ici 0) := by
  have hmon : Monotone (strictModulusAux φ δ) := strictModulusAux_monotone hδ hφpos hφmono
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, strictModulusAux φ δ s
  have hFcont : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hmon.intervalIntegrable) 0
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [ContinuousWithinAt, smoothModulus_zero, ← insert_Ioi, nhdsWithin_insert]
    have hpure : Tendsto (smoothModulus φ δ) (pure 0) (nhds 0) := by
      simpa [smoothModulus_zero] using tendsto_pure_nhds (smoothModulus φ δ) 0
    refine tendsto_sup.mpr ⟨hpure, ?_⟩
    · have hmul2 : Tendsto (fun s : ℝ ↦ 2 * s) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s ↦ 2 * s) ?_ ?_
        · have hc : Continuous (fun s : ℝ ↦ 2 * s) := continuous_const.mul continuous_id
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact Set.mem_Ioi.mpr (by positivity)
      have hlim2 : Tendsto (fun s ↦ strictModulusAux φ δ (2 * s)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        (tendsto_strictModulusAux_zero hδ hφlim).comp hmul2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact (smoothModulus_pos hδ hφpos hφmono hs).le
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact smoothModulus_le_two_mul hδ hφpos hφmono hs.le
  · have heq : ∀ᶠ s in nhds t, s⁻¹ * (F (2 * s) - F s) = smoothModulus φ δ s := by
      filter_upwards [Ioi_mem_nhds htpos] with s (hs : 0 < s)
      simp only [smoothModulus, not_le.mpr hs, ↓reduceIte]
      have hmul : (∫ r in (1 : ℝ)..2, strictModulusAux φ δ (s * r)) =
          ∫ r in (1 : ℝ)..2, strictModulusAux φ δ (r * s) := by
        refine intervalIntegral.integral_congr fun r _ ↦ by ring_nf
      rw [hmul]
      have hcov := intervalIntegral.integral_comp_mul_right
        (fun x ↦ strictModulusAux φ δ x) hs.ne' (a := 1) (b := 2)
      simp only [one_mul] at hcov
      rw [hcov, smul_eq_mul]
      congr 1
      have hint1 : IntervalIntegrable (strictModulusAux φ δ) volume 0 s :=
        hmon.intervalIntegrable
      have hint2 : IntervalIntegrable (strictModulusAux φ δ) volume s (2 * s) :=
        hmon.intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      dsimp only [F]
      linarith
    have hcontAt : ContinuousAt (fun s ↦ s⁻¹ * (F (2 * s) - F s)) t :=
      (continuousAt_inv₀ htpos.ne').mul
        ((hFcont.comp (continuous_const.mul continuous_id)).continuousAt.sub hFcont.continuousAt)
    exact (hcontAt.congr heq).continuousWithinAt

/-- Right-limit `smoothModulus φ δ t → 0` as `t ↘ 0`. -/
theorem tendsto_smoothModulus_zero {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Icc 0 δ))
    (hφlim : Tendsto φ (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (smoothModulus φ δ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hc := continuousOn_smoothModulus hδ hφpos hφmono hφlim 0 self_mem_Ici
  rw [ContinuousWithinAt, smoothModulus_zero] at hc
  exact hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- Right inverse $\tilde{\phi}^{-1}(x) = \sup \{t \ge 0 : \tilde{\phi}(t) \le x\}$ of a
monotone function $\tilde{\phi}$ on $[0, \infty)$. -/
noncomputable def modulusInv (ψ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ ψ₀ t ≤ x}

/-- Definitional expansion of `modulusInv`. -/
theorem modulusInv_def (ψ₀ : ℝ → ℝ) (x : ℝ) :
    modulusInv ψ₀ x = sSup {t : ℝ | 0 ≤ t ∧ ψ₀ t ≤ x} := rfl

/-- Nonnegativity `0 ≤ modulusInv ψ₀ x` for every `x : ℝ`. -/
theorem modulusInv_nonneg (ψ₀ : ℝ → ℝ) (x : ℝ) : 0 ≤ modulusInv ψ₀ x :=
  Real.sSup_nonneg fun _ ht ↦ ht.1

/-- At `x = 0`, `modulusInv ψ₀ 0 = 0` when `ψ₀ 0 = 0` and `ψ₀` is strictly increasing on `Ici 0`. -/
theorem modulusInv_zero {ψ₀ : ℝ → ℝ} (h0 : ψ₀ 0 = 0) (hsmon : StrictMonoOn ψ₀ (Ici 0)) :
    modulusInv ψ₀ 0 = 0 := by
  have hle0 : ∀ t, 0 ≤ t ∧ ψ₀ t ≤ 0 → t ≤ 0 := by
    intro t ⟨ht0, hψt⟩
    by_contra hpos
    push Not at hpos
    linarith [hsmon (le_refl 0) ht0 hpos, h0, hψt]
  refine le_antisymm (csSup_le ⟨0, le_rfl, h0.le⟩ hle0)
    (le_csSup ⟨0, hle0⟩ ⟨le_rfl, h0.le⟩)

/-- Left-inverse identity `modulusInv ψ₀ (ψ₀ t) = t` for `0 ≤ t`. -/
theorem modulusInv_apply_self {ψ₀ : ℝ → ℝ} (h0 : ψ₀ 0 = 0) (hsmon : StrictMonoOn ψ₀ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : modulusInv ψ₀ (ψ₀ t) = t := by
  have hlet : ∀ s, 0 ≤ s ∧ ψ₀ s ≤ ψ₀ t → s ≤ t := by
    intro s ⟨hs0, hψs⟩
    by_contra hgt
    push Not at hgt
    linarith [hsmon ht hs0 hgt, hψs]
  refine le_antisymm
    (csSup_le ⟨0, le_rfl, h0 ▸ hsmon.monotoneOn le_rfl ht ht⟩ hlet)
    (le_csSup ⟨t, hlet⟩ ⟨ht, le_rfl⟩)

/-- Positivity `0 < modulusInv ψ₀ x` for `0 < x` when `ψ₀ 0 = 0`, `ψ₀` is continuous on `Ici 0`,
and `t ≤ ψ₀ t` on `Ici 0`. -/
theorem modulusInv_pos {ψ₀ : ℝ → ℝ} (h0 : ψ₀ 0 = 0) (hcont : ContinuousOn ψ₀ (Ici 0))
    (hid : ∀ t ≥ 0, t ≤ ψ₀ t) {x : ℝ} (hx : 0 < x) : 0 < modulusInv ψ₀ x := by
  have hc := hcont 0 self_mem_Ici
  rw [ContinuousWithinAt, h0] at hc
  obtain ⟨r, hrpos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc x hx
  let t := r / 2
  have htpos : 0 < t := half_pos hrpos
  have hdist : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact half_lt_self hrpos
  have htx : dist (ψ₀ t) 0 < x := hr (show t ∈ Ici 0 from htpos.le) hdist
  have hψt : ψ₀ t ≤ x := by
    rw [Real.dist_eq, sub_zero] at htx
    exact (le_abs_self _).trans htx.le
  refine htpos.trans_le (le_csSup ⟨x, fun s hs ↦ (hid s hs.1).trans hs.2⟩ ⟨htpos.le, hψt⟩)

/-- Monotonicity of `modulusInv ψ₀` on `Ici 0`. -/
theorem monotoneOn_modulusInv {ψ₀ : ℝ → ℝ} (h0 : ψ₀ 0 = 0) (hid : ∀ t ≥ 0, t ≤ ψ₀ t) :
    MonotoneOn (modulusInv ψ₀) (Ici 0) := by
  intro x hx _ _ hxy
  refine csSup_le_csSup ⟨_, fun s hs ↦ (hid s hs.1).trans hs.2⟩ ⟨0, le_rfl, h0.trans_le hx⟩ ?_
  exact fun s hs ↦ ⟨hs.1, hs.2.trans hxy⟩

end ModulusRegularization

section SmoothSeriesAndWeight

private theorem hasDerivAt_tsum_of_uniform_iteratedDeriv {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hbdd : ∀ k : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖iteratedDeriv k (f n) x‖ ≤ u n)
    (x : ℝ) :
    HasDerivAt (fun z ↦ ∑' n, f n z) (∑' n, deriv (f n) x) x := by
  let f' : ℕ → ℝ → ℝ := fun n ↦ deriv (f n)
  obtain ⟨u1, hu1, hbu1⟩ := hbdd 1
  have hu1_nonneg : ∀ n, 0 ≤ u1 n := fun n ↦ (norm_nonneg _).trans (hbu1 n 0)
  have hsum_f' : ∀ y, Summable (fun n ↦ f' n y) := fun y ↦
    hu1.of_norm_bounded fun n ↦ by simpa [f', iteratedDeriv_one] using hbu1 n y
  have hunif : TendstoUniformly (fun N y ↦ ∑ n ∈ Finset.range N, f' n y)
      (fun y ↦ ∑' n, f' n y) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htail : Tendsto (fun N ↦ (∑' n, u1 n) - ∑ n ∈ Finset.range N, u1 n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := ∑' n, u1 n)).sub hu1.hasSum.tendsto_sum_nat
    filter_upwards [(Metric.tendsto_nhds.mp htail) ε hε] with N hN y
    rw [dist_comm, Real.dist_eq, ← (hsum_f' y).sum_add_tsum_nat_add N]
    have hsub_eq : ∑ n ∈ Finset.range N, f' n y -
        (∑ i ∈ Finset.range N, f' i y + ∑' k, f' (k + N) y) = -(∑' k, f' (k + N) y) := by ring
    rw [hsub_eq, abs_neg]
    have htail_u : (∑' n, u1 n) - ∑ n ∈ Finset.range N, u1 n = ∑' k, u1 (k + N) := by
      linarith [hu1.sum_add_tsum_nat_add N]
    rw [Real.dist_eq, sub_zero, htail_u, abs_of_nonneg (tsum_nonneg fun k ↦ hu1_nonneg _)] at hN
    refine lt_of_le_of_lt ?_ hN
    refine (norm_tsum_le_tsum_norm
      ((hsum_f' y).comp_injective (add_left_injective N)).norm).trans ?_
    exact Summable.tsum_le_tsum (fun k ↦ by
      simpa [f', iteratedDeriv_one] using hbu1 (k + N) y)
      ((hsum_f' y).comp_injective (add_left_injective N)).norm
      (hu1.comp_injective (add_left_injective N))
  refine hasDerivAt_of_tendstoUniformly
    (f := fun N z ↦ ∑ n ∈ Finset.range N, f n z) hunif ?_ (fun z ↦ ?_) x
  · refine Eventually.of_forall fun N z ↦ HasDerivAt.fun_sum fun n _ ↦ ?_
    exact ((hf n).differentiable (by simp) z).hasDerivAt
  · obtain ⟨u0, hu0, hbu0⟩ := hbdd 0
    have hsum_f : Summable (fun n ↦ f n z) :=
      hu0.of_norm_bounded fun n ↦ by simpa [iteratedDeriv_zero] using hbu0 n z
    exact hsum_f.hasSum.tendsto_sum_nat

private theorem deriv_tsum_of_uniform_iteratedDeriv {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hbdd : ∀ k : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖iteratedDeriv k (f n) x‖ ≤ u n) :
    deriv (fun z ↦ ∑' n, f n z) = fun z ↦ ∑' n, deriv (f n) z :=
  funext fun z ↦ (hasDerivAt_tsum_of_uniform_iteratedDeriv hf hbdd z).deriv

/-- A sequence of `C^∞` functions `f : ℕ → ℝ → ℝ` whose `k`-th iterated derivatives are bounded
uniformly in `x : ℝ` by a summable sequence has a `C^∞` sum `x ↦ ∑' n, f n x`. -/
theorem contDiff_tsum_of_uniform_iteratedDeriv {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hbdd : ∀ k : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖iteratedDeriv k (f n) x‖ ≤ u n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑' n, f n x) := by
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) (⊤ : ℕ∞)
  induction m generalizing f with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    obtain ⟨u, hu, hbu⟩ := hbdd 0
    refine continuous_tsum (fun n ↦ (hf n).continuous) hu fun n x ↦ ?_
    simpa [iteratedDeriv_zero] using hbu n x
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    let f' : ℕ → ℝ → ℝ := fun n ↦ deriv (f n)
    have hf' : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f' n) := fun n ↦
      (contDiff_succ_iff_deriv.mp (hf n : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (f n))).2.2
    have hbdd' : ∀ k : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖iteratedDeriv k (f' n) x‖ ≤ u n := by
      intro k
      obtain ⟨u, hu, hbu⟩ := hbdd (k + 1)
      exact ⟨u, hu, fun n x ↦ by simpa [f', iteratedDeriv_succ'] using hbu n x⟩
    have hdiff : Differentiable ℝ (fun z ↦ ∑' n, f n z) := fun x ↦
      (hasDerivAt_tsum_of_uniform_iteratedDeriv hf hbdd x).differentiableAt
    refine ⟨hdiff, by simp, ?_⟩
    rw [deriv_tsum_of_uniform_iteratedDeriv hf hbdd]
    exact ihm hf' hbdd'

/-- Termwise `k`-th iterated derivative of a uniformly $C^\infty$-summable function series on
`ℝ`. -/
theorem iteratedDeriv_tsum_of_uniform_iteratedDeriv {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hbdd : ∀ k : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖iteratedDeriv k (f n) x‖ ≤ u n)
    (k : ℕ) :
    iteratedDeriv k (fun z ↦ ∑' n, f n z) = fun z ↦ ∑' n, iteratedDeriv k (f n) z := by
  induction k generalizing f with
  | zero =>
    funext z
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_tsum_of_uniform_iteratedDeriv hf hbdd]
    let f' : ℕ → ℝ → ℝ := fun n ↦ deriv (f n)
    have hf' : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f' n) := fun n ↦
      (contDiff_succ_iff_deriv.mp (hf n : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (f n))).2.2
    have hbdd' : ∀ j : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖iteratedDeriv j (f' n) x‖ ≤ u n := by
      intro j
      obtain ⟨u, hu, hbu⟩ := hbdd (j + 1)
      exact ⟨u, hu, fun n x ↦ by simpa [f', iteratedDeriv_succ'] using hbu n x⟩
    funext z
    rw [ih hf' hbdd']
    refine tsum_congr fun n ↦ ?_
    exact congr_fun (iteratedDeriv_succ' (n := k) (f := f n)).symm z

/-- Normalized smooth bump function supported on `(1 / 4, 5 / 4)` and `≥ 1` on `[1 / 2, 1]`. -/
noncomputable def bumpUnit (y : ℝ) : ℝ :=
  (expNegInvGlue (y - 1 / 4) * expNegInvGlue (5 / 4 - y)) /
    (expNegInvGlue (1 / 4)) ^ 2

/-- Definitional expansion of `bumpUnit`. -/
theorem bumpUnit_def (y : ℝ) :
    bumpUnit y =
      (expNegInvGlue (y - 1 / 4) * expNegInvGlue (5 / 4 - y)) /
        (expNegInvGlue (1 / 4)) ^ 2 := rfl

private theorem bumpUnit_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpUnit := by
  unfold bumpUnit
  exact ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).div_const _

private theorem bumpUnit_nonneg (y : ℝ) : 0 ≤ bumpUnit y := by
  unfold bumpUnit
  positivity [expNegInvGlue.nonneg (y - 1 / 4), expNegInvGlue.nonneg (5 / 4 - y),
    expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

private theorem bumpUnit_eq_zero_of_notMem {y : ℝ} (hy : y ∉ Ioo (1 / 4 : ℝ) (5 / 4)) :
    bumpUnit y = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
  unfold bumpUnit
  rcases hy with h1 | h2
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : y - 1 / 4 ≤ 0)]
    simp
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : 5 / 4 - y ≤ 0)]
    simp

private theorem one_le_bumpUnit_of_mem {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) 1) : 1 ≤ bumpUnit y := by
  unfold bumpUnit
  have hbpos : 0 < (expNegInvGlue (1 / 4)) ^ 2 :=
    sq_pos_of_pos (expNegInvGlue.pos_of_pos (by norm_num))
  rw [le_div_iff₀ hbpos, one_mul, sq]
  exact mul_le_mul (expNegInvGlue.monotone (by linarith [hy.1]))
    (expNegInvGlue.monotone (by linarith [hy.2]))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- Even smooth bump function supported on `(-5/4, -1/4) ∪ (1/4, 5/4)` and `≥ 1` on
`1 / 2 ≤ |y| ≤ 1`. -/
noncomputable def symBump (y : ℝ) : ℝ := bumpUnit y + bumpUnit (-y)

/-- Definitional expansion of `symBump`. -/
theorem symBump_def (y : ℝ) : symBump y = bumpUnit y + bumpUnit (-y) := rfl

private theorem symBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) symBump :=
  bumpUnit_contDiff.add (bumpUnit_contDiff.comp contDiff_neg)

private theorem symBump_neg (y : ℝ) : symBump (-y) = symBump y := by
  simp [symBump, add_comm]

private theorem symBump_nonneg (y : ℝ) : 0 ≤ symBump y :=
  add_nonneg (bumpUnit_nonneg y) (bumpUnit_nonneg (-y))

private theorem symBump_eq_zero_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 4) : symBump y = 0 := by
  rw [abs_le] at hy
  have h1 : y ∉ Ioo (1 / 4 : ℝ) (5 / 4) := by
    rw [mem_Ioo, not_and_or, not_lt]
    left; linarith
  have h2 : -y ∉ Ioo (1 / 4 : ℝ) (5 / 4) := by
    rw [mem_Ioo, not_and_or, not_lt]
    left; linarith
  simp [symBump, bumpUnit_eq_zero_of_notMem h1, bumpUnit_eq_zero_of_notMem h2]

private theorem symBump_eq_zero_of_abs_ge {y : ℝ} (hy : 5 / 4 ≤ |y|) : symBump y = 0 := by
  rcases le_abs.mp hy with h1 | h2
  · have ha : y ∉ Ioo (1 / 4 : ℝ) (5 / 4) := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt]
      right; linarith
    have hb : -y ∉ Ioo (1 / 4 : ℝ) (5 / 4) := by
      rw [mem_Ioo, not_and_or, not_lt]
      left; linarith
    simp [symBump, bumpUnit_eq_zero_of_notMem ha, bumpUnit_eq_zero_of_notMem hb]
  · have ha : y ∉ Ioo (1 / 4 : ℝ) (5 / 4) := by
      rw [mem_Ioo, not_and_or, not_lt]
      left; linarith
    have hb : -y ∉ Ioo (1 / 4 : ℝ) (5 / 4) := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt]
      right; linarith
    simp [symBump, bumpUnit_eq_zero_of_notMem ha, bumpUnit_eq_zero_of_notMem hb]

private theorem one_le_symBump_of_abs_mem {y : ℝ} (hy1 : 1 / 2 ≤ |y|) (hy2 : |y| ≤ 1) :
    1 ≤ symBump y := by
  rcases le_total 0 y with hypos | hyneg
  · rw [abs_of_nonneg hypos] at hy1 hy2
    have h1 := one_le_bumpUnit_of_mem ⟨hy1, hy2⟩
    have h2 := bumpUnit_nonneg (-y)
    dsimp only [symBump]
    linarith
  · rw [abs_of_nonpos hyneg] at hy1 hy2
    have h1 := one_le_bumpUnit_of_mem ⟨hy1, hy2⟩
    have h2 := bumpUnit_nonneg y
    dsimp only [symBump]
    linarith

/-- Uniform supremum bound on the `k`-th iterated derivative of `symBump`. -/
noncomputable def symBumpDerivBound (k : ℕ) : ℝ :=
  max 1 (sSup ((fun y ↦ ‖iteratedDeriv k symBump y‖) '' Icc (-2 : ℝ) 2))

/-- Definitional expansion of `symBumpDerivBound`. -/
theorem symBumpDerivBound_def (k : ℕ) :
    symBumpDerivBound k =
      max 1 (sSup ((fun y ↦ ‖iteratedDeriv k symBump y‖) '' Icc (-2 : ℝ) 2)) := rfl

private theorem symBumpDerivBound_pos (k : ℕ) : 0 < symBumpDerivBound k :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

private theorem norm_iteratedDeriv_symBump_le (k : ℕ) (y : ℝ) :
    ‖iteratedDeriv k symBump y‖ ≤ symBumpDerivBound k := by
  by_cases hy : y ∈ Icc (-2 : ℝ) 2
  · have hmem : ‖iteratedDeriv k symBump y‖ ∈
        (fun z ↦ ‖iteratedDeriv k symBump z‖) '' Icc (-2 : ℝ) 2 := ⟨y, hy, rfl⟩
    refine (le_csSup ?_ hmem).trans (le_max_right 1 _)
    have hcont : Continuous (iteratedDeriv k symBump) :=
      symBump_contDiff.continuous_iteratedDeriv (m := k) (by exact_mod_cast le_top)
    exact isCompact_Icc.bddAbove_image hcont.norm.continuousOn
  · have hzero : symBump =ᶠ[𝓝 y] 0 := by
      have hopen : IsOpen ((Icc (-2 : ℝ) 2)ᶜ) := isClosed_Icc.isOpen_compl
      filter_upwards [hopen.mem_nhds hy] with z hz
      have hnot : ¬ (-2 ≤ z ∧ z ≤ 2) := hz
      have habs : 5 / 4 ≤ |z| := by
        rcases lt_or_ge z (-2) with hlt | hge
        · rw [abs_of_neg (by linarith)]; linarith
        · have hz2 : 2 < z := not_le.mp fun hle ↦ hnot ⟨hge, hle⟩
          rw [abs_of_pos (by linarith)]; linarith
      exact symBump_eq_zero_of_abs_ge habs
    have hderiv0 : iteratedDeriv k symBump y = 0 := by
      rw [hzero.iteratedDeriv_eq]
      simp
    rw [hderiv0, norm_zero]
    exact (symBumpDerivBound_pos k).le

/-- Coefficient $c_n > 0$ of the $n$-th dyadic smooth bump term. -/
noncomputable def dyadicWeightCoeff (ψ₀ : ℝ → ℝ) (n : ℕ) : ℝ :=
  min ((2 : ℝ)⁻¹ ^ (n ^ 2))
    (((1 / 2 : ℝ) ^ (n + 2) * modulusInv ψ₀ ((1 / 2 : ℝ) ^ (n + 2))) / symBumpDerivBound 0)

/-- Definitional expansion of `dyadicWeightCoeff`. -/
theorem dyadicWeightCoeff_def (ψ₀ : ℝ → ℝ) (n : ℕ) :
    dyadicWeightCoeff ψ₀ n =
      min ((2 : ℝ)⁻¹ ^ (n ^ 2))
        (((1 / 2 : ℝ) ^ (n + 2) * modulusInv ψ₀ ((1 / 2 : ℝ) ^ (n + 2))) /
          symBumpDerivBound 0) := rfl

private theorem dyadicWeightCoeff_nonneg (ψ₀ : ℝ → ℝ) (n : ℕ) :
    0 ≤ dyadicWeightCoeff ψ₀ n := by
  refine le_min (by positivity) ?_
  exact div_nonneg (mul_nonneg (by positivity) (modulusInv_nonneg ψ₀ _))
    (symBumpDerivBound_pos 0).le

private theorem dyadicWeightCoeff_pos {ψ₀ : ℝ → ℝ} (h0 : ψ₀ 0 = 0)
    (hcont : ContinuousOn ψ₀ (Ici 0)) (hid : ∀ t ≥ 0, t ≤ ψ₀ t) (n : ℕ) :
    0 < dyadicWeightCoeff ψ₀ n := by
  refine lt_min (by positivity) ?_
  have hinv := modulusInv_pos h0 hcont hid (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2))
  exact div_pos (mul_pos (by positivity) hinv) (symBumpDerivBound_pos 0)

/-- The $n$-th dyadic term $c_n \chi(2^n x)$ in the smooth weight series. -/
noncomputable def dyadicWeightTerm (ψ₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  dyadicWeightCoeff ψ₀ n * symBump ((2 : ℝ) ^ n * x)

/-- Definitional expansion of `dyadicWeightTerm`. -/
theorem dyadicWeightTerm_def (ψ₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    dyadicWeightTerm ψ₀ n x = dyadicWeightCoeff ψ₀ n * symBump ((2 : ℝ) ^ n * x) := rfl

private theorem dyadicWeightTerm_contDiff (ψ₀ : ℝ → ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dyadicWeightTerm ψ₀ n) :=
  contDiff_const.mul (symBump_contDiff.comp (contDiff_const.mul contDiff_id))

private theorem dyadicWeightTerm_uniform_bound (ψ₀ : ℝ → ℝ) (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖iteratedDeriv k (dyadicWeightTerm ψ₀ n) x‖ ≤ u n := by
  let u : ℕ → ℝ := fun n ↦
    (2 : ℝ)⁻¹ ^ (n ^ 2) * ((2 : ℝ) ^ n) ^ k * symBumpDerivBound k
  have htail : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + (k + 1)) * symBumpDerivBound k) :=
    ((summable_geometric_two.comp_injective (add_left_injective (k + 1))).mul_right _)
  refine ⟨u, ?_, fun n x ↦ ?_⟩
  · rw [← summable_nat_add_iff (k + 1)]
    refine htail.of_nonneg_of_le (fun m ↦ by positivity [symBumpDerivBound_pos k]) (fun m ↦ ?_)
    dsimp only [u]
    have hpow : (2 : ℝ)⁻¹ ^ ((m + (k + 1)) ^ 2) * ((2 : ℝ) ^ (m + (k + 1))) ^ k ≤
        (1 / 2 : ℝ) ^ (m + (k + 1)) := by
      rw [← pow_mul, one_div, inv_pow, inv_pow]
      have hexp : (m + (k + 1)) * k + (m + (k + 1)) ≤ (m + (k + 1)) ^ 2 := by nlinarith
      have hle2 : (2 : ℝ) ^ ((m + (k + 1)) * k + (m + (k + 1))) ≤
          (2 : ℝ) ^ ((m + (k + 1)) ^ 2) :=
        pow_le_pow_right₀ (by norm_num) hexp
      rw [pow_add] at hle2
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((m + (k + 1)) ^ 2) := by positivity
      rw [inv_mul_eq_div, div_le_iff₀ hpos2]
      have hmul_inv : ((2 : ℝ) ^ (m + (k + 1)))⁻¹ * (2 : ℝ) ^ ((m + (k + 1)) ^ 2) =
          (2 : ℝ) ^ ((m + (k + 1)) ^ 2) / (2 : ℝ) ^ (m + (k + 1)) := by ring
      rw [hmul_inv, le_div_iff₀ (by positivity)]
      linarith
    exact mul_le_mul_of_nonneg_right hpow (symBumpDerivBound_pos k).le
  · change ‖iteratedDeriv k (fun z ↦ dyadicWeightCoeff ψ₀ n * symBump ((2 : ℝ) ^ n * z)) x‖ ≤
      (2 : ℝ)⁻¹ ^ (n ^ 2) * ((2 : ℝ) ^ n) ^ k * symBumpDerivBound k
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (symBump_contDiff.of_le (by exact_mod_cast le_top)),
      norm_mul, norm_mul,
      Real.norm_of_nonneg (dyadicWeightCoeff_nonneg ψ₀ n),
      Real.norm_of_nonneg (by positivity)]
    have hc : dyadicWeightCoeff ψ₀ n ≤ (2 : ℝ)⁻¹ ^ (n ^ 2) := min_le_left _ _
    have hb := norm_iteratedDeriv_symBump_le k ((2 : ℝ) ^ n * x)
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hb
      (norm_nonneg _) (by positivity)

/-- Smooth even weight $\psi(x) = \sum_{n=0}^\infty c_n \chi(2^n x) + e^{-1/(x^2-1)_+}$ on $\R$,
satisfying $\psi(0) = 0$, $\psi(x) > 0$ for all $x \neq 0$, and
$\psi(x) \le 3 x \tilde{\phi}^{-1}(x)$ for all $x > 0$. -/
noncomputable def smoothEvenWeight (ψ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, dyadicWeightTerm ψ₀ n x) + expNegInvGlue (x ^ 2 - 1)

/-- Definitional expansion of `smoothEvenWeight`. -/
theorem smoothEvenWeight_def (ψ₀ : ℝ → ℝ) (x : ℝ) :
    smoothEvenWeight ψ₀ x =
      (∑' n : ℕ, dyadicWeightTerm ψ₀ n x) + expNegInvGlue (x ^ 2 - 1) :=
  rfl

/-- Infinite smoothness `ContDiff ℝ ⊤ (smoothEvenWeight ψ₀)` on `ℝ`. -/
theorem contDiff_smoothEvenWeight (ψ₀ : ℝ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothEvenWeight ψ₀) :=
  (contDiff_tsum_of_uniform_iteratedDeriv (dyadicWeightTerm_contDiff ψ₀)
    (dyadicWeightTerm_uniform_bound ψ₀)).add
    (expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

/-- Evenness `smoothEvenWeight ψ₀ (-x) = smoothEvenWeight ψ₀ x`. -/
theorem smoothEvenWeight_neg (ψ₀ : ℝ → ℝ) (x : ℝ) :
    smoothEvenWeight ψ₀ (-x) = smoothEvenWeight ψ₀ x := by
  simp only [smoothEvenWeight, dyadicWeightTerm, mul_neg, symBump_neg, neg_sq]

/-- Vanishing at the origin `smoothEvenWeight ψ₀ 0 = 0`. -/
@[simp]
theorem smoothEvenWeight_zero (ψ₀ : ℝ → ℝ) : smoothEvenWeight ψ₀ 0 = 0 := by
  simp [smoothEvenWeight, dyadicWeightTerm, symBump_eq_zero_of_abs_le]

/-- Every iterated derivative of `smoothEvenWeight ψ₀` vanishes at `0`. -/
theorem iteratedDeriv_smoothEvenWeight_zero (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (smoothEvenWeight ψ₀) 0 = 0 := by
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑' n : ℕ, dyadicWeightTerm ψ₀ n z) :=
    contDiff_tsum_of_uniform_iteratedDeriv (dyadicWeightTerm_contDiff ψ₀)
      (dyadicWeightTerm_uniform_bound ψ₀)
  have htail : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ expNegInvGlue (x ^ 2 - 1)) :=
    expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)
  have htsum_eq : iteratedDeriv k (fun z ↦ ∑' n : ℕ, dyadicWeightTerm ψ₀ n z) 0 =
      ∑' n : ℕ, iteratedDeriv k (dyadicWeightTerm ψ₀ n) 0 :=
    congr_fun (iteratedDeriv_tsum_of_uniform_iteratedDeriv (dyadicWeightTerm_contDiff ψ₀)
      (dyadicWeightTerm_uniform_bound ψ₀) k) 0
  have hterm_zero : ∀ n : ℕ, iteratedDeriv k (dyadicWeightTerm ψ₀ n) 0 = 0 := by
    intro n
    have hnear : dyadicWeightTerm ψ₀ n =ᶠ[𝓝 0] 0 := by
      have hr : (0 : ℝ) < (1 / 4 : ℝ) / (2 : ℝ) ^ n := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with z hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      have habs : |(2 : ℝ) ^ n * z| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        exact ((mul_lt_mul_of_pos_left hz (by positivity)).trans_eq (mul_div_cancel₀ _
          (by positivity))).le
      simp [dyadicWeightTerm, symBump_eq_zero_of_abs_le habs]
    simpa using (hnear.iteratedDeriv k).eq_of_nhds
  have htail_zero : iteratedDeriv k (fun x : ℝ ↦ expNegInvGlue (x ^ 2 - 1)) 0 = 0 := by
    have hnear : (fun x : ℝ ↦ expNegInvGlue (x ^ 2 - 1)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz
      exact expNegInvGlue.zero_of_nonpos (by nlinarith)
    simpa using (hnear.iteratedDeriv k).eq_of_nhds
  have heq : smoothEvenWeight ψ₀ =
      (fun z ↦ ∑' n : ℕ, dyadicWeightTerm ψ₀ n z) + (fun x : ℝ ↦ expNegInvGlue (x ^ 2 - 1)) :=
    rfl
  rw [heq, iteratedDeriv_add ((hsum.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((htail.of_le (by exact_mod_cast le_top)).contDiffAt), htsum_eq]
  simp [hterm_zero, htail_zero]

private theorem summable_dyadicWeightTerm (ψ₀ : ℝ → ℝ) (x : ℝ) :
    Summable (fun n : ℕ ↦ dyadicWeightTerm ψ₀ n x) := by
  refine ((summable_geometric_two.mul_right (symBumpDerivBound 0)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (dyadicWeightCoeff_nonneg ψ₀ n) (symBump_nonneg _))
    (fun n ↦ ?_))
  dsimp only [dyadicWeightTerm]
  have hc : dyadicWeightCoeff ψ₀ n ≤ (1 / 2 : ℝ) ^ n := by
    refine (min_le_left _ _).trans ?_
    rw [one_div, inv_pow, inv_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow two_ne_zero n))
  have hb : symBump ((2 : ℝ) ^ n * x) ≤ symBumpDerivBound 0 :=
    (le_abs_self _).trans
      (by simpa [iteratedDeriv_zero] using norm_iteratedDeriv_symBump_le 0 ((2 : ℝ) ^ n * x))
  exact mul_le_mul hc hb (symBump_nonneg _) (by positivity)

/-- Nonnegativity `0 ≤ smoothEvenWeight ψ₀ x` for all `x : ℝ`. -/
theorem smoothEvenWeight_nonneg (ψ₀ : ℝ → ℝ) (x : ℝ) : 0 ≤ smoothEvenWeight ψ₀ x :=
  add_nonneg (tsum_nonneg fun n ↦
    mul_nonneg (dyadicWeightCoeff_nonneg ψ₀ n) (symBump_nonneg _))
    (expNegInvGlue.nonneg _)

/-- Strict positivity `0 < smoothEvenWeight ψ₀ x` for every `x ≠ 0`. -/
theorem smoothEvenWeight_pos_of_ne_zero {ψ₀ : ℝ → ℝ} (h0 : ψ₀ 0 = 0)
    (hcont : ContinuousOn ψ₀ (Ici 0)) (hid : ∀ t ≥ 0, t ≤ ψ₀ t) {x : ℝ} (hx : x ≠ 0) :
    0 < smoothEvenWeight ψ₀ x := by
  rcases lt_or_ge 1 |x| with hgt1 | hle1
  · have hsq : 0 < x ^ 2 - 1 := by
      nlinarith [sq_abs x, abs_nonneg x]
    have htail := expNegInvGlue.pos_of_pos hsq
    have hsum : 0 ≤ ∑' n : ℕ, dyadicWeightTerm ψ₀ n x := tsum_nonneg fun n ↦
      mul_nonneg (dyadicWeightCoeff_pos h0 hcont hid n).le (symBump_nonneg _)
    dsimp only [smoothEvenWeight]
    linarith
  · have habs : 0 < |x| := abs_pos.mpr hx
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ≤ (2 : ℝ) ^ n * |x| ∧ (2 : ℝ) ^ n * |x| ≤ 1 := by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / |x|)
      have hreach : ∃ m : ℕ, 1 ≤ (2 : ℝ) ^ m * |x| := by
        refine ⟨k, ?_⟩
        have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
        have h1 : 1 ≤ (k : ℝ) * |x| := by
          rw [div_lt_iff₀ habs] at hk
          linarith
        nlinarith
      classical
      let m := Nat.find hreach
      have hm : 1 ≤ (2 : ℝ) ^ m * |x| := Nat.find_spec hreach
      rcases eq_or_ne m 0 with hm0 | hmne
      · refine ⟨0, ?_, ?_⟩
        · rw [hm0] at hm; linarith
        · simpa using hle1
      · obtain ⟨n, hmn⟩ := Nat.exists_eq_succ_of_ne_zero hmne
        have hnlt : ¬ (1 ≤ (2 : ℝ) ^ n * |x|) :=
          Nat.find_min hreach (by omega)
        push Not at hnlt
        refine ⟨n, ?_, hnlt.le⟩
        rw [hmn, pow_succ'] at hm
        linarith
    have habs_eq : |(2 : ℝ) ^ n * x| = (2 : ℝ) ^ n * |x| := by
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num) _)]
    have hterm : 0 < dyadicWeightTerm ψ₀ n x :=
      mul_pos (dyadicWeightCoeff_pos h0 hcont hid n)
        (lt_of_lt_of_le zero_lt_one (one_le_symBump_of_abs_mem (habs_eq ▸ hn1) (habs_eq ▸ hn2)))
    have hsum : dyadicWeightTerm ψ₀ n x ≤ ∑' m : ℕ, dyadicWeightTerm ψ₀ m x :=
      (summable_dyadicWeightTerm ψ₀ x).le_tsum n fun m _ ↦
        mul_nonneg (dyadicWeightCoeff_pos h0 hcont hid m).le (symBump_nonneg _)
    dsimp only [smoothEvenWeight]
    linarith [expNegInvGlue.nonneg (x ^ 2 - 1)]

/-- Asymptotic upper bound `smoothEvenWeight ψ₀ x ≤ 3 * (x * modulusInv ψ₀ x)` for `0 < x ≤ 1`. -/
theorem smoothEvenWeight_le_three_mul {ψ₀ : ℝ → ℝ} (h0 : ψ₀ 0 = 0)
    (hid : ∀ t ≥ 0, t ≤ ψ₀ t) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    smoothEvenWeight ψ₀ x ≤ 3 * (x * modulusInv ψ₀ x) := by
  have htail0 : expNegInvGlue (x ^ 2 - 1) = 0 :=
    expNegInvGlue.zero_of_nonpos (by nlinarith)
  rw [smoothEvenWeight, htail0, add_zero]
  have hmonInv : MonotoneOn (modulusInv ψ₀) (Ici 0) := monotoneOn_modulusInv h0 hid
  have hterm_le : ∀ n : ℕ, dyadicWeightTerm ψ₀ n x ≤
      if (1 / 4 : ℝ) < (2 : ℝ) ^ n * x ∧ (2 : ℝ) ^ n * x < 5 / 4 then
        x * modulusInv ψ₀ x else 0 := by
    intro n
    split_ifs with hwin
    · dsimp only [dyadicWeightTerm]
      have hb_le : symBump ((2 : ℝ) ^ n * x) ≤ symBumpDerivBound 0 :=
        (le_abs_self _).trans
          (by simpa [iteratedDeriv_zero] using norm_iteratedDeriv_symBump_le 0 ((2 : ℝ) ^ n * x))
      have hc_le : dyadicWeightCoeff ψ₀ n ≤
          ((1 / 2 : ℝ) ^ (n + 2) * modulusInv ψ₀ ((1 / 2 : ℝ) ^ (n + 2))) / symBumpDerivBound 0 :=
        min_le_right _ _
      have hstep : dyadicWeightCoeff ψ₀ n * symBump ((2 : ℝ) ^ n * x) ≤
          (1 / 2 : ℝ) ^ (n + 2) * modulusInv ψ₀ ((1 / 2 : ℝ) ^ (n + 2)) := by
        calc
          dyadicWeightCoeff ψ₀ n * symBump ((2 : ℝ) ^ n * x)
              ≤ (((1 / 2 : ℝ) ^ (n + 2) * modulusInv ψ₀ ((1 / 2 : ℝ) ^ (n + 2))) /
                  symBumpDerivBound 0) * symBumpDerivBound 0 :=
                mul_le_mul hc_le hb_le (symBump_nonneg _)
                  (div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
                    (le_csSup ⟨(1 / 2 : ℝ) ^ (n + 2), fun s hs ↦ (hid s hs.1).trans hs.2⟩
                      ⟨le_rfl, h0.trans_le (pow_nonneg (by norm_num) _)⟩))
                    (symBumpDerivBound_pos 0).le)
          _ = (1 / 2 : ℝ) ^ (n + 2) * modulusInv ψ₀ ((1 / 2 : ℝ) ^ (n + 2)) :=
                div_mul_cancel₀ _ (symBumpDerivBound_pos 0).ne'
      have hdyad_lt : (1 / 2 : ℝ) ^ (n + 2) < x := by
        have h1 := hwin.1
        rw [one_div, inv_pow]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := pow_pos (by norm_num) _
        rw [inv_lt_iff_one_lt_mul₀ hpos2]
        calc
          (1 : ℝ) = 4 * (1 / 4) := by norm_num
          _ < 4 * ((2 : ℝ) ^ n * x) := by linarith
          _ = x * (2 : ℝ) ^ (n + 2) := by rw [pow_add]; norm_num; ring
      have hinv_nonneg : 0 ≤ modulusInv ψ₀ ((1 / 2 : ℝ) ^ (n + 2)) :=
        le_csSup ⟨(1 / 2 : ℝ) ^ (n + 2), fun s hs ↦ (hid s hs.1).trans hs.2⟩
          ⟨le_rfl, h0.trans_le (pow_nonneg (by norm_num) _)⟩
      exact hstep.trans (mul_le_mul hdyad_lt.le
        (hmonInv (pow_nonneg (by norm_num) _) hx0.le hdyad_lt.le) hinv_nonneg hx0.le)
    · rw [not_and_or, not_lt, not_lt] at hwin
      have hzero : symBump ((2 : ℝ) ^ n * x) = 0 := by
        have habs : |(2 : ℝ) ^ n * x| = (2 : ℝ) ^ n * x :=
          abs_of_pos (mul_pos (pow_pos (by norm_num) _) hx0)
        rcases hwin with h1 | h2
        · exact symBump_eq_zero_of_abs_le (habs.symm ▸ h1)
        · exact symBump_eq_zero_of_abs_ge (habs.symm ▸ h2)
      simp [dyadicWeightTerm, hzero]
  by_cases hex : ∃ n : ℕ, (1 / 4 : ℝ) < (2 : ℝ) ^ n * x ∧ (2 : ℝ) ^ n * x < 5 / 4
  · classical
    let n₀ := Nat.find hex
    have hn₀ : (1 / 4 : ℝ) < (2 : ℝ) ^ n₀ * x ∧ (2 : ℝ) ^ n₀ * x < 5 / 4 := Nat.find_spec hex
    have hvanish : ∀ n : ℕ, n ∉ Finset.Ico n₀ (n₀ + 3) → dyadicWeightTerm ψ₀ n x = 0 := by
      intro n hn
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
      have hnotwin : ¬ ((1 / 4 : ℝ) < (2 : ℝ) ^ n * x ∧ (2 : ℝ) ^ n * x < 5 / 4) := by
        rcases hn with hlt | hge
        · intro hcond
          exact Nat.find_min hex hlt hcond
        · intro hcond
          have hpow : (2 : ℝ) ^ (n₀ + 3) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hge
          have h8 : (2 : ℝ) ^ (n₀ + 3) * x = 8 * ((2 : ℝ) ^ n₀ * x) := by
            rw [pow_add]; norm_num; ring
          have hmul : 8 * ((2 : ℝ) ^ n₀ * x) ≤ (2 : ℝ) ^ n * x := by
            nlinarith [hx0]
          linarith [hn₀.1, hcond.2]
      have hle0 := hterm_le n
      simp only [hnotwin, ↓reduceIte] at hle0
      exact le_antisymm hle0
        (mul_nonneg (dyadicWeightCoeff_nonneg ψ₀ n) (symBump_nonneg _))
    rw [tsum_eq_sum hvanish]
    have hle_sum : ∑ n ∈ Finset.Ico n₀ (n₀ + 3), dyadicWeightTerm ψ₀ n x ≤
        ∑ _ ∈ Finset.Ico n₀ (n₀ + 3), x * modulusInv ψ₀ x := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      refine (hterm_le n).trans ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hx0.le (le_csSup ⟨x, fun s hs ↦ (hid s hs.1).trans hs.2⟩
          ⟨le_rfl, h0.trans_le hx0.le⟩)
    simpa [Nat.add_sub_cancel_left] using hle_sum
  · have hzero : ∀ n : ℕ, dyadicWeightTerm ψ₀ n x = 0 := by
      intro n
      have hnotwin : ¬ ((1 / 4 : ℝ) < (2 : ℝ) ^ n * x ∧ (2 : ℝ) ^ n * x < 5 / 4) :=
        fun h ↦ hex ⟨n, h⟩
      have hle0 := hterm_le n
      simp only [hnotwin, ↓reduceIte] at hle0
      exact le_antisymm hle0
        (mul_nonneg (dyadicWeightCoeff_nonneg ψ₀ n) (symBump_nonneg _))
    simp only [hzero, tsum_zero]
    have hsup_nonneg : 0 ≤ modulusInv ψ₀ x := Real.sSup_nonneg fun _ ht ↦ ht.1
    exact mul_nonneg (by norm_num) (mul_nonneg hx0.le hsup_nonneg)

end SmoothSeriesAndWeight

end Papers.arxiv_2410_19805
