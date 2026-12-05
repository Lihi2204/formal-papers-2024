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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Time Blow-Up and Travelling-Wave Dichotomy for the Characteristic Model

This module formalizes Section 4 of `arXiv:2409.06378`, establishing the lifespan upper bound
`T(\varepsilon) \le C \varepsilon^{-(p-1)}` for classical solutions of the one-dimensional
characteristic derivative semilinear wave equation
$$
  u_{tt} - u_{xx} = |u_t \pm u_x|^{p-1}(u_t \pm u_x) \quad (p > 1), \qquad
  u(x, 0) = \varepsilon f(x), \quad u_t(x, 0^+) = \varepsilon g(x),
$$
whenever `\pm f'(x_0) + g(x_0) \ne 0` at some point `x_0 \in \mathbb{R}`, together with the global
travelling-wave solution `u(x, t) = \varepsilon f(x \mp t)` when `\pm f'(x) + g(x) = 0`
identically on `\mathbb{R}`.

## Main declarations

* `Papers.arxiv_2409_06378.WaveSign`: choice of characteristic sign (`plus` or `minus`) in
  `u_t \pm u_x`.
* `Papers.arxiv_2409_06378.IsSpecialWaveSol`: classical `C^2` solution predicate on
  `ℝ × [0, T]` for `u_{tt} - u_{xx} = |u_t ± u_x|^{p-1}(u_t ± u_x)`, with
  `isSpecialWaveSol_def`, `isSpecialWaveSol_iff`, `IsSpecialWaveSol.neg`, and
  `IsSpecialWaveSol.partialSnd_time_zero`.
* `Papers.arxiv_2409_06378.specialLifespan`: maximal existence time `T(\varepsilon)` in
  `ℝ≥0∞` for the characteristic model, with `specialLifespan_def`.
* `Papers.arxiv_2409_06378.not_exists_isSpecialWaveSol_of_gt`: finite-time blow-up theorem
  showing that no classical solution exists for `T > C * ε ^ (-(p - 1))` when
  `± f'(x₀) + g(x₀) ≠ 0`.
* `Papers.arxiv_2409_06378.specialLifespan_le`: upper bound `T(ε) ≤ C ε^{-(p - 1)}` on the
  lifespan.
* `Papers.arxiv_2409_06378.isSpecialWaveSol_travellingWave_of_null_data`: global-in-time
  classical travelling-wave solution `u(x, t) = ε f(x ∓ t)` for all `ε, T ∈ ℝ` when
  `± f'(x) + g(x) = 0` for every `x ∈ ℝ`.

## Source correspondence

* `main.tex` (Section 4, `arXiv:2409.06378`):
  * `\label{eq:special}`: `WaveSign`, `IsSpecialWaveSol`.
  * `\label{thm:special}`:
    `not_exists_isSpecialWaveSol_of_gt`.
  * Remark 4.1: `specialLifespan`, `specialLifespan_le`.
  * Remark 4.2: `isSpecialWaveSol_travellingWave_of_null_data`.
  * `\label{u_tpmu_x}`, `\label{blow-up_time}`: characteristic transport and ODE
    blow-up proof of `not_exists_isSpecialWaveSol_of_gt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_06378

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval ENNReal

/-! ### Characteristic sign and special wave equation -/

/-- Choice of characteristic sign `+` or `-` in the derivative nonlinearity
`|u_t ± u_x|^{p-1}(u_t ± u_x)`. -/
inductive WaveSign : Type
  | plus : WaveSign
  | minus : WaveSign
  deriving DecidableEq

/-- Real sign factor (`1` for `WaveSign.plus`, `-1` for `WaveSign.minus`). -/
def WaveSign.toReal : WaveSign → ℝ
  | .plus => 1
  | .minus => -1

@[simp]
theorem WaveSign.toReal_plus : WaveSign.plus.toReal = 1 := rfl

@[simp]
theorem WaveSign.toReal_minus : WaveSign.minus.toReal = -1 := rfl

@[simp]
theorem WaveSign.toReal_mul_self (σ : WaveSign) : σ.toReal * σ.toReal = 1 := by
  cases σ <;> norm_num

@[simp]
theorem WaveSign.toReal_sq (σ : WaveSign) : σ.toReal ^ 2 = 1 := by
  cases σ <;> norm_num

theorem WaveSign.toReal_ne_zero (σ : WaveSign) : σ.toReal ≠ 0 := by
  cases σ <;> norm_num

/-- A function `u : ℝ × ℝ → ℝ` is a classical (`C^2`) solution on `ℝ × [0, T]` of the
characteristic derivative semilinear wave equation
`u_{tt} - u_{xx} = |u_t ± u_x|^{p-1}(u_t ± u_x)` with Cauchy data
`u(x, 0) = ε * f x` and `u_t(x, 0^+) = ε * g x`. -/
def IsSpecialWaveSol (σ : WaveSign) (p ε T : ℝ) (f g : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      partialSnd (partialSnd u) (x, t) - partialFst (partialFst u) (x, t) =
        |partialSnd u (x, t) + σ.toReal * partialFst u (x, t)| ^ (p - 1) *
          (partialSnd u (x, t) + σ.toReal * partialFst u (x, t))) ∧
    (∀ x : ℝ, u (x, 0) = ε * f x ∧
      HasDerivWithinAt (fun t ↦ u (x, t)) (ε * g x) (Set.Ici 0) 0)

/-- Definitional unfolding of `IsSpecialWaveSol`. -/
theorem isSpecialWaveSol_def (σ : WaveSign) (p ε T : ℝ) (f g : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsSpecialWaveSol σ p ε T f g u =
      (ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          partialSnd (partialSnd u) (x, t) - partialFst (partialFst u) (x, t) =
            |partialSnd u (x, t) + σ.toReal * partialFst u (x, t)| ^ (p - 1) *
              (partialSnd u (x, t) + σ.toReal * partialFst u (x, t))) ∧
        (∀ x : ℝ, u (x, 0) = ε * f x ∧
          HasDerivWithinAt (fun t ↦ u (x, t)) (ε * g x) (Set.Ici 0) 0)) :=
  rfl

/-- Characterization of `IsSpecialWaveSol`. -/
@[simp, grind =]
theorem isSpecialWaveSol_iff {σ : WaveSign} {p ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsSpecialWaveSol σ p ε T f g u ↔
      ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          partialSnd (partialSnd u) (x, t) - partialFst (partialFst u) (x, t) =
            |partialSnd u (x, t) + σ.toReal * partialFst u (x, t)| ^ (p - 1) *
              (partialSnd u (x, t) + σ.toReal * partialFst u (x, t))) ∧
        (∀ x : ℝ, u (x, 0) = ε * f x ∧
          HasDerivWithinAt (fun t ↦ u (x, t)) (ε * g x) (Set.Ici 0) 0) :=
  Iff.rfl

/-- Odd symmetry of the characteristic nonlinear equation: if `u` is a classical solution with
amplitude `ε`, then `-u` is a classical solution with amplitude `-ε`. -/
theorem IsSpecialWaveSol.neg {σ : WaveSign} {p ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsSpecialWaveSol σ p ε T f g u) :
    IsSpecialWaveSol σ p (-ε) T f g (fun q ↦ -u q) := by
  refine ⟨hu.1.neg, ?_, ?_⟩
  · intro x t ht
    have h1 : partialSnd (partialSnd fun q ↦ -u q) (x, t) =
        -partialSnd (partialSnd u) (x, t) := by
      have : partialSnd (fun q ↦ -u q) = fun q ↦ -partialSnd u q := funext (partialSnd_neg u)
      rw [this, partialSnd_neg]
    have h2 : partialFst (partialFst fun q ↦ -u q) (x, t) =
        -partialFst (partialFst u) (x, t) := by
      have : partialFst (fun q ↦ -u q) = fun q ↦ -partialFst u q := funext (partialFst_neg u)
      rw [this, partialFst_neg]
    rw [h1, h2, partialSnd_neg, partialFst_neg]
    have hcomb : -partialSnd u (x, t) + σ.toReal * -partialFst u (x, t) =
        -(partialSnd u (x, t) + σ.toReal * partialFst u (x, t)) := by ring
    have hneg_eq : -partialSnd (partialSnd u) (x, t) - -partialFst (partialFst u) (x, t) =
        -(partialSnd (partialSnd u) (x, t) - partialFst (partialFst u) (x, t)) := by ring
    rw [hcomb, abs_neg, mul_neg, ← neg_mul, hneg_eq, hu.2.1 x t ht]
    ring
  · intro x
    refine ⟨?_, ?_⟩
    · simp [(hu.2.2 x).1]
    · convert (hu.2.2 x).2.neg using 1
      ring

/-- When `t ↦ u (x, t)` is differentiable at `0` on `ℝ`, the initial velocity condition gives
`partialSnd u (x, 0) = ε * g x`. -/
theorem IsSpecialWaveSol.partialSnd_time_zero {σ : WaveSign} {p ε T : ℝ} {f g : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsSpecialWaveSol σ p ε T f g u) (x : ℝ)
    (hdiff : DifferentiableAt ℝ (fun t ↦ u (x, t)) 0) :
    partialSnd u (x, 0) = ε * g x := by
  have h1 :=
    (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)
  have h2 := (hu.2.2 x).2.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [partialSnd_def, ← hdiff.hasDerivAt.deriv, ← h1, h2]

/-! ### Characteristic ODE blow-up lemma -/

private lemma ode_power_blowup_bound {p A T : ℝ} (hp : 1 < p) (hA : 0 < A) (hT : 0 < T)
    {U : ℝ → ℝ} (hU_cont : ContinuousOn U (Set.Icc 0 T))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt U (|U t| ^ (p - 1) * U t) t)
    (hU0 : U 0 = A) :
    T < A ^ (1 - p) / (p - 1) := by
  have hU_pos : ∀ t ∈ Set.Icc 0 T, 0 < U t := by
    by_contra! hnonpos
    obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hnonpos
    let S : Set ℝ := Set.Icc 0 T ∩ U ⁻¹' Set.Iic 0
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hU_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem, ht₀_le⟩
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hS_comp.exists_isLeast hS_ne
    have ht₁_le : U t₁ ≤ 0 := ht₁_mem.2
    have ht₁_pos : 0 < t₁ := by
      rcases lt_or_eq_of_le ht₁_mem.1.1 with hlt | heq
      · exact hlt
      · exfalso
        have : U 0 ≤ 0 := heq ▸ ht₁_le
        linarith [hU0]
    have hpos_before : ∀ s ∈ Set.Ico 0 t₁, 0 < U s := by
      intro s hs
      by_contra! hs_le
      have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hs_le⟩
      exact not_le_of_gt hs.2 (ht₁_min hs_mem)
    have hmono : MonotoneOn U (Set.Icc 0 t₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
        (hU_cont.mono (Set.Icc_subset_Icc_right ht₁_mem.1.2)) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hU_deriv s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hd := hU_deriv s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩
        rw [hd.deriv]
        have hUs := hpos_before s ⟨hs.1.le, hs.2⟩
        exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hUs.le
    have hle := hmono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
    linarith [hU0, ht₁_le]
  let W : ℝ → ℝ := fun t ↦ (U t) ^ (1 - p) / (1 - p)
  have h1p : 1 - p ≠ 0 := by linarith
  have hW_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt W 1 t := by
    intro t ht
    have hUt_pos : 0 < U t := hU_pos t ⟨ht.1.le, ht.2.le⟩
    have hdU : HasDerivAt U (U t ^ p) t := by
      convert hU_deriv t ht using 1
      rw [abs_of_pos hUt_pos, ← Real.rpow_add_one hUt_pos.ne']
      ring_nf
    have hdPow := hdU.rpow_const (p := 1 - p) (Or.inl hUt_pos.ne')
    convert hdPow.div_const (1 - p) using 1
    have hexp : (U t) ^ ((1 - p) - 1) * (U t ^ p) = 1 := by
      rw [← Real.rpow_add hUt_pos]
      have : (1 - p) - 1 + p = 0 := by ring
      rw [this, Real.rpow_zero]
    symm
    calc
      U t ^ p * (1 - p) * U t ^ (1 - p - 1) / (1 - p) =
          ((1 - p) * (U t ^ (1 - p - 1) * U t ^ p)) / (1 - p) := by ring
      _ = 1 := by rw [hexp, mul_one, div_self h1p]
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := by
    refine ContinuousOn.div_const ?_ (1 - p)
    exact hU_cont.rpow_const fun t ht ↦ Or.inl (hU_pos t ht).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hW_cont
    (fun t ht ↦ hW_deriv t ht) intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hftc
  have hUT_pos : 0 < (U T) ^ (1 - p) := Real.rpow_pos_of_pos (hU_pos T ⟨hT.le, le_rfl⟩) _
  change T = (U T) ^ (1 - p) / (1 - p) - (U 0) ^ (1 - p) / (1 - p) at hftc
  rw [hU0] at hftc
  have hrel : A ^ (1 - p) - (U T) ^ (1 - p) = (p - 1) * T := by
    have hmul := congrArg (fun z ↦ (1 - p) * z) hftc
    rw [mul_sub, mul_div_cancel₀ _ h1p, mul_div_cancel₀ _ h1p] at hmul
    linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [lt_div_iff₀ hp1, mul_comm]
  linarith

/-! ### Finite-time blow-up theorem (Theorem 4.1) and lifespan upper bound -/

/-- **Finite-time blow-up for the characteristic model (`thm:special`)**:
Let `p > 1`, `f ∈ C^2(ℝ)`, and `σ ∈ {plus, minus}`. If `σ.toReal * deriv f x₀ + g x₀ ≠ 0` at
some point `x₀ ∈ ℝ`, then with `C = |σ.toReal * deriv f x₀ + g x₀| ^ (1 - p) / (p - 1) > 0`,
no classical solution of `u_{tt} - u_{xx} = |u_t ± u_x|^{p-1}(u_t ± u_x)` exists on
`ℝ × [0, T]` whenever `T > C * ε ^ (-(p - 1))` (for any `ε > 0`). -/
theorem not_exists_isSpecialWaveSol_of_gt {σ : WaveSign} {p : ℝ} (hp : 1 < p)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x₀ : ℝ} (hdata : σ.toReal * deriv f x₀ + g x₀ ≠ 0) :
    ∃ C > 0, ∀ {ε T : ℝ}, 0 < ε → C * ε ^ (-(p - 1)) < T →
      ¬ ∃ u : ℝ × ℝ → ℝ, IsSpecialWaveSol σ p ε T f g u := by
  let M : ℝ := σ.toReal * deriv f x₀ + g x₀
  have hM_ne : M ≠ 0 := hdata
  have hM_abs_pos : 0 < |M| := abs_pos.mpr hM_ne
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨|M| ^ (1 - p) / (p - 1), div_pos (Real.rpow_pos_of_pos hM_abs_pos _) hp1, ?_⟩
  intro ε T hε hT ⟨u, hu⟩
  have hT_pos : 0 < T := by
    have hpos : 0 < |M| ^ (1 - p) / (p - 1) * ε ^ (-(p - 1)) :=
      mul_pos (div_pos (Real.rpow_pos_of_pos hM_abs_pos _) hp1) (Real.rpow_pos_of_pos hε _)
    linarith
  suffices hpos_case : ∀ {ε' : ℝ} {u' : ℝ × ℝ → ℝ},
      IsSpecialWaveSol σ p ε' T f g u' → ε' * M = |M| * ε →
      T < (|M| * ε) ^ (1 - p) / (p - 1) by
    have hbound : T < (|M| * ε) ^ (1 - p) / (p - 1) := by
      rcases lt_or_gt_of_ne hM_ne with hM_neg | hM_pos
      · refine hpos_case hu.neg ?_
        rw [abs_of_neg hM_neg]
        ring
      · refine hpos_case hu ?_
        rw [abs_of_pos hM_pos]
        ring
    have heq_const : (|M| * ε) ^ (1 - p) / (p - 1) =
        |M| ^ (1 - p) / (p - 1) * ε ^ (-(p - 1)) := by
      rw [Real.mul_rpow hM_abs_pos.le hε.le, show (1 - p : ℝ) = -(p - 1) by ring]
      ring
    linarith
  intro ε' u' hu' hε'M
  let U : ℝ → ℝ := fun t ↦
    partialSnd u' (x₀ - σ.toReal * t, t) + σ.toReal * partialFst u' (x₀ - σ.toReal * t, t)
  let V : ℝ → ℝ := fun t ↦
    fderivWithin ℝ u' (Set.univ ×ˢ Set.Icc 0 T) (x₀ - σ.toReal * t, t) (σ.toReal, 1)
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := isOpen_univ.prod isOpen_Ioo
  have hsub : (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T ⊆ (Set.univ : Set ℝ) ×ˢ Set.Icc 0 T :=
    Set.prod_mono_right Set.Ioo_subset_Icc_self
  have h12 : (1 : WithTop ℕ∞) + 1 = 2 := one_add_one_eq_two
  have hu'_c2_open : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u' (Set.univ ×ˢ Set.Ioo 0 T) := by
    rw [h12]
    exact hu'.1.mono hsub
  have h_ut_c1 : ContDiffOn ℝ 1 (partialSnd u') (Set.univ ×ˢ Set.Ioo 0 T) :=
    hu'_c2_open.partialSnd hopen
  have h_ux_c1 : ContDiffOn ℝ 1 (partialFst u') (Set.univ ×ˢ Set.Ioo 0 T) :=
    hu'_c2_open.partialFst hopen
  have hU_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt U (|U t| ^ (p - 1) * U t) t := by
    intro t ht
    let q : ℝ × ℝ := (x₀ - σ.toReal * t, t)
    have hq_mem : q ∈ Set.univ ×ˢ Set.Ioo 0 T := ⟨trivial, ht⟩
    have hcurve : HasDerivAt (fun s : ℝ ↦ (x₀ - σ.toReal * s, s)) (-σ.toReal, (1 : ℝ)) t := by
      simpa using (((hasDerivAt_id t).const_mul σ.toReal).const_sub x₀).prodMk (hasDerivAt_id t)
    have hd1 :=
      (h_ut_c1.hasFDerivAt_of_partial_real hopen hq_mem).comp_hasDerivAt_of_eq t hcurve rfl
    have hd2 :=
      (h_ux_c1.hasFDerivAt_of_partial_real hopen hq_mem).comp_hasDerivAt_of_eq t hcurve rfl
    have hcomb := hd1.add (hd2.const_mul σ.toReal)
    have hsymm : partialFst (partialSnd u') q = partialSnd (partialFst u') q :=
      partialFst_partialSnd_eq_partialSnd_partialFst hopen (hu'.1.mono hsub) hq_mem
    have hpde := hu'.2.1 (x₀ - σ.toReal * t) t ht
    have hcomb_eq :
        (partialFst (partialSnd u') q • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialSnd (partialSnd u') q • ContinuousLinearMap.snd ℝ ℝ ℝ) (-σ.toReal, 1) +
          σ.toReal *
            (partialFst (partialFst u') q • ContinuousLinearMap.fst ℝ ℝ ℝ +
              partialSnd (partialFst u') q • ContinuousLinearMap.snd ℝ ℝ ℝ) (-σ.toReal, 1) =
          |U t| ^ (p - 1) * U t := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_neg,
        ContinuousLinearMap.coe_snd', mul_one]
      rw [← hpde]
      linear_combination -partialFst (partialFst u') q * σ.toReal_mul_self - σ.toReal * hsymm
    rw [hcomb_eq] at hcomb
    exact hcomb
  have huniq : UniqueDiffOn ℝ ((Set.univ : Set ℝ) ×ˢ Set.Icc 0 T) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT_pos)
  have hV_cont : ContinuousOn V (Set.Icc 0 T) := by
    have hcurve_cont : Continuous (fun t : ℝ ↦ (x₀ - σ.toReal * t, t)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_id
    have hmaps : Set.MapsTo (fun t : ℝ ↦ (x₀ - σ.toReal * t, t))
        (Set.Icc 0 T) (Set.univ ×ˢ Set.Icc 0 T) := fun t ht ↦ ⟨trivial, ht⟩
    have hfderiv_cont : ContinuousOn (fderivWithin ℝ u' (Set.univ ×ˢ Set.Icc 0 T))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      hu'.1.continuousOn_fderivWithin huniq one_le_two
    exact (ContinuousLinearMap.apply ℝ ℝ (σ.toReal, (1 : ℝ))).continuous.comp_continuousOn
      (hfderiv_cont.comp hcurve_cont.continuousOn hmaps)
  have hV0 : V 0 = |M| * ε := by
    let L : ℝ × ℝ →L[ℝ] ℝ := fderivWithin ℝ u' (Set.univ ×ˢ Set.Icc 0 T) (x₀, 0)
    have hmem0 : (x₀, (0 : ℝ)) ∈ Set.univ ×ˢ Set.Icc 0 T := ⟨trivial, ⟨le_rfl, hT_pos.le⟩⟩
    have hdiff_u' : HasFDerivWithinAt u' L (Set.univ ×ˢ Set.Icc 0 T) (x₀, 0) :=
      ((hu'.1.differentiableOn two_ne_zero) (x₀, 0) hmem0).hasFDerivWithinAt
    have hL10 : L (1, 0) = ε' * deriv f x₀ := by
      have hhor : HasDerivAt (fun x : ℝ ↦ u' (x, 0)) (L (1, 0)) x₀ :=
        hdiff_u'.comp_hasDerivAt (t := Set.univ ×ˢ Set.Icc 0 T) x₀
          ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ 0))
          (Eventually.of_forall fun x ↦ ⟨trivial, ⟨le_rfl, hT_pos.le⟩⟩)
      have hfun : (fun x : ℝ ↦ u' (x, 0)) = fun x : ℝ ↦ ε' * f x :=
        funext fun x ↦ (hu'.2.2 x).1
      rw [hfun] at hhor
      have hf_diff : DifferentiableAt ℝ f x₀ :=
        (hf.contDiffAt.differentiableAt two_ne_zero)
      exact hhor.unique (hf_diff.hasDerivAt.const_mul ε')
    have hL01 : L (0, 1) = ε' * g x₀ := by
      have hvert_curve : HasDerivWithinAt (fun s : ℝ ↦ (x₀, s)) (0, (1 : ℝ)) (Set.Icc 0 T) 0 :=
        ((hasDerivAt_const (0 : ℝ) x₀).prodMk (hasDerivAt_id 0)).hasDerivWithinAt
      have hvert : HasDerivWithinAt (fun s : ℝ ↦ u' (x₀, s)) (L (0, 1)) (Set.Icc 0 T) 0 :=
        hdiff_u'.comp_hasDerivWithinAt 0 hvert_curve fun s hs ↦ ⟨trivial, hs⟩
      have hdata0 : HasDerivWithinAt (fun s : ℝ ↦ u' (x₀, s)) (ε' * g x₀) (Set.Icc 0 T) 0 :=
        (hu'.2.2 x₀).2.mono Set.Icc_subset_Ici_self
      have huniq0 : UniqueDiffWithinAt ℝ (Set.Icc 0 T) 0 :=
        (uniqueDiffOn_Icc hT_pos).uniqueDiffWithinAt ⟨le_rfl, hT_pos.le⟩
      rw [← hvert.derivWithin huniq0, ← hdata0.derivWithin huniq0]
    have hvec : (σ.toReal, (1 : ℝ)) = σ.toReal • (1, (0 : ℝ)) + (0, (1 : ℝ)) := by
      ext <;> simp
    have hV0_eq : V 0 = L (σ.toReal, 1) := by
      simp [V, L]
    rw [hV0_eq, hvec, map_add, map_smul, smul_eq_mul, hL10, hL01]
    calc
      σ.toReal * (ε' * deriv f x₀) + ε' * g x₀ = ε' * M := by
        dsimp [M]
        ring
      _ = |M| * ε := hε'M
  have hVU : ∀ t ∈ Set.Ioo 0 T, V t = U t := by
    intro t ht
    let q : ℝ × ℝ := (x₀ - σ.toReal * t, t)
    have hq_open : q ∈ Set.univ ×ˢ Set.Ioo 0 T := ⟨trivial, ht⟩
    have hfderiv_eq : fderivWithin ℝ u' (Set.univ ×ˢ Set.Icc 0 T) q = fderiv ℝ u' q :=
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hq_open) hsub)
    have hvec : (σ.toReal, (1 : ℝ)) = σ.toReal • (1, (0 : ℝ)) + (0, (1 : ℝ)) := by
      ext <;> simp
    have h1 : partialFst u' q = fderiv ℝ u' q (1, 0) :=
      (hu'.1.mono hsub).partialFst_eq_fderiv hopen one_le_two hq_open
    have h2 : partialSnd u' q = fderiv ℝ u' q (0, 1) :=
      (hu'.1.mono hsub).partialSnd_eq_fderiv hopen one_le_two hq_open
    dsimp [V, U, q]
    rw [hfderiv_eq, hvec, map_add, map_smul, smul_eq_mul, ← h1, ← h2]
    ring
  have hV_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt V (|V t| ^ (p - 1) * V t) t := by
    intro t ht
    rw [hVU t ht]
    exact (hU_deriv t ht).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hVU)
  exact ode_power_blowup_bound hp (mul_pos hM_abs_pos hε) hT_pos hV_cont hV_deriv hV0

/-- Maximal existence time (lifespan) `T(ε)` in `ℝ≥0∞` for classical solutions of the
characteristic model `u_{tt} - u_{xx} = |u_t ± u_x|^{p-1}(u_t ± u_x)`. -/
def specialLifespan (σ : WaveSign) (p ε : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ u, IsSpecialWaveSol σ p ε T f g u), ENNReal.ofReal T

/-- Definitional unfolding of `specialLifespan`. -/
theorem specialLifespan_def (σ : WaveSign) (p ε : ℝ) (f g : ℝ → ℝ) :
    specialLifespan σ p ε f g =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ u, IsSpecialWaveSol σ p ε T f g u), ENNReal.ofReal T :=
  rfl

/-- **Lifespan upper bound for the characteristic model (`rem:lifespan_special`, Remark 4.1)**:
if `p > 1`, `f ∈ C^2(ℝ)`, and `σ.toReal * deriv f x₀ + g x₀ ≠ 0` at some `x₀ ∈ ℝ`, then there exists
`C > 0` such that `specialLifespan σ p ε f g ≤ ENNReal.ofReal (C * ε ^ (-(p - 1)))` for all
`ε > 0`. -/
theorem specialLifespan_le {σ : WaveSign} {p : ℝ} (hp : 1 < p)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x₀ : ℝ} (hdata : σ.toReal * deriv f x₀ + g x₀ ≠ 0) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      specialLifespan σ p ε f g ≤ ENNReal.ofReal (C * ε ^ (-(p - 1))) := by
  obtain ⟨C, hC_pos, hbound⟩ := not_exists_isSpecialWaveSol_of_gt hp hf hdata
  refine ⟨C, hC_pos, fun {ε} hε ↦ ?_⟩
  rw [specialLifespan_def]
  refine iSup_le fun T ↦ iSup_le fun _ ↦ iSup_le fun hex ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hgt
  exact hbound hε hgt hex

/-! ### Global travelling-wave solution under null characteristic data (Remark 4.2) -/

/-- **Global travelling-wave solution under null characteristic data (Remark 4.2)**:
if `p > 1`, `f ∈ C^2(ℝ)`, and `σ.toReal * deriv f x + g x = 0` for all `x ∈ ℝ`, then for any
`ε, T ∈ ℝ`, the travelling wave `u(x, t) = ε * f (x - σ.toReal * t)` is a classical solution on
`ℝ × [0, T]` of `u_{tt} - u_{xx} = |u_t ± u_x|^{p-1}(u_t ± u_x)` with initial data
`u(x, 0) = ε * f x` and `u_t(x, 0^+) = ε * g x`. -/
theorem isSpecialWaveSol_travellingWave_of_null_data {σ : WaveSign} {p ε T : ℝ}
    {f g : ℝ → ℝ} (hp : 1 < p) (hf : ContDiff ℝ 2 f)
    (hnull : ∀ x : ℝ, σ.toReal * deriv f x + g x = 0) :
    IsSpecialWaveSol σ p ε T f g (fun q ↦ ε * f (q.1 - σ.toReal * q.2)) := by
  have _ := hp
  let u : ℝ × ℝ → ℝ := fun q ↦ ε * f (q.1 - σ.toReal * q.2)
  have hf1 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    rwa [one_add_one_eq_two]
  have hf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf_diff : Differentiable ℝ (deriv f) := hf1.deriv'.differentiable one_ne_zero
  have hu_fst : ∀ q : ℝ × ℝ, partialFst u q = ε * deriv f (q.1 - σ.toReal * q.2) := by
    intro q
    have hd_arg : HasDerivAt (fun x : ℝ ↦ x - σ.toReal * q.2) 1 q.1 :=
      (hasDerivAt_id q.1).sub_const (σ.toReal * q.2)
    have hd : HasDerivAt (fun x : ℝ ↦ u (x, q.2)) (ε * (deriv f (q.1 - σ.toReal * q.2) * 1)) q.1 :=
      ((hf_diff.differentiableAt.hasDerivAt).comp q.1 hd_arg).const_mul ε
    simpa [partialFst_def, u] using hd.deriv
  have hu_snd : ∀ q : ℝ × ℝ, partialSnd u q = -σ.toReal * ε * deriv f (q.1 - σ.toReal * q.2) := by
    intro q
    have hd_arg : HasDerivAt (fun t : ℝ ↦ q.1 - σ.toReal * t) (-σ.toReal) q.2 := by
      simpa using ((hasDerivAt_id q.2).const_mul σ.toReal).const_sub q.1
    have hd : HasDerivAt (fun t : ℝ ↦ u (q.1, t))
        (ε * (deriv f (q.1 - σ.toReal * q.2) * -σ.toReal)) q.2 :=
      ((hf_diff.differentiableAt.hasDerivAt).comp q.2 hd_arg).const_mul ε
    rw [partialSnd_def, hd.deriv]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.1 - σ.toReal * q.2) :=
      contDiff_fst.sub (contDiff_const.mul contDiff_snd)
    exact (contDiff_const.mul (hf.comp hlin)).contDiffOn
  · intro x t _
    have hu_fst_fn : partialFst u = fun q : ℝ × ℝ ↦ ε * deriv f (q.1 - σ.toReal * q.2) :=
      funext hu_fst
    have hu_snd_fn : partialSnd u = fun q : ℝ × ℝ ↦
        -σ.toReal * ε * deriv f (q.1 - σ.toReal * q.2) :=
      funext hu_snd
    have hxx : partialFst (partialFst u) (x, t) = ε * deriv (deriv f) (x - σ.toReal * t) := by
      rw [hu_fst_fn]
      have hd_arg : HasDerivAt (fun y : ℝ ↦ y - σ.toReal * t) 1 x :=
        (hasDerivAt_id x).sub_const (σ.toReal * t)
      have hd : HasDerivAt (fun y : ℝ ↦ ε * deriv f (y - σ.toReal * t))
          (ε * (deriv (deriv f) (x - σ.toReal * t) * 1)) x :=
        ((hdf_diff.differentiableAt.hasDerivAt).comp x hd_arg).const_mul ε
      simpa [partialFst_def] using hd.deriv
    have htt : partialSnd (partialSnd u) (x, t) = ε * deriv (deriv f) (x - σ.toReal * t) := by
      rw [hu_snd_fn]
      have hd_arg : HasDerivAt (fun s : ℝ ↦ x - σ.toReal * s) (-σ.toReal) t := by
        simpa using ((hasDerivAt_id t).const_mul σ.toReal).const_sub x
      have hd : HasDerivAt (fun s : ℝ ↦ -σ.toReal * ε * deriv f (x - σ.toReal * s))
          (-σ.toReal * ε * (deriv (deriv f) (x - σ.toReal * t) * -σ.toReal)) t :=
        ((hdf_diff.differentiableAt.hasDerivAt).comp t hd_arg).const_mul (-σ.toReal * ε)
      have hderiv_eq : partialSnd (fun q : ℝ × ℝ ↦ -σ.toReal * ε * deriv f (q.1 - σ.toReal * q.2))
          (x, t) = -σ.toReal * ε * (deriv (deriv f) (x - σ.toReal * t) * -σ.toReal) := hd.deriv
      rw [hderiv_eq]
      calc
        -σ.toReal * ε * (deriv (deriv f) (x - σ.toReal * t) * -σ.toReal) =
            (σ.toReal * σ.toReal) * (ε * deriv (deriv f) (x - σ.toReal * t)) := by ring
        _ = ε * deriv (deriv f) (x - σ.toReal * t) := by
          rw [σ.toReal_mul_self, one_mul]
    have hchar : partialSnd u (x, t) + σ.toReal * partialFst u (x, t) = 0 := by
      rw [hu_snd, hu_fst]
      dsimp
      ring
    rw [htt, hxx, hchar, sub_self, mul_zero]
  · intro x
    refine ⟨?_, ?_⟩
    · simp
    · have hd_arg : HasDerivAt (fun t : ℝ ↦ x - σ.toReal * t) (-σ.toReal) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ.toReal).const_sub x
      have hd : HasDerivAt (fun t : ℝ ↦ u (x, t))
          (ε * (deriv f (x - σ.toReal * 0) * -σ.toReal)) 0 :=
        ((hf_diff.differentiableAt.hasDerivAt).comp (0 : ℝ) hd_arg).const_mul ε
      have hval : ε * (deriv f (x - σ.toReal * 0) * -σ.toReal) = ε * g x := by
        have hg : g x = -σ.toReal * deriv f x := by linarith [hnull x]
        rw [mul_zero, sub_zero, hg]
        ring
      rw [hval] at hd
      exact hd.hasDerivWithinAt

end Papers.arxiv_2409_06378
