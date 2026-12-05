module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
   "Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of
   Richards' Equation", arXiv:2401.00171, https://arxiv.org/abs/2401.00171. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
"Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards'
Equation", arXiv:2401.00171 (v1), https://arxiv.org/abs/2401.00171. Original paper copyright (c)
2023 Fabio V. Difonzo, Sabrina F. Pellegrino, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_00171/README.md.
-/

public import Papers.arxiv_2401_00171.Model

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Maximum Principle, Counterexample, and Uniform Water-Content Bounds

This module formalizes Section 3, Lemma 3.1 (`\label{lm:maxprinc}`, `\eqref{eq:maxprinc}`) of
Difonzo and Pellegrino (arXiv:2401.00171v1) under standard Lean axioms, including:

1. **Counterexample to the unmodified `L²_w` inequality (`not_forall_maxPrinciple_L2w`)**:
   using the full gravity-driven equation `\eqref{eq:model}` with `δ = 1 / 2`, `T = 1`,
   `K(s) = 1 / 100`, `h_m = Real.arctan`, `θ⁰ = 0`, and a smooth concentrated source `S` on
   `[-1 / 400, 1 / 400]`, the unique classical solution violates `\eqref{eq:maxprinc}` at
   `z = 0, t = 1` because `‖S‖_{L²_w}` is tiny while `S(0) = 10` drives
   `θ(0, 1) > exp(1 / 2) * ‖S‖_{L²_w} + max(0, sup θ_0, sup θ_Z)`.
2. **Repaired nonlocal maximum principle (`maxPrinciple_diffusive_Linfty`, `[maxprinc2019]`)**:
   for the purely diffusive peridynamic operator `peridynamicDiffusiveOp` (dropping the `+z`
   gravity term in `H`) with `0 ≤ K`, monotone `h_m`, and continuous `S`, any classical diffusive
   solution on `[0, T]` satisfies the sharp linear bound and `exp(t / 2) * ‖S‖` bound, with
   non-vacuity via `existsUnique_classicalDiffusiveSolution`.
3. **Uniform water-content bound (`uniformBound_gravity_Linfty`)**:
   under bounded Lipschitz `(K, h_m)` with `0 ≤ K ≤ M_K` and monotone `h_m`, any
   `IsClassicalRichardsSolution` satisfies `|θ(z, t)| ≤ ‖θ₀‖ + t * (‖S‖ + 2 * M_K)` on
   `[-1, 1] × [0, T]`.

## Main declarations

* `Papers.arxiv_2401_00171.not_forall_maxPrinciple_L2w`: formal disproof of the
  unmodified `\eqref{eq:maxprinc}` inequality for `\eqref{eq:model}`.
* `Papers.arxiv_2401_00171.peridynamicDiffusiveOp` and
  `peridynamicDiffusiveOpCont`: purely diffusive peridynamic operator without the `+z` gravity term.
* `Papers.arxiv_2401_00171.IsClassicalDiffusiveSolution` and
  `existsUnique_classicalDiffusiveSolution`: classical diffusive solution predicate and global
  existence/uniqueness for bounded Lipschitz `(K, h_m)`.
* `Papers.arxiv_2401_00171.maxPrinciple_diffusive_Linfty` and
  `maxPrinciple_diffusive_exp_Linfty`: sharp linear and `exp(t / 2)` nonlocal maximum principles.
* `Papers.arxiv_2401_00171.uniformBound_gravity_Linfty`: uniform two-sided `L^∞`
  water-content bound for the full gravity-driven model `\eqref{eq:model}` (line 382).

## Source correspondence

* Section 3, Lemma 3.1 (`\label{lm:maxprinc}`, `\eqref{eq:maxprinc}`, lines 374–382):
  - Counterexample to unmodified `\eqref{eq:maxprinc}`: `not_forall_maxPrinciple_L2w`.
  - Repaired diffusive maximum principle: `peridynamicDiffusiveOp`,
    `existsUnique_classicalDiffusiveSolution`, `maxPrinciple_diffusive_Linfty`,
    `maxPrinciple_diffusive_exp_Linfty`.
  - Line 382 uniform boundedness under gravity: `uniformBound_gravity_Linfty`.
-/

@[expose] public section

open MeasureTheory intervalIntegral
open scoped Topology NNReal

namespace Papers.arxiv_2401_00171

/-! ### 1. Purely Diffusive Peridynamic Operator and Existence of Diffusive Solutions -/

/-- Purely diffusive peridynamic operator obtained from `peridynamicOp` by removing the `+z`
gravity term in `hydraulicPotential`, so that `H_diff(z') - H_diff(z) = h_m(u z') - h_m(u z)`. -/
noncomputable def peridynamicDiffusiveOp (δ : ℝ) (K h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ z' in (-1 : ℝ)..1,
    peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z)))

theorem peridynamicDiffusiveOp_def (δ : ℝ) (K h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) :
    peridynamicDiffusiveOp δ K h_m u z =
      ∫ z' in (-1 : ℝ)..1,
        peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z))) :=
  rfl

private theorem peridynamicOp_sub_peridynamicDiffusiveOp {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m u : ℝ → ℝ}
    (hK_int : IntervalIntegrable (fun z' ↦ K (u z')) volume (-1) 1)
    (hh_int : IntervalIntegrable (fun z' ↦ h_m (u z')) volume (-1) 1)
    (hKh_int : IntervalIntegrable (fun z' ↦ K (u z') * h_m (u z')) volume (-1) 1) (z : ℝ) :
    peridynamicOp δ K h_m u z - peridynamicDiffusiveOp δ K h_m u z =
      ∫ z' in (-1 : ℝ)..1,
        peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (z' - z)) := by
  have hker_bdd : ∀ x, |peridynamicKernel δ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ x)]
    exact peridynamicKernel_le_one hδ₀ hδ₁.le x
  have hker_meas : Measurable (fun z' ↦ peridynamicKernel δ (z' - z)) :=
    (measurable_peridynamicKernel hδ₀ hδ₁).comp (measurable_id.sub_const z)
  have hmul : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume (-1) 1 →
      IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) * g z') volume (-1) 1 := by
    intro g hg
    refine IntervalIntegrable.mono_fun hg ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hg
      rw [Set.uIoc_of_le (by norm_num)]
      exact hker_meas.aestronglyMeasurable.mul hg.1
    · filter_upwards with z'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hker_bdd (z' - z))
  have h_id_int : IntervalIntegrable (fun z' : ℝ ↦ z') volume (-1) 1 :=
    continuous_id.intervalIntegrable (-1) 1
  have hKid_int : IntervalIntegrable (fun z' ↦ K (u z') * z') volume (-1) 1 := by
    refine IntervalIntegrable.mono_fun hK_int ?_ ?_
    · have hK_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hK_int
      rw [Set.uIoc_of_le (by norm_num)]
      exact hK_on.1.mul continuous_id.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with z' hz'
      rw [Set.uIoc_of_le (by norm_num)] at hz'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hz'.1.le, hz'.2⟩)
  have h_op_int : IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) *
      ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z)))
      volume (-1) 1 := by
    have h_decomp_pt : ∀ z',
        peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 *
          (hydraulicPotential h_m u z' - hydraulicPotential h_m u z)) =
        ((peridynamicKernel δ (z' - z) * (K (u z') * (h_m (u z') + z')) +
          K (u z) * (peridynamicKernel δ (z' - z) * (h_m (u z') + z'))) -
          (h_m (u z) + z) * (peridynamicKernel δ (z' - z) * K (u z')) -
          K (u z) * (h_m (u z) + z) * (peridynamicKernel δ (z' - z) * 1)) / 2 := fun z' ↦ by
      rw [hydraulicPotential_def, hydraulicPotential_def]; ring
    simp_rw [h_decomp_pt]
    have hK_hz : IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) *
        (K (u z') * (h_m (u z') + z'))) volume (-1) 1 := by
      simpa only [mul_add] using hmul (hKh_int.add hKid_int)
    have h_hz := (hmul (hh_int.add h_id_int)).const_mul (K (u z))
    have h_K := (hmul hK_int).const_mul (h_m (u z) + z)
    have h_c := (hmul (intervalIntegrable_const (c := (1 : ℝ)))).const_mul
      (K (u z) * (h_m (u z) + z))
    exact (((hK_hz.add h_hz).sub h_K).sub h_c).div_const 2
  have h_diff_int : IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) *
      ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z)))) volume (-1) 1 := by
    have h_decomp_pt : ∀ z',
        peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z))) =
        ((peridynamicKernel δ (z' - z) * (K (u z') * h_m (u z')) +
          K (u z) * (peridynamicKernel δ (z' - z) * h_m (u z'))) -
          h_m (u z) * (peridynamicKernel δ (z' - z) * K (u z')) -
          K (u z) * h_m (u z) * (peridynamicKernel δ (z' - z) * 1)) / 2 := fun z' ↦ by ring
    simp_rw [h_decomp_pt]
    exact ((((hmul hKh_int).add ((hmul hh_int).const_mul (K (u z)))).sub
      ((hmul hK_int).const_mul (h_m (u z)))).sub
      ((hmul (intervalIntegrable_const (c := (1 : ℝ)))).const_mul (K (u z) * h_m (u z)))).div_const
        2
  rw [peridynamicOp_def, peridynamicDiffusiveOp_def, ← intervalIntegral.integral_sub h_op_int
    h_diff_int]
  refine intervalIntegral.integral_congr fun z' _ ↦ ?_
  rw [hydraulicPotential_def, hydraulicPotential_def]
  ring

private theorem continuousOn_gravityDrift {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K : ℝ → ℝ} (hK : Continuous K) {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) :
    ContinuousOn
      (fun z ↦ ∫ z' in (-1 : ℝ)..1,
        peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (z' - z)))
      (Set.Icc (-1 : ℝ) 1) := by
  have h_eq : ∀ z,
      (∫ z' in (-1 : ℝ)..1,
        peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (z' - z))) =
      peridynamicOp δ K (fun _ ↦ 0) u z := fun z ↦ by
    rw [peridynamicOp_def]
    refine intervalIntegral.integral_congr fun z' _ ↦ ?_
    simp [hydraulicPotential_def]
  simp_rw [h_eq]
  exact continuousOn_peridynamicOp hδ₀ hδ₁ hK continuous_const hu

/-- Continuity of `peridynamicDiffusiveOp δ K h_m u` on `[-1, 1]` for continuous `u`. -/
theorem continuousOn_peridynamicDiffusiveOp {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m : ℝ → ℝ} (hK : Continuous K) (hh : Continuous h_m)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) :
    ContinuousOn (peridynamicDiffusiveOp δ K h_m u) (Set.Icc (-1 : ℝ) 1) := by
  have hK_int : IntervalIntegrable (fun z' ↦ K (u z')) volume (-1) 1 :=
    (hK.comp_continuousOn hu).intervalIntegrable_of_Icc (by norm_num)
  have hh_int : IntervalIntegrable (fun z' ↦ h_m (u z')) volume (-1) 1 :=
    (hh.comp_continuousOn hu).intervalIntegrable_of_Icc (by norm_num)
  have hKh_int : IntervalIntegrable (fun z' ↦ K (u z') * h_m (u z')) volume (-1) 1 :=
    ((hK.comp_continuousOn hu).mul (hh.comp_continuousOn hu)).intervalIntegrable_of_Icc
      (by norm_num)
  have h_op := continuousOn_peridynamicOp hδ₀ hδ₁ hK hh hu
  have h_drift := continuousOn_gravityDrift hδ₀ hδ₁ hK hu
  refine (h_op.sub h_drift).congr fun z _ ↦ ?_
  have hsub := peridynamicOp_sub_peridynamicDiffusiveOp hδ₀ hδ₁ hK_int hh_int hKh_int z
  rw [Pi.sub_apply]
  linarith

/-- Lifted purely diffusive peridynamic operator on `C([-1, 1], ℝ)`. -/
noncomputable def peridynamicDiffusiveOpCont (δ : ℝ) (K h_m : ℝ → ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hK : Continuous K) (hh : Continuous h_m)
    (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun z := peridynamicDiffusiveOp δ K h_m (fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x)) z.1
  continuous_toFun := by
    have hu_cont : ContinuousOn (fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x))
        (Set.Icc (-1 : ℝ) 1) :=
      (u.continuous.comp continuous_projIcc).continuousOn
    exact (continuousOn_peridynamicDiffusiveOp hδ₀ hδ₁ hK hh hu_cont).domRestrict

@[simp]
theorem peridynamicDiffusiveOpCont_apply {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m : ℝ → ℝ} (hK : Continuous K) (hh : Continuous h_m)
    (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) (z : Set.Icc (-1 : ℝ) 1) :
    peridynamicDiffusiveOpCont δ K h_m hδ₀ hδ₁ hK hh u z =
      peridynamicDiffusiveOp δ K h_m (fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x)) z.1 := rfl

/-- Classical pointwise continuous solution predicate for the purely diffusive peridynamic equation
$\partial_t \theta = \mathcal{L}_{\mathrm{diff}}(\theta) + S$ on `[0, T]`. -/
def IsClassicalDiffusiveSolution (δ T : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) (hK : Continuous K) (hh : Continuous h_m)
    (S θ₀ : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (θ : C(Set.Icc 0 T, C(Set.Icc (-1 : ℝ) 1, ℝ))) : Prop :=
  (∃ hT : 0 ≤ T, θ ⟨0, ⟨le_rfl, hT⟩⟩ = θ₀) ∧
  ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
    HasDerivWithinAt (fun τ ↦ θ (Set.projIcc 0 T (le_trans ht.1 ht.2) τ))
      (peridynamicDiffusiveOpCont δ K h_m hδ₀ hδ₁ hK hh (θ ⟨t, ht⟩) + S) (Set.Icc 0 T) t

private theorem hasDerivWithinAt_Ici_of_Icc' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ} (ht : t ∈ Set.Ico a b) {g : ℝ → E} {g' : E}
    (hg : HasDerivWithinAt g g' (Set.Icc a b) t) : HasDerivWithinAt g g' (Set.Ici t) t := by
  have hmem : Set.Icc a b ∈ 𝓝[Set.Ioi t] t := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Iio b, Iio_mem_nhds ht.2, ?_⟩
    exact fun x ⟨hxb, htx⟩ ↦ ⟨le_trans ht.1 htx.le, hxb.le⟩
  exact (hg.mono_of_mem_nhdsWithin hmem).Ici_of_Ioi

private theorem peridynamicDiffusiveOp_abs_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {K h_m u : ℝ → ℝ} {M_K M_h : ℝ} (hM_K0 : 0 ≤ M_K) (hM_K : ∀ s, |K s| ≤ M_K)
    (hM_h : ∀ s, |h_m s| ≤ M_h) {z : ℝ} :
    |peridynamicDiffusiveOp δ K h_m u z| ≤ 2 * (M_K * (2 * M_h)) := by
  rw [peridynamicDiffusiveOp_def, ← Real.norm_eq_abs]
  have h_int_le :
      ‖∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) *
        ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z)))‖ ≤
        (M_K * (2 * M_h)) * |1 - (-1 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z' _ ↦ ?_
    have hker : |peridynamicKernel δ (z' - z)| ≤ 1 := by
      rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
      exact peridynamicKernel_le_one hδ₀ hδ₁ _
    have hK_ave : |(K (u z) + K (u z')) / 2| ≤ M_K := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), div_le_iff₀ two_pos]
      calc |K (u z) + K (u z')| ≤ |K (u z)| + |K (u z')| := abs_add_le _ _
        _ ≤ M_K * 2 := by linarith [hM_K (u z), hM_K (u z')]
    have hH_diff : |h_m (u z') - h_m (u z)| ≤ 2 * M_h := by
      calc |h_m (u z') - h_m (u z)| ≤ |h_m (u z')| + |h_m (u z)| := abs_sub _ _
        _ ≤ 2 * M_h := by linarith [hM_h (u z'), hM_h (u z)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |peridynamicKernel δ (z' - z)| *
          (|(K (u z) + K (u z')) / 2| * |h_m (u z') - h_m (u z)|)
      _ ≤ 1 * (M_K * (2 * M_h)) :=
          mul_le_mul hker (mul_le_mul hK_ave hH_diff (abs_nonneg _) hM_K0)
            (by positivity) zero_le_one
      _ = M_K * (2 * M_h) := one_mul _
  calc ‖∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) *
        ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z)))‖
    _ ≤ (M_K * (2 * M_h)) * |1 - (-1 : ℝ)| := h_int_le
    _ = 2 * (M_K * (2 * M_h)) := by norm_num; ring

private theorem peridynamicDiffusiveOp_pointwise_sub_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {K h_m : ℝ → ℝ} {M_K M_h : ℝ} {L_K L_h : ℝ≥0}
    (hM_K0 : 0 ≤ M_K) (hM_K : ∀ s, |K s| ≤ M_K) (hM_h : ∀ s, |h_m s| ≤ M_h)
    (hL_K : LipschitzWith L_K K) (hL_h : LipschitzWith L_h h_m)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {z : ℝ} :
    |peridynamicDiffusiveOp δ K h_m u z - peridynamicDiffusiveOp δ K h_m v z| ≤
      (2 * ((L_K : ℝ) * M_h + M_K * (L_h : ℝ))) * |u z - v z| +
        ((L_K : ℝ) * M_h + M_K * (L_h : ℝ)) * ∫ z' in (-1 : ℝ)..1, |u z' - v z'| := by
  let A : ℝ := (L_K : ℝ) * M_h + M_K * (L_h : ℝ)
  have hA0 : 0 ≤ A := by
    have hMh0 : 0 ≤ M_h := le_trans (abs_nonneg (h_m 0)) (hM_h 0)
    positivity
  have hker_le : ∀ z', |peridynamicKernel δ (z' - z)| ≤ 1 := fun z' ↦ by
    rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
    exact peridynamicKernel_le_one hδ₀ hδ₁ _
  have hint_fn : ∀ {w : ℝ → ℝ}, Continuous w →
      IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) *
        ((K (w z) + K (w z')) / 2 * (h_m (w z') - h_m (w z)))) volume (-1) 1 := by
    intro w hw
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    have hker_meas : Measurable (fun z' ↦ peridynamicKernel δ (z' - z)) := by
      have hset : MeasurableSet {x : ℝ | |x| ≤ 1} :=
        measurableSet_le continuous_abs.measurable measurable_const
      have h_norm : Measurable (normalizedInfluence δ) := by
        rw [show normalizedInfluence δ = fun x ↦ distributedInfluence δ x / |x| from
          funext (normalizedInfluence_def δ)]
        exact (continuous_distributedInfluence hδ₀).measurable.div continuous_abs.measurable
      exact (Measurable.ite hset h_norm measurable_const).comp (measurable_id.sub_const z)
    have h_cont : Continuous (fun z' ↦ (K (w z) + K (w z')) / 2 * (h_m (w z') - h_m (w z))) :=
      ((continuous_const.add (hL_K.continuous.comp hw)).div_const 2).mul
        ((hL_h.continuous.comp hw).sub continuous_const)
    refine ⟨hker_meas.aestronglyMeasurable.mul h_cont.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := M_K * (2 * M_h)) ?_⟩
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hK_ave : |(K (w z) + K (w z')) / 2| ≤ M_K := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), div_le_iff₀ two_pos]
      calc |K (w z) + K (w z')| ≤ |K (w z)| + |K (w z')| := abs_add_le _ _
        _ ≤ M_K * 2 := by linarith [hM_K (w z), hM_K (w z')]
    have hH_diff : |h_m (w z') - h_m (w z)| ≤ 2 * M_h := by
      calc |h_m (w z') - h_m (w z)| ≤ |h_m (w z')| + |h_m (w z)| := abs_sub _ _
        _ ≤ 2 * M_h := by linarith [hM_h (w z'), hM_h (w z)]
    calc |peridynamicKernel δ (z' - z)| * (|(K (w z) + K (w z')) / 2| * |h_m (w z') - h_m (w z)|)
      _ ≤ 1 * (M_K * (2 * M_h)) :=
          mul_le_mul (hker_le z') (mul_le_mul hK_ave hH_diff (abs_nonneg _) hM_K0)
            (by positivity) zero_le_one
      _ = M_K * (2 * M_h) := one_mul _
  have hint_u := hint_fn hu
  have hint_v := hint_fn hv
  have huv_int : IntervalIntegrable (fun z' ↦ |u z' - v z'|) volume (-1) 1 :=
    (hu.sub hv).abs.intervalIntegrable (-1) 1
  have h_integrand_le : ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
      |peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z))) -
       peridynamicKernel δ (z' - z) * ((K (v z) + K (v z')) / 2 * (h_m (v z') - h_m (v z)))| ≤
        A * |u z - v z| + A * |u z' - v z'| := by
    intro z' _
    have hK_u : |(K (u z) + K (u z')) / 2| ≤ M_K := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), div_le_iff₀ two_pos]
      calc |K (u z) + K (u z')| ≤ |K (u z)| + |K (u z')| := abs_add_le _ _
        _ ≤ M_K * 2 := by linarith [hM_K (u z), hM_K (u z')]
    have hH_v : |h_m (v z') - h_m (v z)| ≤ 2 * M_h := by
      calc |h_m (v z') - h_m (v z)| ≤ |h_m (v z')| + |h_m (v z)| := abs_sub _ _
        _ ≤ 2 * M_h := by linarith [hM_h (v z'), hM_h (v z)]
    have hK_lip : ∀ x y, |K x - K y| ≤ (L_K : ℝ) * |x - y| := fun x y ↦ by
      simpa [Real.dist_eq] using hL_K.dist_le_mul x y
    have hH_lip : ∀ x y, |h_m x - h_m y| ≤ (L_h : ℝ) * |x - y| := fun x y ↦ by
      simpa [Real.dist_eq] using hL_h.dist_le_mul x y
    have hK_diff : |(K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2| ≤
        ((L_K : ℝ) / 2) * (|u z - v z| + |u z' - v z'|) := by
      have heq : (K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2 =
          ((K (u z) - K (v z)) + (K (u z') - K (v z'))) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), div_le_iff₀ two_pos]
      calc |(K (u z) - K (v z)) + (K (u z') - K (v z'))|
        _ ≤ |K (u z) - K (v z)| + |K (u z') - K (v z')| := abs_add_le _ _
        _ ≤ (L_K : ℝ) * |u z - v z| + (L_K : ℝ) * |u z' - v z'| :=
            add_le_add (hK_lip _ _) (hK_lip _ _)
        _ = ((L_K : ℝ) / 2) * (|u z - v z| + |u z' - v z'|) * 2 := by ring
    have hH_diff : |(h_m (u z') - h_m (u z)) - (h_m (v z') - h_m (v z))| ≤
        (L_h : ℝ) * (|u z - v z| + |u z' - v z'|) := by
      have heq : (h_m (u z') - h_m (u z)) - (h_m (v z') - h_m (v z)) =
          (h_m (u z') - h_m (v z')) - (h_m (u z) - h_m (v z)) := by ring
      rw [heq]
      calc |(h_m (u z') - h_m (v z')) - (h_m (u z) - h_m (v z))|
        _ ≤ |h_m (u z') - h_m (v z')| + |h_m (u z) - h_m (v z)| := abs_sub _ _
        _ ≤ (L_h : ℝ) * |u z' - v z'| + (L_h : ℝ) * |u z - v z| :=
            add_le_add (hH_lip _ _) (hH_lip _ _)
        _ = (L_h : ℝ) * (|u z - v z| + |u z' - v z'|) := by ring
    have hfactor :
        peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z))) -
        peridynamicKernel δ (z' - z) * ((K (v z) + K (v z')) / 2 * (h_m (v z') - h_m (v z))) =
        peridynamicKernel δ (z' - z) *
          (((K (u z) + K (u z')) / 2) * ((h_m (u z') - h_m (u z)) - (h_m (v z') - h_m (v z))) +
           ((K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2) * (h_m (v z') - h_m (v z))) := by
      ring
    rw [hfactor, abs_mul]
    have h_inner :
        |((K (u z) + K (u z')) / 2) * ((h_m (u z') - h_m (u z)) - (h_m (v z') - h_m (v z))) +
          ((K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2) * (h_m (v z') - h_m (v z))| ≤
          A * |u z - v z| + A * |u z' - v z'| := by
      calc _ ≤ |(K (u z) + K (u z')) / 2| *
              |(h_m (u z') - h_m (u z)) - (h_m (v z') - h_m (v z))| +
            |(K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2| * |h_m (v z') - h_m (v z)| := by
            refine (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ M_K * ((L_h : ℝ) * (|u z - v z| + |u z' - v z'|)) +
            (((L_K : ℝ) / 2) * (|u z - v z| + |u z' - v z'|)) * (2 * M_h) :=
            add_le_add (mul_le_mul hK_u hH_diff (abs_nonneg _) hM_K0)
              (mul_le_mul hK_diff hH_v (abs_nonneg _) (by positivity))
        _ = A * |u z - v z| + A * |u z' - v z'| := by dsimp only [A]; ring
    exact (mul_le_mul (hker_le z') h_inner (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [peridynamicDiffusiveOp_def, peridynamicDiffusiveOp_def,
    ← intervalIntegral.integral_sub hint_u hint_v]
  calc |∫ z' in (-1 : ℝ)..1,
        (peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z))) -
         peridynamicKernel δ (z' - z) * ((K (v z) + K (v z')) / 2 * (h_m (v z') - h_m (v z))))|
    _ ≤ ∫ z' in (-1 : ℝ)..1,
        |peridynamicKernel δ (z' - z) * ((K (u z) + K (u z')) / 2 * (h_m (u z') - h_m (u z))) -
         peridynamicKernel δ (z' - z) * ((K (v z) + K (v z')) / 2 * (h_m (v z') - h_m (v z)))| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ z' in (-1 : ℝ)..1, (A * |u z - v z| + A * |u z' - v z'|) :=
        intervalIntegral.integral_mono_on (by norm_num) (hint_u.sub hint_v).abs
          (intervalIntegrable_const.add (huv_int.const_mul A)) h_integrand_le
    _ = 2 * A * |u z - v z| + A * ∫ z' in (-1 : ℝ)..1, |u z' - v z'| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (huv_int.const_mul A),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]; ring
    _ = (2 * ((L_K : ℝ) * M_h + M_K * (L_h : ℝ))) * |u z - v z| +
          ((L_K : ℝ) * M_h + M_K * (L_h : ℝ)) * ∫ z' in (-1 : ℝ)..1, |u z' - v z'| := rfl

/-- Global existence and uniqueness of classical solutions to the purely diffusive peridynamic
equation $\partial_t \theta = \mathcal{L}_{\mathrm{diff}}(\theta) + S$ on `[0, T]` when
`(K, h_m)` is bounded and globally Lipschitz (`0 < δ < 1`, `0 < T`). -/
theorem existsUnique_classicalDiffusiveSolution {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m]
    (S θ₀ : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ∃! θ : C(Set.Icc 0 T, C(Set.Icc (-1 : ℝ) 1, ℝ)),
      θ ⟨0, ⟨le_rfl, hT.le⟩⟩ = θ₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
        HasDerivWithinAt (fun τ ↦ θ (Set.projIcc 0 T hT.le τ))
          (peridynamicDiffusiveOpCont δ K h_m hδ₀ hδ₁ hKH.lip_K.choose_spec.continuous
            hKH.lip_hm.choose_spec.continuous (θ ⟨t, ht⟩) + S) (Set.Icc 0 T) t := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := hKH.bdd_K
  obtain ⟨M_h, hM_h0, hM_h⟩ := hKH.bdd_hm
  obtain ⟨L_K, hL_K⟩ := hKH.lip_K
  obtain ⟨L_h, hL_h⟩ := hKH.lip_hm
  let op := peridynamicDiffusiveOpCont δ K h_m hδ₀ hδ₁ hL_K.continuous hL_h.continuous
  let C_bd : ℝ := 2 * (M_K * (2 * M_h))
  have h_bd : ∀ u, ‖op u‖ ≤ C_bd := fun u ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ by
    rw [peridynamicDiffusiveOpCont_apply, Real.norm_eq_abs]
    exact peridynamicDiffusiveOp_abs_le hδ₀ hδ₁.le hM_K0 hM_K hM_h
  let A : ℝ := (L_K : ℝ) * M_h + M_K * (L_h : ℝ)
  have hA0 : 0 ≤ A := by positivity
  let L_lip : ℝ≥0 := ⟨4 * A, by positivity⟩
  have h_lip : LipschitzWith L_lip op := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [ContinuousMap.dist_le (mul_nonneg L_lip.coe_nonneg dist_nonneg)]
    intro z
    rw [peridynamicDiffusiveOpCont_apply, peridynamicDiffusiveOpCont_apply, Real.dist_eq]
    let u' : ℝ → ℝ := fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x)
    let v' : ℝ → ℝ := fun x ↦ v (Set.projIcc (-1) 1 (by norm_num) x)
    have hu' : Continuous u' := u.continuous.comp continuous_projIcc
    have hv' : Continuous v' := v.continuous.comp continuous_projIcc
    have hpt := peridynamicDiffusiveOp_pointwise_sub_le hδ₀ hδ₁.le hM_K0 hM_K hM_h hL_K hL_h
      hu' hv' (z := z.1)
    have h_pt_dist : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |u' x - v' x| ≤ dist u v := fun x hx ↦ by
      have heq : |u' x - v' x| = dist (u ⟨x, hx⟩) (v ⟨x, hx⟩) := by
        simp [u', v', Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx, Real.dist_eq]
      rw [heq]
      exact ContinuousMap.dist_le (dist_nonneg (α := C(Set.Icc (-1 : ℝ) 1, ℝ)) (x := u)) |>.mp
        le_rfl ⟨x, hx⟩
    have h_int_dist : ∫ z' in (-1 : ℝ)..1, |u' z' - v' z'| ≤ 2 * dist u v := by
      have huv_int : IntervalIntegrable (fun z' ↦ |u' z' - v' z'|) volume (-1) 1 :=
        (hu'.sub hv').abs.intervalIntegrable (-1) 1
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        huv_int intervalIntegrable_const h_pt_dist
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc ∫ z' in (-1 : ℝ)..1, |u' z' - v' z'| ≤ (1 - (-1 : ℝ)) * dist u v := hmono
        _ = 2 * dist u v := by ring
    calc |peridynamicDiffusiveOp δ K h_m u' z.1 - peridynamicDiffusiveOp δ K h_m v' z.1|
      _ ≤ (2 * A) * |u' z.1 - v' z.1| + A * ∫ z' in (-1 : ℝ)..1, |u' z' - v' z'| := hpt
      _ ≤ (2 * A) * dist u v + A * (2 * dist u v) :=
          add_le_add (mul_le_mul_of_nonneg_left (h_pt_dist z.1 z.2) (by positivity))
            (mul_le_mul_of_nonneg_left h_int_dist hA0)
      _ = (L_lip : ℝ) * dist u v := by
          change (2 * A) * dist u v + A * (2 * dist u v) = (4 * A) * dist u v; ring
  let f : ℝ → C(Set.Icc (-1 : ℝ) 1, ℝ) → C(Set.Icc (-1 : ℝ) 1, ℝ) := fun _ u ↦ op u + S
  let L_rhs : ℝ≥0 := ⟨C_bd + ‖S‖, by positivity⟩
  let a : ℝ≥0 := ⟨(C_bd + ‖S‖) * T, by positivity⟩
  have hpl : IsPicardLindelof f (⟨0, ⟨le_rfl, hT.le⟩⟩ : Set.Icc 0 T) θ₀ a 0 L_rhs L_lip :=
    { lipschitzOnWith := fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
        simpa [f, dist_eq_norm] using h_lip.dist_le_mul u v
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ u _ ↦ (norm_add_le (op u) S).trans (add_le_add (h_bd u) le_rfl)
      mul_max_le := by
        change (L_rhs : ℝ) * max (T - 0) (0 - 0) ≤ (a : ℝ) - 0
        simp only [sub_zero, max_eq_left hT.le, L_rhs, a]; rfl }
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_cont : ContinuousOn α (Set.Icc 0 T) :=
    HasDerivWithinAt.continuousOn fun t ht ↦ hα_deriv t ht
  let θ_sol : C(Set.Icc 0 T, C(Set.Icc (-1 : ℝ) 1, ℝ)) :=
    ⟨fun t ↦ α t.1, continuousOn_iff_continuous_domRestrict.mp hα_cont⟩
  have heq : Set.EqOn (fun τ ↦ θ_sol (Set.projIcc 0 T hT.le τ)) α (Set.Icc 0 T) := fun τ hτ ↦ by
    change α (Set.projIcc 0 T hT.le τ : Set.Icc 0 T).1 = α τ
    rw [Set.projIcc_of_mem hT.le hτ]
  refine ⟨θ_sol, ⟨hα0, fun t ht ↦ ((hα_deriv t ht).congr heq (heq ht)).congr_deriv rfl⟩,
    fun ψ ⟨hψ0, hψ_deriv⟩ ↦ ?_⟩
  ext1 t
  have hψ_ext : Set.EqOn (fun τ ↦ ψ (Set.projIcc 0 T hT.le τ))
      (fun τ ↦ θ_sol (Set.projIcc 0 T hT.le τ)) (Set.Icc 0 T) := by
    refine ODE_solution_unique (v := f) (K := L_lip) (a := 0) (b := T)
      (fun _ ↦ LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa [f, dist_eq_norm] using h_lip.dist_le_mul u v)
      (ψ.continuous.comp continuous_projIcc).continuousOn
      (fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
        simpa only [f, Set.projIcc_of_mem hT.le hτ_Icc] using
          hasDerivWithinAt_Ici_of_Icc' hτ (hψ_deriv τ hτ_Icc))
      (θ_sol.continuous.comp continuous_projIcc).continuousOn
      (fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
        have hd := ((hα_deriv τ hτ_Icc).congr heq (heq hτ_Icc)).congr_deriv
          (by change op (α τ) + S = f τ (θ_sol (Set.projIcc 0 T hT.le τ))
              rw [Set.projIcc_of_mem hT.le hτ_Icc]; rfl)
        exact hasDerivWithinAt_Ici_of_Icc' hτ hd)
      (by rw [Set.projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩, hψ0]; exact hα0.symm)
  simpa [Set.projIcc_of_mem hT.le t.2] using hψ_ext t.2

/-! ### 2. Repaired Nonlocal Maximum Principle (`[maxprinc2019]`) -/

private theorem hasDerivWithinAt_eval_of_continuousMap {s : Set ℝ} {t : ℝ}
    {g : ℝ → C(Set.Icc (-1 : ℝ) 1, ℝ)} {g' : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hg : HasDerivWithinAt g g' s t) (z : Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun τ ↦ g τ z) (g' z) s t := by
  have hev := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp_hasDerivWithinAt t hg
  exact hev

private theorem peridynamicDiffusiveOp_nonpos_at_max {δ : ℝ} (hδ₀ : 0 < δ) (_hδ₁ : δ ≤ 1)
    {K h_m : ℝ → ℝ} (hK_nonneg : ∀ s, 0 ≤ K s) (hh_mono : Monotone h_m)
    {u : C(Set.Icc (-1 : ℝ) 1, ℝ)} {z_max : Set.Icc (-1 : ℝ) 1}
    (hmax : ∀ y : Set.Icc (-1 : ℝ) 1, u y ≤ u z_max) :
    peridynamicDiffusiveOp δ K h_m (fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)) z_max.1 ≤
      0 := by
  let u' : ℝ → ℝ := fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)
  have h_integrand_nonpos : ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
      peridynamicKernel δ (z' - z_max.1) *
        ((K (u' z_max.1) + K (u' z')) / 2 * (h_m (u' z') - h_m (u' z_max.1))) ≤ 0 := by
    intro z' hz'
    have hker : 0 ≤ peridynamicKernel δ (z' - z_max.1) := peridynamicKernel_nonneg hδ₀ _
    have hK_ave : 0 ≤ (K (u' z_max.1) + K (u' z')) / 2 :=
      div_nonneg (add_nonneg (hK_nonneg _) (hK_nonneg _)) (by norm_num)
    have h_u_le : u' z' ≤ u' z_max.1 := by
      change u (Set.projIcc (-1) 1 (by norm_num) z') ≤ u (Set.projIcc (-1) 1 (by norm_num) z_max.1)
      rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hz',
        Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) z_max.2]
      exact hmax ⟨z', hz'⟩
    have hh_diff : h_m (u' z') - h_m (u' z_max.1) ≤ 0 := sub_nonpos.mpr (hh_mono h_u_le)
    exact mul_nonpos_of_nonneg_of_nonpos hker (mul_nonpos_of_nonneg_of_nonpos hK_ave hh_diff)
  rw [peridynamicDiffusiveOp_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine MeasureTheory.integral_nonpos_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
  exact h_integrand_nonpos z' ⟨hz'.1.le, hz'.2⟩

private theorem neg_one_mem_posTangentConeAt_Icc {T t_m : ℝ} (ht_pos : 0 < t_m)
    (ht_le : t_m ≤ T) : (-1 : ℝ) ∈ posTangentConeAt (Set.Icc 0 T) t_m := by
  refine mem_posTangentConeAt_of_frequently_mem ?_
  have h_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), t_m + r • (-1 : ℝ) ∈ Set.Icc 0 T := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Iio_mem_nhds ht_pos] with r hr hr_pos
    have hr' : r < t_m := hr
    have hr0 : 0 < r := hr_pos
    simp only [smul_eq_mul, mul_neg, mul_one]
    exact ⟨by linarith, by linarith⟩
  exact h_ev.frequently

/-- **Repaired Nonlocal Maximum Principle** (sharp linear-in-time `L^∞` form of Lemma 3.1,
`[maxprinc2019]`): for the purely diffusive peridynamic equation
`\partial_t θ(z, t) = \mathcal{L}_{\mathrm{diff}}(θ(\cdot, t))(z) + S(z)` on `(-1, 1) × (0, T]`
with `0 ≤ K`, monotone `h_m`, and `S : C([-1, 1], ℝ)`, any continuous classical diffusive solution
satisfies
`θ(z, t) ≤ t * ‖S‖ + max(sup_{(-1,1)} θ(·,0), sup_{(0,T]} θ(-1,·), sup_{(0,T]} θ(1,·))`
for all `t ∈ [0, T]` and `z ∈ [-1, 1]`. -/
theorem maxPrinciple_diffusive_Linfty {δ T : ℝ} (hδ₀ : 0 < δ) (_hδ₁ : δ ≤ 1) (_hT : 0 < T)
    {K h_m : ℝ → ℝ} (hK_nonneg : ∀ s, 0 ≤ K s) (hh_mono : Monotone h_m)
    (S : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (θ : ℝ → C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hθ_cont : ContinuousOn θ (Set.Icc 0 T))
    (hθ_eq : ∀ t ∈ Set.Ioc 0 T, ∀ z : Set.Icc (-1 : ℝ) 1, (z : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivWithinAt (fun τ ↦ θ τ z)
        (peridynamicDiffusiveOp δ K h_m
          (fun y ↦ θ t (Set.projIcc (-1) 1 (by norm_num) y)) z.1 + S z)
        (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ z : Set.Icc (-1 : ℝ) 1,
      θ t z ≤ t * ‖S‖ +
        max (sSup ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ 0 y) '' {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}))
          (max (sSup ((fun τ ↦ θ τ ⟨-1, by norm_num⟩) '' Set.Ioc 0 T))
            (sSup ((fun τ ↦ θ τ ⟨1, by norm_num⟩) '' Set.Ioc 0 T))) := by
  let M₀ : ℝ :=
    max (sSup ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ 0 y) '' {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}))
      (max (sSup ((fun τ ↦ θ τ ⟨-1, by norm_num⟩) '' Set.Ioc 0 T))
        (sSup ((fun τ ↦ θ τ ⟨1, by norm_num⟩) '' Set.Ioc 0 T)))
  have hbdd_init : BddAbove ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ 0 y) ''
      {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}) :=
    ⟨‖θ 0‖, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (θ 0) y)⟩
  have h_eval_cont : ∀ y : Set.Icc (-1 : ℝ) 1, ContinuousOn (fun τ ↦ θ τ y) (Set.Icc 0 T) :=
    fun y ↦ (continuous_eval_const y).comp_continuousOn hθ_cont
  have hbdd_left : BddAbove ((fun τ ↦ θ τ ⟨-1, by norm_num⟩) '' Set.Ioc 0 T) :=
    (isCompact_Icc.bddAbove_image (h_eval_cont ⟨-1, by norm_num⟩)).mono
      (Set.image_mono Set.Ioc_subset_Icc_self)
  have hbdd_right : BddAbove ((fun τ ↦ θ τ ⟨1, by norm_num⟩) '' Set.Ioc 0 T) :=
    (isCompact_Icc.bddAbove_image (h_eval_cont ⟨1, by norm_num⟩)).mono
      (Set.image_mono Set.Ioc_subset_Icc_self)
  have h_init_le : ∀ y : Set.Icc (-1 : ℝ) 1, (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 → θ 0 y ≤ M₀ :=
    fun y hy ↦ (le_csSup hbdd_init ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have h_init_all : ∀ y : Set.Icc (-1 : ℝ) 1, θ 0 y ≤ M₀ := by
    intro y
    by_cases hy : (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1
    · exact h_init_le y hy
    · have h_closure : y ∈ closure {w : Set.Icc (-1 : ℝ) 1 | (w : ℝ) ∈ Set.Ioo (-1 : ℝ) 1} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hy_Icc := y.2
        have h_half : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (half_pos hε) (by norm_num)
        by_cases hle0 : (y : ℝ) ≤ 0
        · refine ⟨⟨(y : ℝ) + min (ε / 2) (1 / 2), ⟨by linarith [hy_Icc.1],
            by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]⟩⟩,
            ⟨by linarith [hy_Icc.1], by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]⟩, ?_⟩
          simp only [Subtype.dist_eq, Real.dist_eq]
          rw [show (y : ℝ) - ((y : ℝ) + min (ε / 2) (1 / 2)) = -min (ε / 2) (1 / 2) by ring,
            abs_neg, abs_of_pos h_half]
          linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
        · refine ⟨⟨(y : ℝ) - min (ε / 2) (1 / 2), ⟨by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)],
            by linarith [hy_Icc.2]⟩⟩,
            ⟨by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)], by linarith [hy_Icc.2]⟩, ?_⟩
          simp only [Subtype.dist_eq, Real.dist_eq]
          rw [show (y : ℝ) - ((y : ℝ) - min (ε / 2) (1 / 2)) = min (ε / 2) (1 / 2) by ring,
            abs_of_pos h_half]
          linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
      exact (isClosed_le (θ 0).continuous continuous_const).closure_subset_iff.mpr
        (fun w hw ↦ h_init_le w hw) h_closure
  have h_left_le : ∀ τ ∈ Set.Ioc 0 T, θ τ ⟨-1, by norm_num⟩ ≤ M₀ := fun τ hτ ↦
    (le_csSup hbdd_left ⟨τ, hτ, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h_right_le : ∀ τ ∈ Set.Ioc 0 T, θ τ ⟨1, by norm_num⟩ ≤ M₀ := fun τ hτ ↦
    (le_csSup hbdd_right ⟨τ, hτ, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  suffices h_eps : ∀ ε > 0, ∀ t ∈ Set.Icc 0 T, ∀ z : Set.Icc (-1 : ℝ) 1,
      θ t z ≤ M₀ + t * (‖S‖ + ε) by
    intro t ht z
    have h_lim : Filter.Tendsto (fun ε : ℝ ↦ M₀ + t * (‖S‖ + ε)) (𝓝[>] 0)
        (𝓝 (M₀ + t * (‖S‖ + 0))) := by
      have h0 : Continuous (fun ε : ℝ ↦ M₀ + t * (‖S‖ + ε)) := by fun_prop
      exact h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ t z ≤ M₀ + t * (‖S‖ + ε) :=
      eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε t ht z
    have hle := ge_of_tendsto h_lim h_ev
    linarith
  intro ε hε
  by_contra! h_neg
  let W : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ := fun p ↦ θ p.1 p.2 - M₀ - p.1 * (‖S‖ + ε)
  have hW_cont : ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ) := by
    have h_eval_joint : ContinuousOn (fun p : ℝ × Set.Icc (-1 : ℝ) 1 ↦ θ p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
      have hθ_r : Continuous (fun t : Set.Icc 0 T ↦ θ t.1) :=
        continuousOn_iff_continuous_domRestrict.mp hθ_cont
      have h_comp : Continuous (fun q : Set.Icc 0 T × Set.Icc (-1 : ℝ) 1 ↦ (θ q.1.1) q.2) :=
        continuous_eval.comp (hθ_r.prodMap continuous_id)
      rw [continuousOn_iff_continuous_domRestrict]
      let e : ↥(Set.Icc 0 T ×ˢ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) →
          (Set.Icc 0 T × Set.Icc (-1 : ℝ) 1) :=
        fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2)
      have he_cont : Continuous e :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      exact h_comp.comp he_cont
    exact (h_eval_joint.sub continuousOn_const).sub (continuousOn_fst.mul continuousOn_const)
  have hK_compact : IsCompact (Set.Icc 0 T ×ˢ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨t_bad, ht_bad, z_bad, hz_bad⟩ := h_neg
  have h_ne : (Set.Icc 0 T ×ˢ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))).Nonempty :=
    ⟨(t_bad, z_bad), ⟨ht_bad, trivial⟩⟩
  obtain ⟨⟨t_m, z_m⟩, htm_mem, htm_max⟩ := hK_compact.exists_isMaxOn h_ne hW_cont
  have hW_pos : 0 < W (t_m, z_m) := by
    have h1 : 0 < W (t_bad, z_bad) := by dsimp [W]; linarith
    exact h1.trans_le (htm_max ⟨ht_bad, trivial⟩)
  have ht_m_pos : 0 < t_m := by
    by_contra hle
    have ht0 : t_m = 0 := le_antisymm (not_lt.mp hle) htm_mem.1.1
    subst ht0
    have h0 : W (0, z_m) ≤ 0 := by dsimp [W]; linarith [h_init_all z_m]
    linarith
  have ht_m_Ioc : t_m ∈ Set.Ioc 0 T := ⟨ht_m_pos, htm_mem.1.2⟩
  have hz_m_int : (z_m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne z_m.2.1 ?_, lt_of_le_of_ne z_m.2.2 ?_⟩
    · intro heq
      have hz_eq : z_m = ⟨-1, by norm_num⟩ := Subtype.ext heq.symm
      rw [hz_eq] at hW_pos
      have hbd : W (t_m, ⟨-1, by norm_num⟩) ≤ 0 := by
        dsimp [W]
        have := h_left_le t_m ht_m_Ioc
        nlinarith [norm_nonneg S]
      linarith
    · intro heq
      have hz_eq : z_m = ⟨1, by norm_num⟩ := Subtype.ext heq
      rw [hz_eq] at hW_pos
      have hbd : W (t_m, ⟨1, by norm_num⟩) ≤ 0 := by
        dsimp [W]
        have := h_right_le t_m ht_m_Ioc
        nlinarith [norm_nonneg S]
      linarith
  have h_space_max : ∀ y : Set.Icc (-1 : ℝ) 1, θ t_m y ≤ θ t_m z_m := fun y ↦ by
    have hle' : W (t_m, y) ≤ W (t_m, z_m) := htm_max ⟨htm_mem.1, trivial⟩
    dsimp only [W] at hle'
    linarith
  have h_op_nonpos :
      peridynamicDiffusiveOp δ K h_m
        (fun y ↦ θ t_m (Set.projIcc (-1) 1 (by norm_num) y)) z_m.1 ≤ 0 :=
    peridynamicDiffusiveOp_nonpos_at_max hδ₀ _hδ₁ hK_nonneg hh_mono h_space_max
  let φ : ℝ → ℝ := fun τ ↦ θ τ z_m - M₀ - τ * (‖S‖ + ε)
  have hφ_deriv : HasDerivWithinAt φ
      (peridynamicDiffusiveOp δ K h_m
        (fun y ↦ θ t_m (Set.projIcc (-1) 1 (by norm_num) y)) z_m.1 + S z_m - (‖S‖ + ε))
      (Set.Icc 0 T) t_m := by
    have h1 := (hθ_eq t_m ht_m_Ioc z_m hz_m_int).sub_const M₀
    have h2 := (hasDerivWithinAt_id t_m (Set.Icc 0 T)).mul_const (‖S‖ + ε)
    exact (h1.sub h2).congr_deriv (by ring)
  have hφ_max : IsMaxOn φ (Set.Icc 0 T) t_m := fun τ hτ ↦
    show W (τ, z_m) ≤ W (t_m, z_m) from htm_max ⟨hτ, trivial⟩
  have h_neg_one_cone : (-1 : ℝ) ∈ posTangentConeAt (Set.Icc 0 T) t_m :=
    neg_one_mem_posTangentConeAt_Icc ht_m_pos htm_mem.1.2
  have h_deriv_nonneg : 0 ≤
      peridynamicDiffusiveOp δ K h_m
        (fun y ↦ θ t_m (Set.projIcc (-1) 1 (by norm_num) y)) z_m.1 + S z_m - (‖S‖ + ε) := by
    have h := hφ_max.isLocalMaxOn.hasFDerivWithinAt_nonpos hφ_deriv.hasFDerivWithinAt
      h_neg_one_cone
    simpa [smul_eq_mul] using h
  have hS_le : S z_m ≤ ‖S‖ := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm S z_m)
  linarith

/-- Corollary of `maxPrinciple_diffusive_Linfty` in the exponential-prefactor form of
`\eqref{eq:maxprinc}` (`[maxprinc2019]`), using `t ≤ exp(t / 2)` for `t ≥ 0` and replacing the
missing `L²_w` source norm by `‖S‖_{C([-1, 1])}`. -/
theorem maxPrinciple_diffusive_exp_Linfty {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    {K h_m : ℝ → ℝ} (hK_nonneg : ∀ s, 0 ≤ K s) (hh_mono : Monotone h_m)
    (S : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (θ : ℝ → C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hθ_cont : ContinuousOn θ (Set.Icc 0 T))
    (hθ_eq : ∀ t ∈ Set.Ioc 0 T, ∀ z : Set.Icc (-1 : ℝ) 1, (z : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivWithinAt (fun τ ↦ θ τ z)
        (peridynamicDiffusiveOp δ K h_m
          (fun y ↦ θ t (Set.projIcc (-1) 1 (by norm_num) y)) z.1 + S z)
        (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ z : Set.Icc (-1 : ℝ) 1,
      θ t z ≤ Real.exp (t / 2) * ‖S‖ +
        max (sSup ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ 0 y) '' {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}))
          (max (sSup ((fun τ ↦ θ τ ⟨-1, by norm_num⟩) '' Set.Ioc 0 T))
            (sSup ((fun τ ↦ θ τ ⟨1, by norm_num⟩) '' Set.Ioc 0 T))) := by
  intro t ht z
  have hlin := maxPrinciple_diffusive_Linfty hδ₀ hδ₁ hT hK_nonneg hh_mono S θ hθ_cont hθ_eq t ht z
  have ht_exp : t ≤ Real.exp (t / 2) := by
    have hsq : Real.exp (t / 2) = Real.exp (t / 4) * Real.exp (t / 4) := by
      rw [← Real.exp_add]; ring_nf
    have hq : t / 4 + 1 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    have hq0 : 0 ≤ t / 4 + 1 := by linarith [ht.1]
    nlinarith [sq_nonneg (t / 4 - 1)]
  calc θ t z
    _ ≤ t * ‖S‖ + _ := hlin
    _ ≤ Real.exp (t / 2) * ‖S‖ + _ := by gcongr

/-! ### 3. Uniform Two-Sided `L^∞` Bound for the Full Gravity-Driven Model (Line 382) -/

/-- **Uniform Gravity-Driven Water-Content Bound** (line 382 of `richardsConvergence.tex`):
for any classical solution `θ` of the full gravity-driven peridynamic Richards equation
`\eqref{eq:model}` on `[0, T]` with `0 < δ < 1`, bounded Lipschitz constitutive laws `(K, h_m)`
satisfying `0 ≤ K s ≤ M_K` and monotone `h_m`, we have
`|θ(z, t)| ≤ ‖θ₀‖ + t * (‖S‖ + 2 * M_K)` for all `t ∈ [0, T]` and `z ∈ [-1, 1]`. -/
theorem uniformBound_gravity_Linfty {δ T M_K : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) (hK : Continuous K) (hh : Continuous h_m)
    (hK_bounds : ∀ s, 0 ≤ K s ∧ K s ≤ M_K) (hh_mono : Monotone h_m)
    (S θ₀ : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (θ : C(Set.Icc 0 T, C(Set.Icc (-1 : ℝ) 1, ℝ)))
    (hsol : IsClassicalRichardsSolution δ T hδ₀ hδ₁ K h_m hK hh S θ₀ θ) :
    ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (z : Set.Icc (-1 : ℝ) 1),
      |θ ⟨t, ht⟩ z| ≤ ‖θ₀‖ + t * (‖S‖ + 2 * M_K) := by
  have hM_K0 : 0 ≤ M_K := le_trans (hK_bounds 0).1 (hK_bounds 0).2
  have hθ₀_eq : θ ⟨0, ⟨le_rfl, hT.le⟩⟩ = θ₀ := by
    obtain ⟨_, h0⟩ := hsol.1
    exact h0
  let θ_ext : ℝ → C(Set.Icc (-1 : ℝ) 1, ℝ) := fun t ↦ θ (Set.projIcc 0 T hT.le t)
  have hθ_ext_cont : ContinuousOn θ_ext (Set.Icc 0 T) :=
    (θ.continuous.comp continuous_projIcc).continuousOn
  have h_drift_le : ∀ (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) (z : Set.Icc (-1 : ℝ) 1),
      |∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z.1) *
        ((K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
          K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2 * (z' - z.1))| ≤ 2 * M_K := by
    intro u z
    rw [← Real.norm_eq_abs]
    have h_int_le :
        ‖∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z.1) *
          ((K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
            K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2 * (z' - z.1))‖ ≤
          M_K * |1 - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z' _ ↦ ?_
      have hK_ave : |(K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
          K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2| ≤ M_K := by
        rw [abs_of_nonneg (div_nonneg (add_nonneg (hK_bounds _).1 (hK_bounds _).1) (by norm_num))]
        linarith [(hK_bounds (u (Set.projIcc (-1) 1 (by norm_num) z.1))).2,
          (hK_bounds (u (Set.projIcc (-1) 1 (by norm_num) z'))).2]
      have hker_dist : |peridynamicKernel δ (z' - z.1)| * |z' - z.1| ≤ 1 := by
        by_cases hle : |z' - z.1| ≤ 1
        · have hker : |peridynamicKernel δ (z' - z.1)| ≤ 1 := by
            rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
            exact peridynamicKernel_le_one hδ₀ hδ₁.le _
          calc |peridynamicKernel δ (z' - z.1)| * |z' - z.1| ≤ 1 * 1 :=
                mul_le_mul hker hle (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · have hker0 : peridynamicKernel δ (z' - z.1) = 0 := by
            rw [peridynamicKernel_def, ite_eq_right_iff]
            exact fun h ↦ absurd h hle
          simp [hker0]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |peridynamicKernel δ (z' - z.1)| *
            (|(K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
              K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2| * |z' - z.1|)
        _ = (|peridynamicKernel δ (z' - z.1)| * |z' - z.1|) *
              |(K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
                K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2| := by ring
        _ ≤ 1 * M_K := mul_le_mul hker_dist hK_ave (abs_nonneg _) zero_le_one
        _ = M_K := one_mul _
    calc ‖∫ z' in (-1 : ℝ)..1, _‖ ≤ M_K * |1 - (-1 : ℝ)| := h_int_le
      _ = 2 * M_K := by norm_num; ring
  have h_op_decomp : ∀ (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) (z : Set.Icc (-1 : ℝ) 1),
      peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh u z =
        peridynamicDiffusiveOp δ K h_m (fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)) z.1 +
        ∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z.1) *
          ((K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
            K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2 * (z' - z.1)) := by
    intro u z
    let u' : ℝ → ℝ := fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)
    have hu' : ContinuousOn u' (Set.Icc (-1 : ℝ) 1) :=
      (u.continuous.comp continuous_projIcc).continuousOn
    have hK_int : IntervalIntegrable (fun z' ↦ K (u' z')) volume (-1) 1 :=
      (hK.comp_continuousOn hu').intervalIntegrable_of_Icc (by norm_num)
    have hh_int : IntervalIntegrable (fun z' ↦ h_m (u' z')) volume (-1) 1 :=
      (hh.comp_continuousOn hu').intervalIntegrable_of_Icc (by norm_num)
    have hKh_int : IntervalIntegrable (fun z' ↦ K (u' z') * h_m (u' z')) volume (-1) 1 :=
      ((hK.comp_continuousOn hu').mul (hh.comp_continuousOn hu')).intervalIntegrable_of_Icc
        (by norm_num)
    have hsub := peridynamicOp_sub_peridynamicDiffusiveOp hδ₀ hδ₁ hK_int hh_int hKh_int z.1
    rw [peridynamicOpCont_apply]
    linarith
  have h_W_cont : ∀ (g : ℝ → C(Set.Icc (-1 : ℝ) 1, ℝ)), ContinuousOn g (Set.Icc 0 T) →
      ∀ (C₀ C₁ : ℝ), ContinuousOn (fun p : ℝ × Set.Icc (-1 : ℝ) 1 ↦ g p.1 p.2 - C₀ - p.1 * C₁)
        (Set.Icc 0 T ×ˢ Set.univ) := by
    intro g hg C₀ C₁
    have hg_r : Continuous (fun t : Set.Icc 0 T ↦ g t.1) :=
      continuousOn_iff_continuous_domRestrict.mp hg
    have h_comp : Continuous (fun q : Set.Icc 0 T × Set.Icc (-1 : ℝ) 1 ↦ (g q.1.1) q.2) :=
      continuous_eval.comp (hg_r.prodMap continuous_id)
    let e : ↥(Set.Icc 0 T ×ˢ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) →
        (Set.Icc 0 T × Set.Icc (-1 : ℝ) 1) := fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2)
    have he_cont : Continuous e :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have h_eval : ContinuousOn (fun p : ℝ × Set.Icc (-1 : ℝ) 1 ↦ g p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      continuousOn_iff_continuous_domRestrict.mpr (h_comp.comp he_cont)
    exact (h_eval.sub continuousOn_const).sub (continuousOn_fst.mul continuousOn_const)
  have h_upper : ∀ ε > 0, ∀ t ∈ Set.Icc 0 T, ∀ z : Set.Icc (-1 : ℝ) 1,
      θ_ext t z ≤ ‖θ₀‖ + t * (‖S‖ + 2 * M_K + ε) := by
    intro ε hε
    by_contra! h_neg
    let W : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ :=
      fun p ↦ θ_ext p.1 p.2 - ‖θ₀‖ - p.1 * (‖S‖ + 2 * M_K + ε)
    obtain ⟨t_bad, ht_bad, z_bad, hz_bad⟩ := h_neg
    obtain ⟨⟨t_m, z_m⟩, htm_mem, htm_max⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      ⟨(t_bad, z_bad), ⟨ht_bad, trivial⟩⟩ (h_W_cont θ_ext hθ_ext_cont _ _)
    have hW_pos : 0 < W (t_m, z_m) :=
      (show 0 < W (t_bad, z_bad) by dsimp [W]; linarith).trans_le (htm_max ⟨ht_bad, trivial⟩)
    have ht_m_pos : 0 < t_m := by
      by_contra hle
      have ht0 : t_m = 0 := le_antisymm (not_lt.mp hle) htm_mem.1.1
      subst ht0
      have hθ0_le : θ_ext 0 z_m ≤ ‖θ₀‖ := by
        have h_eq0 : θ_ext 0 = θ₀ := by
          dsimp only [θ_ext]; rw [Set.projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩]; exact hθ₀_eq
        rw [h_eq0]
        exact (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm θ₀ z_m)
      have h0 : W (0, z_m) ≤ 0 := by dsimp [W]; linarith
      linarith
    have h_space_max : ∀ y : Set.Icc (-1 : ℝ) 1, θ_ext t_m y ≤ θ_ext t_m z_m := fun y ↦ by
      have hle' : W (t_m, y) ≤ W (t_m, z_m) := htm_max ⟨htm_mem.1, trivial⟩
      dsimp only [W] at hle'; linarith
    have h_diff_nonpos :
        peridynamicDiffusiveOp δ K h_m
          (fun y ↦ θ_ext t_m (Set.projIcc (-1) 1 (by norm_num) y)) z_m.1 ≤ 0 :=
      peridynamicDiffusiveOp_nonpos_at_max hδ₀ hδ₁.le (fun s ↦ (hK_bounds s).1) hh_mono
        h_space_max
    have hθ_deriv := hasDerivWithinAt_eval_of_continuousMap (hsol.2 t_m htm_mem.1) z_m
    have hθ_deriv' : HasDerivWithinAt (fun τ ↦ θ_ext τ z_m)
        (peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh (θ_ext t_m) z_m + S z_m)
        (Set.Icc 0 T) t_m := by
      simpa only [θ_ext, Set.projIcc_of_mem hT.le htm_mem.1, ContinuousMap.add_apply] using hθ_deriv
    let φ : ℝ → ℝ := fun τ ↦ θ_ext τ z_m - ‖θ₀‖ - τ * (‖S‖ + 2 * M_K + ε)
    have hφ_deriv : HasDerivWithinAt φ
        (peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh (θ_ext t_m) z_m + S z_m -
          (‖S‖ + 2 * M_K + ε)) (Set.Icc 0 T) t_m :=
      ((hθ_deriv'.sub_const ‖θ₀‖).sub ((hasDerivWithinAt_id t_m (Set.Icc 0 T)).mul_const
        (‖S‖ + 2 * M_K + ε))).congr_deriv (by ring)
    have hφ_max : IsMaxOn φ (Set.Icc 0 T) t_m := fun τ hτ ↦
      show W (τ, z_m) ≤ W (t_m, z_m) from htm_max ⟨hτ, trivial⟩
    have h_neg_one_cone : (-1 : ℝ) ∈ posTangentConeAt (Set.Icc 0 T) t_m :=
      neg_one_mem_posTangentConeAt_Icc ht_m_pos htm_mem.1.2
    have h_deriv_nonneg : 0 ≤
        peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh (θ_ext t_m) z_m + S z_m -
          (‖S‖ + 2 * M_K + ε) := by
      have h := hφ_max.isLocalMaxOn.hasFDerivWithinAt_nonpos hφ_deriv.hasFDerivWithinAt
        h_neg_one_cone
      simpa [smul_eq_mul] using h
    have h_decomp := h_op_decomp (θ_ext t_m) z_m
    have h_drift := (le_abs_self _).trans (h_drift_le (θ_ext t_m) z_m)
    have hS_le : S z_m ≤ ‖S‖ := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm S z_m)
    linarith
  have h_lower : ∀ ε > 0, ∀ t ∈ Set.Icc 0 T, ∀ z : Set.Icc (-1 : ℝ) 1,
      -(‖θ₀‖ + t * (‖S‖ + 2 * M_K + ε)) ≤ θ_ext t z := by
    intro ε hε
    by_contra! h_neg
    let W : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ :=
      fun p ↦ (-θ_ext p.1 p.2) - ‖θ₀‖ - p.1 * (‖S‖ + 2 * M_K + ε)
    have h_neg_cont : ContinuousOn (fun t ↦ -θ_ext t) (Set.Icc 0 T) := hθ_ext_cont.neg
    obtain ⟨t_bad, ht_bad, z_bad, hz_bad⟩ := h_neg
    obtain ⟨⟨t_m, z_m⟩, htm_mem, htm_max⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      ⟨(t_bad, z_bad), ⟨ht_bad, trivial⟩⟩ (h_W_cont (fun t ↦ -θ_ext t) h_neg_cont _ _)
    have hW_pos : 0 < W (t_m, z_m) :=
      (show 0 < W (t_bad, z_bad) by dsimp [W]; linarith).trans_le (htm_max ⟨ht_bad, trivial⟩)
    have ht_m_pos : 0 < t_m := by
      by_contra hle
      have ht0 : t_m = 0 := le_antisymm (not_lt.mp hle) htm_mem.1.1
      subst ht0
      have hθ0_le : -θ_ext 0 z_m ≤ ‖θ₀‖ := by
        have h_eq0 : θ_ext 0 = θ₀ := by
          dsimp only [θ_ext]; rw [Set.projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩]; exact hθ₀_eq
        rw [h_eq0]
        exact (neg_le_abs _).trans (ContinuousMap.norm_coe_le_norm θ₀ z_m)
      have h0 : W (0, z_m) ≤ 0 := by dsimp [W]; linarith
      linarith
    have h_space_min : ∀ y : Set.Icc (-1 : ℝ) 1, θ_ext t_m z_m ≤ θ_ext t_m y := fun y ↦ by
      have hle' : W (t_m, y) ≤ W (t_m, z_m) := htm_max ⟨htm_mem.1, trivial⟩
      dsimp only [W] at hle'; linarith
    have h_diff_nonneg :
        0 ≤ peridynamicDiffusiveOp δ K h_m
          (fun y ↦ θ_ext t_m (Set.projIcc (-1) 1 (by norm_num) y)) z_m.1 := by
      let u' : ℝ → ℝ := fun y ↦ θ_ext t_m (Set.projIcc (-1) 1 (by norm_num) y)
      rw [peridynamicDiffusiveOp_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine MeasureTheory.integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
      have hker : 0 ≤ peridynamicKernel δ (z' - z_m.1) := peridynamicKernel_nonneg hδ₀ _
      have hK_ave : 0 ≤ (K (u' z_m.1) + K (u' z')) / 2 :=
        div_nonneg (add_nonneg (hK_bounds _).1 (hK_bounds _).1) (by norm_num)
      have h_le : u' z_m.1 ≤ u' z' := by
        change θ_ext t_m (Set.projIcc (-1) 1 (by norm_num) z_m.1) ≤
          θ_ext t_m (Set.projIcc (-1) 1 (by norm_num) z')
        rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) z_m.2,
          Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ⟨hz'.1.le, hz'.2⟩]
        exact h_space_min ⟨z', ⟨hz'.1.le, hz'.2⟩⟩
      exact mul_nonneg hker (mul_nonneg hK_ave (sub_nonneg.mpr (hh_mono h_le)))
    have hθ_deriv := hasDerivWithinAt_eval_of_continuousMap (hsol.2 t_m htm_mem.1) z_m
    have hθ_deriv' : HasDerivWithinAt (fun τ ↦ θ_ext τ z_m)
        (peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh (θ_ext t_m) z_m + S z_m)
        (Set.Icc 0 T) t_m := by
      simpa only [θ_ext, Set.projIcc_of_mem hT.le htm_mem.1, ContinuousMap.add_apply] using hθ_deriv
    let φ : ℝ → ℝ := fun τ ↦ (-θ_ext τ z_m) - ‖θ₀‖ - τ * (‖S‖ + 2 * M_K + ε)
    have hφ_deriv : HasDerivWithinAt φ
        (-(peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh (θ_ext t_m) z_m + S z_m) -
          (‖S‖ + 2 * M_K + ε)) (Set.Icc 0 T) t_m :=
      (((hθ_deriv'.neg).sub_const ‖θ₀‖).sub ((hasDerivWithinAt_id t_m (Set.Icc 0 T)).mul_const
        (‖S‖ + 2 * M_K + ε))).congr_deriv (by ring)
    have hφ_max : IsMaxOn φ (Set.Icc 0 T) t_m := fun τ hτ ↦
      show W (τ, z_m) ≤ W (t_m, z_m) from htm_max ⟨hτ, trivial⟩
    have h_neg_one_cone : (-1 : ℝ) ∈ posTangentConeAt (Set.Icc 0 T) t_m :=
      neg_one_mem_posTangentConeAt_Icc ht_m_pos htm_mem.1.2
    have h_deriv_nonneg : 0 ≤
        -(peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh (θ_ext t_m) z_m + S z_m) -
          (‖S‖ + 2 * M_K + ε) := by
      have h := hφ_max.isLocalMaxOn.hasFDerivWithinAt_nonpos hφ_deriv.hasFDerivWithinAt
        h_neg_one_cone
      simpa [smul_eq_mul] using h
    have h_decomp := h_op_decomp (θ_ext t_m) z_m
    have h_drift := (neg_le_abs _).trans (h_drift_le (θ_ext t_m) z_m)
    have hS_le : -S z_m ≤ ‖S‖ := (neg_le_abs _).trans (ContinuousMap.norm_coe_le_norm S z_m)
    linarith
  intro t ht z
  have h_lim : Filter.Tendsto (fun ε : ℝ ↦ ‖θ₀‖ + t * (‖S‖ + 2 * M_K + ε)) (𝓝[>] 0)
      (𝓝 (‖θ₀‖ + t * (‖S‖ + 2 * M_K + 0))) := by
    have h0 : Continuous (fun ε : ℝ ↦ ‖θ₀‖ + t * (‖S‖ + 2 * M_K + ε)) := by fun_prop
    exact h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_up : θ ⟨t, ht⟩ z ≤ ‖θ₀‖ + t * (‖S‖ + 2 * M_K) := by
    have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ⟨t, ht⟩ z ≤ ‖θ₀‖ + t * (‖S‖ + 2 * M_K + ε) :=
      eventually_nhdsWithin_of_forall fun ε hε ↦ by
        simpa only [θ_ext, Set.projIcc_of_mem hT.le ht] using h_upper ε hε t ht z
    have hle := ge_of_tendsto h_lim h_ev
    linarith
  have h_lo : -(‖θ₀‖ + t * (‖S‖ + 2 * M_K)) ≤ θ ⟨t, ht⟩ z := by
    have h_lim_neg : Filter.Tendsto (fun ε : ℝ ↦ -(‖θ₀‖ + t * (‖S‖ + 2 * M_K + ε))) (𝓝[>] 0)
        (𝓝 (-(‖θ₀‖ + t * (‖S‖ + 2 * M_K + 0)))) := h_lim.neg
    have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -(‖θ₀‖ + t * (‖S‖ + 2 * M_K + ε)) ≤ θ ⟨t, ht⟩ z :=
      eventually_nhdsWithin_of_forall fun ε hε ↦ by
        simpa only [θ_ext, Set.projIcc_of_mem hT.le ht] using h_lower ε hε t ht z
    have hle := le_of_tendsto h_lim_neg h_ev
    linarith
  exact abs_le.mpr ⟨h_lo, h_up⟩

/-! ### 4. Counterexample Disproving Unmodified `\eqref{eq:maxprinc}` -/

private noncomputable def bumpSourceFun (z : ℝ) : ℝ :=
  10 * (max 0 (1 - (400 * z) ^ 2)) ^ 2

private theorem continuous_bumpSourceFun : Continuous bumpSourceFun := by
  unfold bumpSourceFun; fun_prop

private theorem contDiff_bumpSourceFun : ContDiff ℝ 1 bumpSourceFun := by
  rw [contDiff_one_iff_deriv]
  let d : ℝ → ℝ := fun z ↦
    if |z| < (400 : ℝ)⁻¹ then 20 * (1 - (400 * z) ^ 2) * (-2 * 400 ^ 2 * z) else 0
  have h_deriv : ∀ z : ℝ, HasDerivAt bumpSourceFun (d z) z := by
    intro z
    by_cases hlt : |z| < (400 : ℝ)⁻¹
    · have hpos : 0 < 1 - (400 * z) ^ 2 := by
        have hz2 : (400 * z) ^ 2 < 1 := by
          have : |400 * z| < 1 := by
            rw [abs_mul, abs_of_pos (by norm_num)]
            linarith [hlt]
          nlinarith [sq_abs (400 * z), abs_nonneg (400 * z)]
        linarith
      have h_open : IsOpen {x : ℝ | |x| < (400 : ℝ)⁻¹} :=
        isOpen_lt continuous_abs continuous_const
      have h_ev : bumpSourceFun =ᶠ[𝓝 z] fun x ↦ 10 * (1 - (400 * x) ^ 2) ^ 2 := by
        filter_upwards [h_open.mem_nhds hlt] with x hx
        have hx2 : (400 * x) ^ 2 < 1 := by
          have : |400 * x| < 1 := by
            rw [abs_mul, abs_of_pos (by norm_num)]
            linarith [hx]
          nlinarith [sq_abs (400 * x), abs_nonneg (400 * x)]
        simp [bumpSourceFun, max_eq_right (by linarith : 0 ≤ 1 - (400 * x) ^ 2)]
      have hd1 : HasDerivAt (fun x : ℝ ↦ 10 * (1 - (400 * x) ^ 2) ^ 2) (d z) z := by
        have h_in : HasDerivAt (fun x : ℝ ↦ 1 - (400 * x) ^ 2) (-2 * 400 ^ 2 * z) z := by
          have h1 := ((hasDerivAt_id z).const_mul (400 : ℝ)).pow 2
          refine ((hasDerivAt_const z (1 : ℝ)).sub h1).congr_deriv ?_
          dsimp [id]; ring
        have h_mul := (h_in.pow 2).const_mul (10 : ℝ)
        refine h_mul.congr_deriv ?_
        dsimp only [d]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        norm_num; ring
      exact hd1.congr_of_eventuallyEq h_ev
    · rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | heq
      · have h_open : IsOpen {x : ℝ | (400 : ℝ)⁻¹ < |x|} :=
          isOpen_lt continuous_const continuous_abs
        have h_ev : bumpSourceFun =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [h_open.mem_nhds hgt] with x hx
          have hx2 : 1 ≤ (400 * x) ^ 2 := by
            have : 1 ≤ |400 * x| := by
              rw [abs_mul, abs_of_pos (by norm_num)]
              linarith [hx]
            nlinarith [sq_abs (400 * x), abs_nonneg (400 * x)]
          simp [bumpSourceFun, max_eq_left (by linarith : 1 - (400 * x) ^ 2 ≤ 0)]
        have hdz : d z = 0 := by simp [d, hlt]
        rw [hdz]
        exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h_ev
      · have hdz : d z = 0 := by simp [d, hlt]
        have h1z : (400 * z) ^ 2 = 1 := by
          have hz_eq : |z| = (400 : ℝ)⁻¹ := heq.symm
          have : |400 * z| = 1 := by
            rw [abs_mul, abs_of_pos (by norm_num), hz_eq]; norm_num
          nlinarith [sq_abs (400 * z)]
        have hz0 : bumpSourceFun z = 0 := by simp [bumpSourceFun, h1z]
        rw [hdz, hasDerivAt_iff_isLittleO]
        have h_bound : ∀ x : ℝ, |bumpSourceFun x| ≤ 10 * (800 * |x - z|) ^ 2 := by
          intro x
          by_cases hx_in : 1 - (400 * x) ^ 2 ≤ 0
          · simp [bumpSourceFun, max_eq_left hx_in]
          · have hx_pos : 0 < 1 - (400 * x) ^ 2 := lt_of_not_ge hx_in
            have h_max_le : 1 - (400 * x) ^ 2 ≤ 800 * |x - z| := by
              have h_factor : 1 - (400 * x) ^ 2 = 400 ^ 2 * (z - x) * (z + x) := by linarith [h1z]
              have hx_abs : |400 * x| < 1 := by
                by_contra hge
                have hle : 1 ≤ |400 * x| := not_lt.mp hge
                have : 1 ≤ (400 * x) ^ 2 := by nlinarith [sq_abs (400 * x)]
                linarith
              have hz_abs : |z| = (400 : ℝ)⁻¹ := heq.symm
              have hx_le : |x| < (400 : ℝ)⁻¹ := by
                rw [abs_mul, abs_of_pos (by norm_num)] at hx_abs; linarith
              have hzx : |z + x| ≤ 2 * (400 : ℝ)⁻¹ := by
                calc |z + x| ≤ |z| + |x| := abs_add_le _ _
                  _ ≤ (400 : ℝ)⁻¹ + (400 : ℝ)⁻¹ := add_le_add hz_abs.le hx_le.le
                  _ = 2 * (400 : ℝ)⁻¹ := by ring
              calc 1 - (400 * x) ^ 2 ≤ |1 - (400 * x) ^ 2| := le_abs_self _
                _ = 400 ^ 2 * |z - x| * |z + x| := by
                    rw [h_factor, abs_mul, abs_mul, abs_of_pos (by positivity)]
                _ ≤ 400 ^ 2 * |x - z| * (2 * (400 : ℝ)⁻¹) := by
                    rw [abs_sub_comm]
                    gcongr
                _ = 800 * |x - z| := by ring
            have h_nonneg : 0 ≤ max 0 (1 - (400 * x) ^ 2) := le_max_left _ _
            have h_le : max 0 (1 - (400 * x) ^ 2) ≤ 800 * |x - z| :=
              max_le (by positivity) h_max_le
            calc |bumpSourceFun x| = 10 * (max 0 (1 - (400 * x) ^ 2)) ^ 2 := by
                  rw [bumpSourceFun, abs_mul, abs_of_pos (by norm_num), abs_pow,
                    abs_of_nonneg h_nonneg]
              _ ≤ 10 * (800 * |x - z|) ^ 2 := by gcongr
        have h_isO : (fun x : ℝ ↦ bumpSourceFun x - bumpSourceFun z - (x - z) • (0 : ℝ)) =O[𝓝 z]
            fun x ↦ (x - z) ^ 2 := by
          refine Asymptotics.IsBigO.of_bound (10 * 800 ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [hz0, sub_zero, smul_zero, Real.norm_eq_abs, abs_pow]
          calc |bumpSourceFun x| ≤ 10 * (800 * |x - z|) ^ 2 := h_bound x
            _ = (10 * 800 ^ 2) * |x - z| ^ 2 := by ring
        have h_o : (fun x : ℝ ↦ (x - z) ^ 2) =o[𝓝 z] fun x ↦ x - z := by
          have h_sub : Filter.Tendsto (fun x : ℝ ↦ x - z) (𝓝 z) (𝓝 0) := by
            have hcont : Continuous (fun x : ℝ ↦ x - z) := by fun_prop
            simpa using hcont.continuousAt (x := z) |>.tendsto
          exact (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto h_sub
        exact h_isO.trans_isLittleO h_o
  refine ⟨fun z ↦ (h_deriv z).differentiableAt, ?_⟩
  have h_deriv_eq : deriv bumpSourceFun = d := funext fun z ↦ (h_deriv z).deriv
  rw [h_deriv_eq, continuous_iff_continuousAt]
  intro z
  by_cases hlt : |z| < (400 : ℝ)⁻¹
  · have h_open : IsOpen {x : ℝ | |x| < (400 : ℝ)⁻¹} :=
      isOpen_lt continuous_abs continuous_const
    have h_ev : d =ᶠ[𝓝 z] fun x ↦ 20 * (1 - (400 * x) ^ 2) * (-2 * 400 ^ 2 * x) :=
      Filter.eventually_of_mem (h_open.mem_nhds hlt) fun x hx ↦ by
        have hx' : |x| < (400 : ℝ)⁻¹ := hx
        simp [d, hx']
    exact (by fun_prop : Continuous fun x : ℝ ↦
      20 * (1 - (400 * x) ^ 2) * (-2 * 400 ^ 2 * x)).continuousAt.congr h_ev.symm
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | heq
    · have h_open : IsOpen {x : ℝ | (400 : ℝ)⁻¹ < |x|} :=
        isOpen_lt continuous_const continuous_abs
      have h_ev : d =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (h_open.mem_nhds hgt) fun x hx ↦ by
          have hx' : (400 : ℝ)⁻¹ < |x| := hx
          simp [d, not_lt.mpr hx'.le]
      exact continuousAt_const.congr h_ev.symm
    · have hdz : d z = 0 := by simp [d, hlt]
      rw [ContinuousAt, hdz, Metric.tendsto_nhds]
      intro ε hε
      have h_poly : ContinuousAt (fun x : ℝ ↦ 20 * (1 - (400 * x) ^ 2) * (-2 * 400 ^ 2 * x)) z :=
        by fun_prop
      have h_poly_0 : 20 * (1 - (400 * z) ^ 2) * (-2 * 400 ^ 2 * z) = 0 := by
        have h1z : (400 * z) ^ 2 = 1 := by
          have hz_eq : |z| = (400 : ℝ)⁻¹ := heq.symm
          have : |400 * z| = 1 := by
            rw [abs_mul, abs_of_pos (by norm_num), hz_eq]; norm_num
          nlinarith [sq_abs (400 * z)]
        simp [h1z]
      rw [ContinuousAt, h_poly_0, Metric.tendsto_nhds] at h_poly
      filter_upwards [h_poly ε hε] with x hx
      by_cases hxlt : |x| < (400 : ℝ)⁻¹
      · simpa [d, hxlt] using hx
      · simpa [d, hxlt] using hε

private theorem contDiff_bumpSourceFun_proj :
    ContDiff ℝ 1 (fun z : ℝ ↦ bumpSourceFun (Set.projIcc (-1) 1 (by norm_num) z)) := by
  have h_eq : (fun z : ℝ ↦ bumpSourceFun (Set.projIcc (-1) 1 (by norm_num) z : ℝ)) =
      bumpSourceFun := by
    ext z
    by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hz]
    · have hz_abs : (400 : ℝ)⁻¹ < |z| := by
        rcases not_and_or.mp hz with hlt | hgt
        · have := not_le.mp hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have := not_le.mp hgt
          rw [abs_of_pos (by linarith)]; linarith
      have h_proj_abs : (400 : ℝ)⁻¹ < |(Set.projIcc (-1) 1 (by norm_num) z : ℝ)| := by
        rcases lt_or_ge z (-1) with hlt1 | hge1
        · rw [Set.projIcc_of_le_left (by norm_num) hlt1.le]; norm_num
        · have hge_r : 1 ≤ z := by
            by_contra hlt2
            exact hz ⟨hge1, le_of_not_ge hlt2⟩
          rw [Set.projIcc_of_right_le (by norm_num) hge_r]; norm_num
      have h0 : ∀ w : ℝ, (400 : ℝ)⁻¹ < |w| → bumpSourceFun w = 0 := fun w hw ↦ by
        have hw2 : 1 ≤ (400 * w) ^ 2 := by
          have : 1 ≤ |400 * w| := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
          nlinarith [sq_abs (400 * w), abs_nonneg (400 * w)]
        simp [bumpSourceFun, max_eq_left (by linarith : 1 - (400 * w) ^ 2 ≤ 0)]
      rw [h0 _ h_proj_abs, h0 _ hz_abs]
  rw [h_eq]
  exact contDiff_bumpSourceFun

/-- **Counterexample disproving the unmodified `\eqref{eq:maxprinc}` inequality (Lemma 3.1)**
for the full gravity-driven peridynamic Richards equation
`\eqref{eq:model}`: with `δ = 1 / 2`, `T = 1`, strictly positive bounded Lipschitz
`K(s) = 1 / 100`, strictly increasing bounded smooth `h_m(s) = Real.arctan s`, zero initial
condition `θ⁰ = 0`, and smooth nonnegative `C¹` source `S(z) = 10 * (max 0 (1 - (400 * z)^2))^2`,
the unique classical solution `θ` violates `\eqref{eq:maxprinc}` at `z = 0, t = 1`. -/
theorem not_forall_maxPrinciple_L2w :
    ¬ (∀ (δ T : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (_hT : 0 < T),
        ∀ (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m],
        (∀ s, 0 < K s) → StrictMono h_m → ContDiff ℝ 1 h_m →
        ∀ (S θ₀ : C(Set.Icc (-1 : ℝ) 1, ℝ)),
          ContDiff ℝ 1 (fun z : ℝ ↦ S (Set.projIcc (-1) 1 (by norm_num) z)) →
        ∀ (θ : C(Set.Icc 0 T, C(Set.Icc (-1 : ℝ) 1, ℝ))),
          IsClassicalRichardsSolution δ T hδ₀ hδ₁ K h_m hKH.lip_K.choose_spec.continuous
            hKH.lip_hm.choose_spec.continuous S θ₀ θ →
          ∀ (S_lp : Lp ℝ 2 Polynomial.Chebyshev.measureT),
            (∀ᵐ z ∂Polynomial.Chebyshev.measureT, S_lp z =
              S (Set.projIcc (-1) 1 (by norm_num) z)) →
            ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (z : Set.Icc (-1 : ℝ) 1),
              θ ⟨t, ht⟩ z ≤
                Real.exp (t / 2) * ‖S_lp‖ +
                  max (sSup ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ₀ y) ''
                        {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}))
                    (max (sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
                          θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨-1, by norm_num⟩ else 0) ''
                          Set.Ioc 0 T))
                      (sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
                          θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨1, by norm_num⟩ else 0) ''
                          Set.Ioc 0 T)))) := by
  intro H
  let δ : ℝ := 1 / 2
  let T : ℝ := 1
  have hδ₀ : 0 < δ := by norm_num
  have hδ₁ : δ < 1 := by norm_num
  have hT : 0 < T := by norm_num
  let K : ℝ → ℝ := fun _ ↦ (1 / 100 : ℝ)
  let h_m : ℝ → ℝ := Real.arctan
  let instKH : IsBoundedLipschitzConstitutive K h_m :=
    instIsBoundedLipschitzConstitutive_const_arctan (1 / 100 : ℝ)
  have hK_pos : ∀ s, 0 < K s := fun _ ↦ by norm_num
  have hh_mono : StrictMono h_m := Real.arctan_strictMono
  have hh_diff : ContDiff ℝ 1 h_m := Real.contDiff_arctan
  let S : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun z ↦ bumpSourceFun z.1, continuous_bumpSourceFun.comp continuous_subtype_val⟩
  have hS_diff : ContDiff ℝ 1 (fun z : ℝ ↦ S (Set.projIcc (-1) 1 (by norm_num) z)) := by
    simpa [S] using contDiff_bumpSourceFun_proj
  let θ₀ : C(Set.Icc (-1 : ℝ) 1, ℝ) := 0
  obtain ⟨θ, ⟨hθ0, hθ_eq⟩, _⟩ :=
    @existsUnique_classicalRichardsSolution δ T hδ₀ hδ₁ hT K h_m instKH S θ₀
  have hsol : IsClassicalRichardsSolution δ T hδ₀ hδ₁ K h_m
      instKH.lip_K.choose_spec.continuous instKH.lip_hm.choose_spec.continuous S θ₀ θ :=
    ⟨⟨hT.le, hθ0⟩, hθ_eq⟩
  have hS_memLp : MemLp (fun z : ℝ ↦ S (Set.projIcc (-1) 1 (by norm_num) z)) 2
      Polynomial.Chebyshev.measureT :=
    MemLp.of_bound (S.continuous.comp continuous_projIcc).aestronglyMeasurable 10
      (Filter.Eventually.of_forall fun z ↦ by
        have h01 : 0 ≤ max 0 (1 - (400 * (Set.projIcc (-1) 1 (by norm_num) z : ℝ)) ^ 2) :=
          le_max_left _ _
        have hle1 : max 0 (1 - (400 * (Set.projIcc (-1) 1 (by norm_num) z : ℝ)) ^ 2) ≤ 1 := by
          refine max_le zero_le_one ?_
          have hsq0 : 0 ≤ (400 * (Set.projIcc (-1) 1 (by norm_num) z : ℝ)) ^ 2 := sq_nonneg _
          linarith
        have hsq : (max 0 (1 - (400 * (Set.projIcc (-1) 1 (by norm_num) z : ℝ)) ^ 2)) ^ 2 ≤
            1 := by
          nlinarith
        have hval : ‖S (Set.projIcc (-1) 1 (by norm_num) z)‖ =
            10 * (max 0 (1 - (400 * (Set.projIcc (-1) 1 (by norm_num) z : ℝ)) ^ 2)) ^ 2 := by
          simp only [S, bumpSourceFun, ContinuousMap.coe_mk, Real.norm_eq_abs]
          exact abs_of_nonneg (by positivity)
        rw [hval]
        linarith)
  let S_lp : Lp ℝ 2 Polynomial.Chebyshev.measureT := hS_memLp.toLp _
  have hS_lp_ae : ∀ᵐ z ∂Polynomial.Chebyshev.measureT,
      S_lp z = S (Set.projIcc (-1) 1 (by norm_num) z) := MemLp.coeFn_toLp hS_memLp
  have h_ineq := @H δ T hδ₀ hδ₁ hT K h_m instKH hK_pos hh_mono hh_diff S θ₀ hS_diff θ hsol S_lp
    hS_lp_ae 1 ⟨zero_le_one, le_rfl⟩ ⟨0, by norm_num⟩
  have h_norm_S_lp : ‖S_lp‖ ≤ 1 := by
    have h_sq_norm : ‖S_lp‖ ^ 2 = ∫ z, (S_lp z) ^ 2 ∂Polynomial.Chebyshev.measureT := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [sq]
    have h_int_eq : ∫ z, (S_lp z) ^ 2 ∂Polynomial.Chebyshev.measureT =
        ∫ z in Set.Ioc (-1 : ℝ) 1, √(1 - z ^ 2)⁻¹ * (bumpSourceFun z) ^ 2 := by
      have h_eq_ae : (fun z ↦ (S_lp z) ^ 2) =ᵐ[Polynomial.Chebyshev.measureT]
          fun z ↦ (bumpSourceFun z) ^ 2 := by
        filter_upwards [hS_lp_ae, TauCeti.ae_mem_Icc_measureT] with z hz hzIcc
        rw [hz]
        simp [S, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hzIcc]
      rw [integral_congr_ae h_eq_ae, TauCeti.chebyshevMeasureT_eq_withDensity,
        integral_withDensity_eq_integral_toReal_smul
          TauCeti.measurable_chebyshevWeight.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [smul_eq_mul])
    have h_le_indicator : ∀ z ∈ Set.Ioc (-1 : ℝ) 1,
        √(1 - z ^ 2)⁻¹ * (bumpSourceFun z) ^ 2 ≤
          Set.indicator (Set.Icc (-(400 : ℝ)⁻¹) (400 : ℝ)⁻¹) (fun _ ↦ 200) z := by
      intro z _
      by_cases h_in : z ∈ Set.Icc (-(400 : ℝ)⁻¹) (400 : ℝ)⁻¹
      · rw [Set.indicator_of_mem h_in]
        have hz_abs : |z| ≤ (400 : ℝ)⁻¹ := abs_le.mpr h_in
        have hz2 : z ^ 2 ≤ (400 : ℝ)⁻¹ ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
        have h_1z : 1 / 2 ≤ 1 - z ^ 2 := by linarith [hz2, show (400 : ℝ)⁻¹ ^ 2 ≤ 1 / 2 by norm_num]
        have h_inv : (1 - z ^ 2)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have h_sqrt : √(1 - z ^ 2)⁻¹ ≤ 2 := by
          calc √(1 - z ^ 2)⁻¹ ≤ √2 := Real.sqrt_le_sqrt h_inv
            _ ≤ 2 := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                exact Real.sqrt_le_sqrt (by norm_num)
        have h_bump : (bumpSourceFun z) ^ 2 ≤ 100 := by
          have h01 : 0 ≤ max 0 (1 - (400 * z) ^ 2) := le_max_left _ _
          have hle1 : max 0 (1 - (400 * z) ^ 2) ≤ 1 :=
            max_le zero_le_one (by nlinarith [sq_nonneg (400 * z)])
          have hsq : (max 0 (1 - (400 * z) ^ 2)) ^ 2 ≤ 1 := by nlinarith
          have hb0 : 0 ≤ bumpSourceFun z := by unfold bumpSourceFun; positivity
          have hb10 : bumpSourceFun z ≤ 10 := by unfold bumpSourceFun; linarith
          nlinarith
        nlinarith [Real.sqrt_nonneg (1 - z ^ 2)⁻¹, sq_nonneg (bumpSourceFun z)]
      · rw [Set.indicator_of_notMem h_in]
        have hz_abs : (400 : ℝ)⁻¹ < |z| := by
          by_contra hle
          exact h_in (abs_le.mp (not_lt.mp hle))
        have h1_le : 1 ≤ (400 * z) ^ 2 := by
          have : 1 ≤ |400 * z| := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
          nlinarith [sq_abs (400 * z)]
        have hb0 : bumpSourceFun z = 0 := by
          simp [bumpSourceFun, max_eq_left (by linarith : 1 - (400 * z) ^ 2 ≤ 0)]
        simp [hb0]
    have h_int_bound : ∫ z in Set.Ioc (-1 : ℝ) 1, √(1 - z ^ 2)⁻¹ * (bumpSourceFun z) ^ 2 ≤ 1 := by
      have h_lhs_int : Integrable (fun z ↦ √(1 - z ^ 2)⁻¹ * (bumpSourceFun z) ^ 2)
          (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
        have h1 : Integrable (fun z ↦ (bumpSourceFun z) ^ 2) Polynomial.Chebyshev.measureT := by
          have h_ae : (fun z ↦ (S_lp z) ^ 2) =ᵐ[Polynomial.Chebyshev.measureT]
              fun z ↦ (bumpSourceFun z) ^ 2 := by
            filter_upwards [hS_lp_ae, TauCeti.ae_mem_Icc_measureT] with z hz hzIcc
            rw [hz]
            simp [S, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hzIcc]
          exact ((Lp.memLp S_lp).integrable_sq.congr h_ae)
        rw [TauCeti.chebyshevMeasureT_eq_withDensity] at h1
        have h2 := (integrable_withDensity_iff_integrable_smul'
          TauCeti.measurable_chebyshevWeight.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
        exact h2.congr (Filter.Eventually.of_forall fun z ↦ by simp [smul_eq_mul])
      have h_ind_int : Integrable
          (Set.indicator (Set.Icc (-(400 : ℝ)⁻¹) (400 : ℝ)⁻¹) (fun _ ↦ (200 : ℝ))) volume :=
        integrable_indicator_iff measurableSet_Icc |>.mpr
          (integrableOn_const (by norm_num : volume (Set.Icc (-(400 : ℝ)⁻¹) (400 : ℝ)⁻¹) ≠ ⊤))
      have h_rhs_int : Integrable
          (Set.indicator (Set.Icc (-(400 : ℝ)⁻¹) (400 : ℝ)⁻¹) (fun _ ↦ (200 : ℝ)))
          (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := h_ind_int.restrict
      calc ∫ z in Set.Ioc (-1 : ℝ) 1, √(1 - z ^ 2)⁻¹ * (bumpSourceFun z) ^ 2
        _ ≤ ∫ z in Set.Ioc (-1 : ℝ) 1,
              Set.indicator (Set.Icc (-(400 : ℝ)⁻¹) (400 : ℝ)⁻¹) (fun _ ↦ (200 : ℝ)) z := by
            refine integral_mono_ae h_lhs_int h_rhs_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
            exact h_le_indicator z hz
        _ ≤ ∫ z, Set.indicator (Set.Icc (-(400 : ℝ)⁻¹) (400 : ℝ)⁻¹) (fun _ ↦ (200 : ℝ)) z :=
            setIntegral_le_integral h_ind_int (Filter.Eventually.of_forall fun z ↦
              Set.indicator_nonneg (fun _ _ ↦ by norm_num) z)
        _ = 1 := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
              Real.volume_real_Icc_of_le (by norm_num : -(400 : ℝ)⁻¹ ≤ (400 : ℝ)⁻¹), smul_eq_mul]
            norm_num
    have h_sq_le : ‖S_lp‖ ^ 2 ≤ 1 ^ 2 := by rw [h_sq_norm, h_int_eq]; linarith
    exact le_of_sq_le_sq h_sq_le zero_le_one
  have h_op_bound : ∀ (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) (z : Set.Icc (-1 : ℝ) 1),
      |peridynamicOpCont δ K h_m hδ₀ hδ₁ instKH.lip_K.choose_spec.continuous
        instKH.lip_hm.choose_spec.continuous u z| ≤ (3 / 25 : ℝ) := by
    intro u z
    rw [peridynamicOpCont_apply, peridynamicOp_def, ← Real.norm_eq_abs]
    have h_int_le :
        ‖∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z.1) *
          ((K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
            K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2 *
            (hydraulicPotential h_m (fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)) z' -
             hydraulicPotential h_m (fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)) z.1))‖ ≤
          (3 / 50 : ℝ) * |1 - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z' hz' ↦ ?_
      have hK_val : (K (u (Set.projIcc (-1) 1 (by norm_num) z.1)) +
          K (u (Set.projIcc (-1) 1 (by norm_num) z'))) / 2 = (1 / 100 : ℝ) := by
        dsimp [K]; norm_num
      have hH_le : |hydraulicPotential h_m (fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)) z' -
          hydraulicPotential h_m (fun y ↦ u (Set.projIcc (-1) 1 (by norm_num) y)) z.1| ≤ 6 := by
        rw [hydraulicPotential_def, hydraulicPotential_def]
        have ha1 : |h_m (u (Set.projIcc (-1) 1 (by norm_num) z'))| < Real.pi / 2 :=
          abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
        have ha2 : |h_m (u (Set.projIcc (-1) 1 (by norm_num) z.1))| < Real.pi / 2 :=
          abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hz1 : |z'| ≤ 1 := by
          rw [Set.uIoc_of_le (by norm_num)] at hz'
          exact abs_le.mpr ⟨hz'.1.le, hz'.2⟩
        have hz2 : |z.1| ≤ 1 := abs_le.mpr z.2
        calc |h_m (u (Set.projIcc (-1) 1 (by norm_num) z')) + z' -
              (h_m (u (Set.projIcc (-1) 1 (by norm_num) z.1)) + z.1)|
          _ ≤ |h_m (u (Set.projIcc (-1) 1 (by norm_num) z')) + z'| +
                |h_m (u (Set.projIcc (-1) 1 (by norm_num) z.1)) + z.1| := abs_sub _ _
          _ ≤ (|h_m (u (Set.projIcc (-1) 1 (by norm_num) z'))| + |z'|) +
                (|h_m (u (Set.projIcc (-1) 1 (by norm_num) z.1))| + |z.1|) :=
              add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ 6 := by linarith
      have hker : |peridynamicKernel δ (z' - z.1)| ≤ 1 := by
        rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
        exact peridynamicKernel_le_one hδ₀ hδ₁.le _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, hK_val, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      calc |peridynamicKernel δ (z' - z.1)| * ((1 / 100 : ℝ) * |hydraulicPotential _ _ z' - _|)
        _ ≤ 1 * ((1 / 100 : ℝ) * 6) :=
            mul_le_mul hker (mul_le_mul_of_nonneg_left hH_le (by norm_num)) (by positivity)
              zero_le_one
        _ = 3 / 50 := by norm_num
    calc ‖∫ z' in (-1 : ℝ)..1, _‖ ≤ (3 / 50 : ℝ) * |1 - (-1 : ℝ)| := h_int_le
      _ = 3 / 25 := by norm_num
  have hS_bdry_left : S ⟨-1, by norm_num⟩ = 0 := by simp [S, bumpSourceFun]
  have hS_bdry_right : S ⟨1, by norm_num⟩ = 0 := by simp [S, bumpSourceFun]
  have h_bdry_le : ∀ z_b : Set.Icc (-1 : ℝ) 1, S z_b = 0 →
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), θ ⟨t, ht⟩ z_b ≤ (3 / 25 : ℝ) := by
    intro z_b hz_b t ht
    let f_b : ℝ → ℝ := fun τ ↦ θ (Set.projIcc 0 T hT.le τ) z_b
    have hf_cont : ContinuousOn f_b (Set.Icc 0 T) :=
      (continuous_eval_const z_b).comp_continuousOn
        (θ.continuous.comp continuous_projIcc).continuousOn
    have hf_diff : DifferentiableOn ℝ f_b (interior (Set.Icc 0 T)) := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Set.Icc 0 T := interior_subset hτ
      have hd := (hasDerivWithinAt_eval_of_continuousMap (hθ_eq τ hτ_Icc) z_b).hasDerivAt
        (mem_nhds_iff.mpr ⟨interior (Set.Icc 0 T), interior_subset, isOpen_interior, hτ⟩)
      exact hd.differentiableAt.differentiableWithinAt
    have hf_deriv_le : ∀ τ ∈ interior (Set.Icc 0 T), deriv f_b τ ≤ (3 / 25 : ℝ) := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Set.Icc 0 T := interior_subset hτ
      have hd := (hasDerivWithinAt_eval_of_continuousMap (hθ_eq τ hτ_Icc) z_b).hasDerivAt
        (mem_nhds_iff.mpr ⟨interior (Set.Icc 0 T), interior_subset, isOpen_interior, hτ⟩)
      rw [hd.deriv]
      have h_op := (le_abs_self _).trans (h_op_bound (θ ⟨τ, hτ_Icc⟩) z_b)
      simp only [ContinuousMap.add_apply, hz_b, add_zero]
      exact h_op
    have hmv := convex_Icc (0 : ℝ) T |>.image_sub_le_mul_sub_of_deriv_le hf_cont hf_diff hf_deriv_le
      0 ⟨le_rfl, hT.le⟩ t ht ht.1
    have h0 : f_b 0 = 0 := by
      dsimp only [f_b]; rw [Set.projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩, hθ0]; rfl
    have ht_eq : f_b t = θ ⟨t, ht⟩ z_b := by
      dsimp only [f_b]; rw [Set.projIcc_of_mem hT.le ht]
    rw [h0, sub_zero, sub_zero, ht_eq] at hmv
    calc θ ⟨t, ht⟩ z_b ≤ (3 / 25 : ℝ) * t := hmv
      _ ≤ (3 / 25 : ℝ) * 1 := by gcongr; exact ht.2
      _ = 3 / 25 := mul_one _
  have h_center_ge : (98 / 10 : ℝ) ≤ θ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ⟨0, by norm_num⟩ := by
    let z₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let f_c : ℝ → ℝ := fun τ ↦ θ (Set.projIcc 0 T hT.le τ) z₀
    have hf_cont : ContinuousOn f_c (Set.Icc 0 T) :=
      (continuous_eval_const z₀).comp_continuousOn
        (θ.continuous.comp continuous_projIcc).continuousOn
    have hf_diff : DifferentiableOn ℝ f_c (interior (Set.Icc 0 T)) := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Set.Icc 0 T := interior_subset hτ
      have hd := (hasDerivWithinAt_eval_of_continuousMap (hθ_eq τ hτ_Icc) z₀).hasDerivAt
        (mem_nhds_iff.mpr ⟨interior (Set.Icc 0 T), interior_subset, isOpen_interior, hτ⟩)
      exact hd.differentiableAt.differentiableWithinAt
    have hf_deriv_ge : ∀ τ ∈ interior (Set.Icc 0 T), (98 / 10 : ℝ) ≤ deriv f_c τ := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Set.Icc 0 T := interior_subset hτ
      have hd := (hasDerivWithinAt_eval_of_continuousMap (hθ_eq τ hτ_Icc) z₀).hasDerivAt
        (mem_nhds_iff.mpr ⟨interior (Set.Icc 0 T), interior_subset, isOpen_interior, hτ⟩)
      rw [hd.deriv]
      have h_op := (neg_le_abs _).trans (h_op_bound (θ ⟨τ, hτ_Icc⟩) z₀)
      have hS0 : S z₀ = 10 := by simp [S, z₀, bumpSourceFun]
      simp only [ContinuousMap.add_apply, hS0]
      linarith
    have hmv := convex_Icc (0 : ℝ) T |>.mul_sub_le_image_sub_of_le_deriv hf_cont hf_diff hf_deriv_ge
      0 ⟨le_rfl, hT.le⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    have h0 : f_c 0 = 0 := by
      dsimp only [f_c]; rw [Set.projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩, hθ0]; rfl
    have h1 : f_c 1 = θ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ z₀ := by
      dsimp only [f_c]; rw [Set.projIcc_of_mem hT.le ⟨zero_le_one, le_rfl⟩]
    rw [h0, h1, sub_zero, sub_zero, mul_one] at hmv
    exact hmv
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    calc Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
          rw [Real.exp_neg, inv_inv]
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_neg
      _ = 2 := by norm_num
  have hsSup_init : sSup ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ₀ y) ''
      {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}) = 0 := by
    have h_eq : ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ₀ y) ''
        {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}) = {0} := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, θ₀, ContinuousMap.zero_apply,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨0, by norm_num⟩, by norm_num, rfl⟩
    rw [h_eq, csSup_singleton]
  have hsSup_left : sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
      θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨-1, by norm_num⟩ else 0) '' Set.Ioc 0 T) ≤ 3 / 25 := by
    refine csSup_le ⟨_, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    simp only [hτ, ↓reduceDIte]
    exact h_bdry_le ⟨-1, by norm_num⟩ hS_bdry_left τ (Set.Ioc_subset_Icc_self hτ)
  have hsSup_right : sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
      θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨1, by norm_num⟩ else 0) '' Set.Ioc 0 T) ≤ 3 / 25 := by
    refine csSup_le ⟨_, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    simp only [hτ, ↓reduceDIte]
    exact h_bdry_le ⟨1, by norm_num⟩ hS_bdry_right τ (Set.Ioc_subset_Icc_self hτ)
  have hrhs_le : Real.exp ((1 : ℝ) / 2) * ‖S_lp‖ +
      max (sSup ((fun y : Set.Icc (-1 : ℝ) 1 ↦ θ₀ y) '' {y | (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}))
        (max (sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
              θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨-1, by norm_num⟩ else 0) '' Set.Ioc 0 T))
          (sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
              θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨1, by norm_num⟩ else 0) '' Set.Ioc 0 T))) ≤
      2 + 3 / 25 := by
    have hmul : Real.exp ((1 : ℝ) / 2) * ‖S_lp‖ ≤ 2 * 1 :=
      mul_le_mul hexp_le h_norm_S_lp (norm_nonneg _) (by norm_num)
    rw [hsSup_init]
    have hmax1 : max (sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
        θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨-1, by norm_num⟩ else 0) '' Set.Ioc 0 T))
      (sSup ((fun τ : ℝ ↦ if hτ : τ ∈ Set.Ioc 0 T then
        θ ⟨τ, Set.Ioc_subset_Icc_self hτ⟩ ⟨1, by norm_num⟩ else 0) '' Set.Ioc 0 T)) ≤ 3 / 25 :=
      max_le hsSup_left hsSup_right
    have hmax0 : max (0 : ℝ) _ ≤ 3 / 25 := max_le (by norm_num) hmax1
    linarith
  linarith

end Papers.arxiv_2401_00171
