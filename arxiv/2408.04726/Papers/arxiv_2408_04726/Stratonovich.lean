module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Menon, Celia Anteneodo, "Random search
   with resetting in heterogeneous environments", arXiv:2408.04726 (v1),
   https://arxiv.org/abs/2408.04726v1, DOI: https://doi.org/10.1103/PhysRevE.110.054111. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04726.Defs
import Papers.arxiv_2408_04726.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Mean First-Passage Time in the Stratonovich Interpretation

Closed-form mean first-passage time (MFPT) for one-dimensional diffusion with stochastic resetting
in arbitrary heterogeneous diffusivity profiles `D(x)` under the Stratonovich noise prescription
(`A = 1`), its verification as the unique solution of the backward Fokker-Planck boundary value
problem on `[0, L]`, reduction to the homogeneous formula, and comparison with the homogeneous
baseline for zero-mean heterogeneous and oscillatory cosine profiles.

## Main declarations

- `Papers.arxiv_2408_04726.homoReflectingMFPT`: exact MFPT for a homogeneous medium with constant
  diffusivity `D₀`, absorbing target at `0`, and reflecting boundary at `L`.
- `Papers.arxiv_2408_04726.stratonovichMFPT`: closed-form Stratonovich (`A = 1`) MFPT for an
  arbitrary positive diffusivity profile `D` in terms of `travelTime D`.
- `Papers.arxiv_2408_04726.isReflectingMFPT_stratonovichMFPT`: `stratonovichMFPT D r L x_r`
  solves `IsReflectingMFPT D 1 r L x_r` on `[0, L]`.
- `Papers.arxiv_2408_04726.eq_stratonovichMFPT_of_isReflectingMFPT`: any solution to
  `IsReflectingMFPT D 1 r L x_r` coincides with `stratonovichMFPT D r L x_r` on `[0, L]`.
- `Papers.arxiv_2408_04726.stratonovichMFPT_const`: specialization of `stratonovichMFPT` to a
  constant diffusivity `D₀` recovers `homoReflectingMFPT`.
- `Papers.arxiv_2408_04726.integral_cosineDiffusivity`: spatial average of `cosineDiffusivity`
  over `[0, L]` equals `D₀` for every nonzero integer mode `k`.
- `Papers.arxiv_2408_04726.div_sqrt_lt_travelTime`: strict lower bound `L / √D₀ < travelTime D L`
  for any non-constant positive continuous diffusivity `D` with spatial mean `D₀`.
- `Papers.arxiv_2408_04726.stratonovichMFPT_right_gt_homo`: for any non-constant positive
  continuous diffusivity `D` with spatial mean `D₀`, the Stratonovich MFPT at `x₀ = x_r = L`
  strictly exceeds the homogeneous MFPT `homoReflectingMFPT D₀ r L L L`.

## Source correspondence

- `MAIN.tex` (`arXiv:2408.04726v1`):
  - Eq. (`eq:homo_reflect`), line 211: `homoReflectingMFPT`.
  - Section `sec:stratonovich`, Eqs. (`eq:edo_ts`)–(`eq:A=1`), lines 280–306:
    `stratonovichMFPT`, `isReflectingMFPT_stratonovichMFPT`,
    `eq_stratonovichMFPT_of_isReflectingMFPT`, `stratonovichMFPT_const`.
  - Eq. (`eq:Dcos`), lines 327–330: `integral_cosineDiffusivity`.
  - Line 337 & Section `sec:final`, line 627: `div_sqrt_lt_travelTime`,
    `stratonovichMFPT_right_gt_homo`, `stratonovichMFPT_cosine_right_gt_homo`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2408_04726

open Real Set MeasureTheory intervalIntegral

public section

/-- Exact mean first-passage time in a homogeneous medium with constant diffusivity `D₀`,
resetting rate `r`, absorbing target at `0`, reflecting boundary at `L`, reset position `x_r`,
and initial position `x₀`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def homoReflectingMFPT (D₀ r L x_r x₀ : ℝ) : ℝ :=
  (Real.cosh (Real.sqrt (r / D₀) * L) - Real.cosh (Real.sqrt (r / D₀) * (x₀ - L))) /
    (r * Real.cosh (Real.sqrt (r / D₀) * (L - x_r)))

theorem homoReflectingMFPT_def (D₀ r L x_r x₀ : ℝ) :
    homoReflectingMFPT D₀ r L x_r x₀ =
      (Real.cosh (Real.sqrt (r / D₀) * L) - Real.cosh (Real.sqrt (r / D₀) * (x₀ - L))) /
        (r * Real.cosh (Real.sqrt (r / D₀) * (L - x_r))) :=
  rfl

/-- Closed-form Stratonovich (`A = 1`) mean first-passage time on `[0, L]` with absorbing target
at `0`, reflecting boundary at `L`, resetting rate `r`, reset position `x_r`, and initial
position `x₀`, expressed via the travel-time coordinate `travelTime D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stratonovichMFPT (D : ℝ → ℝ) (r L x_r x₀ : ℝ) : ℝ :=
  (Real.cosh (Real.sqrt r * travelTime D L) -
      Real.cosh (Real.sqrt r * (travelTime D L - travelTime D x₀))) /
    (r * Real.cosh (Real.sqrt r * (travelTime D L - travelTime D x_r)))

theorem stratonovichMFPT_def (D : ℝ → ℝ) (r L x_r x₀ : ℝ) :
    stratonovichMFPT D r L x_r x₀ =
      (Real.cosh (Real.sqrt r * travelTime D L) -
          Real.cosh (Real.sqrt r * (travelTime D L - travelTime D x₀))) /
        (r * Real.cosh (Real.sqrt r * (travelTime D L - travelTime D x_r))) :=
  rfl

private noncomputable def stratonovichReducedMFPT (r y_L y_r y : ℝ) : ℝ :=
  (Real.cosh (Real.sqrt r * y_L) - Real.cosh (Real.sqrt r * (y_L - y))) /
    (r * Real.cosh (Real.sqrt r * (y_L - y_r)))

private lemma hasDerivAt_stratonovichReducedMFPT (r y_L y_r y : ℝ) :
    HasDerivAt (stratonovichReducedMFPT r y_L y_r)
      (Real.sqrt r * Real.sinh (Real.sqrt r * (y_L - y)) /
        (r * Real.cosh (Real.sqrt r * (y_L - y_r)))) y := by
  have h1 : HasDerivAt (fun z ↦ Real.sqrt r * (y_L - z)) (-Real.sqrt r) y := by
    have h0 := ((hasDerivAt_const y y_L).sub (hasDerivAt_id y)).const_mul (Real.sqrt r)
    simpa [sub_eq_add_neg, mul_add] using h0
  have h2 : HasDerivAt (fun z ↦ Real.cosh (Real.sqrt r * (y_L - z)))
      (Real.sinh (Real.sqrt r * (y_L - y)) * (-Real.sqrt r)) y :=
    (Real.hasDerivAt_cosh _).comp y h1
  have h3 : HasDerivAt (fun z ↦ Real.cosh (Real.sqrt r * y_L) -
      Real.cosh (Real.sqrt r * (y_L - z)))
      (Real.sqrt r * Real.sinh (Real.sqrt r * (y_L - y))) y := by
    have hsub := h2.const_sub (Real.cosh (Real.sqrt r * y_L))
    have hval : -(Real.sinh (Real.sqrt r * (y_L - y)) * (-Real.sqrt r)) =
        Real.sqrt r * Real.sinh (Real.sqrt r * (y_L - y)) := by ring
    rwa [hval] at hsub
  exact h3.div_const _

private lemma deriv_stratonovichReducedMFPT (r y_L y_r : ℝ) :
    deriv (stratonovichReducedMFPT r y_L y_r) =
      fun y ↦ Real.sqrt r * Real.sinh (Real.sqrt r * (y_L - y)) /
        (r * Real.cosh (Real.sqrt r * (y_L - y_r))) := by
  ext y
  exact (hasDerivAt_stratonovichReducedMFPT r y_L y_r y).deriv

private lemma hasDerivAt_deriv_stratonovichReducedMFPT {r : ℝ} (hr : 0 < r) (y_L y_r y : ℝ) :
    HasDerivAt (deriv (stratonovichReducedMFPT r y_L y_r))
      (-r * Real.cosh (Real.sqrt r * (y_L - y)) /
        (r * Real.cosh (Real.sqrt r * (y_L - y_r)))) y := by
  rw [deriv_stratonovichReducedMFPT r y_L y_r]
  have h1 : HasDerivAt (fun z ↦ Real.sqrt r * (y_L - z)) (-Real.sqrt r) y := by
    have h0 := ((hasDerivAt_const y y_L).sub (hasDerivAt_id y)).const_mul (Real.sqrt r)
    simpa [sub_eq_add_neg, mul_add] using h0
  have h2 : HasDerivAt (fun z ↦ Real.sinh (Real.sqrt r * (y_L - z)))
      (Real.cosh (Real.sqrt r * (y_L - y)) * (-Real.sqrt r)) y :=
    (Real.hasDerivAt_sinh _).comp y h1
  have h3 := (h2.const_mul (Real.sqrt r)).div_const (r * Real.cosh (Real.sqrt r * (y_L - y_r)))
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have hval : Real.sqrt r * (Real.cosh (Real.sqrt r * (y_L - y)) * -Real.sqrt r) /
      (r * Real.cosh (Real.sqrt r * (y_L - y_r))) =
      -r * Real.cosh (Real.sqrt r * (y_L - y)) /
        (r * Real.cosh (Real.sqrt r * (y_L - y_r))) := by
    congr 1
    calc
      Real.sqrt r * (Real.cosh (Real.sqrt r * (y_L - y)) * -Real.sqrt r)
        = -(Real.sqrt r * Real.sqrt r) * Real.cosh (Real.sqrt r * (y_L - y)) := by ring
      _ = -r * Real.cosh (Real.sqrt r * (y_L - y)) := by rw [hsq]
  rwa [hval] at h3

private lemma stratonovichReducedMFPT_ode {r : ℝ} (hr : 0 < r) (y_L y_r y : ℝ) :
    deriv (deriv (stratonovichReducedMFPT r y_L y_r)) y +
      r * stratonovichReducedMFPT r y_L y_r y_r -
      r * stratonovichReducedMFPT r y_L y_r y = -1 := by
  rw [(hasDerivAt_deriv_stratonovichReducedMFPT hr y_L y_r y).deriv]
  simp only [stratonovichReducedMFPT]
  have hc_ne : r * Real.cosh (Real.sqrt r * (y_L - y_r)) ≠ 0 :=
    mul_ne_zero hr.ne' (Real.cosh_pos _).ne'
  field_simp [hc_ne]
  ring

private lemma exists_nbhd_hasDerivAt_travelTime {D : ℝ → ℝ} {s : Set ℝ} {L : ℝ}
    (hL : 0 < L) (hs : IsOpen s) (hIcc : Icc 0 L ⊆ s)
    (hD_diff : DifferentiableOn ℝ D s) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x) :
    ∃ δ > 0, ∀ x ∈ Ioo (-δ) (L + δ),
      0 < D x ∧ DifferentiableAt ℝ D x ∧ HasDerivAt (travelTime D) ((D x) ^ (-(1 / 2 : ℝ))) x := by
  let U : Set ℝ := s ∩ {u | 0 < D u}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hsx : s ∈ nhds x := hs.mem_nhds hx.1
    have hcont : ContinuousAt D x := hD_diff.continuousOn.continuousAt hsx
    exact Filter.inter_mem hsx (hcont.eventually (lt_mem_nhds hx.2))
  have hIcc_U : Icc 0 L ⊆ U := fun x hx ↦ ⟨hIcc hx, hD_pos x hx⟩
  obtain ⟨ε, hε_pos, hε⟩ := isCompact_Icc.exists_thickening_subset_open hU_open hIcc_U
  refine ⟨ε / 2, half_pos hε_pos, ?_⟩
  have hsub_U : Icc (-(ε / 2)) (L + ε / 2) ⊆ U := by
    intro x hx
    apply hε
    rw [Metric.mem_thickening_iff]
    rcases le_or_gt x 0 with hx0 | hx0
    · refine ⟨0, left_mem_Icc.mpr hL.le, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx0)]
      linarith [hx.1]
    · rcases le_or_gt x L with hxL | hxL
      · refine ⟨x, ⟨hx0.le, hxL⟩, ?_⟩
        simp [hε_pos]
      · refine ⟨L, right_mem_Icc.mpr hL.le, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxL)]
        linarith [hx.2]
  have hab : -(ε / 2) ≤ L + ε / 2 := by linarith
  have huIcc : uIcc (-(ε / 2)) (L + ε / 2) = Icc (-(ε / 2)) (L + ε / 2) := uIcc_of_le hab
  have hcont_Icc : ContinuousOn D (uIcc (-(ε / 2)) (L + ε / 2)) := by
    rw [huIcc]
    intro x hx
    exact (hD_diff.differentiableAt (hs.mem_nhds (hsub_U hx).1)).continuousAt.continuousWithinAt
  have hpos_Icc : ∀ u ∈ uIcc (-(ε / 2)) (L + ε / 2), 0 < D u := by
    rw [huIcc]
    exact fun u hu ↦ (hsub_U hu).2
  have h0_mem : (0 : ℝ) ∈ uIcc (-(ε / 2)) (L + ε / 2) := by
    rw [huIcc]
    exact ⟨by linarith, by linarith⟩
  intro x hx
  have hx_Icc : x ∈ Icc (-(ε / 2)) (L + ε / 2) := Ioo_subset_Icc_self hx
  have hx_mm : x ∈ Ioo (min (-(ε / 2)) (L + ε / 2)) (max (-(ε / 2)) (L + ε / 2)) := by
    rwa [min_eq_left hab, max_eq_right hab]
  exact ⟨(hsub_U hx_Icc).2, hD_diff.differentiableAt (hs.mem_nhds (hsub_U hx_Icc).1),
    hasDerivAt_travelTime hcont_Icc hpos_Icc h0_mem hx_mm⟩

/-- The closed-form Stratonovich expression `stratonovichMFPT D r L x_r` solves the backward
Fokker-Planck MFPT boundary value problem `IsReflectingMFPT D 1 r L x_r` on `[0, L]`. -/
theorem isReflectingMFPT_stratonovichMFPT {D : ℝ → ℝ} {s : Set ℝ} {r L x_r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hs : IsOpen s) (hIcc : Icc 0 L ⊆ s)
    (hD_diff : DifferentiableOn ℝ D s) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x) :
    IsReflectingMFPT D 1 r L x_r (stratonovichMFPT D r L x_r) := by
  let y_L : ℝ := travelTime D L
  let y_r : ℝ := travelTime D x_r
  let Ttilde : ℝ → ℝ := stratonovichReducedMFPT r y_L y_r
  have hT_eq : stratonovichMFPT D r L x_r = Ttilde ∘ travelTime D := by
    ext x₀
    rfl
  obtain ⟨δ, hδ_pos, hnbhd⟩ := exists_nbhd_hasDerivAt_travelTime hL hs hIcc hD_diff hD_pos
  let V : Set ℝ := Ioo (-δ) (L + δ)
  have hIcc_V : Icc 0 L ⊆ V := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hT_deriv_V : ∀ x ∈ V,
      HasDerivAt (Ttilde ∘ travelTime D)
        (deriv Ttilde (travelTime D x) * (D x) ^ (-(1 / 2 : ℝ))) x := fun x hx ↦
    (hasDerivAt_stratonovichReducedMFPT r y_L y_r (travelTime D x)).deriv ▸
      (hasDerivAt_stratonovichReducedMFPT r y_L y_r (travelTime D x)).comp x (hnbhd x hx).2.2
  rw [hT_eq, isReflectingMFPT_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hT_deriv_V x (hIcc_V hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hV_nhds : V ∈ nhds x := isOpen_Ioo.mem_nhds (hIcc_V hx)
    have h_ev : deriv (Ttilde ∘ travelTime D) =ᶠ[nhds x]
        fun u ↦ deriv Ttilde (travelTime D u) * (D u) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [hV_nhds] with u hu
      exact (hT_deriv_V u hu).deriv
    have h1 : DifferentiableAt ℝ (fun u ↦ deriv Ttilde (travelTime D u)) x :=
      ((hasDerivAt_deriv_stratonovichReducedMFPT hr y_L y_r (travelTime D x)).differentiableAt.comp
        x (hnbhd x (hIcc_V hx)).2.2.differentiableAt)
    have h2 : DifferentiableAt ℝ (fun u ↦ (D u) ^ (-(1 / 2 : ℝ))) x :=
      (hnbhd x (hIcc_V hx)).2.1.rpow_const (Or.inl (hD_pos x hx).ne')
    exact ((h1.mul h2).congr_of_eventuallyEq h_ev).differentiableWithinAt
  · intro x hx
    have hV_nhds : V ∈ nhds x := isOpen_Ioo.mem_nhds (hIcc_V hx)
    have hy_ev : ∀ᶠ u in nhds x, HasDerivAt (travelTime D) ((D u) ^ (-(1 / 2 : ℝ))) u := by
      filter_upwards [hV_nhds] with u hu
      exact (hnbhd u hu).2.2
    have hT_ev : ∀ᶠ z in nhds (travelTime D x), DifferentiableAt ℝ Ttilde z :=
      Filter.Eventually.of_forall fun z ↦
        (hasDerivAt_stratonovichReducedMFPT r y_L y_r z).differentiableAt
    have hT'_diff : DifferentiableAt ℝ (deriv Ttilde) (travelTime D x) :=
      (hasDerivAt_deriv_stratonovichReducedMFPT hr y_L y_r (travelTime D x)).differentiableAt
    rw [mfptSpatialOp_comp_travelTime (hD_pos x hx) (hnbhd x (hIcc_V hx)).2.1 hy_ev hT_ev hT'_diff]
    have hA1 : (1 - (1 : ℝ)) / 2 * (deriv D x / Real.sqrt (D x)) *
        deriv Ttilde (travelTime D x) = 0 := by ring
    rw [hA1, add_zero]
    exact stratonovichReducedMFPT_ode hr y_L y_r (travelTime D x)
  · simp [Ttilde, stratonovichReducedMFPT]
  · rw [(hT_deriv_V L (hIcc_V (right_mem_Icc.mpr hL.le))).deriv,
      deriv_stratonovichReducedMFPT r y_L y_r]
    simp [y_L]

/-- Uniqueness characterization in the Stratonovich scenario (`A = 1`): every solution `T` of
`IsReflectingMFPT D 1 r L x_r T` equals `stratonovichMFPT D r L x_r` on `[0, L]`. -/
theorem eq_stratonovichMFPT_of_isReflectingMFPT {D T : ℝ → ℝ} {s : Set ℝ} {r L x_r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hx_r : x_r ∈ Icc 0 L) (hs : IsOpen s) (hIcc : Icc 0 L ⊆ s)
    (hD_diff : DifferentiableOn ℝ D s) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x)
    (hT : IsReflectingMFPT D 1 r L x_r T) :
    ∀ x ∈ Icc 0 L, T x = stratonovichMFPT D r L x_r x :=
  eq_of_isReflectingMFPT hL hr hx_r (hD_diff.mono hIcc) hD_pos hT
    (isReflectingMFPT_stratonovichMFPT hL hr hs hIcc hD_diff hD_pos)

/-- For a constant diffusivity `D(x) = D₀ > 0`, `stratonovichMFPT` reduces identically to the
homogeneous reflecting-boundary formula `homoReflectingMFPT D₀ r L x_r x₀`. -/
theorem stratonovichMFPT_const {D₀ r L x_r x₀ : ℝ} (hD₀ : 0 < D₀) (hr : 0 ≤ r) :
    stratonovichMFPT (fun _ ↦ D₀) r L x_r x₀ = homoReflectingMFPT D₀ r L x_r x₀ := by
  have hy : ∀ x : ℝ, travelTime (fun _ ↦ D₀) x = x / Real.sqrt D₀ := by
    intro x
    rw [travelTime_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      Real.sqrt_eq_rpow, Real.rpow_neg hD₀.le, ← div_eq_mul_inv]
  have harg : ∀ x : ℝ, Real.sqrt r * (x / Real.sqrt D₀) = Real.sqrt (r / D₀) * x := by
    intro x
    rw [Real.sqrt_div hr, div_mul_eq_mul_div, mul_div_assoc]
  have hsub_arg : ∀ x : ℝ,
      Real.sqrt r * (L / Real.sqrt D₀ - x / Real.sqrt D₀) = Real.sqrt (r / D₀) * (L - x) := by
    intro x
    rw [mul_sub, harg L, harg x, ← mul_sub]
  rw [stratonovichMFPT_def, homoReflectingMFPT_def, hy L, hy x₀, hy x_r, harg L,
    hsub_arg x₀, hsub_arg x_r]
  have hneg : Real.sqrt (r / D₀) * (x₀ - L) = -(Real.sqrt (r / D₀) * (L - x₀)) := by ring
  rw [hneg, Real.cosh_neg]

/-- The homogeneous formula `homoReflectingMFPT D₀ r L x_r` solves the backward Fokker-Planck
boundary value problem `IsReflectingMFPT (fun _ ↦ D₀) 1 r L x_r` on `[0, L]`. -/
theorem isReflectingMFPT_homoReflectingMFPT {D₀ r L x_r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hD₀ : 0 < D₀) :
    IsReflectingMFPT (fun _ ↦ D₀) 1 r L x_r (homoReflectingMFPT D₀ r L x_r) := by
  have h_eq : homoReflectingMFPT D₀ r L x_r = stratonovichMFPT (fun _ ↦ D₀) r L x_r := by
    ext x₀
    exact (stratonovichMFPT_const hD₀ hr.le).symm
  rw [h_eq]
  exact isReflectingMFPT_stratonovichMFPT hL hr isOpen_univ (subset_univ _)
    (differentiableOn_const D₀) (fun _ _ ↦ hD₀)

/-- The oscillatory cosine diffusivity profile `cosineDiffusivity D₀ d k L` is everywhere
differentiable on `ℝ`. -/
theorem differentiable_cosineDiffusivity (D₀ d : ℝ) (k : ℤ) (L : ℝ) :
    Differentiable ℝ (cosineDiffusivity D₀ d k L) := by
  intro x
  have h1 : HasDerivAt (fun u ↦ (k : ℝ) * Real.pi * u / L) ((k : ℝ) * Real.pi / L) x := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi / L)
  have h2 : HasDerivAt (fun u ↦ D₀ + d * Real.cos ((k : ℝ) * Real.pi * u / L))
      (d * (-Real.sin ((k : ℝ) * Real.pi * x / L) * ((k : ℝ) * Real.pi / L))) x :=
    (((Real.hasDerivAt_cos _).comp x h1).const_mul d).const_add D₀
  have heq : cosineDiffusivity D₀ d k L = fun u ↦ D₀ + d * Real.cos ((k : ℝ) * Real.pi * u / L) :=
    rfl
  rw [heq]
  exact h2.differentiableAt

/-- For any nonzero integer wavenumber `k`, the spatial average of `cosineDiffusivity D₀ d k L`
over `[0, L]` equals `D₀`. -/
theorem integral_cosineDiffusivity {D₀ d L : ℝ} {k : ℤ} (hL : 0 < L) (hk : k ≠ 0) :
    (1 / L) * ∫ x in (0 : ℝ)..L, cosineDiffusivity D₀ d k L x = D₀ := by
  let ω : ℝ := (k : ℝ) * Real.pi / L
  have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) hL.ne'
  let F : ℝ → ℝ := fun x ↦ D₀ * x + (d / ω) * Real.sin (ω * x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt F (cosineDiffusivity D₀ d k L x) x := by
    intro x _
    have h1 : HasDerivAt (fun u ↦ ω * u) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hsin : HasDerivAt (fun u ↦ (d / ω) * Real.sin (ω * u)) (d * Real.cos (ω * x)) x := by
      have h0 := ((Real.hasDerivAt_sin (ω * x)).comp x h1).const_mul (d / ω)
      have hval : (d / ω) * (Real.cos (ω * x) * ω) = d * Real.cos (ω * x) := by
        field_simp [hω]
      rwa [hval] at h0
    have hadd := ((hasDerivAt_id x).const_mul D₀).add hsin
    have hval2 : D₀ * 1 + d * Real.cos (ω * x) = cosineDiffusivity D₀ d k L x := by
      rw [cosineDiffusivity_def]
      simp only [ω, div_mul_eq_mul_div, mul_one]
    rwa [hval2] at hadd
  have hint : IntervalIntegrable (cosineDiffusivity D₀ d k L) volume 0 L :=
    (differentiable_cosineDiffusivity D₀ d k L).continuous.intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFL : F L = D₀ * L := by
    have hωL : ω * L = (k : ℝ) * Real.pi := div_mul_cancel₀ _ hL.ne'
    simp [F, hωL, Real.sin_int_mul_pi]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hFL, hF0, sub_zero]
  field_simp [hL.ne']

private lemma inv_sqrt_tangent_eq {u D₀ : ℝ} (hu : 0 < u) (hD₀ : 0 < D₀) :
    u ^ (-(1 / 2 : ℝ)) -
      (D₀ ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * D₀ ^ (-(3 / 2 : ℝ)) * (u - D₀)) =
      (Real.sqrt u - Real.sqrt D₀) ^ 2 * (Real.sqrt u + 2 * Real.sqrt D₀) /
        (2 * Real.sqrt u * Real.sqrt D₀ ^ 3) := by
  set a : ℝ := Real.sqrt u
  set b : ℝ := Real.sqrt D₀
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hb : 0 < b := Real.sqrt_pos.mpr hD₀
  have hu_sq : u = a ^ 2 := (Real.sq_sqrt hu.le).symm
  have hD₀_sq : D₀ = b ^ 2 := (Real.sq_sqrt hD₀.le).symm
  have hu_pow : u ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
    rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  have hD₀_pow1 : D₀ ^ (-(1 / 2 : ℝ)) = b⁻¹ := by
    rw [Real.rpow_neg hD₀.le, ← Real.sqrt_eq_rpow]
  have hD₀_pow3 : D₀ ^ (-(3 / 2 : ℝ)) = (b ^ 3)⁻¹ := by
    have hexp : -(3 / 2 : ℝ) = ((1 / 2 : ℝ) * (3 : ℝ)) * (-1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_mul hD₀.le, Real.rpow_mul hD₀.le, ← Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, Real.rpow_neg_one]
    rfl
  rw [hu_pow, hD₀_pow1, hD₀_pow3, hu_sq, hD₀_sq]
  field_simp [ha.ne', hb.ne']
  ring

private lemma inv_sqrt_tangent_nonneg {u D₀ : ℝ} (hu : 0 < u) (hD₀ : 0 < D₀) :
    0 ≤ u ^ (-(1 / 2 : ℝ)) -
      (D₀ ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * D₀ ^ (-(3 / 2 : ℝ)) * (u - D₀)) := by
  rw [inv_sqrt_tangent_eq hu hD₀]
  have ha : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hb : 0 < Real.sqrt D₀ := Real.sqrt_pos.mpr hD₀
  positivity

private lemma inv_sqrt_tangent_pos {u D₀ : ℝ} (hu : 0 < u) (hD₀ : 0 < D₀) (hne : u ≠ D₀) :
    0 < u ^ (-(1 / 2 : ℝ)) -
      (D₀ ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * D₀ ^ (-(3 / 2 : ℝ)) * (u - D₀)) := by
  rw [inv_sqrt_tangent_eq hu hD₀]
  have ha : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hb : 0 < Real.sqrt D₀ := Real.sqrt_pos.mpr hD₀
  have hab_ne : Real.sqrt u ≠ Real.sqrt D₀ := fun h ↦ hne ((Real.sqrt_inj hu.le hD₀.le).mp h)
  have hsq_pos : 0 < (Real.sqrt u - Real.sqrt D₀) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hab_ne)
  positivity

private lemma integral_inv_sqrt_tangent {D : ℝ → ℝ} {D₀ L : ℝ}
    (hL : 0 < L) (hD₀ : 0 < D₀) (hD_cont : ContinuousOn D (Icc 0 L))
    (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x) (hmean : (1 / L) * ∫ x in (0 : ℝ)..L, D x = D₀) :
    ∫ x in (0 : ℝ)..L, ((D x) ^ (-(1 / 2 : ℝ)) -
      (D₀ ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * D₀ ^ (-(3 / 2 : ℝ)) * (D x - D₀))) =
      travelTime D L - L / Real.sqrt D₀ := by
  have huIcc : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL.le
  have hcont_pow : ContinuousOn (fun x ↦ (D x) ^ (-(1 / 2 : ℝ))) (Icc 0 L) :=
    fun x hx ↦ (hD_cont x hx).rpow_const (Or.inl (hD_pos x hx).ne')
  have hint_pow : IntervalIntegrable (fun x ↦ (D x) ^ (-(1 / 2 : ℝ))) volume 0 L :=
    (huIcc ▸ hcont_pow).intervalIntegrable
  have hint_D : IntervalIntegrable D volume 0 L := (huIcc ▸ hD_cont).intervalIntegrable
  have hint_lin : IntervalIntegrable
      (fun x ↦ D₀ ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * D₀ ^ (-(3 / 2 : ℝ)) * (D x - D₀)) volume 0 L :=
    intervalIntegrable_const.sub ((hint_D.sub intervalIntegrable_const).const_mul _)
  rw [intervalIntegral.integral_sub hint_pow hint_lin,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((hint_D.sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_D intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, sub_zero, travelTime_def]
  have hint_eq : ∫ x in (0 : ℝ)..L, D x = L * D₀ := by
    have h1 := congr_arg (L * ·) hmean
    rw [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at h1
    exact h1
  rw [hint_eq, sub_self, mul_zero, sub_zero, Real.sqrt_eq_rpow, Real.rpow_neg hD₀.le,
    ← div_eq_mul_inv]

/-- Jensen lower bound on the total travel time across `[0, L]`: for any positive continuous
diffusivity `D` with spatial average `D₀`, `L / √D₀ ≤ travelTime D L`. -/
theorem div_sqrt_le_travelTime {D : ℝ → ℝ} {D₀ L : ℝ}
    (hL : 0 < L) (hD₀ : 0 < D₀) (hD_cont : ContinuousOn D (Icc 0 L))
    (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x) (hmean : (1 / L) * ∫ x in (0 : ℝ)..L, D x = D₀) :
    L / Real.sqrt D₀ ≤ travelTime D L := by
  let g : ℝ → ℝ := fun x ↦ (D x) ^ (-(1 / 2 : ℝ)) -
    (D₀ ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * D₀ ^ (-(3 / 2 : ℝ)) * (D x - D₀))
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, g x :=
    intervalIntegral.integral_nonneg hL.le fun x hx ↦ inv_sqrt_tangent_nonneg (hD_pos x hx) hD₀
  have hid := integral_inv_sqrt_tangent hL hD₀ hD_cont hD_pos hmean
  linarith

/-- Strict Jensen lower bound on the total travel time across `[0, L]`: for any non-constant
positive continuous diffusivity `D` with spatial average `D₀`, `L / √D₀ < travelTime D L`. -/
theorem div_sqrt_lt_travelTime {D : ℝ → ℝ} {D₀ L : ℝ}
    (hL : 0 < L) (hD₀ : 0 < D₀) (hD_cont : ContinuousOn D (Icc 0 L))
    (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x) (hmean : (1 / L) * ∫ x in (0 : ℝ)..L, D x = D₀)
    (hne : ∃ x ∈ Icc 0 L, D x ≠ D₀) :
    L / Real.sqrt D₀ < travelTime D L := by
  let g : ℝ → ℝ := fun x ↦ (D x) ^ (-(1 / 2 : ℝ)) -
    (D₀ ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * D₀ ^ (-(3 / 2 : ℝ)) * (D x - D₀))
  have hcont_pow : ContinuousOn (fun x ↦ (D x) ^ (-(1 / 2 : ℝ))) (Icc 0 L) :=
    fun x hx ↦ (hD_cont x hx).rpow_const (Or.inl (hD_pos x hx).ne')
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    hcont_pow.sub (continuousOn_const.sub (continuousOn_const.mul (hD_cont.sub continuousOn_const)))
  obtain ⟨x₁, hx₁, hx₁_ne⟩ := hne
  have hpos : 0 < ∫ x in (0 : ℝ)..L, g x :=
    intervalIntegral.integral_pos hL hg_cont
      (fun x hx ↦ inv_sqrt_tangent_nonneg (hD_pos x (Ioc_subset_Icc_self hx)) hD₀)
      ⟨x₁, hx₁, inv_sqrt_tangent_pos (hD_pos x₁ hx₁) hD₀ hx₁_ne⟩
  have hid := integral_inv_sqrt_tangent hL hD₀ hD_cont hD_pos hmean
  linarith

/-- For any non-constant positive continuous diffusivity `D` on `[0, L]` with spatial average `D₀`,
the Stratonovich MFPT when resetting and starting at the reflecting boundary `x₀ = x_r = L` is
strictly larger than in the homogeneous medium with diffusivity `D₀`. -/
theorem stratonovichMFPT_right_gt_homo {D : ℝ → ℝ} {D₀ r L : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hD₀ : 0 < D₀) (hD_cont : ContinuousOn D (Icc 0 L))
    (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x) (hmean : (1 / L) * ∫ x in (0 : ℝ)..L, D x = D₀)
    (hne : ∃ x ∈ Icc 0 L, D x ≠ D₀) :
    homoReflectingMFPT D₀ r L L L < stratonovichMFPT D r L L L := by
  have hy_lt : L / Real.sqrt D₀ < travelTime D L :=
    div_sqrt_lt_travelTime hL hD₀ hD_cont hD_pos hmean hne
  have harg_lt : Real.sqrt (r / D₀) * L < Real.sqrt r * travelTime D L := by
    rw [Real.sqrt_div hr.le, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hy_lt (Real.sqrt_pos.mpr hr)
  have harg_nonneg : 0 ≤ Real.sqrt (r / D₀) * L :=
    mul_nonneg (Real.sqrt_nonneg _) hL.le
  have hcosh_lt :
      Real.cosh (Real.sqrt (r / D₀) * L) < Real.cosh (Real.sqrt r * travelTime D L) := by
    refine Real.cosh_lt_cosh.mpr ?_
    rw [abs_of_nonneg harg_nonneg, abs_of_nonneg (harg_nonneg.trans harg_lt.le)]
    exact harg_lt
  rw [homoReflectingMFPT_def, stratonovichMFPT_def]
  simp only [sub_self, mul_zero, Real.cosh_zero, mul_one]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hcosh_lt 1) hr

/-- Specialization of `stratonovichMFPT_right_gt_homo` to a nontrivial oscillatory cosine profile
`cosineDiffusivity D₀ d k L` (`|d| < D₀`, `d ≠ 0`, `k ≠ 0`): at `x₀ = x_r = L`, the Stratonovich
MFPT strictly exceeds the homogeneous MFPT `homoReflectingMFPT D₀ r L L L`. -/
theorem stratonovichMFPT_cosine_right_gt_homo {D₀ d r L : ℝ} {k : ℤ}
    (hL : 0 < L) (hr : 0 < r) (hD₀ : 0 < D₀) (hd_abs : |d| < D₀) (hd_ne : d ≠ 0) (hk : k ≠ 0) :
    homoReflectingMFPT D₀ r L L L < stratonovichMFPT (cosineDiffusivity D₀ d k L) r L L L := by
  refine stratonovichMFPT_right_gt_homo hL hr hD₀
    (differentiable_cosineDiffusivity D₀ d k L).continuous.continuousOn
    (fun x _ ↦ cosineDiffusivity_pos hd_abs k L x)
    (integral_cosineDiffusivity hL hk)
    ⟨0, left_mem_Icc.mpr hL.le, ?_⟩
  rw [cosineDiffusivity_def]
  simp [hd_ne]

end

end Papers.arxiv_2408_04726
