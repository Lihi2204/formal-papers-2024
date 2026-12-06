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

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.BesselI
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions and Coordinate Transformations for Heterogeneous Resetting MFPT

Core definitions, diffusivity profiles, modified Bessel auxiliary kernels, and the Lamperti
travel-time coordinate transformation for the backward Fokker-Planck mean first-passage time
(MFPT) boundary value problem in one-dimensional heterogeneous media with stochastic resetting.

## Main declarations

- `Papers.arxiv_2408_04726.mfptSpatialOp`: backward spatial differential operator
  `D(x)^(A/2) * d/dx (D(x)^(1 - A/2) * T'(x))` under general noise prescription `A`.
- `Papers.arxiv_2408_04726.IsReflectingMFPT`: boundary value problem for the MFPT on `[0, L]`
  with absorbing target at `0` and reflecting boundary at `L`.
- `Papers.arxiv_2408_04726.IsTwoAbsorbingMFPT`: boundary value problem for the MFPT on `[0, L]`
  with absorbing boundaries at both `0` and `L`.
- `Papers.arxiv_2408_04726.travelTime`: Lamperti travel-time coordinate
  `y(x) = ∫₀ˣ D(x')^(-1/2) dx'`.
- `Papers.arxiv_2408_04726.linearDiffusivity`: linear diffusivity profile
  `D(x) = D₀ + α * (x - L / 2)`.
- `Papers.arxiv_2408_04726.cosineDiffusivity`: oscillatory cosine diffusivity profile
  `D(x) = D₀ + d * cos(k * π * x / L)`.
- `Papers.arxiv_2408_04726.besselAuxU`: modified Bessel combination `U_A(v, w)`.
- `Papers.arxiv_2408_04726.besselWronskianW`: modified Bessel determinant kernel `W_A(u, v)`.
- `Papers.arxiv_2408_04726.mfptSpatialOp_comp_travelTime`: transformation of `mfptSpatialOp`
  under `y = travelTime D`.

## Source correspondence

- `MAIN.tex` (`arXiv:2408.04726v1`):
  - Eq. (`eq:mfpt-general`), lines 136-138: `mfptSpatialOp`, `IsReflectingMFPT`.
  - Eq. (`eq:linearD`), lines 164-166: `linearDiffusivity`.
  - Eq. (`eq:y`), lines 179-181: `travelTime`.
  - Eq. (`eq:U_def`), lines 201-204: `besselAuxU`.
  - Eq. (`eq:Dcos`), lines 327-329: `cosineDiffusivity`.
  - Eq. (`eq:wdef`), lines 491-493: `besselWronskianW`.

## Formalization Notes

None in the definitions of this module.
-/

namespace Papers.arxiv_2408_04726

open Real Set MeasureTheory intervalIntegral

public section

/-- Backward Fokker-Planck spatial differential operator
`D(x)^(A / 2) * d/dx (D(x)^(1 - A / 2) * T'(x))` under noise prescription `A`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mfptSpatialOp (D : ℝ → ℝ) (A : ℝ) (T : ℝ → ℝ) (x : ℝ) : ℝ :=
  D x ^ (A / 2) * deriv (fun u ↦ D u ^ (1 - A / 2) * deriv T u) x

theorem mfptSpatialOp_def (D : ℝ → ℝ) (A : ℝ) (T : ℝ → ℝ) (x : ℝ) :
    mfptSpatialOp D A T x =
      D x ^ (A / 2) * deriv (fun u ↦ D u ^ (1 - A / 2) * deriv T u) x :=
  rfl

/-- `IsReflectingMFPT D A r L x_r T` holds when `T` is twice differentiable on `[0, L]`,
solves the backward MFPT equation `mfptSpatialOp D A T x + r * T x_r - r * T x = -1` on `[0, L]`,
and satisfies absorbing boundary condition `T 0 = 0` and reflecting boundary condition
`deriv T L = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsReflectingMFPT (D : ℝ → ℝ) (A r L x_r : ℝ) (T : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ T (Icc 0 L) ∧
  DifferentiableOn ℝ (deriv T) (Icc 0 L) ∧
  (∀ x ∈ Icc 0 L, mfptSpatialOp D A T x + r * T x_r - r * T x = -1) ∧
  T 0 = 0 ∧
  deriv T L = 0

theorem isReflectingMFPT_iff (D : ℝ → ℝ) (A r L x_r : ℝ) (T : ℝ → ℝ) :
    IsReflectingMFPT D A r L x_r T ↔
      DifferentiableOn ℝ T (Icc 0 L) ∧
      DifferentiableOn ℝ (deriv T) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, mfptSpatialOp D A T x + r * T x_r - r * T x = -1) ∧
      T 0 = 0 ∧
      deriv T L = 0 :=
  Iff.rfl

/-- `IsTwoAbsorbingMFPT D A r L x_r T` holds when `T` is twice differentiable on `[0, L]`,
solves the backward MFPT equation `mfptSpatialOp D A T x + r * T x_r - r * T x = -1` on `[0, L]`,
and satisfies absorbing boundary conditions `T 0 = 0` and `T L = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsTwoAbsorbingMFPT (D : ℝ → ℝ) (A r L x_r : ℝ) (T : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ T (Icc 0 L) ∧
  DifferentiableOn ℝ (deriv T) (Icc 0 L) ∧
  (∀ x ∈ Icc 0 L, mfptSpatialOp D A T x + r * T x_r - r * T x = -1) ∧
  T 0 = 0 ∧
  T L = 0

theorem isTwoAbsorbingMFPT_iff (D : ℝ → ℝ) (A r L x_r : ℝ) (T : ℝ → ℝ) :
    IsTwoAbsorbingMFPT D A r L x_r T ↔
      DifferentiableOn ℝ T (Icc 0 L) ∧
      DifferentiableOn ℝ (deriv T) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, mfptSpatialOp D A T x + r * T x_r - r * T x = -1) ∧
      T 0 = 0 ∧
      T L = 0 :=
  Iff.rfl

/-- Lamperti travel-time coordinate `y(x) = ∫₀ˣ D(x')^(-1/2) dx'`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def travelTime (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, (D u) ^ (-(1 / 2 : ℝ))

theorem travelTime_def (D : ℝ → ℝ) (x : ℝ) :
    travelTime D x = ∫ u in (0 : ℝ)..x, (D u) ^ (-(1 / 2 : ℝ)) :=
  rfl

@[simp]
theorem travelTime_zero (D : ℝ → ℝ) : travelTime D 0 = 0 := by
  simp [travelTime]

/-- Linear diffusivity profile `D(x) = D₀ + α * (x - L / 2)` with mean `D₀` on `[0, L]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearDiffusivity (D₀ α L x : ℝ) : ℝ :=
  D₀ + α * (x - L / 2)

theorem linearDiffusivity_def (D₀ α L x : ℝ) :
    linearDiffusivity D₀ α L x = D₀ + α * (x - L / 2) :=
  rfl

@[simp]
theorem deriv_linearDiffusivity (D₀ α L : ℝ) :
    deriv (linearDiffusivity D₀ α L) = fun _ ↦ α := by
  ext x
  have h : HasDerivAt (fun u ↦ D₀ + α * (u - L / 2)) α x := by
    simpa using (((hasDerivAt_id x).sub_const (L / 2)).const_mul α).const_add D₀
  exact h.deriv

theorem differentiable_linearDiffusivity (D₀ α L : ℝ) :
    Differentiable ℝ (linearDiffusivity D₀ α L) := by
  intro x
  have h : HasDerivAt (fun u ↦ D₀ + α * (u - L / 2)) α x := by
    simpa using (((hasDerivAt_id x).sub_const (L / 2)).const_mul α).const_add D₀
  exact h.differentiableAt

theorem linearDiffusivity_pos {D₀ α L x : ℝ} (hL : 0 < L) (hα : |α| < 2 * D₀ / L)
    (hx : x ∈ Icc 0 L) : 0 < linearDiffusivity D₀ α L x := by
  rw [abs_lt] at hα
  have hlow : -2 * D₀ < α * L := by
    have h1 := (lt_div_iff₀ hL).mp (neg_lt.mp hα.1)
    linarith
  have hhigh : α * L < 2 * D₀ := (lt_div_iff₀ hL).mp hα.2
  rw [linearDiffusivity_def]
  rcases le_or_gt α 0 with hα0 | hα0
  · have h1 : α * (L - L / 2) ≤ α * (x - L / 2) :=
      mul_le_mul_of_nonpos_left (by linarith [hx.2]) hα0
    linarith
  · have h1 : α * (0 - L / 2) ≤ α * (x - L / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) hα0.le
    linarith

/-- Oscillatory cosine diffusivity profile `D(x) = D₀ + d * cos(k * π * x / L)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cosineDiffusivity (D₀ d : ℝ) (k : ℤ) (L x : ℝ) : ℝ :=
  D₀ + d * Real.cos ((k : ℝ) * Real.pi * x / L)

theorem cosineDiffusivity_def (D₀ d : ℝ) (k : ℤ) (L x : ℝ) :
    cosineDiffusivity D₀ d k L x = D₀ + d * Real.cos ((k : ℝ) * Real.pi * x / L) :=
  rfl

theorem cosineDiffusivity_pos {D₀ d : ℝ} (hd : |d| < D₀) (k : ℤ) (L x : ℝ) :
    0 < cosineDiffusivity D₀ d k L x := by
  rw [cosineDiffusivity_def]
  have hcos : -1 ≤ Real.cos ((k : ℝ) * Real.pi * x / L) := Real.neg_one_le_cos _
  have hcos1 : Real.cos ((k : ℝ) * Real.pi * x / L) ≤ 1 := Real.cos_le_one _
  rw [abs_lt] at hd
  rcases le_or_gt d 0 with hd0 | hd0
  · nlinarith
  · nlinarith

/-- Auxiliary modified Bessel combination
`U_A(v, w) = K_{A/2}(v) * I_{(A-2)/2}(w) + I_{A/2}(v) * K_{(A-2)/2}(w)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def besselAuxU (A v w : ℝ) : ℝ :=
  Real.besselK (A / 2) v * Real.besselI ((A - 2) / 2) w +
    Real.besselI (A / 2) v * Real.besselK ((A - 2) / 2) w

theorem besselAuxU_def (A v w : ℝ) :
    besselAuxU A v w =
      Real.besselK (A / 2) v * Real.besselI ((A - 2) / 2) w +
        Real.besselI (A / 2) v * Real.besselK ((A - 2) / 2) w :=
  rfl

/-- Modified Bessel cross-product kernel
`W_A(u, v) = (u * v)^(A/2) * (K_{A/2}(u) * I_{A/2}(v) - I_{A/2}(u) * K_{A/2}(v))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def besselWronskianW (A u v : ℝ) : ℝ :=
  (u * v) ^ (A / 2) *
    (Real.besselK (A / 2) u * Real.besselI (A / 2) v -
      Real.besselI (A / 2) u * Real.besselK (A / 2) v)

theorem besselWronskianW_def (A u v : ℝ) :
    besselWronskianW A u v =
      (u * v) ^ (A / 2) *
        (Real.besselK (A / 2) u * Real.besselI (A / 2) v -
          Real.besselI (A / 2) u * Real.besselK (A / 2) v) :=
  rfl

@[simp]
theorem besselWronskianW_self (A u : ℝ) : besselWronskianW A u u = 0 := by
  simp [besselWronskianW, mul_comm]

theorem besselWronskianW_swap (A u v : ℝ) :
    besselWronskianW A u v = -besselWronskianW A v u := by
  simp only [besselWronskianW]
  rw [mul_comm u v]
  ring

/-! ### Travel-Time Coordinate Properties -/

theorem hasDerivAt_travelTime {D : ℝ → ℝ} {a b x : ℝ} (hcont : ContinuousOn D (uIcc a b))
    (hpos : ∀ u ∈ uIcc a b, 0 < D u) (h0 : (0 : ℝ) ∈ uIcc a b) (hx : x ∈ Ioo (min a b) (max a b)) :
    HasDerivAt (travelTime D) ((D x) ^ (-(1 / 2 : ℝ))) x := by
  have hx_u : x ∈ uIcc a b := Ioo_subset_Icc_self hx
  have hcont_pow : ContinuousOn (fun u ↦ (D u) ^ (-(1 / 2 : ℝ))) (uIcc a b) :=
    fun u hu ↦ (hcont u hu).rpow_const (Or.inl (hpos u hu).ne')
  have hint : IntervalIntegrable (fun u ↦ (D u) ^ (-(1 / 2 : ℝ))) volume 0 x :=
    (hcont_pow.mono (uIcc_subset_uIcc h0 hx_u)).intervalIntegrable
  exact integral_hasDerivAt_right hint
    ((hcont_pow.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    ((hcont_pow.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hx.1 hx.2))

theorem travelTime_strictMonoOn {D : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn D (Icc a b))
    (hpos : ∀ u ∈ Icc a b, 0 < D u) (h0 : (0 : ℝ) ∈ Icc a b) :
    StrictMonoOn (travelTime D) (Icc a b) := by
  have hab : a ≤ b := le_trans h0.1 h0.2
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hcont_pow : ContinuousOn (fun u ↦ (D u) ^ (-(1 / 2 : ℝ))) (Icc a b) :=
    fun u hu ↦ (hcont u hu).rpow_const (Or.inl (hpos u hu).ne')
  have hprim : ContinuousOn (travelTime D) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (huIcc ▸ hcont_pow).intervalIntegrable (huIcc ▸ h0)
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro x hx
    exact (huIcc ▸ hprim) x hx
  · intro x hx
    rw [interior_Icc] at hx
    have hx_mm : x ∈ Ioo (min a b) (max a b) := by
      rwa [min_eq_left hab, max_eq_right hab]
    rw [(hasDerivAt_travelTime (huIcc ▸ hcont) (huIcc ▸ hpos) (huIcc ▸ h0) hx_mm).deriv]
    exact rpow_pos_of_pos (hpos x (Ioo_subset_Icc_self hx)) _

theorem travelTime_pos {D : ℝ → ℝ} {L x : ℝ} (hcont : ContinuousOn D (Icc 0 L))
    (hpos : ∀ u ∈ Icc 0 L, 0 < D u) (hx : x ∈ Ioc 0 L) : 0 < travelTime D x := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr (le_trans hx.1.le hx.2)
  have hmono := travelTime_strictMonoOn hcont hpos h0
  rw [← travelTime_zero D]
  exact hmono h0 (Ioc_subset_Icc_self hx) hx.1

theorem travelTime_nonneg {D : ℝ → ℝ} {L x : ℝ} (hcont : ContinuousOn D (Icc 0 L))
    (hpos : ∀ u ∈ Icc 0 L, 0 < D u) (hx : x ∈ Icc 0 L) : 0 ≤ travelTime D x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · exact (travelTime_pos hcont hpos ⟨hx0, hx.2⟩).le

/-- Under the travel-time change of variables `y = travelTime D`, the backward spatial operator
transforms as `mfptSpatialOp D A (Ttilde ∘ y) x = Ttilde''(y(x)) +
((1 - A) / 2) * (D'(x) / √D(x)) * Ttilde'(y(x))`. -/
theorem mfptSpatialOp_comp_travelTime {D Ttilde : ℝ → ℝ} {A x : ℝ}
    (hD_pos : 0 < D x) (hD_diff : DifferentiableAt ℝ D x)
    (hy_diff : ∀ᶠ u in nhds x, HasDerivAt (travelTime D) ((D u) ^ (-(1 / 2 : ℝ))) u)
    (hT_diff : ∀ᶠ z in nhds (travelTime D x), DifferentiableAt ℝ Ttilde z)
    (hT'_diff : DifferentiableAt ℝ (deriv Ttilde) (travelTime D x)) :
    mfptSpatialOp D A (Ttilde ∘ travelTime D) x =
      deriv (deriv Ttilde) (travelTime D x) +
        (1 - A) / 2 * (deriv D x / Real.sqrt (D x)) * deriv Ttilde (travelTime D x) := by
  have hy_x : HasDerivAt (travelTime D) ((D x) ^ (-(1 / 2 : ℝ))) x := hy_diff.self_of_nhds
  have hD_nhds : ∀ᶠ u in nhds x, 0 < D u :=
    hD_diff.continuousAt.eventually (lt_mem_nhds hD_pos)
  have hT_nhds : ∀ᶠ u in nhds x, DifferentiableAt ℝ Ttilde (travelTime D u) :=
    hy_x.continuousAt.eventually hT_diff
  have h_eq :
      (fun u ↦ D u ^ (1 - A / 2) * deriv (Ttilde ∘ travelTime D) u) =ᶠ[nhds x]
        (fun u ↦ D u ^ ((1 - A) / 2) * deriv Ttilde (travelTime D u)) := by
    filter_upwards [hy_diff, hD_nhds, hT_nhds] with u hyu hDu hTu
    have hcomp : deriv (Ttilde ∘ travelTime D) u =
        deriv Ttilde (travelTime D u) * (D u) ^ (-(1 / 2 : ℝ)) := by
      rw [deriv_comp u hTu hyu.differentiableAt, hyu.deriv]
    rw [hcomp, ← mul_assoc, mul_comm (D u ^ (1 - A / 2)), mul_assoc,
      ← rpow_add hDu]
    ring_nf
  have h_deriv_eq :
      deriv (fun u ↦ D u ^ (1 - A / 2) * deriv (Ttilde ∘ travelTime D) u) x =
        deriv (fun u ↦ D u ^ ((1 - A) / 2) * deriv Ttilde (travelTime D u)) x :=
    h_eq.deriv_eq
  have hp1 : HasDerivAt (fun u ↦ D u ^ ((1 - A) / 2))
      (((1 - A) / 2) * D x ^ ((1 - A) / 2 - 1) * deriv D x) x := by
    convert (hD_diff.hasDerivAt).rpow_const (Or.inl hD_pos.ne') using 1
    ring
  have hp2 : HasDerivAt (fun u ↦ deriv Ttilde (travelTime D u))
      (deriv (deriv Ttilde) (travelTime D x) * (D x) ^ (-(1 / 2 : ℝ))) x :=
    HasDerivAt.comp x hT'_diff.hasDerivAt hy_x
  have hp_prod := hp1.mul hp2
  have h_mul_eq :
      (fun u ↦ D u ^ ((1 - A) / 2) * deriv Ttilde (travelTime D u)) =
        (fun u ↦ D u ^ ((1 - A) / 2)) * (fun u ↦ deriv Ttilde (travelTime D u)) :=
    rfl
  rw [mfptSpatialOp_def, h_deriv_eq, h_mul_eq, hp_prod.deriv]
  have hsqrt : Real.sqrt (D x) = D x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (D x)
  have hinv_sqrt : (D x) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (D x))⁻¹ := by
    rw [hsqrt, rpow_neg hD_pos.le]
  have hpow1 : D x ^ (A / 2) * (D x ^ ((1 - A) / 2) * (D x) ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← mul_assoc, ← rpow_add hD_pos, ← rpow_add hD_pos]
    have hexp : A / 2 + (1 - A) / 2 + -(1 / 2 : ℝ) = 0 := by ring
    rw [hexp, rpow_zero]
  have hpow2 : D x ^ (A / 2) * D x ^ ((1 - A) / 2 - 1) = (Real.sqrt (D x))⁻¹ := by
    rw [← rpow_add hD_pos]
    have hexp : A / 2 + ((1 - A) / 2 - 1) = -(1 / 2 : ℝ) := by ring
    rw [hexp, hinv_sqrt]
  calc
    D x ^ (A / 2) *
        (((1 - A) / 2) * D x ^ ((1 - A) / 2 - 1) * deriv D x * deriv Ttilde (travelTime D x) +
          D x ^ ((1 - A) / 2) *
            (deriv (deriv Ttilde) (travelTime D x) * (D x) ^ (-(1 / 2 : ℝ))))
      = (D x ^ (A / 2) * (D x ^ ((1 - A) / 2) * (D x) ^ (-(1 / 2 : ℝ)))) *
          deriv (deriv Ttilde) (travelTime D x) +
        (1 - A) / 2 * (D x ^ (A / 2) * D x ^ ((1 - A) / 2 - 1)) *
          deriv D x * deriv Ttilde (travelTime D x) := by ring
    _ = deriv (deriv Ttilde) (travelTime D x) +
          (1 - A) / 2 * (deriv D x / Real.sqrt (D x)) * deriv Ttilde (travelTime D x) := by
      rw [hpow1, hpow2, one_mul, div_eq_mul_inv]
      ring

end

end Papers.arxiv_2408_04726
