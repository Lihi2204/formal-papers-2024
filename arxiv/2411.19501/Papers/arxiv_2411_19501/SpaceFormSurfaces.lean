module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A Characterization of Curves
   that Lie on a Totally Umbilical Surface of a Space Form", arXiv:2411.19501,
   https://arxiv.org/abs/2411.19501. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_19501.FrenetFrame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characterization of Curves on Totally Umbilical Surfaces of `ℍ³` and `𝕊³`

This module formalizes the Frenet characterizations of curves lying on totally umbilical surfaces
in $3$-dimensional hyperbolic space $\mathbb{H}^3$ (`c = -1`) and the unit $3$-sphere
$\mathbb{S}^3$ (`c = 1`) under standard Lean axioms, built on
`Papers.arxiv_2411_19501.FrenetFrame` and `Papers.arxiv_2411_19501.Model`:

1. Unified space-form contact and osculating-center reductions (`c ∈ {-1, 1}`), including
   vanishing-torsion characterization for totally geodesic planes/spheres, the curvature-torsion
   differential invariant `1 / κ^2 + κ'^2 / (κ^4 τ^2)`, and constancy of the osculating surface
   center `\eqref{beta}`.
2. Hyperbolic space `ℍ³` characterizations for known surface (`\eqref{eq1}`, `\eqref{eq13}`) and
   unknown totally umbilical surface (`\eqref{eq12}`), distinguishing equidistant surfaces
   (`C > 1`), horospheres (`C = 1`), and geodesic spheres (`C < 1`).
3. Unit `3`-sphere `𝕊³` characterizations for known surface (`\eqref{eq2}`, `\eqref{eq14}`) and
   unknown-radius geodesic sphere (`\eqref{eq3}`).
4. Non-vacuity and joint intended-domain witnesses in both `ℍ³` and `𝕊³`:
   - `exists_sph_nonGeodesic_umbilical_frenet_witness`: an arc-length curve on `Ioo 0 1` inside
     the geodesic sphere `sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2)` satisfying
     `IsFrenetCurveOn 1`, `τ ≠ 0`, and `κ' ≠ 0` simultaneously.
   - `exists_hyp_nonGeodesic_umbilical_frenet_witness`: an arc-length curve on
     `Ioo 0 (Real.pi / 2)` inside the horosphere `hypUmbilicalSurface ![0, 0, 1, -1] 1`
     satisfying `IsFrenetCurveOn (-1)`, `τ ≠ 0`, and `κ' ≠ 0` simultaneously.
   - `exists_sph_totallyGeodesic_frenet_witness` and `exists_hyp_totallyGeodesic_frenet_witness`:
     non-geodesic planar/totally-geodesic curves (`κ > 0`, `τ = 0`) in `𝕊³` and `ℍ³`.

## Main declarations

- `Papers.arxiv_2411_19501.torsion_ne_zero_of_mem_umbilicalSlice_of_deriv_curvature_ne_zero`
- `Papers.arxiv_2411_19501.hyp_torsion_eq_zero_of_mem_umbilical_zero`,
  `Papers.arxiv_2411_19501.hyp_curvature_torsion_eq_of_mem_umbilical`,
  `Papers.arxiv_2411_19501.hyp_mem_totallyGeodesic_of_torsion_eq_zero`,
  `Papers.arxiv_2411_19501.hyp_mem_umbilical_of_curvature_torsion_const`
- `Papers.arxiv_2411_19501.hyp_mem_totallyGeodesic_iff_torsion_eq_zero`,
  `Papers.arxiv_2411_19501.hyp_mem_nonGeodesic_umbilical_iff`
- `Papers.arxiv_2411_19501.sph_torsion_eq_zero_of_mem_umbilical_zero`,
  `Papers.arxiv_2411_19501.sph_curvature_torsion_eq_of_mem_umbilical`,
  `Papers.arxiv_2411_19501.sph_mem_totallyGeodesic_of_torsion_eq_zero`,
  `Papers.arxiv_2411_19501.sph_mem_geodesicSphere_of_curvature_torsion_const`
- `Papers.arxiv_2411_19501.sph_mem_totallyGeodesic_iff_torsion_eq_zero`,
  `Papers.arxiv_2411_19501.sph_mem_geodesicSphere_iff`
- `Papers.arxiv_2411_19501.exists_sph_nonGeodesic_umbilical_frenet_witness`,
  `Papers.arxiv_2411_19501.exists_hyp_nonGeodesic_umbilical_frenet_witness`,
  `Papers.arxiv_2411_19501.exists_sph_totallyGeodesic_frenet_witness`,
  `Papers.arxiv_2411_19501.exists_hyp_totallyGeodesic_frenet_witness`

## Source correspondence

- `characterization-curve-v3.tex`:
  - Section 1 (`\label{t1}`, lines 147–161, `\eqref{eq1}`, `\eqref{eq13}`) and Section 2.1
    (lines 231–280): `hyp_torsion_eq_zero_of_mem_umbilical_zero`,
    `hyp_curvature_torsion_eq_of_mem_umbilical`, `hyp_mem_totallyGeodesic_of_torsion_eq_zero`,
    `hyp_mem_umbilical_of_curvature_torsion_const`.
  - Section 1 (`\label{t12}`, lines 166–170, `\eqref{eq12}`) and Section 2.2 (lines 290–294):
    `hyp_mem_totallyGeodesic_iff_torsion_eq_zero`, `hyp_mem_nonGeodesic_umbilical_iff`.
  - Section 1 (`\label{t2}`, lines 174–189, `\eqref{eq2}`, `\eqref{eq14}`), Section 1
    (`\label{t22}`, lines 191–195, `\eqref{eq3}`), and Section 2.3 (lines 296–316):
    `sph_torsion_eq_zero_of_mem_umbilical_zero`, `sph_curvature_torsion_eq_of_mem_umbilical`,
    `sph_mem_totallyGeodesic_of_torsion_eq_zero`,
    `sph_mem_geodesicSphere_of_curvature_torsion_const`,
    `sph_mem_totallyGeodesic_iff_torsion_eq_zero`, `sph_mem_geodesicSphere_iff`.

## Formalization Notes

None (note that the unified sign identity from `umbilicalSlice_frenet_relations` resolves the
intermediary sign slip in the spherical proof at `c = 1`, as documented in `FrenetFrame.lean`).
-/

public section

namespace Papers.arxiv_2411_19501

open Set
open scoped ContDiff

/-! ### 1. Unified Space-Form Contact and Osculating-Center Reductions -/

section UnifiedReductions

/-- Along a Frenet curve contained in a non-totally-geodesic umbilical slice (`σ ≠ 0`), any
point where `κ'(s) ≠ 0` must also satisfy `τ(s) ≠ 0`. -/
theorem torsion_ne_zero_of_mem_umbilicalSlice_of_deriv_curvature_ne_zero
    {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ} {σ : ℝ}
    (hα : IsFrenetCurveOn c α I) (hslice : ∀ u ∈ I, α u ∈ umbilicalSlice 3 c a σ)
    (hσ : σ ≠ 0) {s : ℝ} (hs : s ∈ I) (hκ' : deriv (spaceFormCurvature c α) s ≠ 0) :
    spaceFormTorsion c α s ≠ 0 := by
  have ⟨_, hN, hB⟩ := umbilicalSlice_frenet_relations hc hα hslice hs
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hNa0 : spaceFormInner c (curvePrincipalNormal c α s) a ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub] at hN
    exact mul_ne_zero hc0 hσ (neg_eq_zero.mp hN)
  intro hτ0
  rw [hτ0, mul_zero, zero_mul, add_zero] at hB
  exact hκ' ((mul_eq_zero.mp hB).resolve_right hNa0)

private lemma umbilical_torsion_eq_zero_of_slice_zero
    {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ}
    (ha : spaceFormInner c a a = 1) (hα : IsFrenetCurveOn c α I)
    (hslice : ∀ u ∈ I, α u ∈ umbilicalSlice 3 c a 0) :
    ∀ s ∈ I, spaceFormTorsion c α s = 0 := by
  have hN0 : ∀ u ∈ I, spaceFormInner c (curvePrincipalNormal c α u) a = 0 := fun u hu ↦ by
    have hN := (umbilicalSlice_frenet_relations hc hα hslice hu).2.1
    rw [mul_zero, sub_zero] at hN
    exact (mul_eq_zero.mp hN).resolve_left (hα.curvature_ne_zero hu)
  intro s hs
  have hrel := umbilicalSlice_frenet_relations hc hα hslice hs
  have hαa : spaceFormInner c (α s) a = 0 := (hslice s hs).2
  have hTa : spaceFormInner c (curveTangent α s) a = 0 := hrel.1
  have hNa : spaceFormInner c (curvePrincipalNormal c α s) a = 0 := hN0 s hs
  have hd := hasDerivAt_spaceFormInner c (hasDerivAt_curvePrincipalNormal hc hα hs)
    (hasDerivAt_const s a)
  have hev : (fun u ↦ spaceFormInner c (curvePrincipalNormal c α u) a) =ᶠ[nhds s]
      (fun _ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hN0
  have hd0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
  rw [spaceFormInner_add_left, spaceFormInner_smul_left, spaceFormInner_smul_left,
    hTa, mul_zero, zero_add, spaceFormInner_zero_right, add_zero] at hd0
  have hparseval := spaceFormInner_self_eq_frenet_sum hc hα hs a
  rw [ha, spaceFormInner_comm c a (α s), hαa,
    spaceFormInner_comm c a (curveTangent α s), hTa,
    spaceFormInner_comm c a (curvePrincipalNormal c α s), hNa,
    spaceFormInner_comm c a (curveBinormal c α s)] at hparseval
  have hB2 : spaceFormInner c (curveBinormal c α s) a ^ 2 = 1 := by linarith
  have hB0 : spaceFormInner c (curveBinormal c α s) a ≠ 0 := by
    intro h0; rw [h0] at hB2; norm_num at hB2
  exact (mul_eq_zero.mp hd0).resolve_right hB0

private lemma umbilical_curvature_torsion_eq_of_slice
    {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ} {σ : ℝ}
    (hσ : σ ≠ 0) (hα : IsFrenetCurveOn c α I)
    (hslice : ∀ u ∈ I, α u ∈ umbilicalSlice 3 c a σ)
    (hτ : ∀ s ∈ I, spaceFormTorsion c α s ≠ 0) :
    ∀ s ∈ I,
      1 / spaceFormCurvature c α s ^ 2 +
        deriv (spaceFormCurvature c α) s ^ 2 /
          (spaceFormCurvature c α s ^ 4 * spaceFormTorsion c α s ^ 2) =
        (spaceFormInner c a a - c * σ ^ 2) / σ ^ 2 := by
  intro s hs
  have ⟨hT, hN, hB⟩ := umbilicalSlice_frenet_relations hc hα hslice hs
  have hαa : spaceFormInner c (α s) a = σ := (hslice s hs).2
  have hκ0 : spaceFormCurvature c α s ≠ 0 := hα.curvature_ne_zero hs
  have hτ0 : spaceFormTorsion c α s ≠ 0 := hτ s hs
  have hc2 : c ^ 2 = 1 := sq_eq_one_of_eq_neg_one_or_one hc
  have hNa : spaceFormInner c (curvePrincipalNormal c α s) a =
      c * σ / spaceFormCurvature c α s := by
    field_simp [hκ0]; linarith
  have hBa : spaceFormInner c (curveBinormal c α s) a =
      -(c * σ * deriv (spaceFormCurvature c α) s) /
        (spaceFormCurvature c α s ^ 2 * spaceFormTorsion c α s) := by
    have hB' : deriv (spaceFormCurvature c α) s * (c * σ / spaceFormCurvature c α s) +
        spaceFormCurvature c α s * spaceFormTorsion c α s *
          spaceFormInner c (curveBinormal c α s) a = 0 := by
      rwa [hNa] at hB
    field_simp [hκ0, hτ0] at hB' ⊢
    linarith
  have hNa2 : spaceFormInner c (curvePrincipalNormal c α s) a ^ 2 =
      σ ^ 2 / spaceFormCurvature c α s ^ 2 := by
    rw [hNa, div_pow, mul_pow, hc2, one_mul]
  have hBa2 : spaceFormInner c (curveBinormal c α s) a ^ 2 =
      σ ^ 2 * deriv (spaceFormCurvature c α) s ^ 2 /
        (spaceFormCurvature c α s ^ 4 * spaceFormTorsion c α s ^ 2) := by
    rw [hBa, div_pow, neg_pow_two, mul_pow, mul_pow, hc2, one_mul]
    ring
  have hparseval := spaceFormInner_self_eq_frenet_sum hc hα hs a
  rw [spaceFormInner_comm c a (α s), hαa,
    spaceFormInner_comm c a (curveTangent α s), hT,
    spaceFormInner_comm c a (curvePrincipalNormal c α s), hNa2,
    spaceFormInner_comm c a (curveBinormal c α s), hBa2] at hparseval
  field_simp [hκ0, hτ0, hσ] at hparseval ⊢
  linarith

private lemma mem_totallyGeodesic_of_torsion_eq_zero
    {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) (hτ : ∀ s ∈ I, spaceFormTorsion c α s = 0) :
    ∃ a : Fin 4 → ℝ, spaceFormInner c a a = 1 ∧ ∀ s ∈ I, α s ∈ umbilicalSlice 3 c a 0 := by
  have hBderiv : ∀ s ∈ I, HasDerivAt (curveBinormal c α) 0 s := fun s hs ↦ by
    simpa [hτ s hs] using hasDerivAt_curveBinormal hc hα hs
  obtain ⟨a, ha⟩ := hα.exists_const_of_hasDerivAt_zero hBderiv
  obtain ⟨s₀, hs₀⟩ := hα.nonempty
  refine ⟨a, ?_, fun s hs ↦ ⟨hα.mem_quadric hs, ?_⟩⟩
  · rw [← ha s₀ hs₀]
    exact spaceFormInner_curveBinormal_self hc hα hs₀
  · rw [← ha s hs]
    exact isTangentAt_curveBinormal hc α s

private lemma osculatingCenter_const_of_curvature_torsion_const
    {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {C : ℝ}
    (hα : IsFrenetCurveOn c α I) (hτ : ∀ s ∈ I, spaceFormTorsion c α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature c α) s ≠ 0)
    (heq : ∀ s ∈ I,
      1 / spaceFormCurvature c α s ^ 2 +
        deriv (spaceFormCurvature c α) s ^ 2 /
          (spaceFormCurvature c α s ^ 4 * spaceFormTorsion c α s ^ 2) = C) :
    ∃ b : Fin 4 → ℝ,
      (∀ s ∈ I, spaceFormInner c (α s) b = c) ∧ spaceFormInner c b b = c + C := by
  have hβderiv : ∀ s ∈ I, HasDerivAt (spaceFormOsculatingCenter c α) 0 s := fun s hs ↦ by
    have hdinv := hasDerivAt_umbilicalCurvatureInvariant hc hα hτ hs
    have hev : (fun u ↦ 1 / spaceFormCurvature c α u ^ 2 +
        deriv (spaceFormCurvature c α) u ^ 2 /
          (spaceFormCurvature c α u ^ 4 * spaceFormTorsion c α u ^ 2)) =ᶠ[nhds s]
        (fun _ ↦ C) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) heq
    have hd0 := (hdinv.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s C)
    have hρ0 : osculatingRatio c α s ≠ 0 := by
      rw [osculatingRatio_def]
      exact div_ne_zero (hκ' s hs)
        (mul_ne_zero (pow_ne_zero 2 (hα.curvature_ne_zero hs)) (hτ s hs))
    have hode : spaceFormTorsion c α s / spaceFormCurvature c α s -
        deriv (osculatingRatio c α) s = 0 := by
      have hsub : deriv (osculatingRatio c α) s -
          spaceFormTorsion c α s / spaceFormCurvature c α s = 0 :=
        (mul_eq_zero.mp hd0).resolve_left (mul_ne_zero two_ne_zero hρ0)
      linarith
    simpa [hode] using hasDerivAt_spaceFormOsculatingCenter hc hα hτ hs
  obtain ⟨b, hb⟩ := hα.exists_const_of_hasDerivAt_zero hβderiv
  obtain ⟨s₀, hs₀⟩ := hα.nonempty
  refine ⟨b, fun s hs ↦ ?_, ?_⟩
  · rw [← hb s hs]
    exact spaceFormInner_quadric_spaceFormOsculatingCenter hc hα hs
  · rw [← hb s₀ hs₀, spaceFormInner_self_spaceFormOsculatingCenter hc hα hs₀, ← heq s₀ hs₀,
      osculatingRatio_def, div_pow, mul_pow]
    ring

private lemma umbilical_curvature_torsion_const_iff_osculatingRatio
    {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) (hτ : ∀ s ∈ I, spaceFormTorsion c α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature c α) s ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ s ∈ I,
      1 / spaceFormCurvature c α s ^ 2 +
        deriv (spaceFormCurvature c α) s ^ 2 /
          (spaceFormCurvature c α s ^ 4 * spaceFormTorsion c α s ^ 2) = C) ↔
      ∀ s ∈ I, spaceFormTorsion c α s / spaceFormCurvature c α s -
        deriv (fun u ↦ deriv (spaceFormCurvature c α) u /
          (spaceFormCurvature c α u ^ 2 * spaceFormTorsion c α u)) s = 0 := by
  constructor
  · rintro ⟨C, _, heq⟩ s hs
    have hdinv := hasDerivAt_umbilicalCurvatureInvariant hc hα hτ hs
    have hev : (fun u ↦ 1 / spaceFormCurvature c α u ^ 2 +
        deriv (spaceFormCurvature c α) u ^ 2 /
          (spaceFormCurvature c α u ^ 4 * spaceFormTorsion c α u ^ 2)) =ᶠ[nhds s]
        (fun _ ↦ C) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) heq
    have hd0 := (hdinv.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s C)
    have hρ0 : osculatingRatio c α s ≠ 0 := by
      rw [osculatingRatio_def]
      exact div_ne_zero (hκ' s hs)
        (mul_ne_zero (pow_ne_zero 2 (hα.curvature_ne_zero hs)) (hτ s hs))
    have hsub : deriv (osculatingRatio c α) s -
        spaceFormTorsion c α s / spaceFormCurvature c α s = 0 :=
      (mul_eq_zero.mp hd0).resolve_left (mul_ne_zero two_ne_zero hρ0)
    change spaceFormTorsion c α s / spaceFormCurvature c α s -
      deriv (osculatingRatio c α) s = 0
    linarith
  · intro hode
    have hderiv0 : ∀ s ∈ I, HasDerivAt
        (fun u ↦ 1 / spaceFormCurvature c α u ^ 2 +
          deriv (spaceFormCurvature c α) u ^ 2 /
            (spaceFormCurvature c α u ^ 4 * spaceFormTorsion c α u ^ 2)) 0 s :=
      fun s hs ↦ by
        have hdinv := hasDerivAt_umbilicalCurvatureInvariant hc hα hτ hs
        have hs0 : deriv (osculatingRatio c α) s -
            spaceFormTorsion c α s / spaceFormCurvature c α s = 0 := by
          have h := hode s hs
          change spaceFormTorsion c α s / spaceFormCurvature c α s -
            deriv (osculatingRatio c α) s = 0 at h
          linarith
        simpa [hs0] using hdinv
    obtain ⟨C, hCeq⟩ := hα.exists_const_of_hasDerivAt_zero hderiv0
    obtain ⟨s₀, hs₀⟩ := hα.nonempty
    have hCpos : 0 < C := by
      rw [← hCeq s₀ hs₀]
      have h1 : 0 < 1 / spaceFormCurvature c α s₀ ^ 2 :=
        one_div_pos.mpr (pow_pos (hα.curvature_pos hs₀) 2)
      have h2 : 0 ≤ deriv (spaceFormCurvature c α) s₀ ^ 2 /
          (spaceFormCurvature c α s₀ ^ 4 * spaceFormTorsion c α s₀ ^ 2) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hα.curvature_pos hs₀).le 4)
          (sq_nonneg _))
      linarith
    exact ⟨C, hCpos, hCeq⟩

end UnifiedReductions

/-! ### 2. Totally Umbilical Surfaces in Hyperbolic Space `ℍ³` -/

section HyperbolicCharacterization

/-- If a Frenet curve in `ℍ³` lies on a totally geodesic plane (`σ = 0`), then its torsion
vanishes identically on `I`. -/
theorem hyp_torsion_eq_zero_of_mem_umbilical_zero
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ}
    (hU : IsHypUmbilical 3 a 0) (hα : IsFrenetCurveOn (-1) α I)
    (hmem : ∀ s ∈ I, α s ∈ hypUmbilicalSurface a 0) :
    ∀ s ∈ I, spaceFormTorsion (-1) α s = 0 := by
  have htg : IsHypTotallyGeodesic 3 a 0 := (hU.sigma_eq_zero_iff).mp rfl
  exact umbilical_torsion_eq_zero_of_slice_zero (Or.inl rfl) htg.1 hα hmem

/-- If a Frenet curve in `ℍ³` with nonvanishing torsion lies on a non-geodesic totally umbilical
surface `U^h_{a, σ}` (`σ ≠ 0`) of mean curvature `H`, then `1 / κ^2 + κ'^2 / (κ^4 τ^2) = 1 / H^2`
identically on `I`. -/
theorem hyp_curvature_torsion_eq_of_mem_umbilical
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ} {σ : ℝ}
    (hU : IsHypUmbilical 3 a σ) (hσ : σ ≠ 0) (hα : IsFrenetCurveOn (-1) α I)
    (hmem : ∀ s ∈ I, α s ∈ hypUmbilicalSurface a σ)
    (hτ : ∀ s ∈ I, spaceFormTorsion (-1) α s ≠ 0) :
    ∀ s ∈ I,
      1 / spaceFormCurvature (-1) α s ^ 2 +
        deriv (spaceFormCurvature (-1) α) s ^ 2 /
          (spaceFormCurvature (-1) α s ^ 4 * spaceFormTorsion (-1) α s ^ 2) =
        1 / hypMeanCurvature a σ ^ 2 := by
  intro s hs
  rw [umbilical_curvature_torsion_eq_of_slice (Or.inl rfl) hσ hα hmem hτ s hs,
    one_div_hypMeanCurvature_sq hU hσ]
  field_simp [hσ]
  ring

/-- Conversely, if a Frenet curve in `ℍ³` has zero torsion identically on `I`, then it lies on a
totally geodesic plane `U^h_{a, 0}`. -/
theorem hyp_mem_totallyGeodesic_of_torsion_eq_zero
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn (-1) α I) (hτ : ∀ s ∈ I, spaceFormTorsion (-1) α s = 0) :
    ∃ a : Fin 4 → ℝ, IsHypTotallyGeodesic 3 a 0 ∧ ∀ s ∈ I, α s ∈ hypUmbilicalSurface a 0 := by
  obtain ⟨a, ha, hmem⟩ := mem_totallyGeodesic_of_torsion_eq_zero (Or.inl rfl) hα hτ
  exact ⟨a, ⟨ha, rfl⟩, hmem⟩

/-- Conversely, if a Frenet curve in `ℍ³` satisfies `τ ≠ 0`, `κ' ≠ 0`, and
`1 / κ^2 + κ'^2 / (κ^4 τ^2) = C > 0` on `I`, then it lies on a non-geodesic totally umbilical
surface `U^h_{a, σ}` with `C = 1 / H^2`, classified as equidistant (`C > 1`), horosphere (`C = 1`),
or geodesic sphere (`C < 1`). -/
theorem hyp_mem_umbilical_of_curvature_torsion_const
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {C : ℝ}
    (hα : IsFrenetCurveOn (-1) α I) (hτ : ∀ s ∈ I, spaceFormTorsion (-1) α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature (-1) α) s ≠ 0) (hC : 0 < C)
    (heq : ∀ s ∈ I,
      1 / spaceFormCurvature (-1) α s ^ 2 +
        deriv (spaceFormCurvature (-1) α) s ^ 2 /
          (spaceFormCurvature (-1) α s ^ 4 * spaceFormTorsion (-1) α s ^ 2) = C) :
    ∃ (a : Fin 4 → ℝ) (σ : ℝ),
      IsHypUmbilical 3 a σ ∧ σ ≠ 0 ∧ C = 1 / hypMeanCurvature a σ ^ 2 ∧
      (∀ s ∈ I, α s ∈ hypUmbilicalSurface a σ) ∧
      (1 < C → IsHypEquidistant 3 a σ) ∧
      (C = 1 → IsHypHorosphere 3 a σ) ∧
      (C < 1 → IsHypGeodesicSphere 3 a σ) := by
  obtain ⟨b, hbα, hbb⟩ :=
    osculatingCenter_const_of_curvature_torsion_const (Or.inl rfl) hα hτ hκ' heq
  obtain ⟨s₀, hs₀⟩ := hα.nonempty
  rcases lt_trichotomy C 1 with hlt | rfl | hgt
  · let r := Real.sqrt (1 - C)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr2 : r ^ 2 = 1 - C := Real.sq_sqrt (by linarith)
    have hrlt : r < 1 := by
      have : r ^ 2 < 1 ^ 2 := by rw [hr2]; linarith
      nlinarith [hrpos]
    let a := (1 / r) • b
    let σ := -1 / r
    have haa : spaceFormInner (-1) a a = -1 := by
      rw [spaceFormInner_smul_left, spaceFormInner_smul_right, hbb]
      field_simp [hrpos.ne']
      rw [hr2]
      ring
    have hσ0 : σ ≠ 0 := div_ne_zero (by norm_num) hrpos.ne'
    have hσabs : 1 < |σ| := by
      dsimp only [σ]
      rw [abs_div, abs_neg, abs_one, abs_of_pos hrpos]
      exact one_lt_one_div hrpos hrlt
    have hmem : ∀ s ∈ I, α s ∈ hypUmbilicalSurface a σ := fun s hs ↦ by
      refine ⟨hα.mem_quadric hs, ?_⟩
      rw [spaceFormInner_smul_right, hbα s hs]
      dsimp only [σ]
      ring
    have hgs : IsHypGeodesicSphere 3 a σ := ⟨haa, hσabs, ⟨α s₀, hmem s₀ hs₀⟩⟩
    have hU : IsHypUmbilical 3 a σ := Or.inr (Or.inr (Or.inr hgs))
    have hHC : C = 1 / hypMeanCurvature a σ ^ 2 := by
      rw [one_div_hypMeanCurvature_sq hU hσ0, haa]
      dsimp only [σ]
      field_simp [hrpos.ne']
      rw [hr2]
      ring
    exact ⟨a, σ, hU, hσ0, hHC, hmem, fun h ↦ by linarith, fun h ↦ by linarith, fun _ ↦ hgs⟩
  · have hbb0 : spaceFormInner (-1) b b = 0 := by linarith
    have hbne : b ≠ 0 := by
      intro h0
      have h1 := hbα s₀ hs₀
      rw [h0, spaceFormInner_zero_right] at h1
      norm_num at h1
    have hmem : ∀ s ∈ I, α s ∈ hypUmbilicalSurface b (-1) := fun s hs ↦
      ⟨hα.mem_quadric hs, hbα s hs⟩
    have hhor : IsHypHorosphere 3 b (-1) :=
      ⟨hbne, hbb0, by norm_num, ⟨α s₀, hmem s₀ hs₀⟩⟩
    have hU : IsHypUmbilical 3 b (-1) := Or.inr (Or.inr (Or.inl hhor))
    have hHC : (1 : ℝ) = 1 / hypMeanCurvature b (-1) ^ 2 := by
      rw [one_div_hypMeanCurvature_sq hU (by norm_num), hbb0]
      norm_num
    exact ⟨b, -1, hU, by norm_num, hHC, hmem, fun h ↦ by linarith, fun _ ↦ hhor,
      fun h ↦ by linarith⟩
  · let r := Real.sqrt (C - 1)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr2 : r ^ 2 = C - 1 := Real.sq_sqrt (by linarith)
    let a := (1 / r) • b
    let σ := -1 / r
    have haa : spaceFormInner (-1) a a = 1 := by
      rw [spaceFormInner_smul_left, spaceFormInner_smul_right, hbb]
      field_simp [hrpos.ne']
      rw [hr2]
      ring
    have hσ0 : σ ≠ 0 := div_ne_zero (by norm_num) hrpos.ne'
    have heqdist : IsHypEquidistant 3 a σ := ⟨haa, hσ0⟩
    have hU : IsHypUmbilical 3 a σ := Or.inr (Or.inl heqdist)
    have hmem : ∀ s ∈ I, α s ∈ hypUmbilicalSurface a σ := fun s hs ↦ by
      refine ⟨hα.mem_quadric hs, ?_⟩
      rw [spaceFormInner_smul_right, hbα s hs]
      dsimp only [σ]
      ring
    have hHC : C = 1 / hypMeanCurvature a σ ^ 2 := by
      rw [one_div_hypMeanCurvature_sq hU hσ0, haa]
      dsimp only [σ]
      field_simp [hrpos.ne']
      rw [hr2]
      ring
    exact ⟨a, σ, hU, hσ0, hHC, hmem, fun _ ↦ heqdist, fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A Frenet curve in `ℍ³` lies on a totally geodesic plane if and only if its torsion vanishes
identically on `I`. -/
theorem hyp_mem_totallyGeodesic_iff_torsion_eq_zero
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn (-1) α I) :
    (∃ a : Fin 4 → ℝ, IsHypTotallyGeodesic 3 a 0 ∧ ∀ s ∈ I, α s ∈ hypUmbilicalSurface a 0) ↔
      ∀ s ∈ I, spaceFormTorsion (-1) α s = 0 :=
  ⟨fun ⟨_, htg, hmem⟩ ↦ hyp_torsion_eq_zero_of_mem_umbilical_zero (Or.inl htg) hα hmem,
    hyp_mem_totallyGeodesic_of_torsion_eq_zero hα⟩

/-- A Frenet curve in `ℍ³` with `τ ≠ 0` and `κ' ≠ 0` lies on some non-geodesic totally umbilical
surface if and only if `τ / κ - (κ' / (κ^2 τ))' = 0` identically on `I`. -/
theorem hyp_mem_nonGeodesic_umbilical_iff
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn (-1) α I) (hτ : ∀ s ∈ I, spaceFormTorsion (-1) α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature (-1) α) s ≠ 0) :
    (∃ (a : Fin 4 → ℝ) (σ : ℝ),
        IsHypUmbilical 3 a σ ∧ σ ≠ 0 ∧ ∀ s ∈ I, α s ∈ hypUmbilicalSurface a σ) ↔
      ∀ s ∈ I,
        spaceFormTorsion (-1) α s / spaceFormCurvature (-1) α s -
          deriv (fun u ↦ deriv (spaceFormCurvature (-1) α) u /
            (spaceFormCurvature (-1) α u ^ 2 * spaceFormTorsion (-1) α u)) s = 0 := by
  rw [← umbilical_curvature_torsion_const_iff_osculatingRatio (Or.inl rfl) hα hτ hκ']
  constructor
  · rintro ⟨a, σ, hU, hσ, hmem⟩
    have hHpos : 0 < 1 / hypMeanCurvature a σ ^ 2 := by
      have hH0 : hypMeanCurvature a σ ≠ 0 := (hypMeanCurvature_eq_zero_iff hU).not.mpr hσ
      exact one_div_pos.mpr (sq_pos_of_ne_zero hH0)
    exact ⟨1 / hypMeanCurvature a σ ^ 2, hHpos,
      hyp_curvature_torsion_eq_of_mem_umbilical hU hσ hα hmem hτ⟩
  · rintro ⟨C, hCpos, heq⟩
    obtain ⟨a, σ, hU, hσ, _, hmem, _⟩ :=
      hyp_mem_umbilical_of_curvature_torsion_const hα hτ hκ' hCpos heq
    exact ⟨a, σ, hU, hσ, hmem⟩

/-- Equivalent `osculatingRatio` formulation of `hyp_mem_nonGeodesic_umbilical_iff`. -/
theorem hyp_mem_nonGeodesic_umbilical_iff_osculatingRatio
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn (-1) α I) (hτ : ∀ s ∈ I, spaceFormTorsion (-1) α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature (-1) α) s ≠ 0) :
    (∃ (a : Fin 4 → ℝ) (σ : ℝ),
        IsHypUmbilical 3 a σ ∧ σ ≠ 0 ∧ ∀ s ∈ I, α s ∈ hypUmbilicalSurface a σ) ↔
      ∀ s ∈ I,
        spaceFormTorsion (-1) α s / spaceFormCurvature (-1) α s -
          deriv (osculatingRatio (-1) α) s = 0 :=
  hyp_mem_nonGeodesic_umbilical_iff hα hτ hκ'

end HyperbolicCharacterization

/-! ### 3. Totally Umbilical Surfaces in the Unit `3`-Sphere `𝕊³` -/

section SphericalCharacterization

/-- If a Frenet curve in `𝕊³` lies on a totally geodesic sphere (`σ = 0`), then its torsion
vanishes identically on `I`. -/
theorem sph_torsion_eq_zero_of_mem_umbilical_zero
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ}
    (hU : IsSphUmbilical 3 a 0) (hα : IsFrenetCurveOn 1 α I)
    (hmem : ∀ s ∈ I, α s ∈ sphUmbilicalSurface a 0) :
    ∀ s ∈ I, spaceFormTorsion 1 α s = 0 :=
  umbilical_torsion_eq_zero_of_slice_zero (Or.inr rfl) hU.1 hα hmem

/-- If a Frenet curve in `𝕊³` with nonvanishing torsion lies on a geodesic sphere `U^s_{a, σ}`
(`σ ≠ 0`) of mean curvature `H`, then `1 / κ^2 + κ'^2 / (κ^4 τ^2) = 1 / H^2` identically on `I`. -/
theorem sph_curvature_torsion_eq_of_mem_umbilical
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ} {σ : ℝ}
    (hU : IsSphUmbilical 3 a σ) (hσ : σ ≠ 0) (hα : IsFrenetCurveOn 1 α I)
    (hmem : ∀ s ∈ I, α s ∈ sphUmbilicalSurface a σ)
    (hτ : ∀ s ∈ I, spaceFormTorsion 1 α s ≠ 0) :
    ∀ s ∈ I,
      1 / spaceFormCurvature 1 α s ^ 2 +
        deriv (spaceFormCurvature 1 α) s ^ 2 /
          (spaceFormCurvature 1 α s ^ 4 * spaceFormTorsion 1 α s ^ 2) =
        1 / sphMeanCurvature σ ^ 2 := by
  intro s hs
  rw [umbilical_curvature_torsion_eq_of_slice (Or.inr rfl) hσ hα hmem hτ s hs, hU.1, one_mul,
    one_div_sphMeanCurvature_sq hU.2 hσ]

/-- Conversely, if a Frenet curve in `𝕊³` has zero torsion identically on `I`, then it lies on a
totally geodesic sphere `U^s_{a, 0}`. -/
theorem sph_mem_totallyGeodesic_of_torsion_eq_zero
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn 1 α I) (hτ : ∀ s ∈ I, spaceFormTorsion 1 α s = 0) :
    ∃ a : Fin 4 → ℝ, IsSphTotallyGeodesic 3 a 0 ∧ ∀ s ∈ I, α s ∈ sphUmbilicalSurface a 0 := by
  obtain ⟨a, ha, hmem⟩ := mem_totallyGeodesic_of_torsion_eq_zero (Or.inr rfl) hα hτ
  exact ⟨a, ⟨ha, rfl⟩, hmem⟩

/-- Conversely, if a Frenet curve in `𝕊³` satisfies `τ ≠ 0`, `κ' ≠ 0`, and
`1 / κ^2 + κ'^2 / (κ^4 τ^2) = C > 0` on `I`, then it lies on a geodesic sphere `U^s_{a, σ}` of
mean curvature `H` with `C = 1 / H^2`. -/
theorem sph_mem_geodesicSphere_of_curvature_torsion_const
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {C : ℝ}
    (hα : IsFrenetCurveOn 1 α I) (hτ : ∀ s ∈ I, spaceFormTorsion 1 α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature 1 α) s ≠ 0) (hC : 0 < C)
    (heq : ∀ s ∈ I,
      1 / spaceFormCurvature 1 α s ^ 2 +
        deriv (spaceFormCurvature 1 α) s ^ 2 /
          (spaceFormCurvature 1 α s ^ 4 * spaceFormTorsion 1 α s ^ 2) = C) :
    ∃ (a : Fin 4 → ℝ) (σ : ℝ),
      IsSphGeodesicSphere 3 a σ ∧ C = 1 / sphMeanCurvature σ ^ 2 ∧
      ∀ s ∈ I, α s ∈ sphUmbilicalSurface a σ := by
  obtain ⟨b, hbα, hbb⟩ :=
    osculatingCenter_const_of_curvature_torsion_const (Or.inr rfl) hα hτ hκ' heq
  let r := Real.sqrt (1 + C)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = 1 + C := Real.sq_sqrt (by linarith)
  have hrgt : 1 < r := by
    have : (1 : ℝ) ^ 2 < r ^ 2 := by rw [hr2]; linarith
    nlinarith [hrpos]
  let a := (1 / r) • b
  let σ := 1 / r
  have haa : spaceFormInner 1 a a = 1 := by
    rw [spaceFormInner_smul_left, spaceFormInner_smul_right, hbb]
    field_simp [hrpos.ne']
    rw [← hr2]
  have hσabs : |σ| < 1 := by
    dsimp only [σ]
    rw [abs_of_pos (one_div_pos.mpr hrpos)]
    exact (div_lt_one hrpos).mpr hrgt
  have hσ0 : σ ≠ 0 := one_div_ne_zero hrpos.ne'
  have hHC : C = 1 / sphMeanCurvature σ ^ 2 := by
    rw [one_div_sphMeanCurvature_sq hσabs hσ0]
    dsimp only [σ]
    field_simp [hrpos.ne']
    rw [hr2]
    ring
  refine ⟨a, σ, ⟨haa, hσabs, hσ0⟩, hHC, fun s hs ↦ ⟨hα.mem_quadric hs, ?_⟩⟩
  rw [spaceFormInner_smul_right, hbα s hs, mul_one]

/-- A Frenet curve in `𝕊³` lies on a totally geodesic sphere if and only if its torsion vanishes
identically on `I`. -/
theorem sph_mem_totallyGeodesic_iff_torsion_eq_zero
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn 1 α I) :
    (∃ a : Fin 4 → ℝ, IsSphTotallyGeodesic 3 a 0 ∧ ∀ s ∈ I, α s ∈ sphUmbilicalSurface a 0) ↔
      ∀ s ∈ I, spaceFormTorsion 1 α s = 0 :=
  ⟨fun ⟨_, htg, hmem⟩ ↦
      sph_torsion_eq_zero_of_mem_umbilical_zero ⟨htg.1, by rw [htg.2]; norm_num⟩ hα hmem,
    sph_mem_totallyGeodesic_of_torsion_eq_zero hα⟩

/-- A Frenet curve in `𝕊³` with `τ ≠ 0` and `κ' ≠ 0` lies on a geodesic sphere if and only if
`τ / κ - (κ' / (κ^2 τ))' = 0` identically on `I`. -/
theorem sph_mem_geodesicSphere_iff
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn 1 α I) (hτ : ∀ s ∈ I, spaceFormTorsion 1 α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature 1 α) s ≠ 0) :
    (∃ (a : Fin 4 → ℝ) (σ : ℝ),
        IsSphGeodesicSphere 3 a σ ∧ ∀ s ∈ I, α s ∈ sphUmbilicalSurface a σ) ↔
      ∀ s ∈ I,
        spaceFormTorsion 1 α s / spaceFormCurvature 1 α s -
          deriv (fun u ↦ deriv (spaceFormCurvature 1 α) u /
            (spaceFormCurvature 1 α u ^ 2 * spaceFormTorsion 1 α u)) s = 0 := by
  rw [← umbilical_curvature_torsion_const_iff_osculatingRatio (Or.inr rfl) hα hτ hκ']
  constructor
  · rintro ⟨a, σ, hgs, hmem⟩
    have hHpos : 0 < 1 / sphMeanCurvature σ ^ 2 := by
      have hH0 : sphMeanCurvature σ ≠ 0 := (sphMeanCurvature_eq_zero_iff hgs.2.1).not.mpr hgs.2.2
      exact one_div_pos.mpr (sq_pos_of_ne_zero hH0)
    exact ⟨1 / sphMeanCurvature σ ^ 2, hHpos,
      sph_curvature_torsion_eq_of_mem_umbilical ⟨hgs.1, hgs.2.1⟩ hgs.2.2 hα hmem hτ⟩
  · rintro ⟨C, hCpos, heq⟩
    obtain ⟨a, σ, hgs, _, hmem⟩ :=
      sph_mem_geodesicSphere_of_curvature_torsion_const hα hτ hκ' hCpos heq
    exact ⟨a, σ, hgs, hmem⟩

/-- Equivalent `osculatingRatio` formulation of `sph_mem_geodesicSphere_iff`. -/
theorem sph_mem_geodesicSphere_iff_osculatingRatio
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn 1 α I) (hτ : ∀ s ∈ I, spaceFormTorsion 1 α s ≠ 0)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature 1 α) s ≠ 0) :
    (∃ (a : Fin 4 → ℝ) (σ : ℝ),
        IsSphGeodesicSphere 3 a σ ∧ ∀ s ∈ I, α s ∈ sphUmbilicalSurface a σ) ↔
      ∀ s ∈ I,
        spaceFormTorsion 1 α s / spaceFormCurvature 1 α s -
          deriv (osculatingRatio 1 α) s = 0 :=
  sph_mem_geodesicSphere_iff hα hτ hκ'

end SphericalCharacterization

/-! ### 4. Joint Intended-Domain Non-Vacuity and Totally Geodesic Witnesses -/

section NonVacuityWitnesses

private lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s)
    (h₂ : HasDerivAt f₂ d₂ s) (h₃ : HasDerivAt f₃ d₃ s) :
    HasDerivAt (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) ![d₀, d₁, d₂, d₃] s := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private lemma contDiffOn_vec4 {n : ℕ∞ω} {f₀ f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ}
    (h₀ : ContDiffOn ℝ n f₀ I) (h₁ : ContDiffOn ℝ n f₁ I)
    (h₂ : ContDiffOn ℝ n f₂ I) (h₃ : ContDiffOn ℝ n f₃ I) :
    ContDiffOn ℝ n (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) I := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private lemma contDiff_vec4 {n : ℕ∞ω} {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁)
    (h₂ : ContDiff ℝ n f₂) (h₃ : ContDiff ℝ n f₃) :
    ContDiff ℝ n (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-! #### 4a. Non-Geodesic Spherical Witness on `U^s_{(0,0,0,1), 1/2}` -/

private noncomputable def sphWitnessPhi (s : ℝ) : ℝ := s / 2

private noncomputable def sphWitnessIntegrand (u : ℝ) : ℝ :=
  Real.sqrt (13 / 12) / max (Real.cos (u / 2)) (1 / 4)

private noncomputable def sphWitnessTheta (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, sphWitnessIntegrand u

private noncomputable def sphWitnessCurve (s : ℝ) : Fin 4 → ℝ :=
  ![(Real.sqrt 3 / 2) * Real.cos (sphWitnessPhi s) * Real.cos (sphWitnessTheta s),
    (Real.sqrt 3 / 2) * Real.cos (sphWitnessPhi s) * Real.sin (sphWitnessTheta s),
    (Real.sqrt 3 / 2) * Real.sin (sphWitnessPhi s),
    1 / 2]

private noncomputable def sphWitnessEr (s : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (sphWitnessPhi s) * Real.cos (sphWitnessTheta s),
    Real.cos (sphWitnessPhi s) * Real.sin (sphWitnessTheta s),
    Real.sin (sphWitnessPhi s), 0]

private noncomputable def sphWitnessEphi (s : ℝ) : Fin 4 → ℝ :=
  ![-Real.sin (sphWitnessPhi s) * Real.cos (sphWitnessTheta s),
    -Real.sin (sphWitnessPhi s) * Real.sin (sphWitnessTheta s),
    Real.cos (sphWitnessPhi s), 0]

private noncomputable def sphWitnessEtheta (s : ℝ) : Fin 4 → ℝ :=
  ![-Real.sin (sphWitnessTheta s), Real.cos (sphWitnessTheta s), 0, 0]

private lemma sphWitness_cos_gt_quarter {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 / 4 : ℝ) < Real.cos (sphWitnessPhi s) := by
  have hle := Real.one_sub_sq_div_two_le_cos (x := sphWitnessPhi s)
  have hsq : (sphWitnessPhi s) ^ 2 < 1 / 4 := by
    dsimp only [sphWitnessPhi]
    nlinarith [hs.1, hs.2]
  linarith

private lemma sphWitness_cos_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < Real.cos (sphWitnessPhi s) :=
  lt_trans (by norm_num) (sphWitness_cos_gt_quarter hs)

private lemma sphWitness_sin_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (sphWitnessPhi s) :=
  Real.sin_pos_of_pos_of_lt_pi (by dsimp [sphWitnessPhi]; linarith [hs.1])
    (by dsimp [sphWitnessPhi]; linarith [hs.2, Real.two_le_pi])

private lemma continuous_sphWitnessIntegrand : Continuous sphWitnessIntegrand :=
  continuous_const.div
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).max continuous_const)
    fun u ↦ by linarith [le_max_right (Real.cos (u / 2)) (1 / 4 : ℝ)]

private lemma hasDerivAt_sphWitnessPhi (s : ℝ) : HasDerivAt sphWitnessPhi (1 / 2) s := by
  change HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s
  exact ((hasDerivAt_id' s).div_const (2 : ℝ)).congr_deriv (by norm_num)

private lemma hasDerivAt_sphWitnessTheta {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sphWitnessTheta (Real.sqrt (13 / 12) / Real.cos (sphWitnessPhi s)) s := by
  have hc := (continuous_sphWitnessIntegrand.integral_hasStrictDerivAt 0 s).hasDerivAt
  refine hc.congr_deriv ?_
  dsimp only [sphWitnessIntegrand]
  rw [show Real.cos (s / 2) = Real.cos (sphWitnessPhi s) from rfl,
    max_eq_left (sphWitness_cos_gt_quarter hs).le]

private lemma contDiffOn_sphWitnessTheta : ContDiffOn ℝ 4 sphWitnessTheta (Ioo 0 1) := by
  have hdiff : DifferentiableOn ℝ sphWitnessTheta (Ioo 0 1) :=
    (intervalIntegral.differentiable_integral_of_continuous
      continuous_sphWitnessIntegrand).differentiableOn
  have hd_eq : EqOn (deriv sphWitnessTheta)
      (fun u ↦ Real.sqrt (13 / 12) / Real.cos (sphWitnessPhi u)) (Ioo 0 1) :=
    fun s hs ↦ (hasDerivAt_sphWitnessTheta hs).deriv
  have hcos_cd : ContDiffOn ℝ 3 (fun u ↦ Real.cos (sphWitnessPhi u)) (Ioo 0 1) :=
    (Real.contDiff_cos.comp (contDiff_id.div_const 2)).contDiffOn
  have hd3 : ContDiffOn ℝ 3 (deriv sphWitnessTheta) (Ioo 0 1) :=
    (contDiffOn_const.div hcos_cd fun s hs ↦ (sphWitness_cos_pos hs).ne').congr hd_eq
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨hdiff, by simp, hd3⟩

private lemma sphWitnessFrame_orthonormal (s : ℝ) :
    spaceFormInner 1 (sphWitnessEr s) (sphWitnessEr s) = 1 ∧
    spaceFormInner 1 (sphWitnessEphi s) (sphWitnessEphi s) = 1 ∧
    spaceFormInner 1 (sphWitnessEtheta s) (sphWitnessEtheta s) = 1 ∧
    spaceFormInner 1 (sphWitnessEr s) (sphWitnessEphi s) = 0 ∧
    spaceFormInner 1 (sphWitnessEr s) (sphWitnessEtheta s) = 0 ∧
    spaceFormInner 1 (sphWitnessEphi s) (sphWitnessEtheta s) = 0 := by
  have hcsφ := Real.cos_sq_add_sin_sq (sphWitnessPhi s)
  have hcsθ := Real.cos_sq_add_sin_sq (sphWitnessTheta s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spaceFormInner_three_apply]
    simp only [sphWitnessEr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (Real.cos (sphWitnessPhi s) ^ 2) * hcsθ + hcsφ
  · rw [spaceFormInner_three_apply]
    simp only [sphWitnessEphi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (Real.sin (sphWitnessPhi s) ^ 2) * hcsθ + hcsφ
  · rw [spaceFormInner_three_apply]
    simp only [sphWitnessEtheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hcsθ
  · rw [spaceFormInner_three_apply]
    simp only [sphWitnessEr, sphWitnessEphi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination -(Real.cos (sphWitnessPhi s) * Real.sin (sphWitnessPhi s)) * hcsθ
  · rw [spaceFormInner_three_apply]
    simp only [sphWitnessEr, sphWitnessEtheta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · rw [spaceFormInner_three_apply]
    simp only [sphWitnessEphi, sphWitnessEtheta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

private lemma hasDerivAt_sphWitnessEr {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sphWitnessEr
      ((1 / 2 : ℝ) • sphWitnessEphi s + Real.sqrt (13 / 12) • sphWitnessEtheta s) s := by
  have hφ := hasDerivAt_sphWitnessPhi s
  have hθ := hasDerivAt_sphWitnessTheta hs
  have hcos : Real.cos (sphWitnessPhi s) ≠ 0 := (sphWitness_cos_pos hs).ne'
  refine (hasDerivAt_vec4 (hφ.cos.mul hθ.cos) (hφ.cos.mul hθ.sin)
    hφ.sin (hasDerivAt_const s 0)).congr_deriv ?_
  ext i; fin_cases i <;> simp [-Real.sqrt_div, sphWitnessEphi, sphWitnessEtheta]
  · field_simp [hcos]
  · field_simp [hcos]
  · ring

private lemma hasDerivAt_sphWitnessEphi {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sphWitnessEphi
      (-(1 / 2 : ℝ) • sphWitnessEr s -
        (Real.sqrt (13 / 12) * (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s))) •
          sphWitnessEtheta s) s := by
  have hφ := hasDerivAt_sphWitnessPhi s
  have hθ := hasDerivAt_sphWitnessTheta hs
  have hcos : Real.cos (sphWitnessPhi s) ≠ 0 := (sphWitness_cos_pos hs).ne'
  refine (hasDerivAt_vec4 (hφ.sin.neg.mul hθ.cos) (hφ.sin.neg.mul hθ.sin)
    hφ.cos (hasDerivAt_const s 0)).congr_deriv ?_
  ext i; fin_cases i <;> simp [-Real.sqrt_div, sphWitnessEr, sphWitnessEtheta]
  · field_simp [hcos]
  · field_simp [hcos]; ring
  · ring

private lemma hasDerivAt_sphWitnessEtheta {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sphWitnessEtheta
      (-Real.sqrt (13 / 12) • sphWitnessEr s +
        (Real.sqrt (13 / 12) * (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s))) •
          sphWitnessEphi s) s := by
  have hθ := hasDerivAt_sphWitnessTheta hs
  have hcos : Real.cos (sphWitnessPhi s) ≠ 0 := (sphWitness_cos_pos hs).ne'
  refine (hasDerivAt_vec4 hθ.sin.neg hθ.cos (hasDerivAt_const s 0)
    (hasDerivAt_const s 0)).congr_deriv ?_
  ext i; fin_cases i <;> simp [-Real.sqrt_div, sphWitnessEr, sphWitnessEphi]
  · field_simp [hcos]; rw [Real.cos_sq']; ring
  · field_simp [hcos]; rw [Real.cos_sq']; ring
  · field_simp [hcos]; ring

private noncomputable def sphWitnessTan (s : ℝ) : Fin 4 → ℝ :=
  (Real.sqrt 3 / 4) • sphWitnessEphi s +
    (Real.sqrt 3 / 2 * Real.sqrt (13 / 12)) • sphWitnessEtheta s

private lemma sphWitnessCurve_eq (s : ℝ) :
    sphWitnessCurve s = (Real.sqrt 3 / 2) • sphWitnessEr s + ![0, 0, 0, 1 / 2] := by
  ext i; fin_cases i <;> simp [sphWitnessCurve, sphWitnessEr] <;> ring

private lemma hasDerivAt_sphWitnessCurve {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sphWitnessCurve (sphWitnessTan s) s := by
  rw [funext sphWitnessCurve_eq]
  have hd := ((hasDerivAt_sphWitnessEr hs).const_smul (Real.sqrt 3 / 2)).add
    (hasDerivAt_const s (![0, 0, 0, 1 / 2] : Fin 4 → ℝ))
  refine hd.congr_deriv ?_
  dsimp only [sphWitnessTan]
  ext i; fin_cases i <;> simp <;> ring

private lemma deriv_sphWitnessCurve_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv sphWitnessCurve s = sphWitnessTan s :=
  (hasDerivAt_sphWitnessCurve hs).deriv

private lemma sphWitnessCurve_unitSpeed {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    spaceFormInner 1 (deriv sphWitnessCurve s) (deriv sphWitnessCurve s) = 1 := by
  obtain ⟨_, hEφ, hEθ, _, _, hEφθ⟩ := sphWitnessFrame_orthonormal s
  have hθφ : spaceFormInner 1 (sphWitnessEtheta s) (sphWitnessEphi s) = 0 := by
    rw [spaceFormInner_comm]; exact hEφθ
  rw [deriv_sphWitnessCurve_eq hs, sphWitnessTan]
  simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right, hEφ, hEθ, hEφθ, hθφ]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : Real.sqrt (13 / 12) ^ 2 = 13 / 12 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h3, h13]
  norm_num

private lemma sphWitnessCurve_covAccel {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    curveCovAccel 1 sphWitnessCurve s =
      (-(Real.sqrt 3 / 6)) • sphWitnessEr s +
        (Real.sqrt 3 / 2 * (13 / 12) *
          (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s))) • sphWitnessEphi s +
        (-(Real.sqrt 3 / 4 * Real.sqrt (13 / 12) *
          (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s)))) • sphWitnessEtheta s +
        ![0, 0, 0, 1 / 2] := by
  have hev : deriv sphWitnessCurve =ᶠ[nhds s] sphWitnessTan :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hu ↦ deriv_sphWitnessCurve_eq hu
  have htan_d : HasDerivAt sphWitnessTan
      ((Real.sqrt 3 / 4) • (-(1 / 2 : ℝ) • sphWitnessEr s -
          (Real.sqrt (13 / 12) *
            (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s))) • sphWitnessEtheta s) +
        (Real.sqrt 3 / 2 * Real.sqrt (13 / 12)) • (-Real.sqrt (13 / 12) • sphWitnessEr s +
          (Real.sqrt (13 / 12) *
            (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s))) • sphWitnessEphi s))
      s :=
    ((hasDerivAt_sphWitnessEphi hs).const_smul (Real.sqrt 3 / 4)).add
      ((hasDerivAt_sphWitnessEtheta hs).const_smul (Real.sqrt 3 / 2 * Real.sqrt (13 / 12)))
  have hd2 := htan_d.congr_of_eventuallyEq hev
  have hquad : ∀ u : ℝ, sphWitnessCurve u ∈ spaceFormQuadric 3 1 := fun u ↦ by
    rw [mem_spaceFormQuadric_iff, spaceFormInner_three_apply]
    refine ⟨?_, fun h ↦ by norm_num at h⟩
    simp only [sphWitnessCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.cos_sq_add_sin_sq (sphWitnessPhi u)
    have h2 := Real.cos_sq_add_sin_sq (sphWitnessTheta u)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (3 / 4 * Real.cos (sphWitnessPhi u) ^ 2) * h2 + (3 / 4) * h1 +
      (1 / 4 * (Real.cos (sphWitnessPhi u) ^ 2 * Real.cos (sphWitnessTheta u) ^ 2 +
        Real.cos (sphWitnessPhi u) ^ 2 * Real.sin (sphWitnessTheta u) ^ 2 +
        Real.sin (sphWitnessPhi u) ^ 2)) * h3
  have htan_ev : ∀ᶠ u in nhds s, IsTangentAt 1 (sphWitnessCurve u) (deriv sphWitnessCurve u) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦
      isTangentAt_deriv_of_mem_spaceFormQuadric (Filter.Eventually.of_forall hquad)
        (hasDerivAt_sphWitnessCurve hu).differentiableAt.hasDerivAt
  rw [curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
    (hasDerivAt_sphWitnessCurve hs).differentiableAt.hasDerivAt hd2.differentiableAt.hasDerivAt
    htan_ev (sphWitnessCurve_unitSpeed hs), hd2.deriv, sphWitnessCurve_eq, one_smul]
  have h13n : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h12d : (Real.sqrt 12)⁻¹ ^ 2 = 1 / 12 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos : Real.cos (sphWitnessPhi s) ≠ 0 := (sphWitness_cos_pos hs).ne'
  ext i; fin_cases i <;> simp [-Real.sqrt_div, sphWitnessEr, sphWitnessEphi, sphWitnessEtheta]
  · ring_nf; rw [h13n, h12d]; ring
  · ring_nf; rw [h13n, h12d]; ring
  · ring_nf; rw [h13n, h12d]; field_simp [hcos]; ring

private lemma sphWitnessCurve_curvature {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    spaceFormCurvature 1 sphWitnessCurve s =
      Real.sqrt (1 / 3 + (13 / 12) *
        (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s)) ^ 2) := by
  obtain ⟨hEr, hEφ, hEθ, hErφ, hErθ, hEφθ⟩ := sphWitnessFrame_orthonormal s
  have hφr : spaceFormInner 1 (sphWitnessEphi s) (sphWitnessEr s) = 0 := by
    rw [spaceFormInner_comm]; exact hErφ
  have hθr : spaceFormInner 1 (sphWitnessEtheta s) (sphWitnessEr s) = 0 := by
    rw [spaceFormInner_comm]; exact hErθ
  have hθφ : spaceFormInner 1 (sphWitnessEtheta s) (sphWitnessEphi s) = 0 := by
    rw [spaceFormInner_comm]; exact hEφθ
  have hEr4 : spaceFormInner 1 (sphWitnessEr s) ![0, 0, 0, 1 / 2] = 0 := by
    rw [spaceFormInner_three_apply]; simp [sphWitnessEr]
  have hEφ4 : spaceFormInner 1 (sphWitnessEphi s) ![0, 0, 0, 1 / 2] = 0 := by
    rw [spaceFormInner_three_apply]; simp [sphWitnessEphi]
  have hEθ4 : spaceFormInner 1 (sphWitnessEtheta s) ![0, 0, 0, 1 / 2] = 0 := by
    rw [spaceFormInner_three_apply]; simp [sphWitnessEtheta]
  have h4Er : spaceFormInner 1 ![0, 0, 0, 1 / 2] (sphWitnessEr s) = 0 := by
    rw [spaceFormInner_comm]; exact hEr4
  have h4Eφ : spaceFormInner 1 ![0, 0, 0, 1 / 2] (sphWitnessEphi s) = 0 := by
    rw [spaceFormInner_comm]; exact hEφ4
  have h4Eθ : spaceFormInner 1 ![0, 0, 0, 1 / 2] (sphWitnessEtheta s) = 0 := by
    rw [spaceFormInner_comm]; exact hEθ4
  have h44 : spaceFormInner 1 (![0, 0, 0, 1 / 2] : Fin 4 → ℝ) ![0, 0, 0, 1 / 2] = 1 / 4 := by
    rw [spaceFormInner_three_apply]; norm_num
  rw [spaceFormCurvature_def, sphWitnessCurve_covAccel hs]
  simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right, hEr, hEφ, hEθ, hErφ, hErθ, hEφθ, hφr, hθr, hθφ,
    hEr4, hEφ4, hEθ4, h4Er, h4Eφ, h4Eθ, h44]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : Real.sqrt (13 / 12) ^ 2 = 13 / 12 := Real.sq_sqrt (by norm_num)
  congr 1
  ring_nf
  rw [h3, h13]
  ring

/-- **Joint intended-domain non-vacuity witness in `𝕊³`**: there exists an explicit Frenet curve
on `Ioo 0 1` lying in the geodesic sphere `sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2)` that
simultaneously satisfies `IsFrenetCurveOn 1`, `τ ≠ 0`, and `κ' ≠ 0` everywhere on `Ioo 0 1`. -/
theorem exists_sph_nonGeodesic_umbilical_frenet_witness :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsSphGeodesicSphere 3 ![0, 0, 0, 1] (1 / 2) ∧
      IsFrenetCurveOn 1 α (Ioo 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, α s ∈ sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, spaceFormTorsion 1 α s ≠ 0) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, deriv (spaceFormCurvature 1 α) s ≠ 0) := by
  have hgs : IsSphGeodesicSphere 3 ![0, 0, 0, 1] (1 / 2) := by
    rw [isSphGeodesicSphere_iff, spaceFormInner_three_apply]
    norm_num
  have hcd : ContDiffOn ℝ 4 sphWitnessCurve (Ioo 0 1) := by
    have hφ : ContDiffOn ℝ 4 sphWitnessPhi (Ioo 0 1) := (contDiff_id.div_const 2).contDiffOn
    have hθ := contDiffOn_sphWitnessTheta
    exact contDiffOn_vec4 ((contDiffOn_const.mul hφ.cos).mul hθ.cos)
      ((contDiffOn_const.mul hφ.cos).mul hθ.sin) (contDiffOn_const.mul hφ.sin) contDiffOn_const
  have hslice : ∀ s ∈ Ioo (0 : ℝ) 1,
      sphWitnessCurve s ∈ sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2) := fun s _ ↦ by
    rw [mem_sphUmbilicalSurface_iff, mem_spaceFormQuadric_iff, spaceFormInner_three_apply,
      spaceFormInner_three_apply]
    refine ⟨⟨?_, fun h ↦ by norm_num at h⟩, ?_⟩
    · simp only [sphWitnessCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 := Real.cos_sq_add_sin_sq (sphWitnessPhi s)
      have h2 := Real.cos_sq_add_sin_sq (sphWitnessTheta s)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination (3 / 4 * Real.cos (sphWitnessPhi s) ^ 2) * h2 + (3 / 4) * h1 +
        (1 / 4 * (Real.cos (sphWitnessPhi s) ^ 2 * Real.cos (sphWitnessTheta s) ^ 2 +
          Real.cos (sphWitnessPhi s) ^ 2 * Real.sin (sphWitnessTheta s) ^ 2 +
          Real.sin (sphWitnessPhi s) ^ 2)) * h3
    · simp [sphWitnessCurve]
  have hfrenet : IsFrenetCurveOn 1 sphWitnessCurve (Ioo 0 1) := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), hcd,
      fun s hs ↦ (hslice s hs).1, fun s hs ↦ sphWitnessCurve_unitSpeed hs, fun s hs ↦ ?_⟩
    rw [sphWitnessCurve_curvature hs]
    exact Real.sqrt_pos.mpr (by positivity)
  have hκ' : ∀ s ∈ Ioo (0 : ℝ) 1, deriv (spaceFormCurvature 1 sphWitnessCurve) s ≠ 0 :=
    fun s hs ↦ by
      have hφ := hasDerivAt_sphWitnessPhi s
      have hcos : Real.cos (sphWitnessPhi s) ≠ 0 := (sphWitness_cos_pos hs).ne'
      have hq : HasDerivAt (fun u ↦ Real.sin (sphWitnessPhi u) / Real.cos (sphWitnessPhi u))
          ((1 / 2) / Real.cos (sphWitnessPhi s) ^ 2) s := by
        refine (hφ.sin.div hφ.cos hcos).congr_deriv ?_
        field_simp [hcos]
        rw [Real.cos_sq']
        ring
      have hrad : HasDerivAt
          (fun u ↦ 1 / 3 + (13 / 12) *
            (Real.sin (sphWitnessPhi u) / Real.cos (sphWitnessPhi u)) ^ 2)
          ((13 / 12) * (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s)) /
            Real.cos (sphWitnessPhi s) ^ 2) s := by
        have hsq := (hq.pow 2).const_mul (13 / 12 : ℝ)
        refine ((hasDerivAt_const s (1 / 3 : ℝ)).add hsq).congr_deriv ?_
        ring
      have hrad_pos : 0 < 1 / 3 + (13 / 12) *
          (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s)) ^ 2 := by positivity
      have hsqrt := hrad.sqrt hrad_pos.ne'
      have hev : spaceFormCurvature 1 sphWitnessCurve =ᶠ[nhds s]
          fun u ↦ Real.sqrt (1 / 3 + (13 / 12) *
            (Real.sin (sphWitnessPhi u) / Real.cos (sphWitnessPhi u)) ^ 2) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ sphWitnessCurve_curvature hu
      have hd := (hsqrt.congr_of_eventuallyEq hev).deriv
      rw [hd]
      have hsin_pos := sphWitness_sin_pos hs
      have hcos_pos := sphWitness_cos_pos hs
      have hden_pos : 0 < 2 * Real.sqrt (1 / 3 + (13 / 12) *
          (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s)) ^ 2) := by positivity
      have hnum_pos : 0 < (13 / 12 : ℝ) *
          (Real.sin (sphWitnessPhi s) / Real.cos (sphWitnessPhi s)) /
          Real.cos (sphWitnessPhi s) ^ 2 :=
        div_pos (mul_pos (by norm_num) (div_pos hsin_pos hcos_pos)) (sq_pos_of_pos hcos_pos)
      exact div_ne_zero hnum_pos.ne' hden_pos.ne'
  have hτ : ∀ s ∈ Ioo (0 : ℝ) 1, spaceFormTorsion 1 sphWitnessCurve s ≠ 0 := fun s hs ↦
    torsion_ne_zero_of_mem_umbilicalSlice_of_deriv_curvature_ne_zero (Or.inr rfl) hfrenet
      hslice (by norm_num) hs (hκ' s hs)
  exact ⟨sphWitnessCurve, hgs, hfrenet, hslice, hτ, hκ'⟩

/-! #### 4b. Non-Geodesic Hyperbolic Horosphere Witness on `U^h_{(0,0,1,-1), 1}` -/

private noncomputable def hypWitnessX1 (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, Real.cos (u ^ 2 / 2)

private noncomputable def hypWitnessX2 (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, Real.sin (u ^ 2 / 2)

private noncomputable def hypWitnessCurve (s : ℝ) : Fin 4 → ℝ :=
  ![hypWitnessX1 s, hypWitnessX2 s,
    -(hypWitnessX1 s ^ 2 + hypWitnessX2 s ^ 2) / 2,
    1 + (hypWitnessX1 s ^ 2 + hypWitnessX2 s ^ 2) / 2]

private lemma hasDerivAt_hypWitnessX1 (s : ℝ) :
    HasDerivAt hypWitnessX1 (Real.cos (s ^ 2 / 2)) s :=
  (Real.continuous_cos.comp ((continuous_pow 2).div_const 2)).integral_hasStrictDerivAt
    0 s |>.hasDerivAt

private lemma hasDerivAt_hypWitnessX2 (s : ℝ) :
    HasDerivAt hypWitnessX2 (Real.sin (s ^ 2 / 2)) s :=
  (Real.continuous_sin.comp ((continuous_pow 2).div_const 2)).integral_hasStrictDerivAt
    0 s |>.hasDerivAt

private lemma contDiff_hypWitnessX1 : ContDiff ℝ 4 hypWitnessX1 := by
  have hdiff : Differentiable ℝ hypWitnessX1 := fun s ↦ (hasDerivAt_hypWitnessX1 s).differentiableAt
  have hd_eq : deriv hypWitnessX1 = fun s ↦ Real.cos (s ^ 2 / 2) :=
    funext fun s ↦ (hasDerivAt_hypWitnessX1 s).deriv
  have hd3 : ContDiff ℝ 3 (deriv hypWitnessX1) := by
    rw [hd_eq]; exact Real.contDiff_cos.comp ((contDiff_id.pow 2).div_const 2)
  exact (contDiff_succ_iff_deriv (n := 3)).mpr ⟨hdiff, by simp, hd3⟩

private lemma contDiff_hypWitnessX2 : ContDiff ℝ 4 hypWitnessX2 := by
  have hdiff : Differentiable ℝ hypWitnessX2 := fun s ↦ (hasDerivAt_hypWitnessX2 s).differentiableAt
  have hd_eq : deriv hypWitnessX2 = fun s ↦ Real.sin (s ^ 2 / 2) :=
    funext fun s ↦ (hasDerivAt_hypWitnessX2 s).deriv
  have hd3 : ContDiff ℝ 3 (deriv hypWitnessX2) := by
    rw [hd_eq]; exact Real.contDiff_sin.comp ((contDiff_id.pow 2).div_const 2)
  exact (contDiff_succ_iff_deriv (n := 3)).mpr ⟨hdiff, by simp, hd3⟩

private noncomputable def hypWitnessD (s : ℝ) : ℝ :=
  hypWitnessX1 s * Real.cos (s ^ 2 / 2) + hypWitnessX2 s * Real.sin (s ^ 2 / 2)

private lemma hasDerivAt_hypWitnessCurve (s : ℝ) :
    HasDerivAt hypWitnessCurve
      ![Real.cos (s ^ 2 / 2), Real.sin (s ^ 2 / 2), -hypWitnessD s, hypWitnessD s] s := by
  have hx1 := hasDerivAt_hypWitnessX1 s
  have hx2 := hasDerivAt_hypWitnessX2 s
  have hr2 : HasDerivAt (fun u ↦ hypWitnessX1 u ^ 2 + hypWitnessX2 u ^ 2)
      (2 * hypWitnessD s) s := by
    refine ((hx1.pow 2).add (hx2.pow 2)).congr_deriv ?_
    dsimp only [hypWitnessD]; ring
  have hx3 : HasDerivAt (fun u ↦ -(hypWitnessX1 u ^ 2 + hypWitnessX2 u ^ 2) / 2)
      (-hypWitnessD s) s := by
    refine (hr2.neg.div_const 2).congr_deriv ?_
    ring
  have hx4 : HasDerivAt (fun u ↦ 1 + (hypWitnessX1 u ^ 2 + hypWitnessX2 u ^ 2) / 2)
      (hypWitnessD s) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).add (hr2.div_const 2)).congr_deriv ?_
    ring
  exact hasDerivAt_vec4 hx1 hx2 hx3 hx4

private lemma hasDerivAt_deriv_hypWitnessCurve (s : ℝ) :
    HasDerivAt (deriv hypWitnessCurve)
      ![-s * Real.sin (s ^ 2 / 2), s * Real.cos (s ^ 2 / 2),
        -(1 + s * (hypWitnessX2 s * Real.cos (s ^ 2 / 2) -
          hypWitnessX1 s * Real.sin (s ^ 2 / 2))),
        1 + s * (hypWitnessX2 s * Real.cos (s ^ 2 / 2) -
          hypWitnessX1 s * Real.sin (s ^ 2 / 2))] s := by
  have heq : deriv hypWitnessCurve = fun u ↦
      ![Real.cos (u ^ 2 / 2), Real.sin (u ^ 2 / 2), -hypWitnessD u, hypWitnessD u] :=
    funext fun u ↦ (hasDerivAt_hypWitnessCurve u).deriv
  rw [heq]
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
    refine (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv ?_; ring
  have hc : HasDerivAt (fun u : ℝ ↦ Real.cos (u ^ 2 / 2)) (-s * Real.sin (s ^ 2 / 2)) s := by
    refine (hsq.cos).congr_deriv ?_; ring
  have hsn : HasDerivAt (fun u : ℝ ↦ Real.sin (u ^ 2 / 2)) (s * Real.cos (s ^ 2 / 2)) s := by
    refine (hsq.sin).congr_deriv ?_; ring
  have hx1 := hasDerivAt_hypWitnessX1 s
  have hx2 := hasDerivAt_hypWitnessX2 s
  have hD : HasDerivAt hypWitnessD
      (1 + s * (hypWitnessX2 s * Real.cos (s ^ 2 / 2) -
        hypWitnessX1 s * Real.sin (s ^ 2 / 2))) s := by
    refine ((hx1.mul hc).add (hx2.mul hsn)).congr_deriv ?_
    linear_combination Real.cos_sq_add_sin_sq (s ^ 2 / 2)
  exact hasDerivAt_vec4 hc hsn hD.neg hD

private lemma hypWitnessCurve_curvature (s : ℝ) :
    spaceFormCurvature (-1) hypWitnessCurve s = Real.sqrt (1 + s ^ 2) := by
  have hquad : ∀ u : ℝ, hypWitnessCurve u ∈ spaceFormQuadric 3 (-1) := fun u ↦ by
    rw [mem_spaceFormQuadric_iff, spaceFormInner_three_apply]
    refine ⟨?_, fun _ ↦ by
      change 0 < 1 + (hypWitnessX1 u ^ 2 + hypWitnessX2 u ^ 2) / 2
      positivity⟩
    simp only [hypWitnessCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hunit : spaceFormInner (-1) (deriv hypWitnessCurve s) (deriv hypWitnessCurve s) = 1 := by
    rw [(hasDerivAt_hypWitnessCurve s).deriv, spaceFormInner_three_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.cos_sq_add_sin_sq (s ^ 2 / 2)
  have htan : ∀ᶠ u in nhds s,
      IsTangentAt (-1) (hypWitnessCurve u) (deriv hypWitnessCurve u) :=
    Filter.Eventually.of_forall fun u ↦
      isTangentAt_deriv_of_mem_spaceFormQuadric (Filter.Eventually.of_forall hquad)
        (hasDerivAt_hypWitnessCurve u).differentiableAt.hasDerivAt
  rw [spaceFormCurvature_def, curveCovAccel_def,
    spaceFormCovDeriv_deriv_of_unitSpeed
      (hasDerivAt_hypWitnessCurve s).differentiableAt.hasDerivAt
      (hasDerivAt_deriv_hypWitnessCurve s).differentiableAt.hasDerivAt htan hunit,
    (hasDerivAt_deriv_hypWitnessCurve s).deriv, spaceFormInner_three_apply]
  simp only [hypWitnessCurve, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  linear_combination s ^ 2 * Real.cos_sq_add_sin_sq (s ^ 2 / 2)

/-- **Joint intended-domain non-vacuity witness in `ℍ³`**: there exists an explicit Frenet curve
on `Ioo 0 (Real.pi / 2)` lying in the horosphere `hypUmbilicalSurface ![0, 0, 1, -1] 1` that
simultaneously satisfies `IsFrenetCurveOn (-1)`, `τ ≠ 0`, and `κ' ≠ 0` everywhere on
`Ioo 0 (Real.pi / 2)`. -/
theorem exists_hyp_nonGeodesic_umbilical_frenet_witness :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsHypHorosphere 3 ![0, 0, 1, -1] 1 ∧
      IsFrenetCurveOn (-1) α (Ioo 0 (Real.pi / 2)) ∧
      (∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), α s ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), spaceFormTorsion (-1) α s ≠ 0) ∧
      (∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), deriv (spaceFormCurvature (-1) α) s ≠ 0) := by
  have hslice : ∀ s : ℝ, hypWitnessCurve s ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1 := fun s ↦ by
    rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff, spaceFormInner_three_apply,
      spaceFormInner_three_apply]
    refine ⟨⟨?_, fun _ ↦ by
      change 0 < 1 + (hypWitnessX1 s ^ 2 + hypWitnessX2 s ^ 2) / 2
      positivity⟩, ?_⟩
    · simp only [hypWitnessCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [hypWitnessCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hhor : IsHypHorosphere 3 ![0, 0, 1, -1] 1 := by
    refine ⟨fun h ↦ by have h2 := congrFun h 2; norm_num at h2,
      by rw [spaceFormInner_three_apply]; norm_num, one_ne_zero, ⟨hypWitnessCurve 0, hslice 0⟩⟩
  have hcd : ContDiff ℝ 4 hypWitnessCurve := by
    have hx1 := contDiff_hypWitnessX1
    have hx2 := contDiff_hypWitnessX2
    have hr2 := (hx1.pow 2).add (hx2.pow 2)
    exact contDiff_vec4 hx1 hx2 (hr2.neg.div_const 2) (contDiff_const.add (hr2.div_const 2))
  have hfrenet : IsFrenetCurveOn (-1) hypWitnessCurve (Ioo 0 (Real.pi / 2)) := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by positivity), hcd.contDiffOn,
      fun s _ ↦ (hslice s).1, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
    · rw [(hasDerivAt_hypWitnessCurve s).deriv, spaceFormInner_three_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.cos_sq_add_sin_sq (s ^ 2 / 2)
    · rw [hypWitnessCurve_curvature s]
      exact Real.sqrt_pos.mpr (by positivity)
  have hκ' : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2),
      deriv (spaceFormCurvature (-1) hypWitnessCurve) s ≠ 0 := fun s hs ↦ by
    have hrad : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * s) s := by
      refine ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).pow 2)).congr_deriv ?_
      ring
    have hsqrt := hrad.sqrt (by positivity : (1 + s ^ 2) ≠ 0)
    have heq : spaceFormCurvature (-1) hypWitnessCurve = fun u ↦ Real.sqrt (1 + u ^ 2) :=
      funext hypWitnessCurve_curvature
    rw [heq, hsqrt.deriv]
    exact div_ne_zero (by linarith [hs.1]) (by positivity)
  have hτ : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2),
      spaceFormTorsion (-1) hypWitnessCurve s ≠ 0 := fun s hs ↦
    torsion_ne_zero_of_mem_umbilicalSlice_of_deriv_curvature_ne_zero (Or.inl rfl) hfrenet
      (fun u _ ↦ hslice u) one_ne_zero hs (hκ' s hs)
  exact ⟨hypWitnessCurve, hhor, hfrenet, fun s _ ↦ hslice s, hτ, hκ'⟩

/-! #### 4c. Totally Geodesic (`τ = 0`) Witnesses in `𝕊³` and `ℍ³` -/

private noncomputable def sphTotallyGeodesicCurve (s : ℝ) : Fin 4 → ℝ :=
  ![(4 / 5 : ℝ) * Real.cos (5 / 4 * s), (4 / 5 : ℝ) * Real.sin (5 / 4 * s), 3 / 5, 0]

private noncomputable def hypTotallyGeodesicCurve (s : ℝ) : Fin 4 → ℝ :=
  ![(3 / 4 : ℝ) * Real.cos (4 / 3 * s), (3 / 4 : ℝ) * Real.sin (4 / 3 * s), 0, 5 / 4]

private lemma hasDerivAt_sphTotallyGeodesicCurve (s : ℝ) :
    HasDerivAt sphTotallyGeodesicCurve ![-Real.sin (5 / 4 * s), Real.cos (5 / 4 * s), 0, 0] s := by
  have h0 : HasDerivAt (fun t ↦ (4 / 5 : ℝ) * Real.cos (5 / 4 * t)) (-Real.sin (5 / 4 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (5 / 4 : ℝ)).cos.const_mul (4 / 5 : ℝ)).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun t ↦ (4 / 5 : ℝ) * Real.sin (5 / 4 * t)) (Real.cos (5 / 4 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (5 / 4 : ℝ)).sin.const_mul (4 / 5 : ℝ)).congr_deriv ?_
    ring
  exact hasDerivAt_vec4 h0 h1 (hasDerivAt_const s (3 / 5)) (hasDerivAt_const s 0)

private lemma hasDerivAt_deriv_sphTotallyGeodesicCurve (s : ℝ) :
    HasDerivAt (deriv sphTotallyGeodesicCurve)
      ![-(5 / 4 : ℝ) * Real.cos (5 / 4 * s), -(5 / 4) * Real.sin (5 / 4 * s), 0, 0] s := by
  have heq : deriv sphTotallyGeodesicCurve =
      fun u ↦ ![-Real.sin (5 / 4 * u), Real.cos (5 / 4 * u), 0, 0] :=
    funext fun u ↦ (hasDerivAt_sphTotallyGeodesicCurve u).deriv
  rw [heq]
  have h0 : HasDerivAt (fun t ↦ -Real.sin (5 / 4 * t)) (-(5 / 4 : ℝ) * Real.cos (5 / 4 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (5 / 4 : ℝ)).sin.neg).congr_deriv ?_; ring
  have h1 : HasDerivAt (fun t ↦ Real.cos (5 / 4 * t)) (-(5 / 4 : ℝ) * Real.sin (5 / 4 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (5 / 4 : ℝ)).cos).congr_deriv ?_; ring
  exact hasDerivAt_vec4 h0 h1 (hasDerivAt_const s 0) (hasDerivAt_const s 0)

/-- **Totally geodesic witness in `𝕊³`**: existence of a Frenet curve (`κ = 3 / 4 > 0`) on
`Set.univ` lying in the totally geodesic sphere `sphUmbilicalSurface ![0, 0, 0, 1] 0` with
identically zero torsion. -/
theorem exists_sph_totallyGeodesic_frenet_witness :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsSphTotallyGeodesic 3 ![0, 0, 0, 1] 0 ∧
      IsFrenetCurveOn 1 α Set.univ ∧
      (∀ s : ℝ, α s ∈ sphUmbilicalSurface ![0, 0, 0, 1] 0) ∧
      (∀ s : ℝ, spaceFormTorsion 1 α s = 0) := by
  have htg : IsSphTotallyGeodesic 3 ![0, 0, 0, 1] 0 := by
    rw [isSphTotallyGeodesic_iff, spaceFormInner_three_apply]; norm_num
  have hcd : ContDiff ℝ 4 sphTotallyGeodesicCurve := contDiff_vec4
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    contDiff_const contDiff_const
  have hslice : ∀ s : ℝ, sphTotallyGeodesicCurve s ∈ sphUmbilicalSurface ![0, 0, 0, 1] 0 :=
    fun s ↦ by
      rw [mem_sphUmbilicalSurface_iff, mem_spaceFormQuadric_iff, spaceFormInner_three_apply,
        spaceFormInner_three_apply]
      refine ⟨⟨?_, fun h ↦ by norm_num at h⟩, by simp [sphTotallyGeodesicCurve]⟩
      simp only [sphTotallyGeodesicCurve, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq (5 / 4 * s)
  have hunit : ∀ s : ℝ,
      spaceFormInner 1 (deriv sphTotallyGeodesicCurve s) (deriv sphTotallyGeodesicCurve s) = 1 :=
    fun s ↦ by
      rw [(hasDerivAt_sphTotallyGeodesicCurve s).deriv, spaceFormInner_three_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.sin_sq_add_cos_sq (5 / 4 * s)
  have hcurv : ∀ s : ℝ, spaceFormCurvature 1 sphTotallyGeodesicCurve s = 3 / 4 := fun s ↦ by
    have htan : ∀ᶠ u in nhds s,
        IsTangentAt 1 (sphTotallyGeodesicCurve u) (deriv sphTotallyGeodesicCurve u) :=
      Filter.Eventually.of_forall fun u ↦ isTangentAt_deriv_of_mem_spaceFormQuadric
        (Filter.Eventually.of_forall fun v ↦ (hslice v).1)
        (hasDerivAt_sphTotallyGeodesicCurve u).differentiableAt.hasDerivAt
    rw [spaceFormCurvature_def, curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
      (hasDerivAt_sphTotallyGeodesicCurve s).differentiableAt.hasDerivAt
      (hasDerivAt_deriv_sphTotallyGeodesicCurve s).differentiableAt.hasDerivAt htan (hunit s),
      (hasDerivAt_deriv_sphTotallyGeodesicCurve s).deriv, spaceFormInner_three_apply]
    simp only [sphTotallyGeodesicCurve, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (-(5 / 4 : ℝ) * Real.cos (5 / 4 * s) + 1 * (4 / 5 * Real.cos (5 / 4 * s))) *
          (-(5 / 4) * Real.cos (5 / 4 * s) + 1 * (4 / 5 * Real.cos (5 / 4 * s))) +
        (-(5 / 4) * Real.sin (5 / 4 * s) + 1 * (4 / 5 * Real.sin (5 / 4 * s))) *
          (-(5 / 4) * Real.sin (5 / 4 * s) + 1 * (4 / 5 * Real.sin (5 / 4 * s))) +
        (0 + 1 * (3 / 5)) * (0 + 1 * (3 / 5)) + 1 * (0 + 1 * 0) * (0 + 1 * 0) = (3 / 4) ^ 2 := by
      linear_combination (81 / 400 : ℝ) * Real.cos_sq_add_sin_sq (5 / 4 * s)
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hfrenet : IsFrenetCurveOn 1 sphTotallyGeodesicCurve Set.univ :=
    ⟨isOpen_univ, isConnected_univ, hcd.contDiffOn,
      fun s _ ↦ (hslice s).1, fun s _ ↦ hunit s, fun s _ ↦ by rw [hcurv s]; norm_num⟩
  have hτ : ∀ s : ℝ, spaceFormTorsion 1 sphTotallyGeodesicCurve s = 0 := fun s ↦
    sph_torsion_eq_zero_of_mem_umbilical_zero ⟨htg.1, by norm_num⟩ hfrenet
      (fun u _ ↦ hslice u) s (Set.mem_univ s)
  exact ⟨sphTotallyGeodesicCurve, htg, hfrenet, hslice, hτ⟩

private lemma hasDerivAt_hypTotallyGeodesicCurve (s : ℝ) :
    HasDerivAt hypTotallyGeodesicCurve ![-Real.sin (4 / 3 * s), Real.cos (4 / 3 * s), 0, 0] s := by
  have h0 : HasDerivAt (fun t ↦ (3 / 4 : ℝ) * Real.cos (4 / 3 * t)) (-Real.sin (4 / 3 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (4 / 3 : ℝ)).cos.const_mul (3 / 4 : ℝ)).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun t ↦ (3 / 4 : ℝ) * Real.sin (4 / 3 * t)) (Real.cos (4 / 3 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (4 / 3 : ℝ)).sin.const_mul (3 / 4 : ℝ)).congr_deriv ?_
    ring
  exact hasDerivAt_vec4 h0 h1 (hasDerivAt_const s 0) (hasDerivAt_const s (5 / 4))

private lemma hasDerivAt_deriv_hypTotallyGeodesicCurve (s : ℝ) :
    HasDerivAt (deriv hypTotallyGeodesicCurve)
      ![-(4 / 3 : ℝ) * Real.cos (4 / 3 * s), -(4 / 3) * Real.sin (4 / 3 * s), 0, 0] s := by
  have heq : deriv hypTotallyGeodesicCurve =
      fun u ↦ ![-Real.sin (4 / 3 * u), Real.cos (4 / 3 * u), 0, 0] :=
    funext fun u ↦ (hasDerivAt_hypTotallyGeodesicCurve u).deriv
  rw [heq]
  have h0 : HasDerivAt (fun t ↦ -Real.sin (4 / 3 * t)) (-(4 / 3 : ℝ) * Real.cos (4 / 3 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (4 / 3 : ℝ)).sin.neg).congr_deriv ?_; ring
  have h1 : HasDerivAt (fun t ↦ Real.cos (4 / 3 * t)) (-(4 / 3 : ℝ) * Real.sin (4 / 3 * s)) s := by
    refine (((hasDerivAt_id' s).const_mul (4 / 3 : ℝ)).cos).congr_deriv ?_; ring
  exact hasDerivAt_vec4 h0 h1 (hasDerivAt_const s 0) (hasDerivAt_const s 0)

/-- **Totally geodesic witness in `ℍ³`**: existence of a Frenet curve (`κ = 5 / 3 > 0`) on
`Set.univ` lying in the totally geodesic plane `hypUmbilicalSurface ![0, 0, 1, 0] 0` with
identically zero torsion. -/
theorem exists_hyp_totallyGeodesic_frenet_witness :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsHypTotallyGeodesic 3 ![0, 0, 1, 0] 0 ∧
      IsFrenetCurveOn (-1) α Set.univ ∧
      (∀ s : ℝ, α s ∈ hypUmbilicalSurface ![0, 0, 1, 0] 0) ∧
      (∀ s : ℝ, spaceFormTorsion (-1) α s = 0) := by
  have htg : IsHypTotallyGeodesic 3 ![0, 0, 1, 0] 0 := by
    rw [isHypTotallyGeodesic_iff, spaceFormInner_three_apply]; norm_num
  have hcd : ContDiff ℝ 4 hypTotallyGeodesicCurve := contDiff_vec4
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    contDiff_const contDiff_const
  have hslice : ∀ s : ℝ, hypTotallyGeodesicCurve s ∈ hypUmbilicalSurface ![0, 0, 1, 0] 0 :=
    fun s ↦ by
      rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff, spaceFormInner_three_apply,
        spaceFormInner_three_apply]
      refine ⟨⟨?_, fun _ ↦ by simp [hypTotallyGeodesicCurve]⟩, by simp [hypTotallyGeodesicCurve]⟩
      simp only [hypTotallyGeodesicCurve, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (9 / 16 : ℝ) * Real.cos_sq_add_sin_sq (4 / 3 * s)
  have hunit : ∀ s : ℝ,
      spaceFormInner (-1) (deriv hypTotallyGeodesicCurve s)
        (deriv hypTotallyGeodesicCurve s) = 1 := fun s ↦ by
    rw [(hasDerivAt_hypTotallyGeodesicCurve s).deriv, spaceFormInner_three_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.sin_sq_add_cos_sq (4 / 3 * s)
  have hcurv : ∀ s : ℝ, spaceFormCurvature (-1) hypTotallyGeodesicCurve s = 5 / 3 := fun s ↦ by
    have htan : ∀ᶠ u in nhds s,
        IsTangentAt (-1) (hypTotallyGeodesicCurve u) (deriv hypTotallyGeodesicCurve u) :=
      Filter.Eventually.of_forall fun u ↦ isTangentAt_deriv_of_mem_spaceFormQuadric
        (Filter.Eventually.of_forall fun v ↦ (hslice v).1)
        (hasDerivAt_hypTotallyGeodesicCurve u).differentiableAt.hasDerivAt
    rw [spaceFormCurvature_def, curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
      (hasDerivAt_hypTotallyGeodesicCurve s).differentiableAt.hasDerivAt
      (hasDerivAt_deriv_hypTotallyGeodesicCurve s).differentiableAt.hasDerivAt htan (hunit s),
      (hasDerivAt_deriv_hypTotallyGeodesicCurve s).deriv, spaceFormInner_three_apply]
    simp only [hypTotallyGeodesicCurve, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (-(4 / 3 : ℝ) * Real.cos (4 / 3 * s) + -1 * (3 / 4 * Real.cos (4 / 3 * s))) *
          (-(4 / 3) * Real.cos (4 / 3 * s) + -1 * (3 / 4 * Real.cos (4 / 3 * s))) +
        (-(4 / 3) * Real.sin (4 / 3 * s) + -1 * (3 / 4 * Real.sin (4 / 3 * s))) *
          (-(4 / 3) * Real.sin (4 / 3 * s) + -1 * (3 / 4 * Real.sin (4 / 3 * s))) +
        (0 + -1 * 0) * (0 + -1 * 0) + -1 * (0 + -1 * (5 / 4)) * (0 + -1 * (5 / 4)) =
        (5 / 3) ^ 2 := by
      linear_combination (625 / 144 : ℝ) * Real.cos_sq_add_sin_sq (4 / 3 * s)
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hfrenet : IsFrenetCurveOn (-1) hypTotallyGeodesicCurve Set.univ :=
    ⟨isOpen_univ, isConnected_univ, hcd.contDiffOn,
      fun s _ ↦ (hslice s).1, fun s _ ↦ hunit s, fun s _ ↦ by rw [hcurv s]; norm_num⟩
  have hτ : ∀ s : ℝ, spaceFormTorsion (-1) hypTotallyGeodesicCurve s = 0 := fun s ↦
    hyp_torsion_eq_zero_of_mem_umbilical_zero (Or.inl htg) hfrenet
      (fun u _ ↦ hslice u) s (Set.mem_univ s)
  exact ⟨hypTotallyGeodesicCurve, htg, hfrenet, hslice, hτ⟩

end NonVacuityWitnesses

end Papers.arxiv_2411_19501
