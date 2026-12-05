module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Radial Decreasing `L^p(B)` Domain `D` and Spherical Polar Identities

This module formalizes the function space `D ⊆ L^p(B)` (`B = B₁(0) ⊆ ℝ³`) from Section 3
(`\label{space}`, lines 221–233) and Section 4 (lines 318–323) of Håkan Andréasson, Markus Kunze,
and Gerhard Rein, *Steady states of the spherically symmetric Vlasov-Poisson system as fixed
points of a mass-preserving algorithm* (`arXiv:2412.01544v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2412.01544».toSphere_real_univ_fin_three`, `volume_real_ball_fin_three`,
  `setIntegral_ball_eq_four_pi_integral`, `integrableOn_ball_radial_iff`,
  `ae_Ioo_of_ae_ball_radial`, `ae_ball_of_ae_Ioo_radial`: 3D spherical surface measure `4π`,
  ball volume `(4π / 3) r³`, polar integration on `ball 0 R ⊆ ℝ³`, and radial `a.e.` transfer
  between `ball 0 1 ⊆ ℝ³` and `(0, 1)`.
* `Papers.«arxiv-2412.01544».IsRadiallyDecreasingOnUnitBall`,
  `isRadiallyDecreasingOnUnitBall_iff_exists_null`: nonnegative, spherically symmetric, radially
  decreasing `a.e.` predicate on `B = B₁(0)` and its equivalence with the null-set radial
  characterization.
* `Papers.«arxiv-2412.01544».polytropeSpace`, `nonempty_polytropeSpace`,
  `convex_polytropeSpace`, `isClosed_polytropeSpace`, `polytropeSpace_mono`: the closed convex
  domain `D ⊆ L^p(B)` and its exponent monotonicity `D_{p₂} ↪ D_{p₁}`.

## Source correspondence

* `main.tex` (`arXiv:2412.01544v1`):
  * Section 3 (lines 221–233): `\label{space}` (`polytropeSpace`, `nonempty_polytropeSpace`,
    `convex_polytropeSpace`, `isClosed_polytropeSpace`, `polytropeSpace_mono`).
  * Section 4 (lines 318–323): `isRadiallyDecreasingOnUnitBall_iff_exists_null`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_01544

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. 3D Spherical Measure and Polar Integral Identities -/

section SphericalPolar

/-- Total surface measure of the unit sphere in `ℝ³`: `4π`. -/
theorem toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real_def,
    EuclideanSpace.volume_ball_fin_three]
  simp only [one_pow, ENNReal.ofReal_one, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- Volume of the ball `ball 0 r` in `ℝ³` for `0 ≤ r`: `(4π / 3) r³`. -/
theorem volume_real_ball_fin_three {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 r) = 4 * Real.pi / 3 * r ^ 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hr 3, ← ENNReal.ofReal_mul (pow_nonneg hr 3),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- 3D-to-1D polar coordinate integration on `ball 0 R ⊆ ℝ³` for radial functions. -/
theorem setIntegral_ball_eq_four_pi_integral (φ : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hφ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ ‖x‖) (ball 0 R) volume) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R, φ ‖x‖ =
      4 * Real.pi * ∫ s in (0 : ℝ)..R, s ^ 2 * φ s := by
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hφ, finrank_euclideanSpace_fin]
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ s ^ (3 - 1) • ∫ θ : sphere (0 : E3) 1, φ ‖s • (θ : E3)‖ ∂volume.toSphere)
      (fun s : ℝ ↦ (4 * Real.pi) * (s ^ 2 * φ s)) (Set.Ioo 0 R) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hnorm : ∀ θ : sphere (0 : E3) 1, ‖s • (θ : E3)‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, toSphere_real_univ_fin_three]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    intervalIntegral.integral_of_le hR, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Integrability of a radial function `x ↦ φ ‖x‖` on `ball 0 R ⊆ ℝ³` (`0 ≤ R`) is equivalent
to integrability of `s ↦ s ^ 2 * φ s` on `(0, R)`. -/
theorem integrableOn_ball_radial_iff {φ : ℝ → ℝ} {R : ℝ} :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ ‖x‖) (ball 0 R) volume ↔
      IntegrableOn (fun s : ℝ ↦ s ^ 2 * φ s) (Set.Ioo 0 R) volume := by
  have h := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
    (c := (0 : E3)) (r := R) (f := φ)
  simp only [sub_zero, finrank_euclideanSpace_fin] at h
  rw [h]
  refine integrableOn_congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  simp [mul_comm]

/-- Transport of an almost-everywhere radial predicate from `ball 0 1 ⊆ ℝ³` to `(0, 1)`. -/
theorem ae_Ioo_of_ae_ball_radial {P : ℝ → Prop}
    (h : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂(volume.restrict (ball 0 1)), P ‖x‖) :
    ∀ᵐ r : ℝ ∂(volume.restrict (Set.Ioo 0 1)), P r := by
  have h1 : ∀ᵐ x : E3 ∂volume, x ∈ ball (0 : E3) 1 → P ‖x‖ :=
    (ae_restrict_iff' measurableSet_ball).mp h
  have h2 := (volume : Measure E3).ae_toSphere_ae_Ioi_of_ae h1
  have hne : NeZero (volume : Measure E3).toSphere := ⟨(volume : Measure E3).toSphere_ne_zero⟩
  obtain ⟨θ, hθ⟩ := h2.exists
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hθ] with r hr hrIoo
  have hmem : r • (θ : E3) ∈ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
      Real.norm_of_nonneg hrIoo.1.le]
    exact hrIoo.2
  have hrp := hr hrIoo.1 hmem
  rwa [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hrIoo.1.le] at hrp

/-- Transport of an almost-everywhere predicate from `(0, 1)` to radial points in
`ball 0 1 ⊆ ℝ³`. -/
theorem ae_ball_of_ae_Ioo_radial {P : ℝ → Prop}
    (h : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Ioo 0 1)), P r) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂(volume.restrict (ball 0 1)), P ‖x‖ := by
  have h1 : ∀ᵐ r : ℝ ∂volume, r ∈ Set.Ioo (0 : ℝ) 1 → P r :=
    (ae_restrict_iff' measurableSet_Ioo).mp h
  have hnull_Ioo : volume {r : ℝ | ¬(r ∈ Set.Ioo (0 : ℝ) 1 → P r)} = 0 := h1
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null hnull_Ioo
  have hint_zero : IntegrableOn (fun s : ℝ ↦ s ^ 2 * (N.indicator (fun _ ↦ (1 : ℝ)) s))
      (Set.Ioo 0 1) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (0 : ℝ))).congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hnotN : ∀ᵐ s : ℝ ∂volume, s ∉ N := compl_mem_ae_iff.mpr hN_zero
    filter_upwards [hnotN] with s hs _
    simp [Set.indicator_of_notMem hs]
  have hball_int : IntegrableOn (fun x : E3 ↦ N.indicator (fun _ ↦ (1 : ℝ)) ‖x‖)
      (ball 0 1) volume :=
    integrableOn_ball_radial_iff.mpr hint_zero
  have heq_zero : ∫ x in ball (0 : E3) 1, N.indicator (fun _ ↦ (1 : ℝ)) ‖x‖ = 0 := by
    rw [setIntegral_ball_eq_four_pi_integral _ zero_le_one hball_int,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hae0 : (fun s : ℝ ↦ s ^ 2 * N.indicator (fun _ ↦ (1 : ℝ)) s)
        =ᵐ[volume.restrict (Set.Ioo 0 1)] fun _ ↦ (0 : ℝ) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have hnotN : ∀ᵐ s : ℝ ∂volume, s ∉ N := compl_mem_ae_iff.mpr hN_zero
      filter_upwards [hnotN] with s hs _
      simp [Set.indicator_of_notMem hs]
    rw [integral_congr_ae hae0, integral_zero, mul_zero]
  have hae_ind : (fun x : E3 ↦ N.indicator (fun _ ↦ (1 : ℝ)) ‖x‖)
      =ᵐ[volume.restrict (ball 0 1)] fun _ ↦ (0 : ℝ) := by
    refine (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ ?_) hball_int).mp heq_zero
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [ae_restrict_iff' measurableSet_ball]
  have hzero_ball : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_imp_of_ae_restrict hae_ind, hzero_ball] with x hx hx0 hx_ball
  by_contra hPx
  have hnorm_Ioo : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hx_ball⟩
  have hxN : ‖x‖ ∈ N := hN_sub fun himp ↦ hPx (himp hnorm_Ioo)
  have h1 : N.indicator (fun _ ↦ (1 : ℝ)) ‖x‖ = 1 := Set.indicator_of_mem hxN _
  have h0 : N.indicator (fun _ ↦ (1 : ℝ)) ‖x‖ = 0 := hx hx_ball
  linarith

end SphericalPolar

/-! ### 2. Radial Decreasing `L^p(B)` Space `D` -/

section PolytropeSpace

/-- A function `f : ℝ³ → ℝ` is nonnegative, spherically symmetric, and radially decreasing a.e.
on the unit ball `B = B₁(0)` if it agrees `a.e.` on `B` with `x ↦ g ‖x‖` for a nonnegative
antitone function `g : ℝ → ℝ` on `(0, 1)`. -/
def IsRadiallyDecreasingOnUnitBall (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r) ∧ AntitoneOn g (Set.Ioo 0 1) ∧
    f =ᵐ[volume.restrict (ball 0 1)] fun x ↦ g ‖x‖

theorem isRadiallyDecreasingOnUnitBall_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsRadiallyDecreasingOnUnitBall f ↔
      ∃ g : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r) ∧ AntitoneOn g (Set.Ioo 0 1) ∧
        f =ᵐ[volume.restrict (ball 0 1)] fun x ↦ g ‖x‖ := Iff.rfl

/-- Equivalence with the null-set radial characterization: `f` is radially decreasing on `B` if
and only if `f` agrees `a.e.` on `B` with `x ↦ g ‖x‖` for a nonnegative function `g` that is
antitone off a Lebesgue-null set `N ⊆ (0, 1)`. -/
theorem isRadiallyDecreasingOnUnitBall_iff_exists_null (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsRadiallyDecreasingOnUnitBall f ↔
      ∃ (g : ℝ → ℝ) (N : Set ℝ), volume N = 0 ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1 \ N, 0 ≤ g r) ∧
        AntitoneOn g (Set.Ioo 0 1 \ N) ∧
        f =ᵐ[volume.restrict (ball 0 1)] fun x ↦ g ‖x‖ := by
  constructor
  · rintro ⟨g, hg_nn, hg_anti, hfg⟩
    exact ⟨g, ∅, measure_empty, by simpa using hg_nn, by simpa using hg_anti, hfg⟩
  · rintro ⟨g, N, hN_zero, hg_nn, hg_anti, hfg⟩
    let S := Set.Ioo (0 : ℝ) 1 \ N
    let g' : ℝ → ℝ := fun r ↦ sSup (g '' (S ∩ Set.Ici r))
    have hS_dense : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (S ∩ Set.Ioo r 1).Nonempty := by
      intro r hr
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Set.Ioo r 1 ⊆ N := fun t ht ↦ by
        by_contra htN
        have htS : t ∈ S ∩ Set.Ioo r 1 := ⟨⟨⟨hr.1.trans ht.1, ht.2⟩, htN⟩, ht⟩
        rw [hemp] at htS
        exact htS
      have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo r 1) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr.2)
      exact hpos.ne' (measure_mono_null hsub hN_zero)
    have hS_upper : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (S ∩ Set.Icc (0 : ℝ) r).Nonempty := by
      intro r hr
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Set.Ioo 0 r ⊆ N := fun t ht ↦ by
        by_contra htN
        have htS : t ∈ S ∩ Set.Icc (0 : ℝ) r :=
          ⟨⟨⟨ht.1, ht.2.trans hr.2⟩, htN⟩, ⟨ht.1.le, ht.2.le⟩⟩
        rw [hemp] at htS
        exact htS
      have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo 0 r) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith [hr.1])
      exact hpos.ne' (measure_mono_null hsub hN_zero)
    have hbdd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, BddAbove (g '' (S ∩ Set.Ici r)) := by
      intro r hr
      obtain ⟨s, hs⟩ := hS_upper r hr
      refine ⟨g s, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hg_anti hs.1 ht.1 (hs.2.2.trans ht.2)
    have hAgree : ∀ r ∈ S, g' r = g r := by
      intro r hr
      apply le_antisymm
      · refine csSup_le ⟨g r, ⟨r, ⟨hr, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hg_anti hr ht.1 ht.2
      · exact le_csSup (hbdd r hr.1) ⟨r, ⟨hr, le_rfl⟩, rfl⟩
    refine ⟨g', fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hS_dense r hr
      have ht_mem : t ∈ S ∩ Set.Ici r := ⟨ht.1, ht.2.1.le⟩
      exact (hg_nn t ht.1).trans (le_csSup (hbdd r hr) ⟨t, ht_mem, rfl⟩)
    · obtain ⟨t, ht⟩ := hS_dense r₂ hr₂
      refine csSup_le ⟨g t, ⟨t, ⟨ht.1, ht.2.1.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact le_csSup (hbdd r₁ hr₁) ⟨s, ⟨hs.1, hr₁₂.trans hs.2⟩, rfl⟩
    · have hae_Ioo : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Ioo 0 1)), g r = g' r := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        have hnotN : ∀ᵐ r : ℝ ∂volume, r ∉ N := compl_mem_ae_iff.mpr hN_zero
        filter_upwards [hnotN] with r hr hrIoo
        exact (hAgree r ⟨hrIoo, hr⟩).symm
      exact hfg.trans (ae_ball_of_ae_Ioo_radial hae_Ioo)

/-- The closed convex domain `D ⊆ L^p(B)` of nonnegative, spherically symmetric, radially
decreasing functions `ρ ∈ L^p(B)` with `∫_B ρ dx = 1`. -/
def polytropeSpace (p : ℝ≥0∞) :
    Set (Lp ℝ p (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  {ρ | IsRadiallyDecreasingOnUnitBall ρ ∧
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 1}

theorem mem_polytropeSpace_iff {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    ρ ∈ polytropeSpace p ↔
      IsRadiallyDecreasingOnUnitBall ρ ∧
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 1 := Iff.rfl

/-- Constant normalized density `ρ₀(x) = 3 / (4π)` on `B = B₁(0)` belonging to `polytropeSpace p`
for every `p : ℝ≥0∞`. -/
theorem nonempty_polytropeSpace (p : ℝ≥0∞) :
    (polytropeSpace p).Nonempty := by
  have : Fact (volume (ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  let c : ℝ := 3 / (4 * Real.pi)
  have hmemLp : MemLp (fun _ : E3 ↦ c) p (volume.restrict (ball (0 : E3) 1)) :=
    memLp_const c
  refine ⟨hmemLp.toLp (fun _ ↦ c), ?_, ?_⟩
  · refine ⟨fun _ ↦ c, fun _ _ ↦ by positivity, fun _ _ _ _ _ ↦ le_rfl, ?_⟩
    exact hmemLp.coeFn_toLp
  · rw [integral_congr_ae hmemLp.coeFn_toLp, setIntegral_const, smul_eq_mul,
      volume_real_ball_fin_three zero_le_one]
    dsimp only [c]
    field_simp [Real.pi_ne_zero]

/-- `polytropeSpace p` is convex in `L^p(B)` for every `1 ≤ p`. -/
theorem convex_polytropeSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] : Convex ℝ (polytropeSpace p) := by
  have : Fact (volume (ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rcases hρ₁ with ⟨⟨g₁, hg₁_nn, hg₁_anti, hfg₁⟩, hmass₁⟩
  rcases hρ₂ with ⟨⟨g₂, hg₂_nn, hg₂_anti, hfg₂⟩, hmass₂⟩
  have hcoe : (↑(a • ρ₁ + b • ρ₂) : E3 → ℝ) =ᵐ[volume.restrict (ball (0 : E3) 1)]
      fun x ↦ a * (ρ₁ : E3 → ℝ) x + b * (ρ₂ : E3 → ℝ) x := by
    have h1 := Lp.coeFn_add (a • ρ₁) (b • ρ₂)
    have h2 := Lp.coeFn_smul a ρ₁
    have h3 := Lp.coeFn_smul b ρ₂
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, Pi.smul_apply, smul_eq_mul]
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hint1 : Integrable (ρ₁ : E3 → ℝ) (volume.restrict (ball (0 : E3) 1)) :=
    ((Lp.memLp ρ₁).mono_exponent hp_ge1).integrable le_rfl
  have hint2 : Integrable (ρ₂ : E3 → ℝ) (volume.restrict (ball (0 : E3) 1)) :=
    ((Lp.memLp ρ₂).mono_exponent hp_ge1).integrable le_rfl
  refine ⟨⟨fun r ↦ a * g₁ r + b * g₂ r, fun r hr ↦ add_nonneg (mul_nonneg ha (hg₁_nn r hr))
    (mul_nonneg hb (hg₂_nn r hr)), fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
    add_le_add (mul_le_mul_of_nonneg_left (hg₁_anti hr₁ hr₂ hr₁₂) ha)
      (mul_le_mul_of_nonneg_left (hg₂_anti hr₁ hr₂ hr₁₂) hb), ?_⟩, ?_⟩
  · filter_upwards [hcoe, hfg₁, hfg₂] with x hxc hx1 hx2
    rw [hxc, hx1, hx2]
  · rw [integral_congr_ae hcoe, integral_add (hint1.const_mul a) (hint2.const_mul b),
      integral_const_mul, integral_const_mul, hmass₁, hmass₂, mul_one, mul_one, hab]

/-- `polytropeSpace p` is closed in `L^p(B)` for `1 ≤ p`. -/
theorem isClosed_polytropeSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed (polytropeSpace p) := by
  have : Fact (volume (ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp_pos : (0 : ℝ≥0∞) < p := zero_lt_one.trans_le hp_ge1
  refine isSeqClosed_iff_isClosed.mp fun u ρ hu_mem hlim ↦ ?_
  have hmass_lim : Tendsto (fun n ↦ ∫ x in ball (0 : E3) 1, (u n : E3 → ℝ) x)
      atTop (𝓝 (∫ x in ball (0 : E3) 1, (ρ : E3 → ℝ) x)) := by
    have hcont_int : Continuous fun f : Lp ℝ p (volume.restrict (ball (0 : E3) 1)) ↦
        ∫ x in ball (0 : E3) 1, (f : E3 → ℝ) x := by
      refine continuous_iff_continuousAt.mpr fun f ↦ ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hvol_pos : 0 < (volume.real (ball (0 : E3) 1)) := by
        rw [volume_real_ball_fin_three zero_le_one]; positivity
      have hC_pos : 0 < (volume.real (ball (0 : E3) 1)) ^ (1 - 1 / p.toReal) :=
        Real.rpow_pos_of_pos hvol_pos _
      refine ⟨ε / (volume.real (ball (0 : E3) 1)) ^ (1 - 1 / p.toReal),
        div_pos hε hC_pos, fun g hdist ↦ ?_⟩
      have hint_g : Integrable (g : E3 → ℝ) (volume.restrict (ball (0 : E3) 1)) :=
        ((Lp.memLp g).mono_exponent hp_ge1).integrable le_rfl
      have hint_f : Integrable (f : E3 → ℝ) (volume.restrict (ball (0 : E3) 1)) :=
        ((Lp.memLp f).mono_exponent hp_ge1).integrable le_rfl
      rw [Real.dist_eq, ← integral_sub hint_g hint_f]
      change |∫ x in ball (0 : E3) 1, ((g : E3 → ℝ) - (f : E3 → ℝ)) x| < ε
      rw [← integral_congr_ae (Lp.coeFn_sub g f)]
      calc |∫ x in ball (0 : E3) 1, ((g - f : Lp ℝ p _) : E3 → ℝ) x|
          ≤ ∫ x in ball (0 : E3) 1, ‖((g - f : Lp ℝ p _) : E3 → ℝ) x‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ ≤ ‖g - f‖ * (volume.real (ball (0 : E3) 1)) ^ (1 - 1 / p.toReal) := by
            have h := MeasureTheory.Lp.integral_norm_le_mul_norm (g - f)
            simpa [Measure.real_def, Measure.restrict_apply_univ, ENNReal.toReal_rpow,
              mul_comm] using h
        _ < (ε / (volume.real (ball (0 : E3) 1)) ^ (1 - 1 / p.toReal)) *
              (volume.real (ball (0 : E3) 1)) ^ (1 - 1 / p.toReal) := by
            gcongr
            simpa [dist_eq_norm] using hdist
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    exact (hcont_int.tendsto ρ).comp hlim
  have hmass_ρ : ∫ x in ball (0 : E3) 1, (ρ : E3 → ℝ) x = 1 :=
    tendsto_nhds_unique hmass_lim (by simp [fun n ↦ (hu_mem n).2])
  have hmeas : TendstoInMeasure (volume.restrict (ball (0 : E3) 1))
      (fun n ↦ (u n : E3 → ℝ)) atTop (ρ : E3 → ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (hp_pos.ne') ?_
    have hsub_real : Tendsto (fun n ↦ (eLpNorm ((u n - ρ : Lp ℝ p _) : E3 → ℝ) p
        (volume.restrict (ball (0 : E3) 1))).toReal) atTop (𝓝 0) := by
      simpa [Lp.norm_def] using (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    have hsub_lim : Tendsto (fun n ↦ eLpNorm ((u n - ρ : Lp ℝ p _) : E3 → ℝ) p
        (volume.restrict (ball (0 : E3) 1))) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff fun n ↦ Lp.eLpNorm_ne_top (u n - ρ)).mp hsub_real
    refine hsub_lim.congr fun n ↦ eLpNorm_congr_ae ?_
    exact Lp.coeFn_sub (u n) ρ
  obtain ⟨ψ, _, hae_conv⟩ := hmeas.exists_seq_tendsto_ae'
  choose g hg_nn hg_anti hfg using fun n ↦ (hu_mem (ψ n)).1
  have hae_all_ball : ∀ᵐ x : E3 ∂(volume.restrict (ball (0 : E3) 1)),
      (∀ n, (u (ψ n) : E3 → ℝ) x = g n ‖x‖) ∧
      Tendsto (fun n ↦ (u (ψ n) : E3 → ℝ) x) atTop (𝓝 ((ρ : E3 → ℝ) x)) :=
    (ae_all_iff.mpr hfg).and hae_conv
  have hae_ball_ex : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂(volume.restrict (ball 0 1)),
      ∃ y : ℝ, Tendsto (fun n ↦ g n ‖x‖) atTop (𝓝 y) := by
    filter_upwards [hae_all_ball] with x ⟨h1, h2⟩
    exact ⟨(ρ : E3 → ℝ) x, h2.congr fun n ↦ h1 n⟩
  have hae_Ioo : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Ioo 0 1)),
      ∃ y : ℝ, Tendsto (fun n ↦ g n r) atTop (𝓝 y) :=
    ae_Ioo_of_ae_ball_radial hae_ball_ex
  have hnull_Ioo : volume {r : ℝ | ¬(r ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ y : ℝ, Tendsto (fun n ↦ g n r) atTop (𝓝 y))} = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae_Ioo
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null hnull_Ioo
  let gLim : ℝ → ℝ := fun r ↦ limUnder atTop (fun n ↦ g n r)
  refine ⟨(isRadiallyDecreasingOnUnitBall_iff_exists_null (ρ : E3 → ℝ)).mpr
    ⟨gLim, N, hN_zero, fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ ?_, ?_⟩, hmass_ρ⟩
  · have hconv : ∃ y, Tendsto (fun n ↦ g n r) atTop (𝓝 y) := by
      by_contra hnc; exact hr.2 (hN_sub fun himp ↦ hnc (himp hr.1))
    obtain ⟨y, hy⟩ := hconv
    rw [show gLim r = y from hy.limUnder_eq]
    exact ge_of_tendsto' hy fun n ↦ hg_nn n r hr.1
  · have hc1 : ∃ y₁, Tendsto (fun n ↦ g n r₁) atTop (𝓝 y₁) := by
      by_contra hnc; exact hr₁.2 (hN_sub fun himp ↦ hnc (himp hr₁.1))
    have hc2 : ∃ y₂, Tendsto (fun n ↦ g n r₂) atTop (𝓝 y₂) := by
      by_contra hnc; exact hr₂.2 (hN_sub fun himp ↦ hnc (himp hr₂.1))
    obtain ⟨y₁, hy₁⟩ := hc1
    obtain ⟨y₂, hy₂⟩ := hc2
    rw [show gLim r₁ = y₁ from hy₁.limUnder_eq, show gLim r₂ = y₂ from hy₂.limUnder_eq]
    exact le_of_tendsto_of_tendsto hy₂ hy₁ (Eventually.of_forall fun n ↦
      hg_anti n hr₁.1 hr₂.1 hr₁₂)
  · filter_upwards [hae_all_ball] with x ⟨h1, h2⟩
    have hlim_g : Tendsto (fun n ↦ g n ‖x‖) atTop (𝓝 ((ρ : E3 → ℝ) x)) :=
      h2.congr fun n ↦ h1 n
    exact (hlim_g.limUnder_eq).symm

/-- Exponent monotonicity for `polytropeSpace`: for `p₁ ≤ p₂`, a function in `polytropeSpace p₂`
defines an element in `polytropeSpace p₁` via `MemLp.mono_exponent`. -/
theorem polytropeSpace_mono {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂)
    (ρ : Lp ℝ p₂ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hρ : ρ ∈ polytropeSpace p₂) :
    ∃ ρ₁ ∈ polytropeSpace p₁,
      (ρ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (ball 0 1)]
        (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let ρ₁ := ((Lp.memLp ρ).mono_exponent hp).toLp ρ
  have hcoe : (ρ₁ : E3 → ℝ) =ᵐ[volume.restrict (ball 0 1)] (ρ : E3 → ℝ) :=
    ((Lp.memLp ρ).mono_exponent hp).coeFn_toLp
  rcases hρ with ⟨⟨g, hg_nn, hg_anti, hfg⟩, hmass⟩
  refine ⟨ρ₁, ⟨⟨g, hg_nn, hg_anti, hcoe.trans hfg⟩, ?_⟩, hcoe⟩
  rw [integral_congr_ae hcoe, hmass]

end PolytropeSpace

end Papers.arxiv_2412_01544
