/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Tominec, Josefin Ahlkrona, Malte
   Braack, "Well-posedness of the Stokes problem under modified pressure Dirichlet boundary
   conditions", arXiv:2407.15971, https://arxiv.org/abs/2407.15971, DOI:
   https://doi.org/10.1007/s10543-025-01068-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStokes
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2407_15971.AverageOperators
public import Papers.arxiv_2407_15971.BandConstant
public import Papers.arxiv_2407_15971.ExtendedNecas
public import Papers.arxiv_2407_15971.MixedSaddlePoint
public import Papers.arxiv_2407_15971.OperatorRange
public import Papers.arxiv_2407_15971.PressureSpaces
public import Papers.arxiv_2407_15971.StokesDivergence

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Main Stokes Well-Posedness, Joint Unit-Disk Witness, and Limiting Degeneration

Formalization of the main well-posedness and a priori stability theorem (Section 3.3, Theorem 3.6,
`\label{theorem:stokes_wellposedness_final}`), a joint unit-disk non-vacuity and nontrivial
Stokes solution witness, and the limiting degeneration and blowup of $C_\Delta^{-1}$ as
$|\Delta| \to 0$ (Section 4.1 and Section 5, `\label{sec:guidelines}`) from
Tominec--Ahlkrona--Braack (`arXiv:2407.15971`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.15971».stokes_well_posedness_of_bounds`,
  `Papers.«arxiv-2407.15971».stokes_well_posedness`,
  `Papers.«arxiv-2407.15971».stokes_well_posedness_band`,
  `Papers.«arxiv-2407.15971».stokes_well_posedness_cDeltaInf`: well-posedness and a priori
  velocity and pressure stability estimates for the Stokes problem on
  `SobolevH10Vec Ω × l2VanishingOnSubmodule Ω Δ`.
* `Papers.«arxiv-2407.15971».stokes_well_posedness_nonvacuous_unitDisk`: joint verification of
  all domain and band hypotheses on the unit disk `B(0, 1) ⊆ ℝ²` with outer annulus
  `B(0, 1) \ closedBall 0 (1 / 2)` together with an explicit nontrivial divergence-free Stokes
  solution `(f, u, p)`.
* `Papers.«arxiv-2407.15971».not_stokes_well_posedness_empty_band`,
  `Papers.«arxiv-2407.15971».cDeltaInf_inv_unitDisk_annulus_tendsto`,
  `Papers.«arxiv-2407.15971».cDeltaInf_inv_unitDisk_interiorBall_tendsto`: uniqueness breakdown
  at `Δ = ∅` and divergence `C_Δ⁻¹ → +∞` as an outer annulus or interior disk shrinks to
  measure zero.

## Source correspondence

* Section 3.3 (`\label{section:Stokes_wellposedness_pressure_L_2_00}`, Theorem 3.6,
  `\label{theorem:stokes_wellposedness_final}`): `stokes_well_posedness_of_bounds`,
  `stokes_well_posedness`, `stokes_well_posedness_band`, `stokes_well_posedness_cDeltaInf`.
* Section 4.1 (`\label{fig:experiments:constant:constants}`) and Section 5
  (`\label{sec:guidelines}`): `not_stokes_well_posedness_empty_band`,
  `cDeltaInf_inv_unitDisk_annulus_tendsto`, `cDeltaInf_inv_unitDisk_interiorBall_tendsto`.

## Formalization notes

* In Theorem 3.6 (`\label{theorem:stokes_wellposedness_final}`), the hypotheses assume that `Ω`
  and `Δ` are bounded Lipschitz domains with `Δ ⊂ Ω`, `∂Ω ⊂ closure Δ`, and `|Δ| > 0`, and the
  proof invokes Theorem 3.5 (`\label{theorem:finalresult_necas_extended}`) directly; Theorem 3.5
  itself omits connectedness of `Ω` (witnessed in `ExtendedNecas.not_extended_necas_disconnected`
  on `Ω = B₁ ∪ B₂` with `Δ = B₁`, though `∂Ω ⊂ closure Δ` rules out `Δ = B₁` on `B₁ ∪ B₂`). The
  proof text also prints `γ` in place of `γ⁻¹`, `‖f‖_{L²}` in place of `‖f‖_{H⁻¹}`, and `C_p` in
  place of `C_p⁻¹`; `stokes_well_posedness` makes `IsConnected Ω` explicit while relaxing the
  redundant Lipschitz-boundary and `∂Ω ⊂ closure Δ` assumptions on `Δ` to measurability, `Δ ⊆ Ω`,
  and `0 < |Δ|`, and `stokes_well_posedness_band` specializes to the paper's band hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open TauCeti.PDE MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Main Well-Posedness and A Priori Stability Estimates -/

section WellPosedness

private lemma stokes_pressure_const_le {C_p C₁ C_Δ a_norm : ℝ} (hCp : 0 < C_p)
    (hC₁ : 0 < C₁) (hCΔ : 0 < C_Δ) (ha : a_norm ≤ 1) :
    (C_Δ * C₁⁻¹)⁻¹ * (1 + a_norm / C_p) ≤ 2 * C_Δ⁻¹ * C₁ * max 1 C_p⁻¹ := by
  have h1 : 1 + a_norm / C_p ≤ 1 + C_p⁻¹ := by
    rw [div_eq_mul_inv]
    exact add_le_add_right (mul_le_of_le_one_left (inv_nonneg.mpr hCp.le) ha) 1
  have h2 : 1 + C_p⁻¹ ≤ 2 * max 1 C_p⁻¹ := by
    linarith [le_max_left (1 : ℝ) C_p⁻¹, le_max_right (1 : ℝ) C_p⁻¹]
  have hinv : (C_Δ * C₁⁻¹)⁻¹ = C_Δ⁻¹ * C₁ := by
    rw [mul_inv, inv_inv]
  have hnonneg : 0 ≤ C_Δ⁻¹ * C₁ := mul_nonneg (inv_nonneg.mpr hCΔ.le) hC₁.le
  calc (C_Δ * C₁⁻¹)⁻¹ * (1 + a_norm / C_p)
      = (C_Δ⁻¹ * C₁) * (1 + a_norm / C_p) := by rw [hinv]
    _ ≤ (C_Δ⁻¹ * C₁) * (2 * max 1 C_p⁻¹) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hnonneg
    _ = 2 * C_Δ⁻¹ * C₁ * max 1 C_p⁻¹ := by ring

/-- Abstract well-posedness and a priori stability for the weak Stokes problem from explicit
coercivity constant `C_p > 0` and extended Nečas constant `C_Δ⁻¹ * C₁` on `L²_Δ(Ω)`. -/
theorem stokes_well_posedness_of_bounds {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Δ : Set (EuclideanSpace ℝ (Fin d)))
    {C_p C₁ C_Δ : ℝ} (hCp : 0 < C_p)
    (ha_coer : ∀ u : SobolevH10Vec Ω, C_p * ‖u‖ ^ 2 ≤ stokesFormA Ω u u)
    (hC₁ : 0 < C₁) (hCΔ : 0 < C_Δ)
    (hnecas : ∀ p : l2VanishingOnSubmodule Ω Δ,
      ‖p‖ ≤ C_Δ⁻¹ * C₁ * ‖distributionalGradL Ω p.1‖)
    (f : StrongDual ℝ (SobolevH10Vec Ω)) :
    (∃! up : SobolevH10Vec Ω × l2VanishingOnSubmodule Ω Δ,
      IsStokesSolution Ω Δ f up.1 up.2) ∧
      ∀ u p, IsStokesSolution Ω Δ f u p →
        ‖p‖ ≤ 2 * C_Δ⁻¹ * C₁ * max 1 C_p⁻¹ * ‖f‖ ∧ ‖u‖ ≤ C_p⁻¹ * ‖f‖ := by
  have hγ : 0 < C_Δ * C₁⁻¹ := mul_pos hCΔ (inv_pos.mpr hC₁)
  have hinfsup : ∀ q : l2VanishingOnSubmodule Ω Δ,
      (C_Δ * C₁⁻¹) * ‖q‖ ≤ ⨆ v : SobolevH10Vec Ω, stokesFormB Ω Δ v q / ‖v‖ :=
    stokesFormB_infsup_of_extendedNecas Ω Δ hC₁ hCΔ hnecas
  obtain ⟨hex, hbounds⟩ := babuska_brezzi_clm (stokesFormA Ω) (stokesFormB Ω Δ)
    hCp ha_coer hγ hinfsup f
  refine ⟨?_, fun u p hsol ↦ ?_⟩
  · simpa only [isStokesSolution_def] using hex
  · obtain ⟨hu, hp⟩ := hbounds u p ((isStokesSolution_def Ω Δ f u p).mp hsol)
    have hp' : ‖p‖ ≤ 2 * C_Δ⁻¹ * C₁ * max 1 C_p⁻¹ * ‖f‖ :=
      hp.trans (mul_le_mul_of_nonneg_right
        (stokes_pressure_const_le hCp hC₁ hCΔ (stokesFormA_norm_le Ω)) (norm_nonneg f))
    exact ⟨hp', hu⟩

/-- **Stokes well-posedness on connected bounded Lipschitz domains**: there exist domain-only
constants `C₁, C_p > 0` depending only on `Ω` such that for every measurable `Δ ⊆ Ω` with
`0 < volume Δ`, taking `C_Δ = √(|Δ| / |Ω|) > 0`, the weak Stokes problem on
`H¹₀(Ω)^d × L²_Δ(Ω)` has a unique solution satisfying the a priori pressure and velocity
bounds. -/
theorem stokes_well_posedness {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {Δ : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet Δ → Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) → 0 < volume Δ →
          ∃ C_Δ : ℝ, 0 < C_Δ ∧
            C_Δ = Real.sqrt (volume.real Δ /
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
            ∀ f : StrongDual ℝ (SobolevH10Vec Ω),
              (∃! up : SobolevH10Vec Ω × l2VanishingOnSubmodule Ω Δ,
                IsStokesSolution Ω Δ f up.1 up.2) ∧
              ∀ u p, IsStokesSolution Ω Δ f u p →
                ‖p‖ ≤ 2 * C_Δ⁻¹ * C₁ * max 1 C_p⁻¹ * ‖f‖ ∧ ‖u‖ ≤ C_p⁻¹ * ‖f‖ := by
  obtain ⟨C₁, hC₁, hnecas⟩ := extended_necas hd hΩ hconn
  obtain ⟨C_p, hCp, ha_coer⟩ := exists_stokesFormA_coercive (isBoundedLipschitzDomain_iff.mp hΩ).1
  refine ⟨C₁, hC₁, C_p, hCp, fun {Δ} hΔ hΔ_sub hΔ_pos ↦ ?_⟩
  obtain ⟨C_Δ, hCΔ_pos, hCΔ_eq, hbound⟩ := hnecas hΔ hΔ_sub hΔ_pos
  exact ⟨C_Δ, hCΔ_pos, hCΔ_eq,
    fun f ↦ stokes_well_posedness_of_bounds Ω Δ hCp ha_coer hC₁ hCΔ_pos hbound f⟩

/-- Paper-hypothesis corollary of Stokes well-posedness for a connected bounded Lipschitz
domain `Ω` and a bounded Lipschitz band `Δ ⊆ Ω` covering `frontier Ω ⊆ closure Δ` with
positive measure `0 < volume Δ`. -/
theorem stokes_well_posedness_band {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {Δ : Set (EuclideanSpace ℝ (Fin d))},
        IsBoundedLipschitzDomain Δ → Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
          frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure Δ → 0 < volume Δ →
          ∃ C_Δ : ℝ, 0 < C_Δ ∧
            C_Δ = Real.sqrt (volume.real Δ /
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
            ∀ f : StrongDual ℝ (SobolevH10Vec Ω),
              (∃! up : SobolevH10Vec Ω × l2VanishingOnSubmodule Ω Δ,
                IsStokesSolution Ω Δ f up.1 up.2) ∧
              ∀ u p, IsStokesSolution Ω Δ f u p →
                ‖p‖ ≤ 2 * C_Δ⁻¹ * C₁ * max 1 C_p⁻¹ * ‖f‖ ∧ ‖u‖ ≤ C_p⁻¹ * ‖f‖ := by
  obtain ⟨C₁, hC₁, C_p, hCp, hwp⟩ := stokes_well_posedness hΩ.dim_pos hΩ hconn
  refine ⟨C₁, hC₁, C_p, hCp, fun {Δ} hΔ hΔ_sub _ hΔ_pos ↦ ?_⟩
  obtain ⟨_, _, _, hL⟩ := isBoundedLipschitzDomain_iff.mp hΔ
  have hΔ_open : IsOpen Δ := (hasLipschitzBoundary_iff.mp hL).2.2.2.1
  exact hwp hΔ_open.measurableSet hΔ_sub hΔ_pos

/-- Stokes well-posedness stated directly in terms of the optimal band constant
`cDeltaInf Ω hfin Δ` when both `0 < volume Δ` and `0 < volume (Ω \ Δ)`. -/
theorem stokes_well_posedness_cDeltaInf {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {Δ : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet Δ → Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) → 0 < volume Δ →
          0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ) →
          0 < cDeltaInf Ω hfin Δ ∧
            ∀ f : StrongDual ℝ (SobolevH10Vec Ω),
              (∃! up : SobolevH10Vec Ω × l2VanishingOnSubmodule Ω Δ,
                IsStokesSolution Ω Δ f up.1 up.2) ∧
              ∀ u p, IsStokesSolution Ω Δ f u p →
                ‖p‖ ≤ 2 * (cDeltaInf Ω hfin Δ)⁻¹ * C₁ * max 1 C_p⁻¹ * ‖f‖ ∧
                  ‖u‖ ≤ C_p⁻¹ * ‖f‖ := by
  intro hfin
  obtain ⟨C₁, hC₁, hnecas⟩ := extended_necas_cDeltaInf hd hΩ hconn
  obtain ⟨C_p, hCp, ha_coer⟩ := exists_stokesFormA_coercive (isBoundedLipschitzDomain_iff.mp hΩ).1
  refine ⟨C₁, hC₁, C_p, hCp, fun {Δ} hΔ hΔ_sub hΔ_pos hdiff ↦ ?_⟩
  obtain ⟨hc_pos, hbound⟩ := hnecas hΔ hΔ_sub hΔ_pos hdiff
  exact ⟨hc_pos, fun f ↦ stokes_well_posedness_of_bounds Ω Δ hCp ha_coer hC₁ hc_pos hbound f⟩

end WellPosedness

/-! ### 2. Joint Non-Vacuity Witness on the Unit Disk -/

section UnitDiskWitness

/-- Joint non-vacuity of the Stokes well-posedness hypotheses on the planar unit disk
`Ω = B(0, 1) ⊆ ℝ²` and outer annulus `Δ = B(0, 1) \ closedBall 0 (1 / 2)`: all hypotheses of
both `stokes_well_posedness_band` and `stokes_well_posedness_cDeltaInf` hold simultaneously,
and there exists an explicit nontrivial divergence-free Stokes solution `(f, u, p)` with
`f ≠ 0`, `u ≠ 0`, `p ≠ 0`, and `sobolevDivH10L u = 0`. -/
theorem stokes_well_posedness_nonvacuous_unitDisk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball 0 1 \ Metric.closedBall 0 (1 / 2)
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsBoundedLipschitzDomain Δ ∧
      MeasurableSet Δ ∧
      Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closure Δ ∧
      0 < volume Δ ∧
      0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Δ) ∧
      ∃ (f : StrongDual ℝ (SobolevH10Vec Ω)) (u : SobolevH10Vec Ω)
        (p : l2VanishingOnSubmodule Ω Δ),
        f ≠ 0 ∧ u ≠ 0 ∧ p ≠ 0 ∧ sobolevDivH10L u = 0 ∧ IsStokesSolution Ω Δ f u p := by
  intro Ω Δ
  have hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (Euc 2)) :=
    isBoundedLipschitzDomain_ball_fin_two
  have hconn : IsConnected (Ω : Set (Euc 2)) :=
    (convex_ball (0 : Euc 2) 1).isConnected (Metric.nonempty_ball.mpr one_pos)
  have hΔ_lip : IsBoundedLipschitzDomain Δ :=
    isBoundedLipschitzDomain_annulus (le_refl 2) (by norm_num) (by norm_num)
  have hΔ_open : IsOpen Δ := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hΔ_meas : MeasurableSet Δ := hΔ_open.measurableSet
  have hΔ_sub : Δ ⊆ (Ω : Set (Euc 2)) := Set.sdiff_subset
  have hfront : frontier (Ω : Set (Euc 2)) ⊆ closure Δ := by
    intro x hx
    rw [Opens.coe_mk, frontier_ball (0 : Euc 2) one_ne_zero, Metric.mem_sphere,
      dist_zero_right] at hx
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 4 : ℝ) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
    have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hnorm : ‖(1 - δ) • x‖ = 1 - δ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hx, mul_one]
    refine ⟨(1 - δ) • x, ⟨by simp [dist_zero_right, hnorm]; linarith,
      by simp [dist_zero_right, hnorm]; linarith⟩, ?_⟩
    rw [dist_eq_norm, show x - (1 - δ) • x = δ • x by module, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, hx, mul_one]
    exact hδε
  have hΔ_ne : Δ.Nonempty := ⟨EuclideanSpace.single 0 (3 / 4 : ℝ), by
    rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
      PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    constructor <;> norm_num⟩
  have hΔ_pos : 0 < volume Δ := hΔ_open.measure_pos volume hΔ_ne
  have hdiff_sub : Metric.ball (0 : Euc 2) (1 / 2) ⊆ (Ω : Set (Euc 2)) \ Δ := fun x hx ↦
    ⟨Metric.ball_subset_ball (by norm_num) hx,
      fun h ↦ h.2 (Metric.ball_subset_closedBall hx)⟩
  have hdiff_pos : 0 < volume ((Ω : Set (Euc 2)) \ Δ) :=
    (measure_ball_pos volume (0 : Euc 2) (by norm_num)).trans_le (measure_mono hdiff_sub)
  refine ⟨hΩ_lip, hconn, hΔ_lip, hΔ_meas, hΔ_sub, hfront, hΔ_pos, hdiff_pos, ?_⟩
  have hu := exists_ne_zero_mem_solenoidalH10Submodule (Ω := Ω) (le_refl 2)
    (Metric.nonempty_ball.mpr one_pos)
  obtain ⟨u, hu_ne, hu_sol⟩ := hu
  rw [mem_solenoidalH10Submodule_iff] at hu_sol
  have instFin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc 2))) :=
    ⟨by simpa [Ω] using (measure_ball_lt_top : volume (Metric.ball (0 : Euc 2) 1) < ⊤)⟩
  let p : l2VanishingOnSubmodule Ω Δ :=
    projVanishingOnL Ω Δ hΔ_meas (Lp.const 2 (volume.restrict (Ω : Set (Euc 2))) (1 : ℝ))
  have hp_ne : p ≠ 0 :=
    (subAvgOpL_const_attains_cDeltaInf Ω measure_ball_lt_top hΔ_meas hΔ_sub hdiff_pos
      one_ne_zero).1
  let f : StrongDual ℝ (SobolevH10Vec Ω) := stokesFormA Ω u + (stokesFormB Ω Δ).flip p
  have hcoer_ex := exists_stokesFormA_coercive (isBoundedLipschitzDomain_iff.mp hΩ_lip).1
  obtain ⟨C_A, hCA, hcoer⟩ := hcoer_ex
  have hbu : stokesFormB Ω Δ u p = 0 := by
    rw [stokesFormB_apply, hu_sol, inner_zero_left, neg_zero]
  have hfu_eq : f u = stokesFormA Ω u u := by
    simp only [f, add_apply, ContinuousLinearMap.flip_apply, hbu, add_zero]
  have hfu_pos : 0 < f u := by
    rw [hfu_eq]
    have hnorm_pos : 0 < C_A * ‖u‖ ^ 2 :=
      mul_pos hCA (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
    exact hnorm_pos.trans_le (hcoer u)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    rw [h0, zero_apply] at hfu_pos
    exact lt_irrefl 0 hfu_pos
  have hsol : IsStokesSolution Ω Δ f u p := by
    rw [isStokesSolution_iff_forms]
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · simp only [f, add_apply, ContinuousLinearMap.flip_apply]
    · rw [stokesFormB_apply, hu_sol, inner_zero_left, neg_zero]
  exact ⟨f, u, p, hf_ne, hu_ne, hp_ne, hu_sol, hsol⟩

end UnitDiskWitness

/-! ### 3. Limiting Degeneration as `|Δ| → 0` -/

section LimitingDegeneration

/-- When `Δ = ∅` on the planar unit disk `Ω = B(0, 1) ⊆ ℝ²`, uniqueness of weak Stokes solutions
fails: both `(0, 0)` and `(0, 1)` solve `IsStokesSolution Ω ∅ 0`. -/
theorem not_stokes_well_posedness_empty_band :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∃ up₁ up₂ : SobolevH10Vec Ω × l2VanishingOnSubmodule Ω ∅,
        up₁ ≠ up₂ ∧
        IsStokesSolution Ω ∅ 0 up₁.1 up₁.2 ∧
        IsStokesSolution Ω ∅ 0 up₂.1 up₂.2) ∧
      ¬ ∃! up : SobolevH10Vec Ω × l2VanishingOnSubmodule Ω ∅,
        IsStokesSolution Ω ∅ 0 up.1 up.2 := by
  intro Ω
  have hnecas := not_extended_necas_empty_band
  dsimp only at hnecas
  obtain ⟨hΩ_lip, hconn, q, hq_ne, hq_grad, _⟩ := hnecas
  have hsol0 : IsStokesSolution Ω ∅ 0 (0 : SobolevH10Vec Ω) (0 : l2VanishingOnSubmodule Ω ∅) := by
    rw [isStokesSolution_iff_forms]
    refine ⟨fun v ↦ by simp, fun r ↦ by simp⟩
  have hsolq : IsStokesSolution Ω ∅ 0 (0 : SobolevH10Vec Ω) q := by
    rw [isStokesSolution_iff_forms]
    refine ⟨fun v ↦ ?_, fun r ↦ by simp⟩
    have hbq : stokesFormB Ω ∅ v q = 0 := by
      rw [← ContinuousLinearMap.flip_apply, ← distributionalGradL_eq_stokesFormB_flip, hq_grad,
        zero_apply]
    simp [hbq]
  have hne : ((0, (0 : l2VanishingOnSubmodule Ω ∅)) :
      SobolevH10Vec Ω × l2VanishingOnSubmodule Ω ∅) ≠ (0, q) := by
    intro heq
    exact hq_ne (congrArg Prod.snd heq).symm
  refine ⟨hΩ_lip, hconn, ⟨(0, 0), (0, q), hne, hsol0, hsolq⟩, ?_⟩
  rintro ⟨up, _, huniq⟩
  exact hne ((huniq (0, 0) hsol0).trans (huniq (0, q) hsolq).symm)

/-- Blowup of `(C_Δ)⁻¹` for a boundary ring around `∂B(0, 1)` on the planar unit disk: as
`r → 1⁻`, `(cDeltaInf Ω measure_ball_lt_top (ball 0 1 \ closedBall 0 r))⁻¹ → +∞`. -/
theorem cDeltaInf_inv_unitDisk_annulus_tendsto :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    Filter.Tendsto
      (fun r : ℝ ↦ (cDeltaInf Ω measure_ball_lt_top
        (Metric.ball 0 1 \ Metric.closedBall 0 r))⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  intro Ω
  have hev : (fun r : ℝ ↦ (cDeltaInf Ω measure_ball_lt_top
      (Metric.ball 0 1 \ Metric.closedBall 0 r))⁻¹) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun r : ℝ ↦ (Real.sqrt (1 - r ^ 2))⁻¹ := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    refine Filter.eventually_of_mem hIoo fun r hr ↦ ?_
    dsimp only [Ω]
    rw [cDeltaInf_unitDisk_annulus hr]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hsub : Filter.Tendsto (fun r : ℝ ↦ 1 - r ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun r : ℝ ↦ 1 - r ^ 2) := continuous_const.sub (continuous_id.pow 2)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
        Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
      refine Filter.eventually_of_mem hIoo fun r hr ↦ ?_
      rw [Set.mem_Ioi, sub_pos]
      nlinarith [hr.1, hr.2]
  have hsqrt : Filter.Tendsto Real.sqrt (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ Real.sqrt_pos.mpr hy
  exact tendsto_inv_nhdsGT_zero.comp (hsqrt.comp hsub)

private lemma cDeltaInf_unitDisk_interiorBall {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    cDeltaInf Ω measure_ball_lt_top (Metric.ball 0 r) = r := by
  intro Ω
  have hΔ : MeasurableSet (Metric.ball (0 : Euc 2) r) := measurableSet_ball
  have hΔ_sub : Metric.ball (0 : Euc 2) r ⊆ (Ω : Set (Euc 2)) :=
    Metric.ball_subset_ball hr.2.le
  have hdiff_pos : 0 < volume ((Ω : Set (Euc 2)) \ Metric.ball 0 r) := by
    let z : Euc 2 := EuclideanSpace.single 0 ((1 + r) / 2)
    have hz_norm : ‖z‖ = (1 + r) / 2 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith [hr.1])]
    have hsub : Metric.ball z ((1 - r) / 4) ⊆ (Ω : Set (Euc 2)) \ Metric.ball 0 r := by
      intro y hy
      have hdyz : dist y z < (1 - r) / 4 := Metric.mem_ball.mp hy
      have htri1 : ‖y‖ ≤ dist y z + ‖z‖ := by
        simpa [dist_zero_right] using dist_triangle y z 0
      have htri2 : ‖z‖ ≤ dist y z + ‖y‖ := by
        simpa [dist_zero_right, dist_comm y z] using dist_triangle z y 0
      exact ⟨by simp [Ω, Metric.mem_ball, dist_zero_right]; linarith [hr.2],
        fun hyr ↦ by rw [Metric.mem_ball, dist_zero_right] at hyr; linarith [hr.2]⟩
    exact (measure_ball_pos volume z (by linarith [hr.2])).trans_le (measure_mono hsub)
  rw [cDeltaInf_eq_sqrt_div Ω measure_ball_lt_top hΔ hΔ_sub hdiff_pos]
  have : Nontrivial (Euc 2) := ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun z : Euc 2 ↦ z 0) h
    simp at h0⟩⟩
  have hfinrank : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
  have hball_meas :
      volume (Metric.ball (0 : Euc 2) r) =
        ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : Euc 2) 1) := by
    rw [Measure.addHaar_ball volume (0 : Euc 2) hr.1.le, hfinrank]
  have hball_pos : 0 < volume.real (Metric.ball (0 : Euc 2) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Euc 2) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hball_real :
      volume.real (Metric.ball (0 : Euc 2) r) =
        r ^ 2 * volume.real (Metric.ball (0 : Euc 2) 1) := by
    rw [Measure.real_def, hball_meas, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
      Measure.real_def]
  have hΩ_real : volume.real (Ω : Set (Euc 2)) = volume.real (Metric.ball (0 : Euc 2) 1) := rfl
  rw [hball_real, hΩ_real, mul_div_cancel_right₀ _ hball_pos.ne', Real.sqrt_sq hr.1.le]

/-- Blowup of `(C_Δ)⁻¹` for a shrinking interior disk on the planar unit disk: as `r → 0⁺`,
`(cDeltaInf Ω measure_ball_lt_top (ball 0 r))⁻¹ → +∞`. -/
theorem cDeltaInf_inv_unitDisk_interiorBall_tendsto :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    Filter.Tendsto
      (fun r : ℝ ↦ (cDeltaInf Ω measure_ball_lt_top (Metric.ball 0 r))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  intro Ω
  have hev : (fun r : ℝ ↦ (cDeltaInf Ω measure_ball_lt_top (Metric.ball 0 r))⁻¹) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] fun r : ℝ ↦ r⁻¹ := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    refine Filter.eventually_of_mem hIoo fun r hr ↦ ?_
    dsimp only [Ω]
    rw [cDeltaInf_unitDisk_interiorBall hr]
  exact Filter.Tendsto.congr' hev.symm tendsto_inv_nhdsGT_zero

end LimitingDegeneration

end Papers.arxiv_2407_15971

end
