module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v2, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.EqualityRigidity

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Main Theorem: Dirichlet Energy Minimization for Degree-$j$ Annular Mappings

This module assembles the complete main theorem (`\label{theoj}`, Theorem 1.1) of David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v2`, Section 1.4):

1. **Radial harmonic existence criterion**: for $0 < j$, $1 < r$, and $1 < R$, there exists a
   $j$-degree radial harmonic mapping from $\mathbb{A}(1, r)$ onto $\mathbb{A}(1, R)$ if and
   only if the degree-$j$ Nitsche bound $R \ge \frac{1}{2}(r^j + r^{-j})$ (`generalNitscheBound`)
   holds, in which case the radial harmonic map is $g^\circ$ (`stationaryHarmonicMap j r R`).
2. **Minimization and rotational uniqueness under the degree-$j$ Nitsche bound**: when
   `generalNitscheBound j r R` holds,
   $g^\circ \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ minimizes the Dirichlet energy
   $\mathcal{E}[h] = \int_{\mathbb{A}(1, r)} |Dh|^2\,dx\,dy$, and every Sobolev minimizer
   $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ agrees almost everywhere on
   $\mathbb{A}(1, r)$ with $e^{i\theta} g^\circ(z)$ for some $\theta \in \mathbb{R}$ (with no
   classical continuity or $C^1$ assumption on $h$).
3. **Minimization, harmonic/squeezing structure, and rotational uniqueness below the degree-$j$
   Nitsche bound**: when `¬ generalNitscheBound j r R`, the rescaled squeezing-harmonic mapping
   $z \mapsto g^\diamond(r_\circ z / r)$ (`unitSqueezingHarmonicMap j r R`) belongs to
   $\mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$, is harmonic on the outer sub-annulus
   $\mathbb{A}(r / r_\circ, r)$, squeezes the inner sub-annulus $\mathbb{A}(1, r / r_\circ)$ onto
   the unit circle, minimizes the Dirichlet energy over all
   $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$, and every Sobolev minimizer in
   $\mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ agrees almost everywhere on
   $\mathbb{A}(1, r)$ with $e^{i\theta} g^\diamond(r_\circ z / r)$ for some $\theta \in \mathbb{R}$
   (with no classical continuity or $C^1$ assumption on $h$).

## Main declarations

* `Papers.arxiv_2405_08902.harmonicOnNhd_unitSqueezingHarmonicMap_outer`: harmonicity of
  `unitSqueezingHarmonicMap j r R` on the outer sub-annulus $\mathbb{A}(r / r_\circ, r)$.
* `Papers.arxiv_2405_08902.norm_unitSqueezingHarmonicMap_inner`: unit-circle squeezing of
  `unitSqueezingHarmonicMap j r R` on the inner sub-annulus $\mathbb{A}(1, r / r_\circ)$.
* `Papers.arxiv_2405_08902.dirichletEnergy_minimization_degreeJ_annuli`: unified statement of
  Theorem 1.1.

## Source correspondence

Corresponds to `arXiv:2405.08902v2` (`DegreeJEnergy.tex`), Section 1.4 (`\label{theoj}`,
Theorem 1.1).

## Formalization Notes

None.
-/

noncomputable section

open InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2405_08902

open Complex

section MainTheorem

/-- On the outer sub-annulus $\mathbb{A}(r / r_\circ, r)$, `unitSqueezingHarmonicMap j r R` is
harmonic (`0 < j`, `1 < r`, `1 < R`, `¬ generalNitscheBound j r R`). -/
public theorem harmonicOnNhd_unitSqueezingHarmonicMap_outer {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) :
    HarmonicOnNhd (unitSqueezingHarmonicMap j r R)
      (openAnnulus (r / criticalNitscheRadius j R) r) := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hρ_pos : 0 < ρ := div_pos hr₀_pos hr_pos
  have hr₀_lt_r : r₀ < r :=
    not_le.mp (mt (generalNitscheBound_iff_le_criticalNitscheRadius hj hr hR).mpr hnb)
  have h1r : 1 - r₀ ^ (2 * j) ≠ 0 := by
    have : 1 < r₀ ^ (2 * j) := one_lt_pow₀ hr₀ (by omega); linarith
  let c_anti : ℂ := ((r₀ ^ j * R - r₀ ^ (2 * j)) / (1 - r₀ ^ (2 * j)) : ℝ) *
    ((ρ : ℂ) ^ (-(j : ℤ)))
  let c_hol : ℂ := ((1 - r₀ ^ j * R) / (1 - r₀ ^ (2 * j)) : ℝ) * ((ρ : ℂ) ^ j)
  have hharm_model : HarmonicOnNhd
      (fun z : ℂ ↦ c_anti * (conj z) ^ (-(j : ℤ)) + c_hol * z ^ j)
      (openAnnulus (r / r₀) r) := by
    intro z hz
    have hz' : z ≠ 0 := ne_zero_of_mem_openAnnulus (div_pos hr_pos hr₀_pos).le hz
    have h1 : HarmonicAt (fun w : ℂ ↦ c_anti * (conj w) ^ (-(j : ℤ))) z := by
      have ha : HarmonicAt (fun w : ℂ ↦ conj ((conj w) ^ (-(j : ℤ)))) z := by
        have hfn : (fun w : ℂ ↦ conj ((conj w) ^ (-(j : ℤ)))) = fun w : ℂ ↦ w ^ (-(j : ℤ)) := by
          ext w; rw [← map_zpow₀, conj_conj]
        rw [hfn]
        refine ContDiffAt.harmonicAt ?_
        simp only [zpow_neg, zpow_natCast]
        fun_prop (disch := exact pow_ne_zero j hz')
      have hharm_conj : HarmonicAt (fun w : ℂ ↦ (conj w) ^ (-(j : ℤ))) z :=
        (harmonicAt_comp_CLE_iff conjCLE).1 ha
      exact hharm_conj.comp_CLM
        ((ContinuousLinearMap.mul ℂ ℂ c_anti).restrictScalars ℝ)
    have h2 : HarmonicAt (fun w : ℂ ↦ c_hol * w ^ j) z :=
      ContDiffAt.harmonicAt (by fun_prop)
    exact h1.add h2
  intro z hz
  have hev : unitSqueezingHarmonicMap j r R =ᶠ[𝓝 z]
      fun w : ℂ ↦ c_anti * (conj w) ^ (-(j : ℤ)) + c_hol * w ^ j := by
    filter_upwards [(isOpen_openAnnulus (r / r₀) r).mem_nhds hz] with w hw
    rcases mem_openAnnulus.mp hw with ⟨hw1, hw2⟩
    have hρw_gt1 : 1 < ‖((ρ : ℝ) : ℂ) * w‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc 1 = ρ * (r / r₀) := by dsimp [ρ]; field_simp [hr₀_pos.ne', hr_pos.ne']
        _ < ρ * ‖w‖ := mul_lt_mul_of_pos_left hw1 hρ_pos
    rw [unitSqueezingHarmonicMap_def, squeezingHarmonicMap_def]
    dsimp only
    rw [ite_eq_left hρw_gt1.le, stationaryHarmonicMap_apply]
    dsimp only [c_anti, c_hol]
    rw [map_mul, conj_ofReal, mul_zpow, mul_pow]
    ring
  exact (harmonicAt_congr_nhds hev).2 (hharm_model z hz)

/-- On the inner sub-annulus $\mathbb{A}(1, r / r_\circ)$, `unitSqueezingHarmonicMap j r R`
squeezes points onto the unit circle (`0 < j`, `1 < r`, `1 < R`). -/
public theorem norm_unitSqueezingHarmonicMap_inner {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) {z : ℂ}
    (hz : z ∈ openAnnulus 1 (r / criticalNitscheRadius j R)) :
    ‖unitSqueezingHarmonicMap j r R z‖ = 1 := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hρ_pos : 0 < ρ := div_pos hr₀_pos hr_pos
  rcases mem_openAnnulus.mp hz with ⟨hz1, hz2⟩
  have hρz_pos : 0 < ‖((ρ : ℝ) : ℂ) * z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact mul_pos hρ_pos (zero_lt_one.trans hz1)
  have hρz_lt1 : ‖((ρ : ℝ) : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
    calc ρ * ‖z‖ < ρ * (r / r₀) := mul_lt_mul_of_pos_left hz2 hρ_pos
      _ = 1 := by dsimp [ρ]; field_simp [hr₀_pos.ne', hr_pos.ne']
  rw [unitSqueezingHarmonicMap_def]
  exact norm_squeezingHarmonicMap_of_norm_lt_one j R hρz_pos hρz_lt1

/-- **Main Theorem (`\label{theoj}`, Theorem 1.1)**: complete characterization of radial
harmonic existence, Dirichlet energy minimization over
$\mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$, and uniqueness up to rotation both under and
below the degree-$j$ Nitsche bound $R \ge \frac{1}{2}(r^j + r^{-j})$. -/
public theorem dirichletEnergy_minimization_degreeJ_annuli {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    ((∃ G : ℝ → ℝ, ContinuousOn G (Icc 1 r) ∧ G 1 = 1 ∧ G r = R ∧
        HarmonicOnNhd (radialDegreeJMap j G) (openAnnulus 1 r) ∧
        MapsTo (radialDegreeJMap j G) (openAnnulus 1 r) (openAnnulus 1 R)) ↔
      generalNitscheBound j r R) ∧
    (generalNitscheBound j r R →
      stationaryHarmonicMap j r R ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R ∧
      HarmonicOnNhd (stationaryHarmonicMap j r R) (openAnnulus 1 r) ∧
      MapsTo (stationaryHarmonicMap j r R) (openAnnulus 1 r) (openAnnulus 1 R) ∧
      (∀ h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R,
        planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) ≤
          planarDirichletEnergy (openAnnulus 1 r) h) ∧
      (∀ h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R,
        planarDirichletEnergy (openAnnulus 1 r) h =
          planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) →
        ∃ θ : ℝ, h =ᵐ[volume.restrict (openAnnulus 1 r)]
          fun z ↦ Complex.exp ((θ : ℂ) * I) * stationaryHarmonicMap j r R z)) ∧
    (¬ generalNitscheBound j r R →
      unitSqueezingHarmonicMap j r R ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R ∧
      HarmonicOnNhd (unitSqueezingHarmonicMap j r R)
        (openAnnulus (r / criticalNitscheRadius j R) r) ∧
      (∀ z ∈ openAnnulus 1 (r / criticalNitscheRadius j R),
        ‖unitSqueezingHarmonicMap j r R z‖ = 1) ∧
      (∀ h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R,
        planarDirichletEnergy (openAnnulus 1 r) (unitSqueezingHarmonicMap j r R) ≤
          planarDirichletEnergy (openAnnulus 1 r) h) ∧
      (∀ h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R,
        planarDirichletEnergy (openAnnulus 1 r) h =
          planarDirichletEnergy (openAnnulus 1 r) (unitSqueezingHarmonicMap j r R) →
        ∃ θ : ℝ, h =ᵐ[volume.restrict (openAnnulus 1 r)]
          fun z ↦ Complex.exp ((θ : ℂ) * I) * unitSqueezingHarmonicMap j r R z)) := by
  refine ⟨exists_radialDegreeJMap_harmonicOnNhd_iff_generalNitscheBound hj hr hR, ?_, ?_⟩
  · intro hnb
    refine ⟨stationaryHarmonicMap_mem_degreeJSobolevAnnulusClass hj hr hR hnb,
      harmonicOnNhd_stationaryHarmonicMap_openAnnulus j r R,
      fun z hz ↦ ?_,
      fun _ hh ↦
        planarDirichletEnergy_stationaryHarmonicMap_le_of_generalNitscheBound hj hr hR hnb hh,
      fun _ hh hmin ↦
        ae_eq_rotate_stationaryHarmonicMap_of_generalNitscheBound hj hr hR hnb hh hmin⟩
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
    have hG_mem := (stationaryRadialProfile_bijOn_Ioo hj hr hR hnb).mapsTo (mem_openAnnulus.mp hz)
    rw [stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne, mem_openAnnulus,
      norm_radialDegreeJMap_of_nonneg j hz_ne (zero_lt_one.trans hG_mem.1).le]
    exact hG_mem
  · intro hnb
    exact ⟨unitSqueezingHarmonicMap_mem_degreeJSobolevAnnulusClass hj hr hR hnb,
      harmonicOnNhd_unitSqueezingHarmonicMap_outer hj hr hR hnb,
      fun _ hz ↦ norm_unitSqueezingHarmonicMap_inner hj hr hR hz,
      fun _ hh ↦ planarDirichletEnergy_unitSqueezingHarmonicMap_le_of_not_generalNitscheBound
        hj hr hR hnb hh,
      fun _ hh hmin ↦
        ae_eq_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound
          hj hr hR hnb hh hmin⟩

end MainTheorem

end Papers.arxiv_2405_08902

end
