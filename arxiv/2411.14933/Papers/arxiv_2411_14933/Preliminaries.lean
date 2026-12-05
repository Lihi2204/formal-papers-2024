module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano De Marchi, Giacomo Cappellazzo,
   "Fast-Decaying Polynomial Reproduction", arXiv:2411.14933, https://arxiv.org/abs/2411.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction

import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Scattered-Data Preliminaries and Fast-Decaying Polynomial Reproduction

This module formalizes the geometric, mesh-distribution, and polynomial-reproduction preliminaries
of Giacomo Cappellazzo and Stefano De Marchi, *Fast-Decaying Polynomial Reproduction*
(`arXiv:2411.14933`), covering Section 2 and the foundational fast-decaying polynomial reproduction
definitions at the start of Section 3:

1. **Finite-set mesh parameters, cone rays, and quasi-uniformity**: finite-set formulas
   for the separation radius $q_X$ and fill distance $h_{X,\Omega}$, the ray parameterization of
   closed Euclidean cones, the quasi-uniformity predicate $q_X \le h_{X,\Omega} \le c_{\mathrm{qu}}
   q_X$, the interior-cone witness showing $q_X \le h_{X,\Omega}$ whenever $q_X \le r$, and
   strict positivity of $q_X$ under quasi-uniformity or sub-cone-radius fill distance.
2. **Local polynomial reproduction, quasi-interpolation, and stationary scaling**:
   the nodal quasi-interpolant $z_{f,X}(x) = \sum_{x_j \in X} f(x_j) u_j^X(x)$, Lebesgue-constant
   perturbation stability, local polynomial reproduction (`HasLocalPolyReproduction`), the
   stationary scaling regime $\gamma c_\gamma h_{X,\Omega} \le \delta \le c_\gamma h_{X,\Omega}$
   and its separation-radius bounds under quasi-uniformity, existence of local polynomial
   reproduction on compact interior-cone domains, and global polynomial unisolvency of reproducing
   node sets.
3. **Fast-decaying polynomial reproduction**: fast-decay profiles
   (`IsFastDecayProfile`), equivalence with non-vanishing on $\mathbb{N}$ under antitonicity and
   asymptotic ratio strictly below $1$, closure under exponential decay and square roots, and
   fast-decaying polynomial reproduction (`HasFastDecayingPolyReproduction`).

## Main declarations

* `separationRadius_coe_finset_eq_half_inf'`, `infDist_coe_finset_eq_inf'`,
  `fillDistance_coe_finset_eq_sSup_inf'`: finite-set separation radius and fill distance
  formulas.
* `euclideanCone_eq_ray_set`, `IsQuasiUniform`, `isQuasiUniform_def`,
  `isQuasiUniform_iff`, `exists_mem_cone_norm_sub_eq_separationRadius`,
  `separationRadius_le_fillDistance_of_interiorCone`,
  `nontrivial_and_separationRadius_pos_of_isQuasiUniform`,
  `nontrivial_and_separationRadius_pos_of_fillDistance_lt`: cone ray characterization,
  quasi-uniform node sets, and separation-radius bounds.
* `quasiInterpolant`, `HasLocalPolyReproduction`,
  `abs_quasiInterpolant_sub_le`,
  `abs_quasiInterpolant_sub_le_of_sum_abs_le`: quasi-interpolant linearity, Lebesgue
  stability, and local polynomial reproduction.
* `IsStationaryScaling`, `IsStationaryScaling.separationRadius_bounds`,
  `IsStationaryScaling.delta_pos`: stationary RBF scaling regime.
* `exists_localPolyReproduction_compact_interiorCone_lt_radius`,
  `exists_localPolyReproduction_compact_interiorCone`,
  `exists_scheme_hasLocalPolyReproduction`,
  `isPolyUnisolventOn_coe_of_reproducing`: existence of local polynomial reproduction
  on compact interior-cone domains and resulting global polynomial unisolvency.
* `IsFastDecayProfile`, `isFastDecayProfile_iff_nat_ne_zero`,
  `isFastDecayProfile_exp_neg`, `IsFastDecayProfile.sqrt`,
  `HasFastDecayingPolyReproduction`: fast-decay profiles and fast-decaying polynomial
  reproduction.

## Source correspondence

`template.tex` (Section 2, and
Section 3):
* Finite-set separation radius $q_X$ and fill distance $h_{X,\Omega}$:
  `separationRadius_coe_finset_eq_half_inf'`, `infDist_coe_finset_eq_inf'`,
  `fillDistance_coe_finset_eq_sSup_inf'`.
* Definition, equation,
  and Lebesgue stability estimate: `HasLocalPolyReproduction`,
  `quasiInterpolant`, `abs_quasiInterpolant_sub_le`,
  `abs_quasiInterpolant_sub_le_of_sum_abs_le`.
* Interior cone ray representation, Definition, and
  $q_X \le h_{X,\Omega}$ cone-ray argument: `euclideanCone_eq_ray_set`,
  `IsQuasiUniform`, `exists_mem_cone_norm_sub_eq_separationRadius`,
  `separationRadius_le_fillDistance_of_interiorCone`,
  `nontrivial_and_separationRadius_pos_of_isQuasiUniform`,
  `nontrivial_and_separationRadius_pos_of_fillDistance_lt`.
* Equations:
  `IsStationaryScaling`, `IsStationaryScaling.separationRadius_bounds`,
  `IsStationaryScaling.delta_pos`.
* Theorem and global unisolvency consequence:
  `exists_localPolyReproduction_compact_interiorCone_lt_radius`,
  `exists_localPolyReproduction_compact_interiorCone`,
  `exists_scheme_hasLocalPolyReproduction`,
  `isPolyUnisolventOn_coe_of_reproducing`.
* Definition: `IsFastDecayProfile`,
  `isFastDecayProfile_iff_nat_ne_zero`, `isFastDecayProfile_exp_neg`,
  `IsFastDecayProfile.sqrt`, `HasFastDecayingPolyReproduction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14933

open Set Filter RadialBasis
open scoped InnerProductSpace Topology

/-! ### 1. Finite-Set Mesh Parameters, Cone Rays, and Quasi-Uniform Data Sets -/

/-- For a finite subset `X` of `EuclideanSpace ℝ (Fin d)` containing at least two distinct points,
the separation radius equals half the minimum pairwise Euclidean distance over `X.offDiag`. -/
theorem separationRadius_coe_finset_eq_half_inf' {d : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial) :
    Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) =
      (1 / 2 : ℝ) *
        X.offDiag.inf'
          (by rw [← Finset.coe_nonempty, Finset.coe_offDiag]; exact hX.offDiag_nonempty)
          (fun p ↦ ‖p.1 - p.2‖) := by
  have hOff : X.offDiag.Nonempty := by
    rw [← Finset.coe_nonempty, Finset.coe_offDiag]
    exact hX.offDiag_nonempty
  let SX : Set (EuclideanSpace ℝ (Fin d)) := X
  rw [Metric.separationRadius_def SX]
  congr 1
  let S : Set ℝ := (fun p : SX × SX ↦ dist p.1.1 p.2.1) '' {p : SX × SX | p.1 ≠ p.2}
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨p, -, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨p₀, hp₀, heq⟩ := Finset.exists_mem_eq_inf' hOff (fun p ↦ ‖p.1 - p.2‖)
    obtain ⟨hp₁, hp₂, hp_ne⟩ := Finset.mem_offDiag.mp hp₀
    rw [heq, ← dist_eq_norm]
    exact csInf_le hS_bdd
      ⟨(⟨p₀.1, hp₁⟩, ⟨p₀.2, hp₂⟩), fun h ↦ hp_ne (congrArg Subtype.val h), rfl⟩
  · obtain ⟨p₀, hp₀⟩ := id hOff
    obtain ⟨hp₁, hp₂, hp_ne⟩ := Finset.mem_offDiag.mp hp₀
    have hS_ne : S.Nonempty :=
      ⟨dist p₀.1 p₀.2, (⟨p₀.1, hp₁⟩, ⟨p₀.2, hp₂⟩), fun h ↦ hp_ne (congrArg Subtype.val h), rfl⟩
    refine le_csInf hS_ne ?_
    rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
    change X.offDiag.inf' hOff (fun p ↦ ‖p.1 - p.2‖) ≤ dist a b
    rw [dist_eq_norm]
    exact Finset.inf'_le (fun p ↦ ‖p.1 - p.2‖)
      ((Finset.mem_offDiag (x := (a, b))).mpr ⟨ha, hb, fun h ↦ hab (Subtype.ext h)⟩)

/-- The distance from a point `x` to a nonempty finite node set `X` in `EuclideanSpace ℝ (Fin d)`
equals the minimum Euclidean distance `X.inf' hX (fun x_j ↦ ‖x - x_j‖)`. -/
theorem infDist_coe_finset_eq_inf' {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (X : Set (EuclideanSpace ℝ (Fin d))) =
      X.inf' hX (fun x_j ↦ ‖x - x_j‖) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_inf' hX (fun x_j ↦ ‖x - x_j‖)
    rw [heq, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hx₀
  · refine (Metric.le_infDist (Finset.coe_nonempty.mpr hX)).mpr fun x_j hx_j ↦ ?_
    rw [dist_eq_norm]
    exact Finset.inf'_le (fun y ↦ ‖x - y‖) hx_j

/-- For a nonempty finite node set `X` in `EuclideanSpace ℝ (Fin d)`, the fill distance on `Ω`
equals $\sup_{x \in \Omega} \min_{x_j \in X} \|x - x_j\|_2$. -/
theorem fillDistance_coe_finset_eq_sSup_inf' {d : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω =
      sSup ((fun x ↦ X.inf' hX (fun x_j ↦ ‖x - x_j‖)) '' Ω) := by
  rw [Metric.fillDistance_def]
  simp_rw [infDist_coe_finset_eq_inf' hX]

/-- Ray characterization of `Metric.euclideanCone`: for nonnegative radius `0 ≤ r` and unit axis
`‖ξ‖ = 1`, `Metric.euclideanCone x ξ ϑ r` coincides with the set of points `x + lam • y` with
unit direction `‖y‖ = 1` satisfying `Real.cos ϑ ≤ ⟪y, ξ⟫_ℝ` and radial parameter
`lam ∈ Set.Icc 0 r`. -/
theorem euclideanCone_eq_ray_set {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ξ : EuclideanSpace ℝ (Fin d)} (ϑ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) :
    Metric.euclideanCone x ξ ϑ r =
      {w | ∃ y : EuclideanSpace ℝ (Fin d), ∃ lam : ℝ,
        ‖y‖ = 1 ∧ Real.cos ϑ ≤ ⟪y, ξ⟫_ℝ ∧ lam ∈ Set.Icc 0 r ∧ w = x + lam • y} := by
  ext w
  rw [Metric.mem_euclideanCone_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hnorm, hinner⟩
    by_cases hwx : w = x
    · refine ⟨ξ, 0, hξ, ?_, ⟨le_rfl, hr⟩, by simp [hwx]⟩
      rw [real_inner_self_eq_norm_sq, hξ, one_pow]
      exact Real.cos_le_one ϑ
    · set lam := ‖w - x‖
      have hlam_pos : 0 < lam := norm_pos_iff.mpr (sub_ne_zero.mpr hwx)
      refine ⟨lam⁻¹ • (w - x), lam, ?_, ?_, ⟨hlam_pos.le, hnorm⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le),
          inv_mul_cancel₀ hlam_pos.ne']
      · rw [real_inner_smul_left]
        exact (le_inv_mul_iff₀ hlam_pos).mpr hinner
      · rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, add_sub_cancel]
  · rintro ⟨y, lam, hy, hcos, ⟨hlam_nonneg, hlam_le⟩, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam_nonneg, hy, mul_one,
      real_inner_smul_left]
    exact ⟨hlam_le, mul_le_mul_of_nonneg_left hcos hlam_nonneg⟩

/-- A subset `X` of a pseudo-metric space `E` is *quasi-uniform* in `Ω` with constant `c_qu` if
`0 < c_qu` and $q_X \le h_{X,\Omega} \le c_{\mathrm{qu}} q_X$. -/
def IsQuasiUniform {E : Type*} [PseudoMetricSpace E] (c_qu : ℝ) (X Ω : Set E) : Prop :=
  0 < c_qu ∧
    Metric.separationRadius X ≤ Metric.fillDistance X Ω ∧
    Metric.fillDistance X Ω ≤ c_qu * Metric.separationRadius X

/-- Definitional unfolding of `Metric.IsQuasiUniform`. -/
theorem isQuasiUniform_def {E : Type*} [PseudoMetricSpace E] (c_qu : ℝ) (X Ω : Set E) :
    IsQuasiUniform c_qu X Ω ↔
      0 < c_qu ∧
        Metric.separationRadius X ≤ Metric.fillDistance X Ω ∧
        Metric.fillDistance X Ω ≤ c_qu * Metric.separationRadius X :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiUniform_iff {E : Type*} [PseudoMetricSpace E] {c_qu : ℝ} {X Ω : Set E} :
    IsQuasiUniform c_qu X Ω ↔
      0 < c_qu ∧
        Metric.separationRadius X ≤ Metric.fillDistance X Ω ∧
        Metric.fillDistance X Ω ≤ c_qu * Metric.separationRadius X :=
  Iff.rfl

private lemma two_mul_separationRadius_le_norm_sub {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {a b : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    2 * Metric.separationRadius X ≤ ‖a - b‖ := by
  have hbdd : BddBelow ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) :=
    ⟨0, by rintro _ ⟨p, -, rfl⟩; exact dist_nonneg⟩
  have hmem : dist a b ∈ (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2} :=
    ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h ↦ hab (congrArg Subtype.val h), rfl⟩
  rw [Metric.separationRadius_def, ← mul_assoc, ← dist_eq_norm]
  norm_num
  exact csInf_le hbdd hmem

/-- On a domain `Ω` satisfying `HasInteriorConeCondition r ϑ Ω`, if a finite node set `X ⊆ Ω` has
separation radius `q_X ≤ r`, then around every node `x_i ∈ X` there exists a point `y ∈ Ω` along
the interior cone axis at distance `‖y - x_i‖ = q_X` whose distance to every node `x_j ∈ X` is at
least `q_X`. -/
theorem exists_mem_cone_norm_sub_eq_separationRadius {d : ℕ} {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition r ϑ Ω)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hq_le : Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) ≤ r)
    {x_i : EuclideanSpace ℝ (Fin d)} (hx_i : x_i ∈ X) :
    ∃ y ∈ Ω, ‖y - x_i‖ = Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ x_j ∈ X, Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) ≤ ‖y - x_j‖ := by
  obtain ⟨hr, -, hcones⟩ := Metric.hasInteriorConeCondition_iff.mp hΩ
  obtain ⟨ξ, hξ, hcone⟩ := hcones x_i (hX_sub hx_i)
  set q := Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))
  have hq_nonneg : 0 ≤ q := Metric.separationRadius_nonneg _
  let y := x_i + q • ξ
  have hy_cone : y ∈ Metric.euclideanCone x_i ξ ϑ r := by
    rw [euclideanCone_eq_ray_set x_i ϑ hr.le hξ]
    refine ⟨ξ, q, hξ, ?_, ⟨hq_nonneg, hq_le⟩, rfl⟩
    rw [real_inner_self_eq_norm_sq, hξ, one_pow]
    exact Real.cos_le_one ϑ
  have hy_dist : ‖y - x_i‖ = q := by
    dsimp [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hq_nonneg, hξ, mul_one]
  refine ⟨y, hcone hy_cone, hy_dist, fun x_j hx_j ↦ ?_⟩
  by_cases hji : x_j = x_i
  · rw [hji, hy_dist]
  · have h2q : 2 * q ≤ ‖x_j - x_i‖ :=
      two_mul_separationRadius_le_norm_sub hx_j hx_i hji
    have htri : ‖x_j - x_i‖ ≤ ‖y - x_j‖ + ‖y - x_i‖ := by
      calc ‖x_j - x_i‖ = ‖(y - x_i) - (y - x_j)‖ := by congr 1; abel
        _ ≤ ‖y - x_i‖ + ‖y - x_j‖ := norm_sub_le _ _
        _ = ‖y - x_j‖ + ‖y - x_i‖ := add_comm _ _
    linarith

/-- On a bounded domain `Ω` satisfying `Metric.HasInteriorConeCondition r ϑ Ω`, every nonempty
finite node set `X ⊆ Ω` with separation radius `q_X ≤ r` satisfies `q_X ≤ h_{X,Ω}`. -/
theorem separationRadius_le_fillDistance_of_interiorCone {d : ℕ} {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition r ϑ Ω)
    (hbdd : Bornology.IsBounded Ω) {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hq_le : Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) ≤ r) :
    Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) ≤
      Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω := by
  obtain ⟨x_i, hx_i⟩ := id hX
  obtain ⟨y, hyΩ, -, hy_ge⟩ :=
    exists_mem_cone_norm_sub_eq_separationRadius hΩ hX_sub hq_le hx_i
  have hle_inf : Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) ≤
      Metric.infDist y (X : Set (EuclideanSpace ℝ (Fin d))) := by
    refine (Metric.le_infDist (Finset.coe_nonempty.mpr hX)).mpr fun x_j hx_j ↦ ?_
    rw [dist_eq_norm]
    exact hy_ge x_j hx_j
  exact hle_inf.trans (Metric.le_fillDistance_of_mem hbdd hyΩ)

/-- On a bounded interior-cone domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), any nonempty
quasi-uniform finite node set `X ⊆ Ω` has at least two distinct nodes and strictly positive
separation radius `0 < q_X`. -/
theorem nontrivial_and_separationRadius_pos_of_isQuasiUniform {d : ℕ} [NeZero d] {r ϑ c_qu : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition r ϑ Ω)
    (hbdd : Bornology.IsBounded Ω) {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hqu : IsQuasiUniform c_qu (X : Set (EuclideanSpace ℝ (Fin d))) Ω) :
    (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial ∧
      0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) := by
  have _ : Nonempty X := hX.to_subtype
  have hΩ_ne : Ω.Nonempty := (Finset.coe_nonempty.mpr hX).mono hX_sub
  have hrange :
      Set.range (Subtype.val : X → EuclideanSpace ℝ (Fin d)) =
        (X : Set (EuclideanSpace ℝ (Fin d))) := by
    ext z; simp
  have hh_pos : 0 < Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω := by
    rw [← hrange]
    exact Metric.fillDistance_pos_of_hasInteriorConeCondition hΩ hbdd hΩ_ne
      (Subtype.val : X → EuclideanSpace ℝ (Fin d))
  obtain ⟨hc_pos, -, hh_le⟩ := isQuasiUniform_iff.mp hqu
  have hq_pos : 0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) :=
    pos_of_mul_pos_right (hh_pos.trans_le hh_le) hc_pos.le
  have hnt : (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial := by
    by_contra hnot
    have hzero := Metric.separationRadius_of_subsingleton (Set.not_nontrivial_iff.mp hnot)
    exact hq_pos.ne' hzero
  exact ⟨hnt, hq_pos⟩

/-- On a bounded domain `Ω` satisfying `Metric.HasInteriorConeCondition r ϑ Ω`, any nonempty finite
node set `X ⊆ Ω` with fill distance strictly smaller than the cone radius `r` contains at least
two distinct nodes and has strictly positive separation radius `0 < q_X`. -/
theorem nontrivial_and_separationRadius_pos_of_fillDistance_lt {d : ℕ} {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition r ϑ Ω)
    (hbdd : Bornology.IsBounded Ω) {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hh_lt : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < r) :
    (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial ∧
      0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨x₁, hx₁⟩ := id hX
  obtain ⟨hr, -, hcones⟩ := Metric.hasInteriorConeCondition_iff.mp hΩ
  obtain ⟨ξ, hξ, hcone⟩ := hcones x₁ (hX_sub hx₁)
  let y := x₁ + r • ξ
  have hyΩ : y ∈ Ω := by
    refine hcone ?_
    rw [euclideanCone_eq_ray_set x₁ ϑ hr.le hξ]
    refine ⟨ξ, r, hξ, ?_, ⟨hr.le, le_rfl⟩, rfl⟩
    rw [real_inner_self_eq_norm_sq, hξ, one_pow]
    exact Real.cos_le_one ϑ
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := Finset.exists_mem_eq_inf' hX (fun x_j ↦ ‖y - x_j‖)
  have hx₂_lt : ‖y - x₂‖ < r := by
    calc ‖y - x₂‖
        = Metric.infDist y (X : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [infDist_coe_finset_eq_inf' hX y, hx₂_eq]
      _ ≤ Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω :=
          Metric.le_fillDistance_of_mem hbdd hyΩ
      _ < r := hh_lt
  have hy_x₁ : ‖y - x₁‖ = r := by
    dsimp [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hξ, mul_one]
  have hne : x₁ ≠ x₂ := fun h ↦ by
    rw [← h, hy_x₁] at hx₂_lt
    exact lt_irrefl r hx₂_lt
  have hnt : (X : Set (EuclideanSpace ℝ (Fin d))).Nontrivial := ⟨x₁, hx₁, x₂, hx₂, hne⟩
  exact ⟨hnt, Metric.separationRadius_pos X.finite_toSet hnt⟩

/-! ### 2. Quasi-Interpolant, Local Polynomial Reproduction, and Stationary Scaling -/

/-- Nodal quasi-interpolant $z_{f,X}(x) = \sum_{x_j \in X} f(x_j) u(X, x_j, x)$ associated with a
family of basis functions `u`. -/
noncomputable def quasiInterpolant {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ x_j ∈ X, f x_j * u X x_j x

/-- Definitional unfolding of `RadialBasis.quasiInterpolant`. -/
theorem quasiInterpolant_def {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    quasiInterpolant u f X x = ∑ x_j ∈ X, f x_j * u X x_j x :=
  rfl

/-- `RadialBasis.quasiInterpolant` over the empty node set vanishes identically. -/
@[simp, grind =]
theorem quasiInterpolant_empty {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quasiInterpolant u f ∅ x = 0 := by
  simp [quasiInterpolant_def]

/-- Additivity of `RadialBasis.quasiInterpolant` in the sampled function. -/
theorem quasiInterpolant_add {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    quasiInterpolant u (f + g) X x = quasiInterpolant u f X x + quasiInterpolant u g X x := by
  simp only [quasiInterpolant_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `RadialBasis.quasiInterpolant` in the sampled function. -/
theorem quasiInterpolant_sub {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    quasiInterpolant u (f - g) X x = quasiInterpolant u f X x - quasiInterpolant u g X x := by
  simp only [quasiInterpolant_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `RadialBasis.quasiInterpolant` under `•`. -/
theorem quasiInterpolant_smul {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    quasiInterpolant u (c • f) X x = c * quasiInterpolant u f X x := by
  simp only [quasiInterpolant_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Pointwise constant-multiple homogeneity of `RadialBasis.quasiInterpolant`. -/
theorem quasiInterpolant_const_mul {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    quasiInterpolant u (fun y ↦ c * f y) X x = c * quasiInterpolant u f X x :=
  quasiInterpolant_smul u c f X x

/-- A scheme `u` provides *local polynomial reproduction* of degree `ℓ` on `Ω` if there exist
`h₀, C₁, C₂ > 0` such that for every nonempty finite node set `X ⊆ Ω` with fill distance at most
`h₀`, `u` reproduces `euclideanPolySubspace d ℓ` on `Ω`, has Lebesgue sum bounded by `C₁`, and
vanishes outside balls of radius `C₂ * h_{X,Ω}`. -/
def HasLocalPolyReproduction (d ℓ : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ h₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
    ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.Nonempty →
      (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
      Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
      (∀ p ∈ euclideanPolySubspace d ℓ, ∀ x ∈ Ω, ∑ x_j ∈ X, p x_j * u X x_j x = p x) ∧
      (∀ x ∈ Ω, ∑ x_j ∈ X, |u X x_j x| ≤ C₁) ∧
      (∀ x ∈ Ω, ∀ x_j ∈ X,
        C₂ * Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < ‖x - x_j‖ →
          u X x_j x = 0)

/-- Definitional unfolding of `RadialBasis.HasLocalPolyReproduction`. -/
theorem hasLocalPolyReproduction_def (d ℓ : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ) :
    HasLocalPolyReproduction d ℓ Ω u ↔
      ∃ h₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
        ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
          X.Nonempty →
          (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
          Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
          (∀ p ∈ euclideanPolySubspace d ℓ, ∀ x ∈ Ω, ∑ x_j ∈ X, p x_j * u X x_j x = p x) ∧
          (∀ x ∈ Ω, ∑ x_j ∈ X, |u X x_j x| ≤ C₁) ∧
          (∀ x ∈ Ω, ∀ x_j ∈ X,
            C₂ * Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < ‖x - x_j‖ →
              u X x_j x = 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasLocalPolyReproduction_iff {d ℓ : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLocalPolyReproduction d ℓ Ω u ↔
      ∃ h₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
        ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
          X.Nonempty →
          (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
          Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
          (∀ p ∈ euclideanPolySubspace d ℓ, ∀ x ∈ Ω, ∑ x_j ∈ X, p x_j * u X x_j x = p x) ∧
          (∀ x ∈ Ω, ∑ x_j ∈ X, |u X x_j x| ≤ C₁) ∧
          (∀ x ∈ Ω, ∀ x_j ∈ X,
            C₂ * Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < ‖x - x_j‖ →
              u X x_j x = 0) :=
  Iff.rfl

/-- Pointwise Lebesgue stability estimate for `quasiInterpolant`: the perturbation error at `x` is
bounded by the maximum nodal discrepancy on `X` times the nodal Lebesgue sum `∑ x_j ∈ X, |u|`. -/
theorem abs_quasiInterpolant_sub_le {d : ℕ}
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    |quasiInterpolant u f X x - quasiInterpolant u g X x| ≤
      X.sup' hX (fun x_j ↦ |f x_j - g x_j|) * ∑ x_j ∈ X, |u X x_j x| := by
  calc |quasiInterpolant u f X x - quasiInterpolant u g X x|
      = |quasiInterpolant u (f - g) X x| := by rw [quasiInterpolant_sub]
    _ = |∑ x_j ∈ X, (f x_j - g x_j) * u X x_j x| := rfl
    _ ≤ ∑ x_j ∈ X, |(f x_j - g x_j) * u X x_j x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x_j ∈ X, |f x_j - g x_j| * |u X x_j x| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ x_j ∈ X, X.sup' hX (fun y ↦ |f y - g y|) * |u X x_j x| :=
        Finset.sum_le_sum fun x_j hx_j ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (fun y ↦ |f y - g y|) hx_j) (abs_nonneg _)
    _ = X.sup' hX (fun x_j ↦ |f x_j - g x_j|) * ∑ x_j ∈ X, |u X x_j x| :=
        (Finset.mul_sum _ _ _).symm

/-- Uniform Lebesgue stability bound: when `∑ x_j ∈ X, |u X x_j x| ≤ C₁`, the quasi-interpolant
perturbation is bounded by `max_{x_j ∈ X} |f(x_j) - g(x_j)| * C₁`. -/
theorem abs_quasiInterpolant_sub_le_of_sum_abs_le {d : ℕ}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) {x : EuclideanSpace ℝ (Fin d)} {C₁ : ℝ}
    (hu : ∑ x_j ∈ X, |u X x_j x| ≤ C₁) :
    |quasiInterpolant u f X x - quasiInterpolant u g X x| ≤
      X.sup' hX (fun x_j ↦ |f x_j - g x_j|) * C₁ := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hsup_nonneg : 0 ≤ X.sup' ⟨x₀, hx₀⟩ (fun x_j ↦ |f x_j - g x_j|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun x_j ↦ |f x_j - g x_j|) hx₀)
  exact (abs_quasiInterpolant_sub_le u f g ⟨x₀, hx₀⟩ x).trans
    (mul_le_mul_of_nonneg_left hu hsup_nonneg)

/-- Stationary scaling relation $\gamma c_\gamma h \le \delta \le c_\gamma h$ with
$\gamma \in (0, 1)$ and $c_\gamma > 1$. -/
def IsStationaryScaling (γ c_γ h δ : ℝ) : Prop :=
  γ ∈ Set.Ioo 0 1 ∧ 1 < c_γ ∧ γ * c_γ * h ≤ δ ∧ δ ≤ c_γ * h

/-- Definitional unfolding of `RadialBasis.IsStationaryScaling`. -/
theorem isStationaryScaling_def (γ c_γ h δ : ℝ) :
    IsStationaryScaling γ c_γ h δ ↔
      γ ∈ Set.Ioo 0 1 ∧ 1 < c_γ ∧ γ * c_γ * h ≤ δ ∧ δ ≤ c_γ * h :=
  Iff.rfl

@[simp, grind =]
theorem isStationaryScaling_iff {γ c_γ h δ : ℝ} :
    IsStationaryScaling γ c_γ h δ ↔
      γ ∈ Set.Ioo 0 1 ∧ 1 < c_γ ∧ γ * c_γ * h ≤ δ ∧ δ ≤ c_γ * h :=
  Iff.rfl

/-- Under stationary scaling in `h_{X,Ω}` and quasi-uniformity of `X` in `Ω`, the scaling
parameter `δ` satisfies $\gamma c_\gamma q_X \le \delta \le c_\gamma c_{\mathrm{qu}} q_X$. -/
theorem IsStationaryScaling.separationRadius_bounds {E : Type*} [PseudoMetricSpace E]
    {γ c_γ δ c_qu : ℝ} {X Ω : Set E}
    (hscale : IsStationaryScaling γ c_γ (Metric.fillDistance X Ω) δ)
    (hqu : IsQuasiUniform c_qu X Ω) :
    γ * c_γ * Metric.separationRadius X ≤ δ ∧
      δ ≤ c_γ * c_qu * Metric.separationRadius X := by
  obtain ⟨⟨hγ_pos, -⟩, hc_γ, hlo, hhi⟩ := isStationaryScaling_iff.mp hscale
  obtain ⟨-, hq_le_h, hh_le_qu⟩ := isQuasiUniform_iff.mp hqu
  have hc_pos : 0 < c_γ := zero_lt_one.trans hc_γ
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hq_le_h (mul_pos hγ_pos hc_pos).le).trans hlo
  · calc δ ≤ c_γ * Metric.fillDistance X Ω := hhi
      _ ≤ c_γ * (c_qu * Metric.separationRadius X) := mul_le_mul_of_nonneg_left hh_le_qu hc_pos.le
      _ = c_γ * c_qu * Metric.separationRadius X := (mul_assoc _ _ _).symm

/-- If `IsStationaryScaling γ c_γ h δ` holds with strictly positive mesh parameter `0 < h`, then
`0 < δ`. -/
theorem IsStationaryScaling.delta_pos {γ c_γ h δ : ℝ}
    (hscale : IsStationaryScaling γ c_γ h δ) (hh : 0 < h) :
    0 < δ := by
  obtain ⟨⟨hγ_pos, -⟩, hc_γ, hlo, -⟩ := isStationaryScaling_iff.mp hscale
  exact (mul_pos (mul_pos hγ_pos (zero_lt_one.trans hc_γ)) hh).trans_le hlo

/-! ### 3. Existence of Local Polynomial Reproduction and Global Unisolvency -/

/-- Strengthened existence of local polynomial reproduction weights on compact interior-cone
domains with threshold `h₀ < r` and explicit `ℓ¹` bound `2`. -/
theorem exists_localPolyReproduction_compact_interiorCone_lt_radius {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) {r ϑ : ℝ}
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω) (m : ℕ) :
    ∃ h₀ > 0, h₀ < r ∧ ∃ C₂ > 0,
      ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
        X.Nonempty →
        (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        ∀ x ∈ Ω, ∃ u_tilde : EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * u_tilde x_j = p x) ∧
          (∑ x_j ∈ X, |u_tilde x_j| ≤ 2) ∧
          (∀ x_j ∈ X,
            C₂ * Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < ‖x - x_j‖ →
              u_tilde x_j = 0) := by
  obtain ⟨hr, hϑ, -⟩ := Metric.hasInteriorConeCondition_iff.mp hΩ_cone
  obtain ⟨h₀', hh₀'_pos, C₂, hC₂_pos, huni⟩ :=
    exists_localPolyReproduction_uniform_of_interiorCone d m hr hϑ
  let h₀ := min h₀' (r / 2)
  have hh₀_pos : 0 < h₀ := lt_min hh₀'_pos (half_pos hr)
  have hh₀_lt : h₀ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  refine ⟨h₀, hh₀_pos, hh₀_lt, C₂, hC₂_pos, fun X hX _ hh_le x hx ↦ ?_⟩
  classical
  have _ : Nonempty X := hX.to_subtype
  have hh_coe :
      Metric.fillDistance (Set.range (Subtype.val : X → EuclideanSpace ℝ (Fin d))) Ω ≤ h₀' := by
    rw [Subtype.range_coe]
    exact hh_le.trans (min_le_left _ _)
  obtain ⟨u₀, hrepro, hl1, hsupp⟩ :=
    huni hΩ_cone hΩ_comp.isBounded (Subtype.val : X → EuclideanSpace ℝ (Fin d)) hh_coe x hx
  let u_tilde : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if hy : y ∈ X then u₀ ⟨y, hy⟩ else 0
  refine ⟨u_tilde, fun p hp ↦ ?_, ?_, fun x_j hx_j hdist ↦ ?_⟩
  · calc ∑ x_j ∈ X, p x_j * u_tilde x_j
        = ∑ j ∈ X.attach, p j.1 * u_tilde j.1 := (Finset.sum_attach X _).symm
      _ = ∑ j : X, u₀ j * p j.1 := by
          rw [← Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [u_tilde, j.2, mul_comm]
      _ = p x := hrepro p hp
  · have hsum_eq : (∑ x_j ∈ X, |u_tilde x_j|) = ∑ j : X, |u₀ j| := by
      calc ∑ x_j ∈ X, |u_tilde x_j|
          = ∑ j ∈ X.attach, |u_tilde j.1| := (Finset.sum_attach X _).symm
        _ = ∑ j : X, |u₀ j| := by
            rw [← Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [u_tilde, j.2]
    exact hsum_eq.trans_le hl1
  · by_contra hne
    have hu₀_ne : u₀ ⟨x_j, hx_j⟩ ≠ 0 := by simpa [u_tilde, hx_j] using hne
    have hball := hsupp ⟨x_j, hx_j⟩ hu₀_ne
    rw [Subtype.range_coe, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hball
    exact hdist.not_gt hball

/-- Existence of local polynomial reproduction weights on compact interior-cone domains: for any
compact `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfying `Metric.HasInteriorConeCondition r ϑ Ω`
and any degree `m : ℕ`, there exist `h₀, C₁, C₂ > 0` such that every nonempty finite `X ⊆ Ω` with
`h_{X,Ω} ≤ h₀` admits nodal weights reproducing `euclideanPolySubspace d m` at each `x ∈ Ω` with
`ℓ¹` norm at most `C₁` and support radius `C₂ * h_{X,Ω}`. -/
theorem exists_localPolyReproduction_compact_interiorCone {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) {r ϑ : ℝ}
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω) (m : ℕ) :
    ∃ h₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
        X.Nonempty →
        (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        ∀ x ∈ Ω, ∃ u_tilde : EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * u_tilde x_j = p x) ∧
          (∑ x_j ∈ X, |u_tilde x_j| ≤ C₁) ∧
          (∀ x_j ∈ X,
            C₂ * Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω < ‖x - x_j‖ →
              u_tilde x_j = 0) := by
  obtain ⟨h₀, hh₀_pos, -, C₂, hC₂_pos, hrepro⟩ :=
    exists_localPolyReproduction_compact_interiorCone_lt_radius hΩ_comp hΩ_cone m
  exact ⟨h₀, hh₀_pos, 2, by norm_num, C₂, hC₂_pos, hrepro⟩

/-- Every compact domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfying an interior cone
condition admits a numerical scheme `u` providing `HasLocalPolyReproduction d m Ω u`. -/
theorem exists_scheme_hasLocalPolyReproduction {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) {r ϑ : ℝ}
    (hΩ_cone : Metric.HasInteriorConeCondition r ϑ Ω) (m : ℕ) :
    ∃ u, HasLocalPolyReproduction d m Ω u := by
  classical
  obtain ⟨h₀, hh₀, C₁, hC₁, C₂, hC₂, hrepro⟩ :=
    exists_localPolyReproduction_compact_interiorCone hΩ_comp hΩ_cone m
  let u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun X x_j x ↦
      if h : X.Nonempty ∧ (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω ∧
          Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ ∧ x ∈ Ω then
        (hrepro X h.1 h.2.1 h.2.2.1 x h.2.2.2).choose x_j
      else 0
  have hu_eq : ∀ {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
      (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
      (hh : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀)
      {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (x_j : EuclideanSpace ℝ (Fin d)),
      u X x_j x = (hrepro X hX hX_sub hh x hx).choose x_j := by
    intro X hX hX_sub hh x hx x_j
    dsimp only [u]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨hX, hX_sub, hh, hx⟩)
  refine ⟨u, h₀, hh₀, C₁, hC₁, C₂, hC₂, fun X hX hX_sub hh ↦ ⟨?_, ?_, ?_⟩⟩
  · intro p hp x hx
    simp_rw [hu_eq hX hX_sub hh hx]
    exact (hrepro X hX hX_sub hh x hx).choose_spec.1 p hp
  · intro x hx
    simp_rw [hu_eq hX hX_sub hh hx]
    exact (hrepro X hX hX_sub hh x hx).choose_spec.2.1
  · intro x hx x_j hx_j hdist
    rw [hu_eq hX hX_sub hh hx x_j]
    exact (hrepro X hX hX_sub hh x hx).choose_spec.2.2 x_j hx_j hdist

private lemma analyticOnNhd_of_mem_polySubspace {d deg : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    AnalyticOnNhd ℝ p Set.univ := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    dsimp only
    rw [show euclideanMonomial d α.1 =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          ∏ j ∈ Finset.univ, (EuclideanSpace.proj (𝕜 := ℝ) j x) ^ (α.1 j) by
      ext x; rw [euclideanMonomial_def]; rfl]
    exact Finset.analyticOnNhd_fun_prod Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticOnNhd Set.univ).pow (α.1 j)
  | zero => exact analyticOnNhd_const
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul _ _ _ hu => exact analyticOnNhd_const.mul hu

/-- If a nonempty finite node set `X ⊆ Ω` in an interior-cone domain `Ω` admits pointwise weights
reproducing `euclideanPolySubspace d m` at every `x ∈ Ω`, then `X` is globally unisolvent for
`euclideanPolySubspace d m`. -/
theorem isPolyUnisolventOn_coe_of_reproducing {d m : ℕ} {r ϑ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition r ϑ Ω)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    (hX_sub : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hrepro : ∀ x ∈ Ω, ∃ u_tilde : EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ p ∈ euclideanPolySubspace d m, ∑ x_j ∈ X, p x_j * u_tilde x_j = p x) :
    IsPolyUnisolventOn d m (Subtype.val : X → EuclideanSpace ℝ (Fin d)) := by
  rw [isPolyUnisolventOn_iff]
  intro p hp hvan
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨hr, hϑ, hcones⟩ := Metric.hasInteriorConeCondition_iff.mp hΩ
  obtain ⟨ξ, hξ, hcone⟩ := hcones x₀ (hX_sub hx₀)
  obtain ⟨y₀, hy₀⟩ := Metric.nonempty_interior_euclideanCone x₀ hr hϑ hξ
  have hp_Ω : ∀ x ∈ Ω, p x = 0 := fun x hx ↦ by
    obtain ⟨u_tilde, hu⟩ := hrepro x hx
    rw [← hu p hp]
    exact Finset.sum_eq_zero fun x_j hx_j ↦ by rw [hvan ⟨x_j, hx_j⟩, zero_mul]
  exact (analyticOnNhd_of_mem_polySubspace hp).eq_of_eventuallyEq analyticOnNhd_const
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hy₀) fun x hx ↦ hp_Ω x (hcone hx))

/-! ### 4. Fast-Decaying Polynomial Reproduction -/

/-- A function `φ : ℝ → ℝ` is a *fast-decay profile* if `φ` is strictly positive and antitone on
`[0, ∞)` and the consecutive integer ratio `φ(n + 1) / φ(n)` converges as `n → ∞` to a limit
strictly smaller than `1`. -/
def IsFastDecayProfile (φ : ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, 0 < φ x) ∧
    AntitoneOn φ (Set.Ici 0) ∧
    ∃ L < 1, Filter.Tendsto (fun n : ℕ ↦ φ ((n : ℝ) + 1) / φ (n : ℝ)) Filter.atTop (nhds L)

/-- Definitional unfolding of `RadialBasis.IsFastDecayProfile`. -/
theorem isFastDecayProfile_def (φ : ℝ → ℝ) :
    IsFastDecayProfile φ ↔
      (∀ x ≥ 0, 0 < φ x) ∧
        AntitoneOn φ (Set.Ici 0) ∧
        ∃ L < 1,
          Filter.Tendsto (fun n : ℕ ↦ φ ((n : ℝ) + 1) / φ (n : ℝ)) Filter.atTop (nhds L) :=
  Iff.rfl

@[simp, grind =]
theorem isFastDecayProfile_iff {φ : ℝ → ℝ} :
    IsFastDecayProfile φ ↔
      (∀ x ≥ 0, 0 < φ x) ∧
        AntitoneOn φ (Set.Ici 0) ∧
        ∃ L < 1,
          Filter.Tendsto (fun n : ℕ ↦ φ ((n : ℝ) + 1) / φ (n : ℝ)) Filter.atTop (nhds L) :=
  Iff.rfl

/-- Characterization of `IsFastDecayProfile`: non-vanishing on `ℕ`, antitonicity on `[0, ∞)`, and
an asymptotic ratio limit `L < 1` automatically force `0 < φ x` for all `x ≥ 0`. -/
theorem isFastDecayProfile_iff_nat_ne_zero {φ : ℝ → ℝ} :
    IsFastDecayProfile φ ↔
      (∀ n : ℕ, φ (n : ℝ) ≠ 0) ∧
        AntitoneOn φ (Set.Ici 0) ∧
        ∃ L < 1,
          Filter.Tendsto (fun n : ℕ ↦ φ ((n : ℝ) + 1) / φ (n : ℝ)) Filter.atTop (nhds L) := by
  rw [isFastDecayProfile_iff]
  refine ⟨fun ⟨hpos, hanti, hlim⟩ ↦ ⟨fun n ↦ (hpos n (Nat.cast_nonneg n)).ne', hanti, hlim⟩, ?_⟩
  rintro ⟨hne, hanti, L, hL_lt, htend⟩
  refine ⟨fun x hx ↦ ?_, hanti, L, hL_lt, htend⟩
  by_contra hnot_pos
  have hφx : φ x ≤ 0 := not_lt.mp hnot_pos
  let N := Nat.ceil x
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ φ ((n : ℝ) + 1) / φ (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hxn : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr hn)
    have hφn_le : φ (n : ℝ) ≤ 0 := (hanti hx (Nat.cast_nonneg n) hxn).trans hφx
    have hφn_neg : φ (n : ℝ) < 0 := lt_of_le_of_ne hφn_le (hne n)
    have hstep : φ ((n : ℝ) + 1) ≤ φ (n : ℝ) :=
      hanti (Nat.cast_nonneg n) (Set.mem_Ici.mpr (by positivity))
        (le_add_of_nonneg_right zero_le_one)
    have hdiv : 1 ≤ (-φ ((n : ℝ) + 1)) / (-φ (n : ℝ)) :=
      (one_le_div (neg_pos.mpr hφn_neg)).mpr (neg_le_neg hstep)
    rwa [neg_div_neg_eq] at hdiv
  have h1_le_L : 1 ≤ L := ge_of_tendsto htend hev
  exact hL_lt.not_ge h1_le_L

/-- Every decaying exponential `x ↦ exp(-α * x)` with `0 < α` is a fast-decay profile. -/
theorem isFastDecayProfile_exp_neg {α : ℝ} (hα : 0 < α) :
    IsFastDecayProfile (fun x ↦ Real.exp (-α * x)) := by
  rw [isFastDecayProfile_iff]
  refine ⟨fun x _ ↦ Real.exp_pos _, fun x _ y _ hxy ↦ Real.exp_le_exp.mpr (by nlinarith),
    Real.exp (-α), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα), ?_⟩
  have hconst : (fun n : ℕ ↦ Real.exp (-α * ((n : ℝ) + 1)) / Real.exp (-α * (n : ℝ))) =
      fun _ ↦ Real.exp (-α) := by
    ext n
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hconst]
  exact tendsto_const_nhds

/-- Closure of `IsFastDecayProfile` under pointwise square roots. -/
theorem IsFastDecayProfile.sqrt {φ : ℝ → ℝ} (hφ : IsFastDecayProfile φ) :
    IsFastDecayProfile (fun x ↦ Real.sqrt (φ x)) := by
  obtain ⟨hpos, hanti, L, hL_lt, htend⟩ := isFastDecayProfile_iff.mp hφ
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto' htend fun n ↦
      div_nonneg (hpos _ (by positivity)).le (hpos _ (Nat.cast_nonneg n)).le
  rw [isFastDecayProfile_iff]
  refine ⟨fun x hx ↦ Real.sqrt_pos.mpr (hpos x hx),
    fun x hx y hy hxy ↦ Real.sqrt_le_sqrt (hanti hx hy hxy),
    Real.sqrt L, ?_, ?_⟩
  · calc Real.sqrt L < Real.sqrt 1 := Real.sqrt_lt_sqrt hL_nonneg hL_lt
      _ = 1 := Real.sqrt_one
  · have hfun : (fun n : ℕ ↦ Real.sqrt (φ ((n : ℝ) + 1)) / Real.sqrt (φ (n : ℝ))) =
        fun n : ℕ ↦ Real.sqrt (φ ((n : ℝ) + 1) / φ (n : ℝ)) := by
      ext n
      exact (Real.sqrt_div (hpos _ (by positivity)).le _).symm
    rw [hfun]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp htend

/-- A scheme `u` provides *fast-decaying polynomial reproduction* of degree `ℓ` on `Ω` with respect
to a profile `φ` if `IsFastDecayProfile φ` holds and there exist `C, h₀ > 0` such that for every
nonempty finite node set `X ⊆ Ω` with `h_{X,Ω} ≤ h₀`, `u` reproduces `euclideanPolySubspace d ℓ`
on `Ω` and satisfies $|u_j^X(x)| \le C \varphi(\|x - x_j\|_2 / q_X)$ for all $x \in \Omega$ and
$x_j \in X$. -/
def HasFastDecayingPolyReproduction (d ℓ : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → ℝ)
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsFastDecayProfile φ ∧
    ∃ C > 0, ∃ h₀ > 0,
      ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
        X.Nonempty →
        (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
        Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
        (∀ p ∈ euclideanPolySubspace d ℓ, ∀ x ∈ Ω, ∑ x_j ∈ X, p x_j * u X x_j x = p x) ∧
        (∀ x ∈ Ω, ∀ x_j ∈ X,
          |u X x_j x| ≤
            C * φ (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d)))))

/-- Definitional unfolding of `RadialBasis.HasFastDecayingPolyReproduction`. -/
theorem hasFastDecayingPolyReproduction_def (d ℓ : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → ℝ)
    (u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ) :
    HasFastDecayingPolyReproduction d ℓ Ω φ u ↔
      IsFastDecayProfile φ ∧
        ∃ C > 0, ∃ h₀ > 0,
          ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
            X.Nonempty →
            (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
            Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
            (∀ p ∈ euclideanPolySubspace d ℓ, ∀ x ∈ Ω, ∑ x_j ∈ X, p x_j * u X x_j x = p x) ∧
            (∀ x ∈ Ω, ∀ x_j ∈ X,
              |u X x_j x| ≤
                C * φ (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))) :=
  Iff.rfl

@[simp, grind =]
theorem hasFastDecayingPolyReproduction_iff {d ℓ : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : ℝ → ℝ}
    {u : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ} :
    HasFastDecayingPolyReproduction d ℓ Ω φ u ↔
      IsFastDecayProfile φ ∧
        ∃ C > 0, ∃ h₀ > 0,
          ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
            X.Nonempty →
            (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω →
            Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin d))) Ω ≤ h₀ →
            (∀ p ∈ euclideanPolySubspace d ℓ, ∀ x ∈ Ω, ∑ x_j ∈ X, p x_j * u X x_j x = p x) ∧
            (∀ x ∈ Ω, ∀ x_j ∈ X,
              |u X x_j x| ≤
                C * φ (‖x - x_j‖ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin d))))) :=
  Iff.rfl

end Papers.arxiv_2411_14933
