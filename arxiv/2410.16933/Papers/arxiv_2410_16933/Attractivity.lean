module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.Model

import PaperLib.Optimization.Control.Passivity.LocalLaSalle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Zero-Field Energy Wells, Connected Basins, and LaSalle Attractivity

This module formalizes the zero-field basin attractivity lemma
(, `main.tex:755–775`) of Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

* `sublevelRegion`, `basinPlus`, `basinMinus`, `attractivityRegion`, `attractivityMinus`,
  `attractivityPlus`: zero-field energy sublevel sets on `tangentSphere` ($T\mathbb{S}^2$),
  hemispheric basins, and the  connected components.
* `zeroField_freeEnergy_ge_anisotropy`, `firstCoord_ne_zero_of_mem_sublevelRegion`,
  `sublevelRegion_eq_basinPlus_union_basinMinus`, `isCompact_sublevelRegion`,
  `isCompact_basinMinus`, `isCompact_basinPlus`, `isConnected_basinMinus`,
  `isConnected_basinPlus`, `connectedComponentIn_sublevelRegion_eqMinus`,
  `connectedComponentIn_sublevelRegion_eqPlus`, `attractivityMinus_eq_basinMinus`,
  `attractivityPlus_eq_basinPlus`: energy coercive bounds, equatorial separation, compactness,
  connectedness, and exact identification of the connected components for
  `0 ≤ c < dDiff D 1 0 / 2`.
* `basinMinus_forwardInvariant`, `basinPlus_forwardInvariant`,
  `tendsto_eqMinus_of_mem_basinMinus`, `tendsto_eqPlus_of_mem_basinPlus`,
  `lyapunovStable_eqMinus_in_tangentSphere`, `lyapunovStable_eqPlus_in_tangentSphere`,
  `lem_attractivity_minus`, `lem_attractivity_plus`, `lem_attractivity`:
  forward invariance, Lyapunov stability, and Barbashin–Krasovskii–LaSalle attractivity via
  `Dynamics.tendsto_of_local_lasalle`.
* `attractivity_active_witness`, `erratum_lem_attractivity_off_tangentSphere_witness`:
  concrete active convergence witness and disproof of the literal `ℝ³ × ℝ³` formulation.

## Source correspondence

* `main.tex`, Section 6 (, lines 755–775):
   (`attractivityRegion`, `attractivityMinus`, `attractivityPlus`),
   (`lem_attractivity_minus`, `lem_attractivity_plus`,
  `lem_attractivity`), generalized to arbitrary sublevel thresholds `0 ≤ c < dDiff D 1 0 / 2`.

## Formalization Notes

* Line 761: defines `\mathcal{S}` inside the ambient state space `\mathcal{Z}
  = ℝ³ × ℝ³` rather than on the invariant submanifold `tangentSphere` ($T\mathbb{S}^2$). In `ℝ³ ×
  ℝ³`, the radial segment `s ↦ (s • e₀, 0)` connects the unstable origin `(0, 0)` to `eqMinus 0`
  within `{z | freeEnergy 0 D η z ≤ dDiff D 1 0 / 3}`, so the ambient connected component is not
  attracted to `eqMinus 0`. Witness: `erratum_lem_attractivity_off_tangentSphere_witness`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Dynamics.InertialLLG

/-! ### 1. Zero-Field Sublevel Regions and Hemispheric Basins on $T\mathbb{S}^2$ -/

section Basins

/-- Zero-field energy sublevel set `tangentSphere ∩ {z | freeEnergy 0 D η z ≤ c}`
(repairing  by restricting to `tangentSphere`). -/
noncomputable def sublevelRegion (D : Fin 3 → ℝ) (η c : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  tangentSphere ∩ {z | freeEnergy 0 D η z ≤ c}

lemma sublevelRegion_def (D : Fin 3 → ℝ) (η c : ℝ) :
    sublevelRegion D η c = tangentSphere ∩ {z | freeEnergy 0 D η z ≤ c} := rfl

@[simp, grind =]
theorem mem_sublevelRegion_iff {D : Fin 3 → ℝ} {η c : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ sublevelRegion D η c ↔ z ∈ tangentSphere ∧ freeEnergy 0 D η z ≤ c := Iff.rfl

/-- Positive easy-axis hemisphere sublevel `sublevelRegion D η c ∩ {z | 0 < z.1 0}`. -/
noncomputable def basinPlus (D : Fin 3 → ℝ) (η c : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  sublevelRegion D η c ∩ {z | 0 < z.1 0}

lemma basinPlus_def (D : Fin 3 → ℝ) (η c : ℝ) :
    basinPlus D η c = sublevelRegion D η c ∩ {z | 0 < z.1 0} := rfl

@[simp, grind =]
theorem mem_basinPlus_iff {D : Fin 3 → ℝ} {η c : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ basinPlus D η c ↔ z ∈ tangentSphere ∧ freeEnergy 0 D η z ≤ c ∧ 0 < z.1 0 :=
  and_assoc

/-- Negative easy-axis hemisphere sublevel `sublevelRegion D η c ∩ {z | z.1 0 < 0}`. -/
noncomputable def basinMinus (D : Fin 3 → ℝ) (η c : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  sublevelRegion D η c ∩ {z | z.1 0 < 0}

lemma basinMinus_def (D : Fin 3 → ℝ) (η c : ℝ) :
    basinMinus D η c = sublevelRegion D η c ∩ {z | z.1 0 < 0} := rfl

@[simp, grind =]
theorem mem_basinMinus_iff {D : Fin 3 → ℝ} {η c : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ basinMinus D η c ↔ z ∈ tangentSphere ∧ freeEnergy 0 D η z ≤ c ∧ z.1 0 < 0 :=
  and_assoc

/-- Canonical  region `S := sublevelRegion D η (dDiff D 1 0 / 3)` on
`tangentSphere`. -/
noncomputable def attractivityRegion (D : Fin 3 → ℝ) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  sublevelRegion D η (dDiff D 1 0 / 3)

lemma attractivityRegion_def (D : Fin 3 → ℝ) (η : ℝ) :
    attractivityRegion D η = sublevelRegion D η (dDiff D 1 0 / 3) := rfl

@[simp, grind =]
theorem mem_attractivityRegion_iff {D : Fin 3 → ℝ} {η : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ attractivityRegion D η ↔ z ∈ tangentSphere ∧ freeEnergy 0 D η z ≤ dDiff D 1 0 / 3 :=
  Iff.rfl

/-- Target connected component `S⁻ := connectedComponentIn (attractivityRegion D η) (eqMinus 0)`. -/
noncomputable def attractivityMinus (D : Fin 3 → ℝ) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  connectedComponentIn (attractivityRegion D η) (eqMinus 0)

lemma attractivityMinus_def (D : Fin 3 → ℝ) (η : ℝ) :
    attractivityMinus D η = connectedComponentIn (attractivityRegion D η) (eqMinus 0) := rfl

/-- Initial connected component `S⁺ := connectedComponentIn (attractivityRegion D η) (eqPlus 0)`. -/
noncomputable def attractivityPlus (D : Fin 3 → ℝ) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  connectedComponentIn (attractivityRegion D η) (eqPlus 0)

lemma attractivityPlus_def (D : Fin 3 → ℝ) (η : ℝ) :
    attractivityPlus D η = connectedComponentIn (attractivityRegion D η) (eqPlus 0) := rfl

/-- Coercive lower bound on `freeEnergy 0 D η` along `tangentSphere` under `IsEasyAxis D` and
`0 ≤ η`. -/
theorem zeroField_freeEnergy_ge_anisotropy {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η : ℝ} (hη : 0 ≤ η) {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ tangentSphere) :
    (dDiff D 1 0 / 2) * (z.1 1 ^ 2 + z.1 2 ^ 2) + (η / 2) * ‖z.2‖ ^ 2 ≤ freeEnergy 0 D η z := by
  have hm1 : ‖z.1‖ = 1 := (mem_tangentSphere_iff.mp hz).1
  rw [freeEnergy_def, zeroField_potentialEnergy_eq hm1, dDiff_def]
  have hdiff : D 1 - D 0 ≤ D 2 - D 0 := by linarith [hD.2]
  have hle : (D 1 - D 0) * z.1 2 ^ 2 ≤ (D 2 - D 0) * z.1 2 ^ 2 :=
    mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
  have hkin : 0 ≤ (η / 2) * ‖z.2‖ ^ 2 := by positivity
  linarith

/-- Any state in `sublevelRegion D η c` with `c < dDiff D 1 0 / 2` avoids the equator
`z.1 0 = 0`. -/
theorem firstCoord_ne_zero_of_mem_sublevelRegion {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 ≤ η) (hc : c < dDiff D 1 0 / 2)
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ sublevelRegion D η c) : z.1 0 ≠ 0 := by
  have hz_ts : z ∈ tangentSphere := hz.1
  have hm1 : ‖z.1‖ = 1 := (mem_tangentSphere_iff.mp hz_ts).1
  have hge := zeroField_freeEnergy_ge_anisotropy hD hη hz_ts
  have hkin : 0 ≤ (η / 2) * ‖z.2‖ ^ 2 := by positivity
  have hdpos : 0 < dDiff D 1 0 / 2 := half_pos (dDiff_pos_of_lt hD (by decide))
  have hfe : freeEnergy 0 D η z ≤ c := hz.2
  have hmul_lt : (dDiff D 1 0 / 2) * (z.1 1 ^ 2 + z.1 2 ^ 2) < dDiff D 1 0 / 2 :=
    lt_of_le_of_lt (by linarith) hc
  have hsum_lt : z.1 1 ^ 2 + z.1 2 ^ 2 < 1 := by
    nlinarith
  have hnorm_sq : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq z.1
    rw [hm1, one_pow, Fin.sum_univ_three] at h
    linarith
  intro hz0
  rw [hz0] at hnorm_sq
  linarith

/-- Decomposition of `sublevelRegion D η c` into disjoint positive and negative basins for
`c < dDiff D 1 0 / 2`. -/
theorem sublevelRegion_eq_basinPlus_union_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 ≤ η) (hc : c < dDiff D 1 0 / 2) :
    sublevelRegion D η c = basinPlus D η c ∪ basinMinus D η c := by
  ext z
  simp only [mem_union, mem_basinPlus_iff, mem_basinMinus_iff, mem_sublevelRegion_iff,
    mem_tangentSphere_iff]
  constructor
  · intro hz
    have hne := firstCoord_ne_zero_of_mem_sublevelRegion hD hη hc hz
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact Or.inr ⟨hz.1, hz.2, hneg⟩
    · exact Or.inl ⟨hz.1, hz.2, hpos⟩
  · rintro (⟨hts, hle, _⟩ | ⟨hts, hle, _⟩) <;> exact ⟨hts, hle⟩

theorem disjoint_basinPlus_basinMinus (D : Fin 3 → ℝ) (η c : ℝ) :
    Disjoint (basinPlus D η c) (basinMinus D η c) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_gt (mem_basinPlus_iff.mp h1).2.2 (mem_basinMinus_iff.mp h2).2.2

theorem isClosed_sublevelRegion (D : Fin 3 → ℝ) (η c : ℝ) : IsClosed (sublevelRegion D η c) :=
  isClosed_tangentSphere.inter (isClosed_le (continuous_freeEnergy 0 D η) continuous_const)

theorem isClosed_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η c : ℝ}
    (hη : 0 ≤ η) (hc : c < dDiff D 1 0 / 2) : IsClosed (basinMinus D η c) := by
  have heq : basinMinus D η c = sublevelRegion D η c ∩ {z | z.1 0 ≤ 0} := by
    ext z
    simp only [mem_basinMinus_iff, mem_inter_iff, mem_sublevelRegion_iff, mem_tangentSphere_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3.le⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
    have hne := firstCoord_ne_zero_of_mem_sublevelRegion hD hη hc ⟨h1, h2⟩
    exact ⟨h1, h2, lt_of_le_of_ne h3 hne⟩
  rw [heq]
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst
  exact (isClosed_sublevelRegion D η c).inter (isClosed_le hcont continuous_const)

theorem isClosed_basinPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η c : ℝ}
    (hη : 0 ≤ η) (hc : c < dDiff D 1 0 / 2) : IsClosed (basinPlus D η c) := by
  have heq : basinPlus D η c = sublevelRegion D η c ∩ {z | 0 ≤ z.1 0} := by
    ext z
    simp only [mem_basinPlus_iff, mem_inter_iff, mem_sublevelRegion_iff, mem_tangentSphere_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3.le⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
    have hne := firstCoord_ne_zero_of_mem_sublevelRegion hD hη hc ⟨h1, h2⟩
    exact ⟨h1, h2, lt_of_le_of_ne h3 hne.symm⟩
  rw [heq]
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst
  exact (isClosed_sublevelRegion D η c).inter (isClosed_le continuous_const hcont)

/-- Compactness of `sublevelRegion D η c` for `0 < η`. -/
theorem isCompact_sublevelRegion {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η : ℝ} (hη : 0 < η)
    (c : ℝ) : IsCompact (sublevelRegion D η c) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let R : ℝ := max 1 (Real.sqrt (max ((2 / η) * c) 0))
  have hsub : sublevelRegion D η c ⊆ closedBall (0 : Z) R := fun z hz ↦ by
    have hm1 : ‖z.1‖ = 1 := (mem_tangentSphere_iff.mp hz.1).1
    have hpot_nn : 0 ≤ potentialEnergy 0 D z.1 := by
      have h := potentialEnergy_ge_neg_norm_of_isEasyAxis (ha := 0) hD
        (mem_sphere_zero_iff_norm.mpr hm1)
      simpa using h
    have hkin : (η / 2) * ‖z.2‖ ^ 2 ≤ c := by
      have hfe : freeEnergy 0 D η z ≤ c := hz.2
      rw [freeEnergy_def] at hfe
      linarith
    have hv_sq : ‖z.2‖ ^ 2 ≤ (2 / η) * c := by
      have hmul := mul_le_mul_of_nonneg_left hkin (by positivity : 0 ≤ 2 / η)
      have heq : (2 / η) * ((η / 2) * ‖z.2‖ ^ 2) = ‖z.2‖ ^ 2 := by field_simp [hη.ne']
      linarith
    have hv_le : ‖z.2‖ ≤ Real.sqrt (max ((2 / η) * c) 0) :=
      Real.le_sqrt_of_sq_le (hv_sq.trans (le_max_left _ _))
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hm1.le.trans (le_max_left _ _)) (hv_le.trans (le_max_right _ _))
  exact (isCompact_closedBall (0 : Z) R).of_isClosed_subset (isClosed_sublevelRegion D η c) hsub

theorem isCompact_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η c : ℝ}
    (hη : 0 < η) (hc : c < dDiff D 1 0 / 2) : IsCompact (basinMinus D η c) :=
  (isCompact_sublevelRegion hD hη c).of_isClosed_subset (isClosed_basinMinus hD hη.le hc)
    inter_subset_left

theorem isCompact_basinPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η c : ℝ}
    (hη : 0 < η) (hc : c < dDiff D 1 0 / 2) : IsCompact (basinPlus D η c) :=
  (isCompact_sublevelRegion hD hη c).of_isClosed_subset (isClosed_basinPlus hD hη.le hc)
    inter_subset_left

/-- Zero-field free energy of `eqMinus 0` vanishes. -/
@[simp]
theorem freeEnergy_zero_eqMinus (D : Fin 3 → ℝ) (η : ℝ) :
    freeEnergy 0 D η (eqMinus 0) = 0 := by
  rw [eqMinus_def, eqPoint_def, freeEnergy_mk_zero, show (-1 : ℝ) •
    EuclideanSpace.basisFun (Fin 3) ℝ 0 = -(EuclideanSpace.basisFun (Fin 3) ℝ 0) by simp,
    potentialEnergy_neg_basisFun]
  simp

/-- Zero-field free energy of `eqPlus 0` vanishes. -/
@[simp]
theorem freeEnergy_zero_eqPlus (D : Fin 3 → ℝ) (η : ℝ) :
    freeEnergy 0 D η (eqPlus 0) = 0 := by
  rw [eqPlus_def, eqPoint_def, freeEnergy_mk_zero, one_smul, potentialEnergy_basisFun]
  simp

theorem eqMinus_mem_basinMinus (D : Fin 3 → ℝ) {η c : ℝ} (hc : 0 ≤ c) :
    eqMinus 0 ∈ basinMinus D η c := by
  refine mem_basinMinus_iff.mpr ⟨eqMinus_mem_tangentSphere 0, by simp [hc], ?_⟩
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

theorem eqPlus_mem_basinPlus (D : Fin 3 → ℝ) {η c : ℝ} (hc : 0 ≤ c) :
    eqPlus 0 ∈ basinPlus D η c := by
  refine mem_basinPlus_iff.mpr ⟨eqPlus_mem_tangentSphere 0, by simp [hc], ?_⟩
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private noncomputable def linearRadialArc
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (sgn : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  let eTarget : EuclideanSpace ℝ (Fin 3) := sgn • EuclideanSpace.basisFun (Fin 3) ℝ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (1 - s) • z₀.1 + s • eTarget
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (z₀.1, (1 - s) • z₀.2)
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (‖u s‖⁻¹ • u s, 0)
  (γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1)

private lemma linearRadialArc_props {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η c : ℝ}
    (hη : 0 ≤ η) {z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz₀_ts : z₀ ∈ tangentSphere) (hz₀_fe : freeEnergy 0 D η z₀ ≤ c)
    (sgn : ℝ) (hsgn_sq : sgn ^ 2 = 1) (hsgn_pos : 0 < sgn * z₀.1 0) :
    IsConnected (linearRadialArc z₀ sgn) ∧
      (∀ z ∈ linearRadialArc z₀ sgn, z ∈ sublevelRegion D η c ∧ 0 < sgn * z.1 0) ∧
      z₀ ∈ linearRadialArc z₀ sgn ∧
      (sgn • EuclideanSpace.basisFun (Fin 3) ℝ 0, (0 : EuclideanSpace ℝ (Fin 3))) ∈
        linearRadialArc z₀ sgn := by
  let eTarget : EuclideanSpace ℝ (Fin 3) := sgn • EuclideanSpace.basisFun (Fin 3) ℝ 0
  let zMid : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (z₀.1, 0)
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (1 - s) • z₀.1 + s • eTarget
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (z₀.1, (1 - s) • z₀.2)
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (‖u s‖⁻¹ • u s, 0)
  change IsConnected ((γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1)) ∧
    (∀ z ∈ (γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1), z ∈ sublevelRegion D η c ∧ 0 < sgn * z.1 0) ∧
    z₀ ∈ (γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1) ∧
    (eTarget, (0 : EuclideanSpace ℝ (Fin 3))) ∈ (γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1)
  have hm1 : ‖z₀.1‖ = 1 := (mem_tangentSphere_iff.mp hz₀_ts).1
  have hmv : ⟪z₀.1, z₀.2⟫_ℝ = 0 := (mem_tangentSphere_iff.mp hz₀_ts).2
  have he1 : ‖eTarget‖ = 1 := by
    dsimp only [eTarget]
    rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0, mul_one]
    nlinarith [abs_nonneg sgn, sq_abs sgn, hsgn_sq]
  have he_inner : ⟪z₀.1, eTarget⟫_ℝ = sgn * z₀.1 0 := by
    dsimp only [eTarget]
    rw [inner_smul_right, EuclideanSpace.inner_basisFun_real]
  have hu_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < sgn * u s 0 := fun s hs ↦ by
    dsimp only [u, eTarget]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    have hterm1 : 0 ≤ (1 - s) * (sgn * z₀.1 0) :=
      mul_nonneg (sub_nonneg.mpr hs.2) hsgn_pos.le
    have hsum : sgn * ((1 - s) * z₀.1 0 + s * (sgn * 1)) =
        (1 - s) * (sgn * z₀.1 0) + s * sgn ^ 2 := by
      ring
    change 0 < sgn * ((1 - s) * z₀.1 0 + s * (sgn * 1))
    rw [hsum, hsgn_sq, mul_one]
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · linarith
    · have hpos1 : 0 < (1 - s) * (sgn * z₀.1 0) := mul_pos (sub_pos.mpr hs_lt) hsgn_pos
      linarith [hs.1]
  have hu_ne : ∀ s ∈ Icc (0 : ℝ) 1, u s ≠ 0 := fun s hs heq ↦ by
    have h0 := hu_pos s hs
    have hval : (u s).ofLp 0 = 0 := by rw [heq]; rfl
    change 0 < sgn * (u s).ofLp 0 at h0
    rw [hval, mul_zero] at h0
    exact lt_irrefl 0 h0
  have hu_sq_ge : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) ^ 2 ≤ ‖u s‖ ^ 2 := fun s hs ↦ by
    have hinner_uu : ‖u s‖ ^ 2 =
        (1 - s) ^ 2 * ‖z₀.1‖ ^ 2 + 2 * (1 - s) * s * ⟪z₀.1, eTarget⟫_ℝ + s ^ 2 * ‖eTarget‖ ^ 2 := by
      dsimp only [u]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hinner_uu, hm1, he1, he_inner, one_pow, mul_one, mul_one]
    have hcross : 0 ≤ 2 * (1 - s) * s * (sgn * z₀.1 0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)) hs.1) hsgn_pos.le
    linarith [sq_nonneg s]
  have hγ₁_cont : ContinuousOn γ₁ (Icc 0 1) :=
    (continuous_const.prodMk
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hγ₂_cont : ContinuousOn γ₂ (Icc 0 1) := by
    refine ContinuousOn.prodMk ?_ continuousOn_const
    exact ((hu_cont.norm.inv₀ fun s hs ↦ norm_ne_zero_iff.mpr (hu_ne s hs)).smul hu_cont)
  have hC₁ : IsConnected (γ₁ '' Icc 0 1) := (isConnected_Icc zero_le_one).image γ₁ hγ₁_cont
  have hC₂ : IsConnected (γ₂ '' Icc 0 1) := (isConnected_Icc zero_le_one).image γ₂ hγ₂_cont
  have hmid₁ : zMid ∈ γ₁ '' Icc 0 1 := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ₁, zMid]⟩
  have hmid₂ : zMid ∈ γ₂ '' Icc 0 1 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ₂, u, hm1, zMid]⟩
  have hconn : IsConnected ((γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1)) :=
    ⟨⟨zMid, Or.inl hmid₁⟩, hC₁.isPreconnected.union zMid hmid₁ hmid₂ hC₂.isPreconnected⟩
  have hmem : ∀ z ∈ (γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1),
      z ∈ sublevelRegion D η c ∧ 0 < sgn * z.1 0 := by
    rintro z (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · have hsq_le : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have hfe_le : freeEnergy 0 D η (γ₁ s) ≤ c := by
        dsimp only [γ₁]
        rw [freeEnergy_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : (η / 2) * ((1 - s) ^ 2 * ‖z₀.2‖ ^ 2) ≤ (η / 2) * ‖z₀.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hsq_le) (by positivity)
        have h2 : freeEnergy 0 D η z₀ = (η / 2) * ‖z₀.2‖ ^ 2 + potentialEnergy 0 D z₀.1 :=
          freeEnergy_def _ _ _ _
        linarith
      refine ⟨⟨mem_tangentSphere_iff.mpr ⟨hm1, by rw [inner_smul_right, hmv, mul_zero]⟩, hfe_le⟩,
        hsgn_pos⟩
    · have hnorm_pos : 0 < ‖u s‖ := norm_pos_iff.mpr (hu_ne s hs)
      have hnorm_γ₂ : ‖(γ₂ s).1‖ = 1 := by
        dsimp only [γ₂]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      have hsq_pos : 0 < ‖u s‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have hratio_le : (1 - s) ^ 2 / ‖u s‖ ^ 2 ≤ 1 := (div_le_one hsq_pos).mpr (hu_sq_ge s hs)
      have hcomp_sq (k : Fin 3) (hk : k = 1 ∨ k = 2) :
          (γ₂ s).1 k ^ 2 = ((1 - s) ^ 2 / ‖u s‖ ^ 2) * z₀.1 k ^ 2 := by
        have hek : eTarget k = 0 := by
          dsimp only [eTarget]
          rcases hk with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
        dsimp only [γ₂, u]
        rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, hek, mul_zero, add_zero]
        ring
      have hfe_le : freeEnergy 0 D η (γ₂ s) ≤ c := by
        dsimp only [γ₂]
        rw [freeEnergy_mk_zero, zeroField_potentialEnergy_eq (by
          simpa [γ₂] using hnorm_γ₂)]
        have h1_le : (γ₂ s).1 1 ^ 2 ≤ z₀.1 1 ^ 2 := by
          rw [hcomp_sq 1 (Or.inl rfl)]
          exact mul_le_of_le_one_left (sq_nonneg _) hratio_le
        have h2_le : (γ₂ s).1 2 ^ 2 ≤ z₀.1 2 ^ 2 := by
          rw [hcomp_sq 2 (Or.inr rfl)]
          exact mul_le_of_le_one_left (sq_nonneg _) hratio_le
        have hpot0 : (1 / 2 : ℝ) * ((D 1 - D 0) * z₀.1 1 ^ 2 + (D 2 - D 0) * z₀.1 2 ^ 2) ≤
            freeEnergy 0 D η z₀ := by
          rw [← zeroField_potentialEnergy_eq hm1, freeEnergy_def]
          nlinarith [hη, sq_nonneg ‖z₀.2‖]
        have hd1 : 0 < D 1 - D 0 := dDiff_pos_of_lt hD (by decide)
        have hd2 : 0 < D 2 - D 0 := dDiff_pos_of_lt hD (by decide)
        have hmul1 : (D 1 - D 0) * (γ₂ s).1 1 ^ 2 ≤ (D 1 - D 0) * z₀.1 1 ^ 2 :=
          mul_le_mul_of_nonneg_left h1_le hd1.le
        have hmul2 : (D 2 - D 0) * (γ₂ s).1 2 ^ 2 ≤ (D 2 - D 0) * z₀.1 2 ^ 2 :=
          mul_le_mul_of_nonneg_left h2_le hd2.le
        change (1 / 2 : ℝ) * ((D 1 - D 0) * (γ₂ s).1 1 ^ 2 + (D 2 - D 0) * (γ₂ s).1 2 ^ 2) ≤ c
        linarith
      refine ⟨⟨mem_tangentSphere_iff.mpr ⟨hnorm_γ₂, inner_zero_right _⟩, hfe_le⟩, ?_⟩
      dsimp only [γ₂]
      rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
      exact mul_pos (inv_pos.mpr hnorm_pos) (hu_pos s hs)
  refine ⟨hconn, hmem, Or.inl ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ₁]⟩,
    Or.inr ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩⟩
  simp [γ₂, u, he1]

/-- Exact characterization of the connected component of `eqMinus 0` inside
`sublevelRegion D η c` for `0 ≤ c < dDiff D 1 0 / 2`. -/
theorem connectedComponentIn_sublevelRegion_eqMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 ≤ η) (hc0 : 0 ≤ c) (hc : c < dDiff D 1 0 / 2) :
    connectedComponentIn (sublevelRegion D η c) (eqMinus 0) = basinMinus D η c := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Uneg : Set Z := {z | z.1 0 < 0}
  let Upos : Set Z := {z | 0 < z.1 0}
  have hcont : Continuous fun z : Z ↦ z.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst
  have hUneg_open : IsOpen Uneg := isOpen_lt hcont continuous_const
  have hUpos_open : IsOpen Upos := isOpen_lt continuous_const hcont
  have heqM_mem : eqMinus 0 ∈ basinMinus D η c := eqMinus_mem_basinMinus D hc0
  have heqM_sub : eqMinus 0 ∈ sublevelRegion D η c := heqM_mem.1
  apply Set.Subset.antisymm
  · have hcc_pre : IsPreconnected (connectedComponentIn (sublevelRegion D η c) (eqMinus 0)) :=
      isPreconnected_connectedComponentIn
    have hcc_sub_S : connectedComponentIn (sublevelRegion D η c) (eqMinus 0) ⊆
        sublevelRegion D η c :=
      connectedComponentIn_subset _ _
    have hS_union : sublevelRegion D η c ⊆ Uneg ∪ Upos := by
      intro z hz
      rw [sublevelRegion_eq_basinPlus_union_basinMinus hD hη hc] at hz
      rcases hz with hpos | hneg
      · exact Or.inr hpos.2
      · exact Or.inl hneg.2
    have hcc_sub_Uneg : connectedComponentIn (sublevelRegion D η c) (eqMinus 0) ⊆ Uneg :=
      hcc_pre.subset_left_of_subset_union hUneg_open hUpos_open
        (Set.disjoint_left.mpr fun z h1 h2 ↦
          lt_asymm (show 0 < z.1 0 from h2) (show z.1 0 < 0 from h1))
        (hcc_sub_S.trans hS_union)
        ⟨eqMinus 0, mem_connectedComponentIn heqM_sub, heqM_mem.2⟩
    intro z hz
    exact ⟨hcc_sub_S hz, hcc_sub_Uneg hz⟩
  · intro z₀ hz₀
    have hz₀_lt : z₀.1 0 < 0 := hz₀.2
    obtain ⟨hconn, hmem, hz₀_in, he_in⟩ :=
      linearRadialArc_props hD hη hz₀.1.1 hz₀.1.2 (-1) (by norm_num) (by linarith)
    have he_eq : ((-1 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
        (0 : EuclideanSpace ℝ (Fin 3))) = eqMinus 0 := by
      rw [eqMinus_def, eqPoint_def]
    rw [he_eq] at he_in
    have hsub : linearRadialArc z₀ (-1) ⊆ sublevelRegion D η c := fun z hz ↦ (hmem z hz).1
    exact hconn.isPreconnected.subset_connectedComponentIn he_in hsub hz₀_in

/-- Exact characterization of the connected component of `eqPlus 0` inside
`sublevelRegion D η c` for `0 ≤ c < dDiff D 1 0 / 2`. -/
theorem connectedComponentIn_sublevelRegion_eqPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 ≤ η) (hc0 : 0 ≤ c) (hc : c < dDiff D 1 0 / 2) :
    connectedComponentIn (sublevelRegion D η c) (eqPlus 0) = basinPlus D η c := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Uneg : Set Z := {z | z.1 0 < 0}
  let Upos : Set Z := {z | 0 < z.1 0}
  have hcont : Continuous fun z : Z ↦ z.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst
  have hUneg_open : IsOpen Uneg := isOpen_lt hcont continuous_const
  have hUpos_open : IsOpen Upos := isOpen_lt continuous_const hcont
  have heqP_mem : eqPlus 0 ∈ basinPlus D η c := eqPlus_mem_basinPlus D hc0
  have heqP_sub : eqPlus 0 ∈ sublevelRegion D η c := heqP_mem.1
  apply Set.Subset.antisymm
  · have hcc_pre : IsPreconnected (connectedComponentIn (sublevelRegion D η c) (eqPlus 0)) :=
      isPreconnected_connectedComponentIn
    have hcc_sub_S : connectedComponentIn (sublevelRegion D η c) (eqPlus 0) ⊆
        sublevelRegion D η c :=
      connectedComponentIn_subset _ _
    have hS_union : sublevelRegion D η c ⊆ Upos ∪ Uneg := by
      intro z hz
      rw [sublevelRegion_eq_basinPlus_union_basinMinus hD hη hc] at hz
      rcases hz with hpos | hneg
      · exact Or.inl hpos.2
      · exact Or.inr hneg.2
    have hcc_sub_Upos : connectedComponentIn (sublevelRegion D η c) (eqPlus 0) ⊆ Upos :=
      hcc_pre.subset_left_of_subset_union hUpos_open hUneg_open
        (Set.disjoint_left.mpr fun z h1 h2 ↦
          lt_asymm (show 0 < z.1 0 from h1) (show z.1 0 < 0 from h2))
        (hcc_sub_S.trans hS_union)
        ⟨eqPlus 0, mem_connectedComponentIn heqP_sub, heqP_mem.2⟩
    intro z hz
    exact ⟨hcc_sub_S hz, hcc_sub_Upos hz⟩
  · intro z₀ hz₀
    have hz₀_gt : 0 < z₀.1 0 := hz₀.2
    obtain ⟨hconn, hmem, hz₀_in, he_in⟩ :=
      linearRadialArc_props hD hη hz₀.1.1 hz₀.1.2 1 (by norm_num) (by linarith)
    have he_eq : ((1 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
        (0 : EuclideanSpace ℝ (Fin 3))) = eqPlus 0 := by
      rw [eqPlus_def, eqPoint_def]
    rw [he_eq] at he_in
    have hsub : linearRadialArc z₀ 1 ⊆ sublevelRegion D η c := fun z hz ↦ (hmem z hz).1
    exact hconn.isPreconnected.subset_connectedComponentIn he_in hsub hz₀_in

theorem isConnected_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η c : ℝ}
    (hη : 0 ≤ η) (hc0 : 0 ≤ c) (hc : c < dDiff D 1 0 / 2) :
    IsConnected (basinMinus D η c) := by
  rw [← connectedComponentIn_sublevelRegion_eqMinus hD hη hc0 hc]
  exact ⟨⟨eqMinus 0, mem_connectedComponentIn (eqMinus_mem_basinMinus D hc0).1⟩,
    isPreconnected_connectedComponentIn⟩

theorem isConnected_basinPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η c : ℝ}
    (hη : 0 ≤ η) (hc0 : 0 ≤ c) (hc : c < dDiff D 1 0 / 2) :
    IsConnected (basinPlus D η c) := by
  rw [← connectedComponentIn_sublevelRegion_eqPlus hD hη hc0 hc]
  exact ⟨⟨eqPlus 0, mem_connectedComponentIn (eqPlus_mem_basinPlus D hc0).1⟩,
    isPreconnected_connectedComponentIn⟩

/-- Identification `attractivityMinus D η = basinMinus D η (dDiff D 1 0 / 3)`. -/
theorem attractivityMinus_eq_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η : ℝ} (hη : 0 ≤ η) :
    attractivityMinus D η = basinMinus D η (dDiff D 1 0 / 3) := by
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  exact connectedComponentIn_sublevelRegion_eqMinus hD hη (by positivity) (by linarith)

/-- Identification `attractivityPlus D η = basinPlus D η (dDiff D 1 0 / 3)`. -/
theorem attractivityPlus_eq_basinPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {η : ℝ} (hη : 0 ≤ η) :
    attractivityPlus D η = basinPlus D η (dDiff D 1 0 / 3) := by
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  exact connectedComponentIn_sublevelRegion_eqPlus hD hη (by positivity) (by linarith)

end Basins

/-! ### 2. Positive-Definiteness, Forward Invariance, LaSalle Attractivity, and Stability -/

section AttractivityAndStability

/-- Zero-field free energy is strictly positive on `basinMinus D η c \ {eqMinus 0}` when
`IsEasyAxis D` and `0 < η`. -/
theorem freeEnergy_pos_of_mem_basinMinus_ne {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 < η) {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ basinMinus D η c) (hne : p ≠ eqMinus 0) : 0 < freeEnergy 0 D η p := by
  have hm1 : ‖p.1‖ = 1 := (mem_tangentSphere_iff.mp hp.1.1).1
  have hge := zeroField_freeEnergy_ge_anisotropy hD hη.le hp.1.1
  have hdpos : 0 < dDiff D 1 0 / 2 := half_pos (dDiff_pos_of_lt hD (by decide))
  have hnn : 0 ≤ freeEnergy 0 D η p := by
    have hterm1 : 0 ≤ (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) := by positivity
    have hterm2 : 0 ≤ (η / 2) * ‖p.2‖ ^ 2 := by positivity
    linarith
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hne ?_)
  rw [h0] at hge
  have hsum_zero : (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) = 0 := by nlinarith [sq_nonneg ‖p.2‖]
  have hv_zero : (η / 2) * ‖p.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
  have hp12 : p.1 1 ^ 2 + p.1 2 ^ 2 = 0 := (mul_eq_zero.mp hsum_zero).resolve_left hdpos.ne'
  have hp1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
  have hp2 : p.1 2 = 0 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
  have hvp : p.2 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hv_zero).resolve_left (half_pos hη).ne'))
  have hnorm_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [hm1, one_pow, Fin.sum_univ_three] at h
    linarith
  have hp0_sq : p.1 0 ^ 2 = 1 := by linarith
  have hp0_lt : p.1 0 < 0 := hp.2
  have hp0 : p.1 0 = -1 := by
    rcases sq_eq_one_iff.mp hp0_sq with hpos | hneg
    · linarith
    · exact hneg
  refine Prod.ext (PiLp.ext fun j ↦ ?_) hvp
  fin_cases j <;> simp [hp0, hp1, hp2, eqMinus_fst, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single]

/-- Zero-field free energy is strictly positive on `basinPlus D η c \ {eqPlus 0}` when
`IsEasyAxis D` and `0 < η`. -/
theorem freeEnergy_pos_of_mem_basinPlus_ne {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 < η) {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ basinPlus D η c) (hne : p ≠ eqPlus 0) : 0 < freeEnergy 0 D η p := by
  have hm1 : ‖p.1‖ = 1 := (mem_tangentSphere_iff.mp hp.1.1).1
  have hge := zeroField_freeEnergy_ge_anisotropy hD hη.le hp.1.1
  have hdpos : 0 < dDiff D 1 0 / 2 := half_pos (dDiff_pos_of_lt hD (by decide))
  have hnn : 0 ≤ freeEnergy 0 D η p := by
    have hterm1 : 0 ≤ (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) := by positivity
    have hterm2 : 0 ≤ (η / 2) * ‖p.2‖ ^ 2 := by positivity
    linarith
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hne ?_)
  rw [h0] at hge
  have hsum_zero : (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) = 0 := by nlinarith [sq_nonneg ‖p.2‖]
  have hv_zero : (η / 2) * ‖p.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
  have hp12 : p.1 1 ^ 2 + p.1 2 ^ 2 = 0 := (mul_eq_zero.mp hsum_zero).resolve_left hdpos.ne'
  have hp1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
  have hp2 : p.1 2 = 0 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
  have hvp : p.2 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hv_zero).resolve_left (half_pos hη).ne'))
  have hnorm_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [hm1, one_pow, Fin.sum_univ_three] at h
    linarith
  have hp0_sq : p.1 0 ^ 2 = 1 := by linarith
  have hp0_gt : 0 < p.1 0 := hp.2
  have hp0 : p.1 0 = 1 := by
    rcases sq_eq_one_iff.mp hp0_sq with hpos | hneg
    · exact hpos
    · linarith
  refine Prod.ext (PiLp.ext fun j ↦ ?_) hvp
  fin_cases j <;> simp [hp0, hp1, hp2, eqPlus_fst, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single]

/-- Unique zero-field equilibrium inside `basinMinus D η c` is `eqMinus 0`. -/
theorem eqMinus_unique_zeroField_eq_in_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η c : ℝ} (hη : η ≠ 0) (hc : c < dDiff D 1 0 / 2)
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ basinMinus D η c) (heq : illgSixDRHS 0 D α η p = 0) : p = eqMinus 0 := by
  rcases (isEquilibrium_zeroField_tangentSphere_iff hD hη hp.1.1).mp heq with ⟨hv0, j, hpj⟩
  have hj0 : j = 0 := by
    by_contra hj
    have hpot_ge : dDiff D 1 0 / 2 ≤ potentialEnergy 0 D p.1 := by
      have hj_pos : (1 : Fin 3) ≤ j := by
        fin_cases j <;> simp_all [Fin.le_iff_val_le_val]
      have hdiff : dDiff D 1 0 ≤ D j - D 0 := by
        rw [dDiff_def]
        exact sub_le_sub_right (hD.strictMono.monotone hj_pos) (D 0)
      rcases hpj with hpos | hneg
      · rw [hpos, potentialEnergy_basisFun, PiLp.zero_apply, sub_zero]; linarith
      · rw [hneg, potentialEnergy_neg_basisFun, PiLp.zero_apply, add_zero]; linarith
    have hfe : freeEnergy 0 D η p = potentialEnergy 0 D p.1 := by rw [freeEnergy_def, hv0]; simp
    have hfe_le : freeEnergy 0 D η p ≤ c := hp.1.2
    linarith
  subst hj0
  rcases hpj with hpos | hneg
  · exfalso
    have h0 : p.1 0 = 1 := by rw [hpos]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hp0_lt : p.1 0 < 0 := hp.2
    linarith
  · exact Prod.ext (hneg.trans (eqMinus_fst 0).symm) hv0

/-- Unique zero-field equilibrium inside `basinPlus D η c` is `eqPlus 0`. -/
theorem eqPlus_unique_zeroField_eq_in_basinPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η c : ℝ} (hη : η ≠ 0) (hc : c < dDiff D 1 0 / 2)
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ basinPlus D η c) (heq : illgSixDRHS 0 D α η p = 0) : p = eqPlus 0 := by
  rcases (isEquilibrium_zeroField_tangentSphere_iff hD hη hp.1.1).mp heq with ⟨hv0, j, hpj⟩
  have hj0 : j = 0 := by
    by_contra hj
    have hpot_ge : dDiff D 1 0 / 2 ≤ potentialEnergy 0 D p.1 := by
      have hj_pos : (1 : Fin 3) ≤ j := by
        fin_cases j <;> simp_all [Fin.le_iff_val_le_val]
      have hdiff : dDiff D 1 0 ≤ D j - D 0 := by
        rw [dDiff_def]
        exact sub_le_sub_right (hD.strictMono.monotone hj_pos) (D 0)
      rcases hpj with hpos | hneg
      · rw [hpos, potentialEnergy_basisFun, PiLp.zero_apply, sub_zero]; linarith
      · rw [hneg, potentialEnergy_neg_basisFun, PiLp.zero_apply, add_zero]; linarith
    have hfe : freeEnergy 0 D η p = potentialEnergy 0 D p.1 := by rw [freeEnergy_def, hv0]; simp
    have hfe_le : freeEnergy 0 D η p ≤ c := hp.1.2
    linarith
  subst hj0
  rcases hpj with hpos | hneg
  · exact Prod.ext (hpos.trans (eqPlus_fst 0).symm) hv0
  · exfalso
    have h0 : p.1 0 = -1 := by
      rw [hneg]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hp0_gt : 0 < p.1 0 := hp.2
    linarith

/-- Forward invariance of `basinMinus D η c` along any zero-field 6D iLLG solution with `0 ≤ α`,
`0 < η`, and `c < dDiff D 1 0 / 2`. -/
theorem basinMinus_forwardInvariant {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η c : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (hc : c < dDiff D 1 0 / 2)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ 0) D α η z) (hz0 : z 0 ∈ basinMinus D η c) :
    ∀ t ∈ Ici (0 : ℝ), z t ∈ basinMinus D η c := by
  have hinv := tangentSphere_invariant_of_isILLGSixDSol hz0.1.1 hz
  have hanti := antitoneOn_freeEnergy_of_isILLGSixDSol hα hη.ne' hz0.1.1 hz
  have hsub : ∀ t ∈ Ici (0 : ℝ), z t ∈ sublevelRegion D η c := fun t ht ↦
    ⟨hinv t ht, (hanti le_rfl ht ht).trans hz0.1.2⟩
  intro t ht
  refine ⟨hsub t ht, ?_⟩
  have hne := firstCoord_ne_zero_of_mem_sublevelRegion hD hη.le hc (hsub t ht)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact hneg
  · exfalso
    have hcont : ContinuousOn (fun s ↦ (z s).1 0) (Icc 0 t) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).comp_continuousOn
        (hz.1.mono Icc_subset_Ici_self)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (mem_Ici.mp ht) hcont ⟨hz0.2.le, hpos.le⟩
    exact firstCoord_ne_zero_of_mem_sublevelRegion hD hη.le hc
      (hsub s (mem_Ici.mpr hs.1)) hs0

/-- Forward invariance of `basinPlus D η c` along any zero-field 6D iLLG solution with `0 ≤ α`,
`0 < η`, and `c < dDiff D 1 0 / 2`. -/
theorem basinPlus_forwardInvariant {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η c : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (hc : c < dDiff D 1 0 / 2)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ 0) D α η z) (hz0 : z 0 ∈ basinPlus D η c) :
    ∀ t ∈ Ici (0 : ℝ), z t ∈ basinPlus D η c := by
  have hinv := tangentSphere_invariant_of_isILLGSixDSol hz0.1.1 hz
  have hanti := antitoneOn_freeEnergy_of_isILLGSixDSol hα hη.ne' hz0.1.1 hz
  have hsub : ∀ t ∈ Ici (0 : ℝ), z t ∈ sublevelRegion D η c := fun t ht ↦
    ⟨hinv t ht, (hanti le_rfl ht ht).trans hz0.1.2⟩
  intro t ht
  refine ⟨hsub t ht, ?_⟩
  have hne := firstCoord_ne_zero_of_mem_sublevelRegion hD hη.le hc (hsub t ht)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exfalso
    have hcont : ContinuousOn (fun s ↦ (z s).1 0) (Icc 0 t) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).comp_continuousOn
        (hz.1.mono Icc_subset_Ici_self)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (mem_Ici.mp ht) hcont ⟨hneg.le, hz0.2.le⟩
    exact firstCoord_ne_zero_of_mem_sublevelRegion hD hη.le hc
      (hsub s (mem_Ici.mpr hs.1)) hs0
  · exact hpos

private lemma zeroField_shiftedLimit_eq_const {D : Fin 3 → ℝ}
    {α η c : ℝ} (hα : 0 < α) (hη : 0 < η)
    {z_tilde : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hzt_sub : ∀ t ≥ 0, z_tilde t ∈ sublevelRegion D η c)
    (hzd : ∀ t ≥ 0, HasDerivAt z_tilde (illgSixDRHS 0 D α η (z_tilde t)) t)
    (hconst : ∀ t ≥ 0, freeEnergy 0 D η (z_tilde t) = freeEnergy 0 D η (z_tilde 0)) :
    ∀ t ≥ 0, illgSixDRHS 0 D α η (z_tilde t) = 0 := fun t ht ↦ by
  have hv_zero : ∀ s ≥ 0, (z_tilde s).2 = 0 := fun s hs ↦ by
    have hderiv_fe := hasDerivWithinAt_freeEnergy_of_tangentSphere (z := z_tilde) hη.ne'
      (hzt_sub s hs).1 (hzd s hs).hasDerivWithinAt
    have hderiv_const : HasDerivWithinAt (fun r ↦ freeEnergy 0 D η (z_tilde r)) 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (freeEnergy 0 D η (z_tilde 0))).congr
        (fun r hr ↦ hconst r (hs.trans (mem_Ici.mp hr))) (hconst s hs)
    have heq0 : -α * ‖(z_tilde s).2‖ ^ 2 = 0 :=
      (hderiv_fe.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
        (hderiv_const.derivWithin (uniqueDiffWithinAt_Ici s))
    have hnorm0 : ‖(z_tilde s).2‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp heq0 with hnegα | hn2
      · linarith
      · exact hn2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hvd_rhs : HasDerivWithinAt (fun s ↦ (z_tilde s).2)
      (illgSixDRHS 0 D α η (z_tilde t)).2 (Ici t) t :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt t (hzd t ht)).hasDerivWithinAt
  have hvd_zero : HasDerivWithinAt (fun s ↦ (z_tilde s).2) 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (0 : EuclideanSpace ℝ (Fin 3))).congr
      (fun s hs ↦ hv_zero s (ht.trans (mem_Ici.mp hs))) (hv_zero t ht)
  have hrhs_snd : (illgSixDRHS 0 D α η (z_tilde t)).2 = 0 :=
    (hvd_rhs.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (hvd_zero.derivWithin (uniqueDiffWithinAt_Ici t))
  exact Prod.ext (hv_zero t ht) hrhs_snd

/-- **Attractivity on `basinMinus D η c`**: for `IsEasyAxis D`, `0 < α`, `0 < η`, and
`c < dDiff D 1 0 / 2`, every zero-field solution starting in `basinMinus D η c` stays in
`basinMinus D η c` and converges to `eqMinus 0` as `t → +∞` (via
`Dynamics.tendsto_of_local_lasalle`). -/
theorem tendsto_eqMinus_of_mem_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η c : ℝ} (hα : 0 < α) (hη : 0 < η) (hc : c < dDiff D 1 0 / 2)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ 0) D α η z) (hz0 : z 0 ∈ basinMinus D η c) :
    Tendsto z atTop (𝓝 (eqMinus 0)) := by
  have hinv := basinMinus_forwardInvariant hD hα.le hη hc hz hz0
  have hanti := antitoneOn_freeEnergy_of_isILLGSixDSol hα.le hη.ne' hz0.1.1 hz
  refine PaperLib.Dynamics.tendsto_of_local_lasalle (isCompact_basinMinus hD hη hc)
    (continuous_illgSixDRHS 0 D α η).continuousOn hinv
    (fun t ht ↦ hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hz t ht)
    (continuous_freeEnergy 0 D η).continuousOn (freeEnergy_zero_eqMinus D η)
    (fun p hp hne ↦ freeEnergy_pos_of_mem_basinMinus_ne hD hη hp hne) hanti ?_
  intro z_tilde hzt_mem hzd hconst
  have h0 := zeroField_shiftedLimit_eq_const hα hη (fun t ht ↦ (hzt_mem t ht).1)
    hzd hconst 0 le_rfl
  have hz0_eq : z_tilde 0 = eqMinus 0 :=
    eqMinus_unique_zeroField_eq_in_basinMinus hD hη.ne' hc (hzt_mem 0 le_rfl) h0
  have hfe_zero : ∀ t ≥ 0, freeEnergy 0 D η (z_tilde t) = 0 := fun t ht ↦ by
    rw [hconst t ht, hz0_eq, freeEnergy_zero_eqMinus]
  have hzt_eq : ∀ t ≥ 0, z_tilde t = eqMinus 0 := fun t ht ↦ by
    by_contra hne
    linarith [freeEnergy_pos_of_mem_basinMinus_ne hD hη (hzt_mem t ht) hne, hfe_zero t ht]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hzt_eq t ht).symm⟩)

/-- **Attractivity on `basinPlus D η c`**: for `IsEasyAxis D`, `0 < α`, `0 < η`, and
`c < dDiff D 1 0 / 2`, every zero-field solution starting in `basinPlus D η c` stays in
`basinPlus D η c` and converges to `eqPlus 0` as `t → +∞`. -/
theorem tendsto_eqPlus_of_mem_basinPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η c : ℝ} (hα : 0 < α) (hη : 0 < η) (hc : c < dDiff D 1 0 / 2)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ 0) D α η z) (hz0 : z 0 ∈ basinPlus D η c) :
    Tendsto z atTop (𝓝 (eqPlus 0)) := by
  have hinv := basinPlus_forwardInvariant hD hα.le hη hc hz hz0
  have hanti := antitoneOn_freeEnergy_of_isILLGSixDSol hα.le hη.ne' hz0.1.1 hz
  refine PaperLib.Dynamics.tendsto_of_local_lasalle (isCompact_basinPlus hD hη hc)
    (continuous_illgSixDRHS 0 D α η).continuousOn hinv
    (fun t ht ↦ hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hz t ht)
    (continuous_freeEnergy 0 D η).continuousOn (freeEnergy_zero_eqPlus D η)
    (fun p hp hne ↦ freeEnergy_pos_of_mem_basinPlus_ne hD hη hp hne) hanti ?_
  intro z_tilde hzt_mem hzd hconst
  have h0 := zeroField_shiftedLimit_eq_const hα hη (fun t ht ↦ (hzt_mem t ht).1)
    hzd hconst 0 le_rfl
  have hz0_eq : z_tilde 0 = eqPlus 0 :=
    eqPlus_unique_zeroField_eq_in_basinPlus hD hη.ne' hc (hzt_mem 0 le_rfl) h0
  have hfe_zero : ∀ t ≥ 0, freeEnergy 0 D η (z_tilde t) = 0 := fun t ht ↦ by
    rw [hconst t ht, hz0_eq, freeEnergy_zero_eqPlus]
  have hzt_eq : ∀ t ≥ 0, z_tilde t = eqPlus 0 := fun t ht ↦ by
    by_contra hne
    linarith [freeEnergy_pos_of_mem_basinPlus_ne hD hη (hzt_mem t ht) hne, hfe_zero t ht]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hzt_eq t ht).symm⟩)

private lemma dist_eqMinus_sq_le_of_mem_basinMinus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 < η) {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ basinMinus D η c) :
    max (‖p.1 - (eqMinus 0).1‖ ^ 2) (‖p.2 - (eqMinus 0).2‖ ^ 2) ≤
      max (4 / dDiff D 1 0) (2 / η) * freeEnergy 0 D η p := by
  have hm1 : ‖p.1‖ = 1 := (mem_tangentSphere_iff.mp hp.1.1).1
  have hnorm_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [hm1, one_pow, Fin.sum_univ_three] at h
    linarith
  have hm_sq : ‖p.1 - (eqMinus 0).1‖ ^ 2 = 2 * (1 + p.1 0) := by
    rw [eqMinus_fst, sub_neg_eq_add, norm_add_sq_real, hm1,
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0, EuclideanSpace.inner_basisFun_real]
    ring
  have hp0_lt : p.1 0 < 0 := hp.2
  have hm0_le : 1 - p.1 0 ≥ 1 := by linarith
  have hm1_sq : ‖p.1 - (eqMinus 0).1‖ ^ 2 ≤ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) := by
    rw [hm_sq]
    have hmul : (1 + p.1 0) * (1 - p.1 0) = p.1 1 ^ 2 + p.1 2 ^ 2 := by linarith
    have hle : 1 + p.1 0 ≤ (1 + p.1 0) * (1 - p.1 0) := by
      have hpos : 0 ≤ 1 + p.1 0 := by nlinarith
      nlinarith
    linarith
  have hge := zeroField_freeEnergy_ge_anisotropy hD hη.le hp.1.1
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  have hfe_nn : 0 ≤ freeEnergy 0 D η p := by
    have h1 : 0 ≤ (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) := by positivity
    have h2 : 0 ≤ (η / 2) * ‖p.2‖ ^ 2 := by positivity
    linarith
  have hpos_m : ‖p.1 - (eqMinus 0).1‖ ^ 2 ≤ (4 / dDiff D 1 0) * freeEnergy 0 D η p := by
    have hterm1 : (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) ≤ freeEnergy 0 D η p := by
      have h2 : 0 ≤ (η / 2) * ‖p.2‖ ^ 2 := by positivity
      linarith
    have hsum_le : p.1 1 ^ 2 + p.1 2 ^ 2 ≤ (2 / dDiff D 1 0) * freeEnergy 0 D η p := by
      have hmul := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 2 / dDiff D 1 0)
      have heq : (2 / dDiff D 1 0) * ((dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2)) =
          p.1 1 ^ 2 + p.1 2 ^ 2 := by field_simp [hd.ne']
      linarith
    calc ‖p.1 - (eqMinus 0).1‖ ^ 2 ≤ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) := hm1_sq
      _ ≤ 2 * ((2 / dDiff D 1 0) * freeEnergy 0 D η p) := by gcongr
      _ = (4 / dDiff D 1 0) * freeEnergy 0 D η p := by ring
  have hpos_v : ‖p.2 - (eqMinus 0).2‖ ^ 2 ≤ (2 / η) * freeEnergy 0 D η p := by
    rw [eqMinus_snd, sub_zero]
    have hterm2 : (η / 2) * ‖p.2‖ ^ 2 ≤ freeEnergy 0 D η p := by
      have h1 : 0 ≤ (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 2 / η)
    have heq : (2 / η) * ((η / 2) * ‖p.2‖ ^ 2) = ‖p.2‖ ^ 2 := by field_simp [hη.ne']
    linarith
  have hmax1 : (4 / dDiff D 1 0) * freeEnergy 0 D η p ≤
      max (4 / dDiff D 1 0) (2 / η) * freeEnergy 0 D η p :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hfe_nn
  have hmax2 : (2 / η) * freeEnergy 0 D η p ≤
      max (4 / dDiff D 1 0) (2 / η) * freeEnergy 0 D η p :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hfe_nn
  exact max_le (hpos_m.trans hmax1) (hpos_v.trans hmax2)

private lemma dist_eqPlus_sq_le_of_mem_basinPlus {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {η c : ℝ} (hη : 0 < η) {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ basinPlus D η c) :
    max (‖p.1 - (eqPlus 0).1‖ ^ 2) (‖p.2 - (eqPlus 0).2‖ ^ 2) ≤
      max (4 / dDiff D 1 0) (2 / η) * freeEnergy 0 D η p := by
  have hm1 : ‖p.1‖ = 1 := (mem_tangentSphere_iff.mp hp.1.1).1
  have hnorm_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [hm1, one_pow, Fin.sum_univ_three] at h
    linarith
  have hm_sq : ‖p.1 - (eqPlus 0).1‖ ^ 2 = 2 * (1 - p.1 0) := by
    rw [eqPlus_fst, norm_sub_sq_real, hm1,
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0, EuclideanSpace.inner_basisFun_real]
    ring
  have hp0_gt : 0 < p.1 0 := hp.2
  have hm0_le : 1 + p.1 0 ≥ 1 := by linarith
  have hm1_sq : ‖p.1 - (eqPlus 0).1‖ ^ 2 ≤ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) := by
    rw [hm_sq]
    have hmul : (1 - p.1 0) * (1 + p.1 0) = p.1 1 ^ 2 + p.1 2 ^ 2 := by linarith
    have hle : 1 - p.1 0 ≤ (1 - p.1 0) * (1 + p.1 0) := by
      have hpos : 0 ≤ 1 - p.1 0 := by nlinarith
      nlinarith
    linarith
  have hge := zeroField_freeEnergy_ge_anisotropy hD hη.le hp.1.1
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  have hfe_nn : 0 ≤ freeEnergy 0 D η p := by
    have h1 : 0 ≤ (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) := by positivity
    have h2 : 0 ≤ (η / 2) * ‖p.2‖ ^ 2 := by positivity
    linarith
  have hpos_m : ‖p.1 - (eqPlus 0).1‖ ^ 2 ≤ (4 / dDiff D 1 0) * freeEnergy 0 D η p := by
    have hterm1 : (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) ≤ freeEnergy 0 D η p := by
      have h2 : 0 ≤ (η / 2) * ‖p.2‖ ^ 2 := by positivity
      linarith
    have hsum_le : p.1 1 ^ 2 + p.1 2 ^ 2 ≤ (2 / dDiff D 1 0) * freeEnergy 0 D η p := by
      have hmul := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 2 / dDiff D 1 0)
      have heq : (2 / dDiff D 1 0) * ((dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2)) =
          p.1 1 ^ 2 + p.1 2 ^ 2 := by field_simp [hd.ne']
      linarith
    calc ‖p.1 - (eqPlus 0).1‖ ^ 2 ≤ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) := hm1_sq
      _ ≤ 2 * ((2 / dDiff D 1 0) * freeEnergy 0 D η p) := by gcongr
      _ = (4 / dDiff D 1 0) * freeEnergy 0 D η p := by ring
  have hpos_v : ‖p.2 - (eqPlus 0).2‖ ^ 2 ≤ (2 / η) * freeEnergy 0 D η p := by
    rw [eqPlus_snd, sub_zero]
    have hterm2 : (η / 2) * ‖p.2‖ ^ 2 ≤ freeEnergy 0 D η p := by
      have h1 : 0 ≤ (dDiff D 1 0 / 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 2 / η)
    have heq : (2 / η) * ((η / 2) * ‖p.2‖ ^ 2) = ‖p.2‖ ^ 2 := by field_simp [hη.ne']
    linarith
  have hmax1 : (4 / dDiff D 1 0) * freeEnergy 0 D η p ≤
      max (4 / dDiff D 1 0) (2 / η) * freeEnergy 0 D η p :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hfe_nn
  have hmax2 : (2 / η) * freeEnergy 0 D η p ≤
      max (4 / dDiff D 1 0) (2 / η) * freeEnergy 0 D η p :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hfe_nn
  exact max_le (hpos_m.trans hmax1) (hpos_v.trans hmax2)

/-- Lyapunov stability of `eqMinus 0` inside `tangentSphere` under `IsEasyAxis D`, `0 ≤ α`,
`0 < η`. -/
theorem lyapunovStable_eqMinus_in_tangentSphere {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        IsILLGSixDSol (fun _ ↦ 0) D α η z →
        z 0 ∈ tangentSphere → dist (z 0) (eqMinus 0) < δ →
        ∀ t ≥ 0, dist (z t) (eqMinus 0) < ε := by
  intro ε hε
  let M : ℝ := max (4 / dDiff D 1 0) (2 / η)
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  have hM : 0 < M := lt_max_of_lt_left (div_pos (by norm_num) hd)
  let c : ℝ := min (dDiff D 1 0 / 4) (ε ^ 2 / (2 * M))
  have hc_pos : 0 < c :=
    lt_min (div_pos hd (by norm_num)) (div_pos (sq_pos_of_pos hε) (by positivity))
  have hc_lt : c < dDiff D 1 0 / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hfe_cont : ContinuousAt (freeEnergy 0 D η) (eqMinus 0) :=
    (continuous_freeEnergy 0 D η).continuousAt
  obtain ⟨δ₁, hδ₁, hfe_ball⟩ := Metric.continuousAt_iff.mp hfe_cont c hc_pos
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun z hz hz0_ts hdist0 t ht ↦ ?_⟩
  have hdist0_1 : dist (z 0) (eqMinus 0) < 1 := hdist0.trans_le (min_le_right _ _)
  have hdist0_δ : dist (z 0) (eqMinus 0) < δ₁ := hdist0.trans_le (min_le_left _ _)
  have hz0_first : (z 0).1 0 < 0 := by
    have hcomp : |(z 0).1 0 - (eqMinus 0).1 0| < 1 := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist0_1
      have h1 : |(z 0).1 0 - (eqMinus 0).1 0| ≤ ‖(z 0).1 - (eqMinus 0).1‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le ((z 0).1 - (eqMinus 0).1) 0
      exact h1.trans_lt (lt_of_le_of_lt (le_max_left _ _) hdist0_1)
    have heq_m0 : (eqMinus 0).1 0 = -1 := by
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    linarith [(abs_lt.mp hcomp).2]
  have hz0_fe : freeEnergy 0 D η (z 0) ≤ c := by
    have hclose := hfe_ball hdist0_δ
    rw [freeEnergy_zero_eqMinus, Real.dist_eq, sub_zero] at hclose
    exact (le_abs_self _).trans hclose.le
  have hz0_basin : z 0 ∈ basinMinus D η c := ⟨⟨hz0_ts, hz0_fe⟩, hz0_first⟩
  have hinv := basinMinus_forwardInvariant hD hα hη hc_lt hz hz0_basin t ht
  have hsq_le := dist_eqMinus_sq_le_of_mem_basinMinus hD hη hinv
  have hprod : dist (z t) (eqMinus 0) ^ 2 ≤ M * freeEnergy 0 D η (z t) := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    have hmax_sq : max ‖(z t).1 - (eqMinus 0).1‖ ‖(z t).2 - (eqMinus 0).2‖ ^ 2 =
        max (‖(z t).1 - (eqMinus 0).1‖ ^ 2) (‖(z t).2 - (eqMinus 0).2‖ ^ 2) := by
      rcases le_total ‖(z t).1 - (eqMinus 0).1‖ ‖(z t).2 - (eqMinus 0).2‖ with hle | hle
      · rw [max_eq_right hle,
          max_eq_right (sq_le_sq' (by linarith [norm_nonneg ((z t).1 - (eqMinus 0).1)]) hle)]
      · rw [max_eq_left hle,
          max_eq_left (sq_le_sq' (by linarith [norm_nonneg ((z t).2 - (eqMinus 0).2)]) hle)]
    rw [hmax_sq]
    exact hsq_le
  have hfe_t : freeEnergy 0 D η (z t) ≤ c := hinv.1.2
  have hlt_sq : dist (z t) (eqMinus 0) ^ 2 < ε ^ 2 := by
    calc dist (z t) (eqMinus 0) ^ 2 ≤ M * freeEnergy 0 D η (z t) := hprod
      _ ≤ M * c := mul_le_mul_of_nonneg_left hfe_t hM.le
      _ ≤ M * (ε ^ 2 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = ε ^ 2 / 2 := by field_simp [hM.ne']
      _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
  nlinarith [dist_nonneg (x := z t) (y := eqMinus 0)]

/-- Lyapunov stability of `eqPlus 0` inside `tangentSphere` under `IsEasyAxis D`, `0 ≤ α`,
`0 < η`. -/
theorem lyapunovStable_eqPlus_in_tangentSphere {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        IsILLGSixDSol (fun _ ↦ 0) D α η z →
        z 0 ∈ tangentSphere → dist (z 0) (eqPlus 0) < δ →
        ∀ t ≥ 0, dist (z t) (eqPlus 0) < ε := by
  intro ε hε
  let M : ℝ := max (4 / dDiff D 1 0) (2 / η)
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  have hM : 0 < M := lt_max_of_lt_left (div_pos (by norm_num) hd)
  let c : ℝ := min (dDiff D 1 0 / 4) (ε ^ 2 / (2 * M))
  have hc_pos : 0 < c :=
    lt_min (div_pos hd (by norm_num)) (div_pos (sq_pos_of_pos hε) (by positivity))
  have hc_lt : c < dDiff D 1 0 / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hfe_cont : ContinuousAt (freeEnergy 0 D η) (eqPlus 0) :=
    (continuous_freeEnergy 0 D η).continuousAt
  obtain ⟨δ₁, hδ₁, hfe_ball⟩ := Metric.continuousAt_iff.mp hfe_cont c hc_pos
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun z hz hz0_ts hdist0 t ht ↦ ?_⟩
  have hdist0_1 : dist (z 0) (eqPlus 0) < 1 := hdist0.trans_le (min_le_right _ _)
  have hdist0_δ : dist (z 0) (eqPlus 0) < δ₁ := hdist0.trans_le (min_le_left _ _)
  have hz0_first : 0 < (z 0).1 0 := by
    have hcomp : |(z 0).1 0 - (eqPlus 0).1 0| < 1 := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist0_1
      have h1 : |(z 0).1 0 - (eqPlus 0).1 0| ≤ ‖(z 0).1 - (eqPlus 0).1‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le ((z 0).1 - (eqPlus 0).1) 0
      exact h1.trans_lt (lt_of_le_of_lt (le_max_left _ _) hdist0_1)
    have heq_p0 : (eqPlus 0).1 0 = 1 := by
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    linarith [(abs_lt.mp hcomp).1]
  have hz0_fe : freeEnergy 0 D η (z 0) ≤ c := by
    have hclose := hfe_ball hdist0_δ
    rw [freeEnergy_zero_eqPlus, Real.dist_eq, sub_zero] at hclose
    exact (le_abs_self _).trans hclose.le
  have hz0_basin : z 0 ∈ basinPlus D η c := ⟨⟨hz0_ts, hz0_fe⟩, hz0_first⟩
  have hinv := basinPlus_forwardInvariant hD hα hη hc_lt hz hz0_basin t ht
  have hsq_le := dist_eqPlus_sq_le_of_mem_basinPlus hD hη hinv
  have hprod : dist (z t) (eqPlus 0) ^ 2 ≤ M * freeEnergy 0 D η (z t) := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    have hmax_sq : max ‖(z t).1 - (eqPlus 0).1‖ ‖(z t).2 - (eqPlus 0).2‖ ^ 2 =
        max (‖(z t).1 - (eqPlus 0).1‖ ^ 2) (‖(z t).2 - (eqPlus 0).2‖ ^ 2) := by
      rcases le_total ‖(z t).1 - (eqPlus 0).1‖ ‖(z t).2 - (eqPlus 0).2‖ with hle | hle
      · rw [max_eq_right hle,
          max_eq_right (sq_le_sq' (by linarith [norm_nonneg ((z t).1 - (eqPlus 0).1)]) hle)]
      · rw [max_eq_left hle,
          max_eq_left (sq_le_sq' (by linarith [norm_nonneg ((z t).2 - (eqPlus 0).2)]) hle)]
    rw [hmax_sq]
    exact hsq_le
  have hfe_t : freeEnergy 0 D η (z t) ≤ c := hinv.1.2
  have hlt_sq : dist (z t) (eqPlus 0) ^ 2 < ε ^ 2 := by
    calc dist (z t) (eqPlus 0) ^ 2 ≤ M * freeEnergy 0 D η (z t) := hprod
      _ ≤ M * c := mul_le_mul_of_nonneg_left hfe_t hM.le
      _ ≤ M * (ε ^ 2 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = ε ^ 2 / 2 := by field_simp [hM.ne']
      _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
  nlinarith [dist_nonneg (x := z t) (y := eqPlus 0)]

/-- **Zero-field basin attractivity (, negative target well)**: under
`IsEasyAxis D`, `0 < α`, `0 < η`, any zero-field 6D iLLG solution starting in
`attractivityMinus D η` converges to the asymptotically stable equilibrium `eqMinus 0` as
`t → +∞`. -/
theorem lem_attractivity_minus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {α η : ℝ}
    (hα : 0 < α) (hη : 0 < η) {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ 0) D α η z) (hz0 : z 0 ∈ attractivityMinus D η) :
    Tendsto z atTop (𝓝 (eqMinus 0)) := by
  rw [attractivityMinus_eq_basinMinus hD hη.le] at hz0
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  exact tendsto_eqMinus_of_mem_basinMinus hD hα hη (by linarith) hz hz0

/-- **Zero-field basin attractivity (, positive well)**: under
`IsEasyAxis D`, `0 < α`, `0 < η`, any zero-field 6D iLLG solution starting in `attractivityPlus D η`
converges to the asymptotically stable equilibrium `eqPlus 0` as `t → +∞`. -/
theorem lem_attractivity_plus {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {α η : ℝ}
    (hα : 0 < α) (hη : 0 < η) {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ 0) D α η z) (hz0 : z 0 ∈ attractivityPlus D η) :
    Tendsto z atTop (𝓝 (eqPlus 0)) := by
  rw [attractivityPlus_eq_basinPlus hD hη.le] at hz0
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  exact tendsto_eqPlus_of_mem_basinPlus hD hα hη (by linarith) hz hz0

/-- **Zero-field basin attractivity (, combined statement)**:
`attractivityMinus D η` and `attractivityPlus D η` are compact connected basins of `eqMinus 0`
and `eqPlus 0` on `tangentSphere`, contained respectively in their basins of attraction, and both
equilibria are Lyapunov-stable in `tangentSphere`. -/
theorem lem_attractivity {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {α η : ℝ}
    (hα : 0 < α) (hη : 0 < η) :
    eqMinus 0 ∈ attractivityMinus D η ∧ eqPlus 0 ∈ attractivityPlus D η ∧
      IsCompact (attractivityMinus D η) ∧ IsCompact (attractivityPlus D η) ∧
      IsConnected (attractivityMinus D η) ∧ IsConnected (attractivityPlus D η) ∧
      (∀ z, IsILLGSixDSol (fun _ ↦ 0) D α η z → z 0 ∈ attractivityMinus D η →
        Tendsto z atTop (𝓝 (eqMinus 0))) ∧
      (∀ z, IsILLGSixDSol (fun _ ↦ 0) D α η z → z 0 ∈ attractivityPlus D η →
        Tendsto z atTop (𝓝 (eqPlus 0))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z, IsILLGSixDSol (fun _ ↦ 0) D α η z →
        z 0 ∈ tangentSphere → dist (z 0) (eqMinus 0) < δ →
        ∀ t ≥ 0, dist (z t) (eqMinus 0) < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z, IsILLGSixDSol (fun _ ↦ 0) D α η z →
        z 0 ∈ tangentSphere → dist (z 0) (eqPlus 0) < δ →
        ∀ t ≥ 0, dist (z t) (eqPlus 0) < ε) := by
  have hd : 0 < dDiff D 1 0 := dDiff_pos_of_lt hD (by decide)
  have hc0 : (0 : ℝ) ≤ dDiff D 1 0 / 3 := by positivity
  have hc_lt : dDiff D 1 0 / 3 < dDiff D 1 0 / 2 := by linarith
  rw [attractivityMinus_eq_basinMinus hD hη.le, attractivityPlus_eq_basinPlus hD hη.le]
  refine ⟨eqMinus_mem_basinMinus D hc0, eqPlus_mem_basinPlus D hc0,
    isCompact_basinMinus hD hη hc_lt, isCompact_basinPlus hD hη hc_lt,
    isConnected_basinMinus hD hη.le hc0 hc_lt, isConnected_basinPlus hD hη.le hc0 hc_lt,
    fun z hz hz0 ↦ tendsto_eqMinus_of_mem_basinMinus hD hα hη hc_lt hz hz0,
    fun z hz hz0 ↦ tendsto_eqPlus_of_mem_basinPlus hD hα hη hc_lt hz hz0,
    lyapunovStable_eqMinus_in_tangentSphere hD hα.le hη,
    lyapunovStable_eqPlus_in_tangentSphere hD hα.le hη⟩

end AttractivityAndStability

/-! ### 3. Active Convergence Witness and Source-Erratum Disproof Witness -/

section Witnesses

/-- **Joint intended-domain active witness for **: with `D = ![1, 2, 3]`,
`α = 1 / 10`, `η = 1 / 4`, and non-equilibrium state
`z₀ = (![-(4/5), 3/5, 0], ![0, 0, 1/5]) ∈ tangentSphere` having nonzero velocity and strictly
positive energy `37 / 200 ≤ 1 / 3 = dDiff D 1 0 / 3`, `z₀ ∈ attractivityMinus D η` and the global
zero-field 6D iLLG solution starting at `z₀` satisfies `z t → eqMinus 0` as `t → +∞`. -/
theorem attractivity_active_witness :
    let D : Fin 3 → ℝ := ![1, 2, 3]
    let m₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(4 / 5), 3 / 5, 0]
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1 / 5]
    let z₀ := (m₀, v₀)
    IsEasyAxis D ∧ z₀ ∈ attractivityMinus D (1 / 4) ∧ z₀ ≠ eqMinus 0 ∧
      0 < freeEnergy 0 D (1 / 4) z₀ ∧
      ∃ z, IsILLGSixDSol (fun _ ↦ 0) D (1 / 10) (1 / 4) z ∧ z 0 = z₀ ∧
        Tendsto z atTop (𝓝 (eqMinus 0)) := by
  let D : Fin 3 → ℝ := ![1, 2, 3]
  let m₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(4 / 5), 3 / 5, 0]
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1 / 5]
  let z₀ := (m₀, v₀)
  have hD : IsEasyAxis D := by rw [isEasyAxis_iff]; norm_num [D]
  have hm1 : ‖m₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    norm_num [m₀]
  have hmv : ⟪m₀, v₀⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [m₀, v₀]
  have hz₀_ts : z₀ ∈ tangentSphere := mem_tangentSphere_iff.mpr ⟨hm1, hmv⟩
  have hv_sq : ‖v₀‖ ^ 2 = 1 / 25 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [v₀]
  have hfe_val : freeEnergy 0 D (1 / 4) z₀ = 37 / 200 := by
    rw [freeEnergy_def, zeroField_potentialEnergy_eq hm1, hv_sq]
    norm_num [D, m₀]
  have hd : dDiff D 1 0 = 1 := by norm_num [dDiff_def, D]
  have hz₀_basin : z₀ ∈ basinMinus D (1 / 4) (dDiff D 1 0 / 3) := by
    refine ⟨⟨hz₀_ts, ?_⟩, by norm_num [z₀, m₀]⟩
    change freeEnergy 0 D (1 / 4) z₀ ≤ dDiff D 1 0 / 3
    rw [hfe_val, hd]
    norm_num
  have hz₀_att : z₀ ∈ attractivityMinus D (1 / 4) := by
    rwa [attractivityMinus_eq_basinMinus hD (by norm_num)]
  have hne : z₀ ≠ eqMinus 0 := fun h ↦ by
    have hv := congrArg (fun p ↦ p.2 2) h
    norm_num [z₀, v₀, eqMinus_snd] at hv
  obtain ⟨z, hz0, hz_prop, -⟩ :=
    existsUnique_globalForward_illgSixD 0 D (α := 1 / 10) (η := 1 / 4) (by norm_num) (by norm_num)
      hz₀_ts
  have hz_sol : IsILLGSixDSol (fun _ ↦ 0) D (1 / 10) (1 / 4) z :=
    ⟨fun t ht ↦ (hz_prop t ht).2.2.continuousAt.continuousWithinAt,
     fun t ht ↦ (hz_prop t ht).2.2.hasDerivWithinAt⟩
  exact ⟨hD, hz₀_att, hne, by rw [hfe_val]; norm_num, z, hz_sol, hz0,
    lem_attractivity_minus hD (by norm_num) (by norm_num) hz_sol (hz0 ▸ hz₀_att)⟩

/-- **Erratum witness for  (`main.tex:761`)**: defining `\mathcal{S}` on the
unconstrained space `\mathcal{Z} = ℝ³ × ℝ³` (omitting `tangentSphere`) makes `(0, 0)` belong to the
connected component of `eqMinus 0` inside `{z | freeEnergy 0 D η z ≤ dDiff D 1 0 / 3}` (along the
segment `s ↦ (s • e₀, 0)`), yet the constant solution `z(t) ≡ (0, 0)` is an equilibrium of
`illgSixDRHS 0 D α η` that fails to converge to `eqMinus 0`. -/
theorem erratum_lem_attractivity_off_tangentSphere_witness :
    let D : Fin 3 → ℝ := ![1, 2, 3]
    let α : ℝ := 1 / 10
    let η : ℝ := 1 / 4
    let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
    let ambientS : Set Z := {z | freeEnergy 0 D η z ≤ dDiff D 1 0 / 3}
    ((0 : Z) ∈ connectedComponentIn ambientS (eqMinus 0)) ∧
      IsILLGSixDSol (fun _ ↦ 0) D α η (fun _ ↦ (0 : Z)) ∧
      ¬ Tendsto (fun _ : ℝ ↦ (0 : Z)) atTop (𝓝 (eqMinus 0)) := by
  let D : Fin 3 → ℝ := ![1, 2, 3]
  let α : ℝ := 1 / 10
  let η : ℝ := 1 / 4
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let ambientS : Set Z := {z | freeEnergy 0 D η z ≤ dDiff D 1 0 / 3}
  let γ : ℝ → Z := fun s ↦ (s • EuclideanSpace.basisFun (Fin 3) ℝ 0, 0)
  have hγ_cont : ContinuousOn γ (Icc (-1) 0) :=
    ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
  have hconn : IsConnected (γ '' Icc (-1) 0) :=
    (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 0)).image γ hγ_cont
  have hsub : γ '' Icc (-1) 0 ⊆ ambientS := by
    rintro z ⟨s, hs, rfl⟩
    change freeEnergy 0 D η (s • EuclideanSpace.basisFun (Fin 3) ℝ 0, 0) ≤ dDiff D 1 0 / 3
    rw [freeEnergy_mk_zero, potentialEnergy_def, inner_zero_left, sub_zero]
    have hsum : ∑ j : Fin 3, D j * ((s • EuclideanSpace.basisFun (Fin 3) ℝ 0) j) ^ 2 =
        D 0 * s ^ 2 := by
      rw [Fin.sum_univ_three]
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    rw [hsum]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    norm_num [D, dDiff_def]
    linarith
  have heqM_mem : eqMinus 0 ∈ γ '' Icc (-1) 0 :=
    ⟨-1, left_mem_Icc.mpr (by norm_num), by rw [eqMinus_def, eqPoint_def]⟩
  have hzero_mem : (0 : Z) ∈ γ '' Icc (-1) 0 :=
    ⟨0, right_mem_Icc.mpr (by norm_num), by simp [γ]; rfl⟩
  have hcc : (0 : Z) ∈ connectedComponentIn ambientS (eqMinus 0) :=
    hconn.isPreconnected.subset_connectedComponentIn heqM_mem hsub hzero_mem
  have hrhs0 : illgSixDRHS 0 D α η (0 : Z) = 0 := by
    have h0eq : (0 : Z) = eqPoint 0 0 :=
      Prod.ext (zero_smul ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 0)).symm rfl
    conv_lhs => rw [h0eq]
    exact illgSixDRHS_zero_eqPoint_eq_zero D α η 0 0
  have hsol0 : IsILLGSixDSol (fun _ ↦ 0) D α η (fun _ ↦ (0 : Z)) :=
    ⟨continuousOn_const, fun t _ ↦
      (hasDerivWithinAt_const t (Ici t) (0 : Z)).congr_deriv hrhs0.symm⟩
  have hnot_lim : ¬ Tendsto (fun _ : ℝ ↦ (0 : Z)) atTop (𝓝 (eqMinus 0)) := by
    intro hlim
    have h0eq : (0 : Z) = eqMinus 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    have h00 := congrArg (fun p : Z ↦ p.1 0) h0eq
    norm_num [eqMinus_fst, EuclideanSpace.basisFun_apply, EuclideanSpace.single] at h00
  exact ⟨hcc, hsol0, hnot_lim⟩

end Witnesses

end Dynamics.InertialLLG
