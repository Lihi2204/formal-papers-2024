module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The Gauss image problem
   for pseudo-cones", arXiv:2412.06005, https://arxiv.org/abs/2412.06005, DOI:
   https://doi.org/10.1016/j.aim.2025.110461. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import PaperLib.Geometry.Convex.PseudoCone.CopolarDuality
public import PaperLib.Geometry.Convex.PseudoCone.Radial
public import PaperLib.Geometry.Convex.PseudoCone.SingularMeasure
public import PaperLib.Geometry.Convex.PseudoCone.SphericalMap

/-!
# Core Definitions of Internal Pseudo-Cones, Radial Gauss Maps, and Gauss Image Measures

This module defines internal and restricted $C$-pseudo-cones, the radial Gauss image
$\boldsymbol{\alpha}_K$, the reverse radial Gauss map $\alpha_K^*$, admissible dual measures
$\lambda$, and the Gauss image measure $\lambda(K, \cdot)$ for `arXiv:2412.06005v1`, together
with equations `\eqref{2.3}` and `\eqref{2.4}` and Borel evaluation of $\lambda(K, \cdot)$.

## Main declarations

- `IsInternalCPseudoCone`, `IsRestrictedCPseudoCone`, and inclusion/scaling lemmas.
- `radialGaussImage`, `fullSingularDualDirections`, `dualActiveDomain`, `revRadialGaussMapPC`.
- `radialGaussImage_inter_nonsingular_eq_preimage` and
  `revRadialGaussMapPC_eq_radialGaussMapPC_copolar`.
- `IsGaussDualMeasure`, `gaussImageMeasure`, `gaussImageMeasure_apply`,
  `gaussImageMeasure_eq_zero_of_radialGaussImage_subset`.

## Source correspondence

`main.tex` (`arXiv:2412.06005v1`):
- Sections `\label{sec1}` and `\label{sec2}`: internal pseudo-cones $psi(C)$,
  $\boldsymbol{\alpha}_K(\eta)$, $\omega_K$, $\alpha_K^*$, `\eqref{2.3}`, and `\eqref{2.4}`.
- Section `\label{sec3}`: $\lambda(K, \cdot)$, `\eqref{2.x}`, and Borel evaluation.
- Section `\label{sec6}`: restricted pseudo-cones (`L596`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_06005

open Convex

/-! ### Private analytic and geometric helpers -/

private lemma smul_mem_interior_cone_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma isPseudoOuterNormal_smul_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {c : ℝ} (hc : 0 < c) {y u : E} :
    IsPseudoOuterNormal (c • K) (c • y) u ↔ IsPseudoOuterNormal K y u := by
  have himg : (Homeomorph.smulOfNeZero c hc.ne') '' K = c • K := by
    ext z; simp only [Set.mem_image, Homeomorph.smulOfNeZero_apply, Set.mem_smul_set]
  have hfr : (Homeomorph.smulOfNeZero c hc.ne') '' frontier K = frontier (c • K) := by
    rw [← himg, (Homeomorph.smulOfNeZero c hc.ne').image_frontier]
  constructor
  · intro h
    have hy_fr : y ∈ frontier K := by
      have hmem : c • y ∈ (Homeomorph.smulOfNeZero c hc.ne') '' frontier K := hfr ▸ h.mem_frontier
      obtain ⟨w, hw, hwy⟩ := hmem
      change c • w = c • y at hwy
      exact (smul_right_injective E hc.ne' hwy) ▸ hw
    refine ⟨hy_fr, h.norm_eq_one, fun z hz ↦ ?_⟩
    have hle := h.inner_sub_le (Set.smul_mem_smul_set hz)
    rw [← smul_sub, real_inner_smul_left] at hle
    exact nonpos_of_mul_nonpos_right hle hc
  · intro h
    refine ⟨hfr ▸ ⟨y, h.mem_frontier, rfl⟩, h.norm_eq_one, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (h.inner_sub_le hz)

private lemma isPseudoOuterNormal_smul_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {c : ℝ} (hc : 0 < c) {y u : E}
    (h : IsPseudoOuterNormal (c • K) y u) : IsPseudoOuterNormal K (c⁻¹ • y) u := by
  have h' : IsPseudoOuterNormal (c • K) (c • (c⁻¹ • y)) u := by
    rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  exact (isPseudoOuterNormal_smul_iff hc).mp h'

private lemma isPseudoOuterNormal_of_mem_revSpherical {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C)
    {y : E} (hy : y ∈ revSphericalImage K {u}) : IsPseudoOuterNormal K y u.1 := by
  obtain ⟨w, hw, hnor⟩ := (mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK
    (Set.singleton_subset_iff.mpr (subset_closure hu))).mp hy
  rwa [Set.mem_singleton_iff.mp hw] at hnor

private lemma mem_revSpherical_of_isPseudoOuterNormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C)
    {y : E} (hy : IsPseudoOuterNormal K y u.1) : y ∈ revSphericalImage K {u} :=
  (mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK
    (Set.singleton_subset_iff.mpr (subset_closure hu))).mpr ⟨u, rfl, hy⟩

/-! ### Section 1: Internal and restricted $C$-pseudo-cones -/

section InternalAndRestricted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A $C$-pseudo-cone `K` is **internal** if every outer unit normal vector of `K` lying in
`omegaDualCone C` is attained only at points of `interior (C : Set E)`. -/
def IsInternalCPseudoCone (C : ProperCone ℝ E) (K : Set E) : Prop :=
  IsCPseudoCone C K ∧
    ∀ u ∈ omegaDualCone C, ∀ y : E, IsPseudoOuterNormal K y u.1 → y ∈ interior (C : Set E)

/-- Definitional unfolding of `IsInternalCPseudoCone`. -/
theorem isInternalCPseudoCone_def (C : ProperCone ℝ E) (K : Set E) :
    IsInternalCPseudoCone C K =
      (IsCPseudoCone C K ∧
        ∀ u ∈ omegaDualCone C, ∀ y : E, IsPseudoOuterNormal K y u.1 →
          y ∈ interior (C : Set E)) := by
  rfl

@[simp, grind =]
theorem isInternalCPseudoCone_iff {C : ProperCone ℝ E} {K : Set E} :
    IsInternalCPseudoCone C K ↔
      IsCPseudoCone C K ∧
        ∀ u ∈ omegaDualCone C, ∀ y : E, IsPseudoOuterNormal K y u.1 →
          y ∈ interior (C : Set E) :=
  Iff.rfl

/-- An internal $C$-pseudo-cone is a $C$-pseudo-cone. -/
theorem IsInternalCPseudoCone.isCPseudoCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsInternalCPseudoCone C K) : IsCPseudoCone C K :=
  hK.1

/-- An outer normal of an internal $C$-pseudo-cone in `omegaDualCone C` is attained only in
`interior C`. -/
theorem IsInternalCPseudoCone.mem_interior {C : ProperCone ℝ E} {K : Set E}
    (hK : IsInternalCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C)
    {y : E} (hy : IsPseudoOuterNormal K y u.1) : y ∈ interior (C : Set E) :=
  hK.2 u hu y hy

/-- Any positive dilate of an internal $C$-pseudo-cone is internal. -/
theorem IsInternalCPseudoCone.smul_pos {C : ProperCone ℝ E} {K : Set E}
    (hK : IsInternalCPseudoCone C K) {c : ℝ} (hc : 0 < c) :
    IsInternalCPseudoCone C (c • K) := by
  refine ⟨hK.isCPseudoCone.smul_pos hc, fun u hu y hy ↦ ?_⟩
  have hy' := hK.mem_interior hu (isPseudoOuterNormal_smul_inv hc hy)
  simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using smul_mem_interior_cone_local hc hy'

/-- Any $C$-pseudo-cone contained in `interior C` is internal. -/
theorem isInternalCPseudoCone_of_subset_interior {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (hsub : K ⊆ interior (C : Set E)) :
    IsInternalCPseudoCone C K :=
  ⟨hK, fun _ _ _ hy ↦ hsub (hK.isClosed.frontier_subset hy.mem_frontier)⟩

/-- For an internal $C$-pseudo-cone `K` and `u ∈ omegaDualCone C`, `revSphericalImageMap K u`
lies in `interior C`. -/
theorem IsInternalCPseudoCone.revSphericalImageMap_mem_interior {C : ProperCone ℝ E} {K : Set E}
    (hK : IsInternalCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C) :
    revSphericalImageMap K u ∈ interior (C : Set E) :=
  hK.mem_interior hu
    (isPseudoOuterNormal_of_mem_revSpherical hK.isCPseudoCone hu
      (revSphericalImageMap_mem hK.isCPseudoCone hu))

/-- A $C$-pseudo-cone `K` is **restricted** if every outer unit normal vector of `K` belongs to
`interior (polarCone C)`. -/
def IsRestrictedCPseudoCone (C : ProperCone ℝ E) (K : Set E) : Prop :=
  IsCPseudoCone C K ∧
    ∀ y u : E, IsPseudoOuterNormal K y u → u ∈ interior (polarCone C : Set E)

/-- Definitional unfolding of `IsRestrictedCPseudoCone`. -/
theorem isRestrictedCPseudoCone_def (C : ProperCone ℝ E) (K : Set E) :
    IsRestrictedCPseudoCone C K =
      (IsCPseudoCone C K ∧
        ∀ y u : E, IsPseudoOuterNormal K y u → u ∈ interior (polarCone C : Set E)) := by
  rfl

@[simp, grind =]
theorem isRestrictedCPseudoCone_iff {C : ProperCone ℝ E} {K : Set E} :
    IsRestrictedCPseudoCone C K ↔
      IsCPseudoCone C K ∧
        ∀ y u : E, IsPseudoOuterNormal K y u → u ∈ interior (polarCone C : Set E) :=
  Iff.rfl

/-- A restricted $C$-pseudo-cone is a $C$-pseudo-cone. -/
theorem IsRestrictedCPseudoCone.isCPseudoCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsRestrictedCPseudoCone C K) : IsCPseudoCone C K :=
  hK.1

/-- Every outer unit normal on the unit sphere of a restricted $C$-pseudo-cone belongs to
`omegaDualCone C`. -/
theorem IsRestrictedCPseudoCone.mem_omegaDualCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsRestrictedCPseudoCone C K) {y : E} {u : Metric.sphere (0 : E) 1}
    (h : IsPseudoOuterNormal K y u.1) : u ∈ omegaDualCone C :=
  hK.2 y u.1 h

/-- Any positive dilate of a restricted $C$-pseudo-cone is restricted. -/
theorem IsRestrictedCPseudoCone.smul_pos {C : ProperCone ℝ E} {K : Set E}
    (hK : IsRestrictedCPseudoCone C K) {c : ℝ} (hc : 0 < c) :
    IsRestrictedCPseudoCone C (c • K) :=
  ⟨hK.isCPseudoCone.smul_pos hc,
    fun _ u hy ↦ hK.2 _ u (isPseudoOuterNormal_smul_inv hc hy)⟩

/-- When `interior C` is nonempty, every restricted $C$-pseudo-cone is contained in
`interior C`. -/
theorem IsRestrictedCPseudoCone.subset_interior {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsRestrictedCPseudoCone C K) :
    K ⊆ interior (C : Set E) := by
  intro y hyK
  by_contra hy_not
  have hy_fr : y ∈ frontier (C : Set E) := by
    rw [C.isClosed.frontier_eq]
    exact ⟨hK.isCPseudoCone.subset hyK, hy_not⟩
  obtain ⟨u, hu⟩ := exists_isPseudoOuterNormal C.convex C.isClosed hint hy_fr
  have hy_zero : ⟪y, u⟫ = 0 := by
    have h0 := hu.inner_sub_le C.zero_mem
    have h2 := hu.inner_sub_le
      (C.smul_mem (hK.isCPseudoCone.subset hyK) (by norm_num : (0 : ℝ) ≤ 2))
    rw [zero_sub, inner_neg_left] at h0
    rw [two_smul, add_sub_cancel_right] at h2
    linarith
  have hy_frK : y ∈ frontier K := by
    rw [hK.isCPseudoCone.isClosed.frontier_eq]
    exact ⟨hyK, fun hy_intK ↦ hy_not (interior_mono hK.isCPseudoCone.subset hy_intK)⟩
  have hnorK : IsPseudoOuterNormal K y u :=
    ⟨hy_frK, hu.norm_eq_one, fun z hz ↦ hu.inner_sub_le (hK.isCPseudoCone.subset hz)⟩
  have hu_int : u ∈ interior (polarCone C : Set E) := hK.2 y u hnorK
  have hy0 : y ≠ 0 := fun h0 ↦ hK.isCPseudoCone.zero_notMem (h0 ▸ hyK)
  have hlt := (interior_polarCone_iff C u).mp hu_int y (hK.isCPseudoCone.subset hyK) hy0
  rw [real_inner_comm, hy_zero] at hlt
  exact lt_irrefl 0 hlt

/-- When `interior C` is nonempty, every restricted $C$-pseudo-cone is internal. -/
theorem IsRestrictedCPseudoCone.isInternal {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsRestrictedCPseudoCone C K) :
    IsInternalCPseudoCone C K :=
  isInternalCPseudoCone_of_subset_interior hK.isCPseudoCone (hK.subset_interior hint)

end InternalAndRestricted

/-! ### Section 2: Radial Gauss image, reverse radial Gauss map, and dual identities -/

section RadialGaussMaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **radial Gauss image** $\boldsymbol{\alpha}_K(\eta)$ of $\eta \subseteq \Omega_C$:
outer unit normal vectors of `K` attained at points $r_K(v)$ for $v \in \eta \cap \Omega_C$. -/
def radialGaussImage (C : ProperCone ℝ E) (K : Set E)
    (η : Set (Metric.sphere (0 : E) 1)) : Set (Metric.sphere (0 : E) 1) :=
  {u | ∃ v ∈ η ∩ omegaCone C, IsPseudoOuterNormal K (pseudoRadialMap K v) u.1}

/-- Definitional unfolding of `radialGaussImage`. -/
theorem radialGaussImage_def (C : ProperCone ℝ E) (K : Set E)
    (η : Set (Metric.sphere (0 : E) 1)) :
    radialGaussImage C K η =
      {u | ∃ v ∈ η ∩ omegaCone C, IsPseudoOuterNormal K (pseudoRadialMap K v) u.1} := by
  rfl

@[simp, grind =]
theorem mem_radialGaussImage {C : ProperCone ℝ E} {K : Set E}
    {η : Set (Metric.sphere (0 : E) 1)} {u : Metric.sphere (0 : E) 1} :
    u ∈ radialGaussImage C K η ↔
      ∃ v ∈ η ∩ omegaCone C, IsPseudoOuterNormal K (pseudoRadialMap K v) u.1 :=
  Iff.rfl

/-- Membership in `radialGaussImage C K η` when `η ⊆ omegaCone C`. -/
theorem mem_radialGaussImage_of_subset {C : ProperCone ℝ E} {K : Set E}
    {η : Set (Metric.sphere (0 : E) 1)} (hη : η ⊆ omegaCone C)
    {u : Metric.sphere (0 : E) 1} :
    u ∈ radialGaussImage C K η ↔
      ∃ v ∈ η, IsPseudoOuterNormal K (pseudoRadialMap K v) u.1 := by
  simp [Set.inter_eq_left.mpr hη]

/-- Monotonicity of `radialGaussImage` in the set argument. -/
theorem radialGaussImage_mono (C : ProperCone ℝ E) (K : Set E)
    {η₁ η₂ : Set (Metric.sphere (0 : E) 1)} (h : η₁ ⊆ η₂) :
    radialGaussImage C K η₁ ⊆ radialGaussImage C K η₂ := by
  rintro u ⟨v, ⟨hv1, hv2⟩, hnor⟩
  exact ⟨v, ⟨h hv1, hv2⟩, hnor⟩

/-- `radialGaussImage` distributes over unions. -/
theorem radialGaussImage_union (C : ProperCone ℝ E) (K : Set E)
    (η₁ η₂ : Set (Metric.sphere (0 : E) 1)) :
    radialGaussImage C K (η₁ ∪ η₂) = radialGaussImage C K η₁ ∪ radialGaussImage C K η₂ := by
  ext u; simp only [mem_radialGaussImage, Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro ⟨v, ⟨hv1 | hv2, hvc⟩, hnor⟩
    · exact Or.inl ⟨v, ⟨hv1, hvc⟩, hnor⟩
    · exact Or.inr ⟨v, ⟨hv2, hvc⟩, hnor⟩
  · rintro (⟨v, ⟨hv1, hvc⟩, hnor⟩ | ⟨v, ⟨hv2, hvc⟩, hnor⟩)
    · exact ⟨v, ⟨Or.inl hv1, hvc⟩, hnor⟩
    · exact ⟨v, ⟨Or.inr hv2, hvc⟩, hnor⟩

/-- Positive scaling invariance of `radialGaussImage`. -/
theorem radialGaussImage_smul_pos {C : ProperCone ℝ E} {K : Set E}
    {c : ℝ} (hc : 0 < c) (η : Set (Metric.sphere (0 : E) 1)) :
    radialGaussImage C (c • K) η = radialGaussImage C K η := by
  ext u
  have hpt : ∀ v, pseudoRadialMap (c • K) v = c • pseudoRadialMap K v := fun v ↦ by
    rw [pseudoRadialMap_def, pseudoRadialMap_def, pseudoRadialFun_set_smul hc K v.1, smul_smul]
  simp only [mem_radialGaussImage]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦
    (hpt v).symm ▸ isPseudoOuterNormal_smul_iff hc

/-- The **reverse radial Gauss map** $\alpha_K^* : S_E \to S_E$, mapping $u$ to the normalized
vector of $x_K(u)$ when $x_K(u) \ne 0$, and to $u$ otherwise. -/
noncomputable def revRadialGaussMapPC (K : Set E) (u : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 := by
  classical
  exact let x := revSphericalImageMap K u
    if hx : x = 0 then u
    else ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩

/-- Definitional unfolding of `revRadialGaussMapPC`. -/
theorem revRadialGaussMapPC_def (K : Set E) (u : Metric.sphere (0 : E) 1) :
    revRadialGaussMapPC K u = by
      classical
      exact let x := revSphericalImageMap K u
        if hx : x = 0 then u
        else ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩ := by
  rfl

@[simp]
theorem revRadialGaussMapPC_apply_of_ne_zero {K : Set E} {u : Metric.sphere (0 : E) 1}
    (hx : revSphericalImageMap K u ≠ 0) :
    (revRadialGaussMapPC K u).1 = ‖revSphericalImageMap K u‖⁻¹ • revSphericalImageMap K u := by
  classical
  rw [revRadialGaussMapPC_def]
  simp only [hx, ↓reduceDIte]

private lemma revSphericalImageMap_ne_zero [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C) :
    revSphericalImageMap K u ≠ 0 := fun h0 ↦
  hK.zero_notMem (h0 ▸ hK.isClosed.frontier_subset (revSphericalImageMap_mem hK hu).1)

private lemma pseudoRadialFun_eq_norm_of_frontier {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hxK : x ∈ frontier K) (hx_int : x ∈ interior (C : Set E)) :
    let v : Metric.sphere (0 : E) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        have hx0 : x ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hK.isClosed.frontier_subset hxK)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)])⟩
    pseudoRadialFun K v.1 = ‖x‖ ∧ pseudoRadialMap K v = x := by
  have hx0 : x ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hK.isClosed.frontier_subset hxK)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let v : Metric.sphere (0 : E) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hxn.ne'])⟩
  have hv_om : v ∈ omegaCone C := smul_mem_interior_cone_local (inv_pos.mpr hxn) hx_int
  have hv_dom := omegaCone_subset_omegaConeSet hK hv_om
  have hsmul : ‖x‖ • v.1 = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  have hle : pseudoRadialFun K v.1 ≤ ‖x‖ := by
    refine (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone hv_dom hxn).mp ?_
    rw [hsmul]
    exact hK.isClosed.frontier_subset hxK
  have hge : ‖x‖ ≤ pseudoRadialFun K v.1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨_, hr_mem, _⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom
    have hopen : IsOpen {z : E | z - pseudoRadialMap K v ∈ interior (C : Set E)} :=
      isOpen_interior.preimage (continuous_id.sub continuous_const)
    have hsubK : {z : E | z - pseudoRadialMap K v ∈ interior (C : Set E)} ⊆ K := fun z hz ↦ by
      rw [show z = pseudoRadialMap K v + (z - pseudoRadialMap K v) by abel]
      exact hK.add_mem_of_mem_cone hr_mem (interior_subset hz)
    have hx_in : x ∈ {z : E | z - pseudoRadialMap K v ∈ interior (C : Set E)} := by
      have heq : x - pseudoRadialMap K v = (‖x‖ - pseudoRadialFun K v.1) • v.1 := by
        rw [pseudoRadialMap_def, sub_smul, hsmul]
      rw [Set.mem_ofPred_eq, heq]
      exact smul_mem_interior_cone_local (sub_pos.mpr hlt) hv_om
    exact hxK.2 (interior_maximal hsubK hopen hx_in)
  have hrad : pseudoRadialFun K v.1 = ‖x‖ := le_antisymm hle hge
  exact ⟨hrad, by rw [pseudoRadialMap_def, hrad, hsmul]⟩

section FiniteDimMaps

variable [FiniteDimensional ℝ E]

/-- When `revSphericalImageMap K u ∈ interior C`, `revRadialGaussMapPC K u ∈ omegaCone C`. -/
theorem revRadialGaussMapPC_mem_omegaCone_of_mem_interior {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C)
    (hint : revSphericalImageMap K u ∈ interior (C : Set E)) :
    revRadialGaussMapPC K u ∈ omegaCone C := by
  have hne : revSphericalImageMap K u ≠ 0 := revSphericalImageMap_ne_zero hK hu
  rw [mem_omegaCone, revRadialGaussMapPC_apply_of_ne_zero hne]
  exact smul_mem_interior_cone_local (inv_pos.mpr (norm_pos_iff.mpr hne)) hint

/-- When `K` is internal and `u ∈ omegaDualCone C`, `revRadialGaussMapPC K u ∈ omegaCone C`. -/
theorem IsInternalCPseudoCone.revRadialGaussMapPC_mem_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsInternalCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C) :
    revRadialGaussMapPC K u ∈ omegaCone C :=
  revRadialGaussMapPC_mem_omegaCone_of_mem_interior hK.isCPseudoCone hu
    (hK.revSphericalImageMap_mem_interior hu)

/-- `pseudoRadialMap K (revRadialGaussMapPC K u) = revSphericalImageMap K u` whenever
`revSphericalImageMap K u ∈ interior C`. -/
theorem pseudoRadialMap_revRadialGaussMapPC {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C)
    (hint : revSphericalImageMap K u ∈ interior (C : Set E)) :
    pseudoRadialMap K (revRadialGaussMapPC K u) = revSphericalImageMap K u := by
  have hne : revSphericalImageMap K u ≠ 0 := revSphericalImageMap_ne_zero hK hu
  have hfr : revSphericalImageMap K u ∈ frontier K := (revSphericalImageMap_mem hK hu).1
  have hsub : revRadialGaussMapPC K u =
      ⟨‖revSphericalImageMap K u‖⁻¹ • revSphericalImageMap K u, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)])⟩ :=
    Subtype.ext (revRadialGaussMapPC_apply_of_ne_zero hne)
  rw [hsub]
  exact (pseudoRadialFun_eq_norm_of_frontier hK hfr hint).2

/-- If `v ∈ omegaCone C`, `u ∈ omegaDualCone C \ singularDualDirections C K`, and `u.1` is an
outer normal of `K` at `pseudoRadialMap K v`, then `v = revRadialGaussMapPC K u`. -/
theorem eq_revRadialGaussMapPC_of_isPseudoOuterNormal {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C \ singularDualDirections C K)
    (hnor : IsPseudoOuterNormal K (pseudoRadialMap K v) u.1) :
    v = revRadialGaussMapPC K u := by
  have heq : pseudoRadialMap K v = revSphericalImageMap K u :=
    eq_revSphericalImageMap_of_mem hK hu (mem_revSpherical_of_isPseudoOuterNormal hK hu.1 hnor)
  have hne : revSphericalImageMap K u ≠ 0 := revSphericalImageMap_ne_zero hK hu.1
  have hrpos : 0 < pseudoRadialFun K v.1 :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)).1
  have hnorm : ‖revSphericalImageMap K u‖ = pseudoRadialFun K v.1 := by
    rw [← heq, norm_pseudoRadialMap]
  ext
  rw [revRadialGaussMapPC_apply_of_ne_zero hne, hnorm, ← heq, pseudoRadialMap_def, smul_smul,
    inv_mul_cancel₀ hrpos.ne', one_smul]

/-- Left inverse relation $\alpha_K^*(\alpha_K(v)) = v$ away from `singularDualDirections`. -/
theorem revRadialGaussMapPC_radialGaussMapPC {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    (hu : radialGaussMapPC K v ∈ omegaDualCone C \ singularDualDirections C K) :
    revRadialGaussMapPC K (radialGaussMapPC K v) = v :=
  (eq_revRadialGaussMapPC_of_isPseudoOuterNormal hK hv hu
    (isPseudoOuterNormal_radialGaussMapPC hK hv)).symm

/-- Every vector in `radialGaussImage C K η` lies in `closure (omegaDualCone C)`. -/
theorem radialGaussImage_subset_closure_omegaDualCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E} (hK : IsCPseudoCone C K)
    (η : Set (Metric.sphere (0 : E) 1)) :
    radialGaussImage C K η ⊆ closure (omegaDualCone C) := by
  rintro u ⟨_, _, hnor⟩
  simpa using hnor.mem_closure_omegaDualCone hsal hK

/-- The singular dual directions $\omega_K \subseteq \mathrm{cl}\,\Omega_{C^\circ}$ where
more than one boundary point of `K` admits `u` as an outer unit normal vector. -/
def fullSingularDualDirections (C : ProperCone ℝ E) (K : Set E) :
    Set (Metric.sphere (0 : E) 1) :=
  {u ∈ closure (omegaDualCone C) |
    ¬ Set.Subsingleton {y ∈ frontier K | IsPseudoOuterNormal K y u.1}}

/-- Definitional unfolding of `fullSingularDualDirections`. -/
theorem fullSingularDualDirections_def (C : ProperCone ℝ E) (K : Set E) :
    fullSingularDualDirections C K =
      {u ∈ closure (omegaDualCone C) |
        ¬ Set.Subsingleton {y ∈ frontier K | IsPseudoOuterNormal K y u.1}} := by
  rfl

@[simp, grind =]
theorem mem_fullSingularDualDirections {C : ProperCone ℝ E} {K : Set E}
    {u : Metric.sphere (0 : E) 1} :
    u ∈ fullSingularDualDirections C K ↔
      u ∈ closure (omegaDualCone C) ∧
        ¬ Set.Subsingleton {y ∈ frontier K | IsPseudoOuterNormal K y u.1} :=
  Iff.rfl

/-- `fullSingularDualDirections C K` is contained in `singularDualDirections C K` union the polar
cone boundary sphere. -/
theorem fullSingularDualDirections_subset {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E} (hK : IsCPseudoCone C K) :
    fullSingularDualDirections C K ⊆
      singularDualDirections C K ∪
        {u : Metric.sphere (0 : E) 1 | u.1 ∈ frontier (polarCone C : Set E)} := by
  rintro u ⟨hu_cl, hu_not⟩
  by_cases hu_om : u ∈ omegaDualCone C
  · refine Or.inl ⟨hu_om, fun hsub ↦ hu_not fun y₁ hy₁ y₂ hy₂ ↦ hsub ?_ ?_⟩
    · exact mem_revSpherical_of_isPseudoOuterNormal hK hu_om hy₁.2
    · exact mem_revSpherical_of_isPseudoOuterNormal hK hu_om hy₂.2
  · refine Or.inr ?_
    rw [closure_omegaDualCone_eq hsal] at hu_cl
    rw [mem_omegaDualCone] at hu_om
    exact (polarCone C).isClosed.frontier_eq.symm ▸ ⟨hu_cl, hu_om⟩

/-- Overlapping radial Gauss images of disjoint subsets of `omegaCone C` lie in
`fullSingularDualDirections C K`. -/
theorem radialGaussImage_inter_subset_of_disjoint {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E} (hK : IsCPseudoCone C K)
    {η₁ η₂ : Set (Metric.sphere (0 : E) 1)} (hdisj : Disjoint η₁ η₂) :
    radialGaussImage C K η₁ ∩ radialGaussImage C K η₂ ⊆ fullSingularDualDirections C K := by
  rintro u ⟨⟨v₁, ⟨hv₁η, hv₁c⟩, hnor₁⟩, ⟨v₂, ⟨hv₂η, hv₂c⟩, hnor₂⟩⟩
  refine ⟨radialGaussImage_subset_closure_omegaDualCone hsal hK η₁ ⟨v₁, ⟨hv₁η, hv₁c⟩, hnor₁⟩,
    fun hsub ↦ ?_⟩
  have hpt : pseudoRadialMap K v₁ = pseudoRadialMap K v₂ :=
    hsub ⟨hnor₁.mem_frontier, hnor₁⟩ ⟨hnor₂.mem_frontier, hnor₂⟩
  have hv_eq : v₁ = v₂ :=
    pseudoRadialMap_injOn hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv₁c)
      (omegaCone_subset_omegaConeSet hK hv₂c) hpt
  exact hdisj.le_bot ⟨hv₁η, hv_eq ▸ hv₂η⟩

/-- The active dual domain in `omegaDualCone C \ singularDualDirections C K` where `x_K(u)` lies
in `interior C`. -/
def dualActiveDomain (C : ProperCone ℝ E) (K : Set E) : Set (Metric.sphere (0 : E) 1) :=
  {u ∈ omegaDualCone C \ singularDualDirections C K |
    revSphericalImageMap K u ∈ interior (C : Set E)}

/-- Definitional unfolding of `dualActiveDomain`. -/
theorem dualActiveDomain_def (C : ProperCone ℝ E) (K : Set E) :
    dualActiveDomain C K =
      {u ∈ omegaDualCone C \ singularDualDirections C K |
        revSphericalImageMap K u ∈ interior (C : Set E)} := by
  rfl

@[simp, grind =]
theorem mem_dualActiveDomain {C : ProperCone ℝ E} {K : Set E} {u : Metric.sphere (0 : E) 1} :
    u ∈ dualActiveDomain C K ↔
      u ∈ omegaDualCone C \ singularDualDirections C K ∧
        revSphericalImageMap K u ∈ interior (C : Set E) :=
  Iff.rfl

/-- For an internal $C$-pseudo-cone `K`, `dualActiveDomain C K` equals
`omegaDualCone C \ singularDualDirections C K`. -/
theorem IsInternalCPseudoCone.dualActiveDomain_eq {C : ProperCone ℝ E} {K : Set E}
    (hK : IsInternalCPseudoCone C K) :
    dualActiveDomain C K = omegaDualCone C \ singularDualDirections C K := by
  ext u
  simp only [mem_dualActiveDomain, and_iff_left_iff_imp]
  exact fun hu ↦ hK.revSphericalImageMap_mem_interior hu.1

/-- Equation `(2.3)` on `omegaDualCone C \ singularDualDirections C K`:
$\boldsymbol{\alpha}_K(\eta) \cap (\Omega_{C^\circ} \setminus \omega_K) =
\mathrm{dualActiveDomain}\; C\; K \cap (\alpha_K^*)^{-1}(\eta)$. -/
theorem radialGaussImage_inter_nonsingular_eq_preimage {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (η : Set (Metric.sphere (0 : E) 1)) :
    radialGaussImage C K η ∩ (omegaDualCone C \ singularDualDirections C K) =
      dualActiveDomain C K ∩ revRadialGaussMapPC K ⁻¹' η := by
  ext u; constructor
  · rintro ⟨⟨v, ⟨hvη, hvc⟩, hnor⟩, hu⟩
    have hv_eq := eq_revRadialGaussMapPC_of_isPseudoOuterNormal hK hvc hu hnor
    have hrev : pseudoRadialMap K v = revSphericalImageMap K u :=
      eq_revSphericalImageMap_of_mem hK hu (mem_revSpherical_of_isPseudoOuterNormal hK hu.1 hnor)
    refine ⟨⟨hu, hrev ▸ (pseudoRadialMap_mem_innerFrontier hK hvc).2⟩, ?_⟩
    simpa [Set.mem_preimage, ← hv_eq] using hvη
  · rintro ⟨⟨hu, hx_int⟩, hvη⟩
    have hv_om : revRadialGaussMapPC K u ∈ omegaCone C :=
      revRadialGaussMapPC_mem_omegaCone_of_mem_interior hK hu.1 hx_int
    have hrad : pseudoRadialMap K (revRadialGaussMapPC K u) = revSphericalImageMap K u :=
      pseudoRadialMap_revRadialGaussMapPC hK hu.1 hx_int
    have hnor : IsPseudoOuterNormal K (pseudoRadialMap K (revRadialGaussMapPC K u)) u.1 :=
      hrad ▸ isPseudoOuterNormal_of_mem_revSpherical hK hu.1 (revSphericalImageMap_mem hK hu.1)
    exact ⟨⟨revRadialGaussMapPC K u, ⟨hvη, hv_om⟩, hnor⟩, hu⟩

/-- Equation `(2.3)` for internal $C$-pseudo-cones:
$\boldsymbol{\alpha}_K(\eta) \cap (\Omega_{C^\circ} \setminus \omega_K) =
(\Omega_{C^\circ} \setminus \omega_K) \cap (\alpha_K^*)^{-1}(\eta)$. -/
theorem IsInternalCPseudoCone.radialGaussImage_inter_omegaDualCone_diff_eq {C : ProperCone ℝ E}
    {K : Set E} (hK : IsInternalCPseudoCone C K) (η : Set (Metric.sphere (0 : E) 1)) :
    radialGaussImage C K η ∩ (omegaDualCone C \ singularDualDirections C K) =
      (omegaDualCone C \ singularDualDirections C K) ∩ revRadialGaussMapPC K ⁻¹' η := by
  rw [radialGaussImage_inter_nonsingular_eq_preimage hK.isCPseudoCone η, hK.dualActiveDomain_eq]

/-- Equation `(2.4)` relating the reverse radial Gauss map of `K` and the radial Gauss map of
`copolar K`: $\alpha_K^*(u) = \alpha_{K^*}(u)$ on `omegaDualCone C \ singularDualDirections C K`. -/
theorem revRadialGaussMapPC_eq_radialGaussMapPC_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C \ singularDualDirections C K) :
    revRadialGaussMapPC K u = radialGaussMapPC (copolar K) u := by
  have hKcop : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  have hu_dom : u ∈ omegaCone (polarCone C) := hu.1
  let ystar : E := pseudoRadialMap (copolar K) u
  have hnor_star : IsPseudoOuterNormal (copolar K) ystar (radialGaussMapPC (copolar K) u).1 :=
    isPseudoOuterNormal_radialGaussMapPC hKcop hu_dom
  let w : Metric.sphere (0 : E) 1 := radialGaussMapPC (copolar K) u
  have hw_cl : w ∈ closure (omegaDualCone (polarCone C)) :=
    radialGaussMapPC_mem_closure_omegaDualCone
      (salient_polarCone_of_interior_nonempty hint) hKcop hu_dom
  have hw_cone : w.1 ∈ (C : Set E) := by
    have hcl := closure_omegaDualCone_eq (salient_polarCone_of_interior_nonempty hint)
    have hw_mem : w ∈ closure (omegaDualCone (polarCone C)) := hw_cl
    rw [hcl, Set.mem_ofPred_eq, polarCone_polarCone] at hw_mem
    exact hw_mem
  have hrpos : 0 < pseudoRadialFun (copolar K) u.1 :=
    (exists_smul_eq_pseudoRadialFun hKcop.isPseudoCone
      (omegaCone_subset_omegaConeSet hKcop hu_dom)).1
  have huw_neg : ⟪u.1, w.1⟫ < 0 :=
    (interior_polarCone_iff C u.1).mp hu.1 w.1 hw_cone
      (fun h0 ↦ by have h1 := norm_eq_of_mem_sphere w; simp [h0] at h1)
  have hinner_neg : ⟪ystar, w.1⟫ < 0 := by
    change ⟪pseudoRadialFun (copolar K) u.1 • u.1, w.1⟫ < 0
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg hrpos huw_neg
  let c : ℝ := -⟪ystar, w.1⟫
  have hc_pos : 0 < c := neg_pos.mpr hinner_neg
  have hcp_star : IsCrucialPair (copolar K) ystar (c⁻¹ • w.1) := by
    refine ⟨hnor_star.mem_frontier, fun z hz ↦ ?_, ?_⟩
    · rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, ← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc_pos).le
        (by rw [← inner_sub_left]; exact hnor_star.inner_sub_le hz)
    · have hys : ⟪ystar, w.1⟫ = -c := by dsimp [c]; ring
      rw [real_inner_smul_right, hys]; field_simp [hc_pos.ne']
  have hcp_K : IsCrucialPair K (c⁻¹ • w.1) ystar :=
    (isCrucialPair_copolar_iff hsal hK).mp hcp_star
  have hnor_K : IsPseudoOuterNormal K (c⁻¹ • w.1) u.1 := by
    have hnor0 := hcp_K.isPseudoOuterNormal
    have hnorm_ystar : ‖ystar‖ = pseudoRadialFun (copolar K) u.1 :=
      norm_pseudoRadialMap (copolar K) u
    have heq_u : ‖ystar‖⁻¹ • ystar = u.1 := by
      change ‖pseudoRadialMap (copolar K) u‖⁻¹ • (pseudoRadialFun (copolar K) u.1 • u.1) = u.1
      rw [hnorm_ystar, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    rwa [heq_u] at hnor0
  have hpt_eq : c⁻¹ • w.1 = revSphericalImageMap K u :=
    eq_revSphericalImageMap_of_mem hK hu (mem_revSpherical_of_isPseudoOuterNormal hK hu.1 hnor_K)
  have hx_ne : revSphericalImageMap K u ≠ 0 := revSphericalImageMap_ne_zero hK hu.1
  have hnorm_x : ‖revSphericalImageMap K u‖ = c⁻¹ := by
    rw [← hpt_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      norm_eq_of_mem_sphere w, mul_one]
  ext
  rw [revRadialGaussMapPC_apply_of_ne_zero hx_ne, hnorm_x, ← hpt_eq, inv_inv, smul_smul,
    mul_inv_cancel₀ hc_pos.ne', one_smul]

/-- Continuity of `revRadialGaussMapPC K` on `omegaDualCone C \ singularDualDirections C K`. -/
theorem continuousOn_revRadialGaussMapPC {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    ContinuousOn (revRadialGaussMapPC K) (omegaDualCone C \ singularDualDirections C K) := by
  let S := omegaDualCone C \ singularDualDirections C K
  have hcont_vec : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦
      ‖revSphericalImageMap K u‖⁻¹ • revSphericalImageMap K u) S :=
    ((continuousOn_revSphericalImageMap hK).norm.inv₀ fun u hu ↦
      norm_ne_zero_iff.mpr (revSphericalImageMap_ne_zero hK hu.1)).smul
      (continuousOn_revSphericalImageMap hK)
  have hcont_coe : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦
      (revRadialGaussMapPC K u : E)) S :=
    hcont_vec.congr fun u hu ↦ revRadialGaussMapPC_apply_of_ne_zero
      (revSphericalImageMap_ne_zero hK hu.1)
  rw [continuousOn_iff_continuous_domRestrict] at hcont_coe ⊢
  exact hcont_coe.subtype_mk fun u ↦ (revRadialGaussMapPC K u.1).2

end FiniteDimMaps

end RadialGaussMaps

/-! ### Section 3: Admissible dual measures and the Gauss image measure $\lambda(K, \cdot)$ -/

section GaussImageMeasureDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The **Gauss image measure** $\lambda(K, \cdot)$ associated with `K`, defined as the pushforward
under `revRadialGaussMapPC K` of `lam.restrict (dualActiveDomain C K)`. -/
noncomputable def gaussImageMeasure (C : ProperCone ℝ E)
    (lam : Measure (Metric.sphere (0 : E) 1)) (K : Set E) :
    Measure (Metric.sphere (0 : E) 1) :=
  Measure.map (revRadialGaussMapPC K) (lam.restrict (dualActiveDomain C K))

/-- Definitional unfolding of `gaussImageMeasure`. -/
theorem gaussImageMeasure_def (C : ProperCone ℝ E) (lam : Measure (Metric.sphere (0 : E) 1))
    (K : Set E) :
    gaussImageMeasure C lam K =
      Measure.map (revRadialGaussMapPC K) (lam.restrict (dualActiveDomain C K)) := by
  rfl

/-- `gaussImageMeasure C lam K` is finite whenever `lam` is finite. -/
theorem isFiniteMeasure_gaussImageMeasure {C : ProperCone ℝ E}
    {lam : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure lam] (K : Set E) :
    IsFiniteMeasure (gaussImageMeasure C lam K) := by
  rw [gaussImageMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

/-- A Borel measure $\lambda$ on the unit sphere is an **admissible Gauss dual measure** for `C`
if it is nonzero, finite, concentrated on `closure (omegaDualCone C)`, and assigns measure zero
to every Borel subset of `closure (omegaDualCone C)` of Hausdorff dimension `finrank ℝ E - 2`. -/
def IsGaussDualMeasure (C : ProperCone ℝ E)
    (lam : Measure (Metric.sphere (0 : E) 1)) : Prop :=
  IsFiniteMeasure lam ∧
    lam (closure (omegaDualCone C))ᶜ = 0 ∧
    lam Set.univ ≠ 0 ∧
    ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
      s ⊆ closure (omegaDualCone C) →
      dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → lam s = 0

/-- Definitional unfolding of `IsGaussDualMeasure`. -/
theorem isGaussDualMeasure_def (C : ProperCone ℝ E) (lam : Measure (Metric.sphere (0 : E) 1)) :
    IsGaussDualMeasure C lam =
      (IsFiniteMeasure lam ∧
        lam (closure (omegaDualCone C))ᶜ = 0 ∧
        lam Set.univ ≠ 0 ∧
        ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
          s ⊆ closure (omegaDualCone C) →
          dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → lam s = 0) := by
  rfl

@[simp, grind =]
theorem isGaussDualMeasure_iff {C : ProperCone ℝ E} {lam : Measure (Metric.sphere (0 : E) 1)} :
    IsGaussDualMeasure C lam ↔
      IsFiniteMeasure lam ∧
        lam (closure (omegaDualCone C))ᶜ = 0 ∧
        lam Set.univ ≠ 0 ∧
        ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
          s ⊆ closure (omegaDualCone C) →
          dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → lam s = 0 :=
  Iff.rfl

/-- An admissible Gauss dual measure is finite. -/
theorem IsGaussDualMeasure.isFiniteMeasure {C : ProperCone ℝ E}
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    IsFiniteMeasure lam :=
  hlam.1

/-- An admissible Gauss dual measure vanishes outside `closure (omegaDualCone C)`. -/
theorem IsGaussDualMeasure.measure_compl_closure {C : ProperCone ℝ E}
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    lam (closure (omegaDualCone C))ᶜ = 0 :=
  hlam.2.1

/-- An admissible Gauss dual measure is nonzero on `Set.univ`. -/
theorem IsGaussDualMeasure.ne_zero {C : ProperCone ℝ E} {lam : Measure (Metric.sphere (0 : E) 1)}
    (hlam : IsGaussDualMeasure C lam) : lam Set.univ ≠ 0 :=
  hlam.2.2.1

/-- An admissible Gauss dual measure gives positive finite measure to `Set.univ`. -/
theorem IsGaussDualMeasure.measure_univ_pos {C : ProperCone ℝ E}
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    0 < lam Set.univ :=
  pos_iff_ne_zero.mpr hlam.ne_zero

end GaussImageMeasureDefs

section GaussImageMeasureBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `dualActiveDomain C K` is Borel measurable for every $C$-pseudo-cone `K`. -/
theorem measurableSet_dualActiveDomain {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    MeasurableSet (dualActiveDomain C K) := by
  let S := omegaDualCone C \ singularDualDirections C K
  have hS : MeasurableSet S :=
    (isOpen_omegaDualCone C).measurableSet.diff (measurableSet_singularDualDirections hK)
  have hcont : Continuous (S.domRestrict (revSphericalImageMap K)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_revSphericalImageMap hK)
  have hsub_meas :
      MeasurableSet ((S.domRestrict (revSphericalImageMap K)) ⁻¹' interior (C : Set E)) :=
    (isOpen_interior.preimage hcont).measurableSet
  have heq : dualActiveDomain C K =
      Subtype.val '' ((S.domRestrict (revSphericalImageMap K)) ⁻¹' interior (C : Set E)) := by
    ext u; simp only [mem_dualActiveDomain, Set.mem_image, Set.mem_preimage, Set.domRestrict_apply,
      Subtype.exists, Set.mem_sdiff, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hsub_meas

/-- `revRadialGaussMapPC K` is almost everywhere measurable on `lam.restrict (dualActiveDomain C K)`
for every $C$-pseudo-cone `K`. -/
theorem aemeasurable_revRadialGaussMapPC {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (lam : Measure (Metric.sphere (0 : E) 1)) :
    AEMeasurable (revRadialGaussMapPC K) (lam.restrict (dualActiveDomain C K)) :=
  ((continuousOn_revRadialGaussMapPC hK).mono
    fun _ hu ↦ (mem_dualActiveDomain.mp hu).1).aemeasurable (measurableSet_dualActiveDomain hK)

/-- For an admissible Gauss dual measure, `lam (omegaDualCone C) = lam Set.univ`. -/
theorem IsGaussDualMeasure.measure_omegaDualCone_eq_univ {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    lam (omegaDualCone C) = lam Set.univ :=
  Convex.measure_omegaDualCone_eq_univ hdim hsal hint hlam.2.2.2 hlam.measure_compl_closure

/-- An admissible Gauss dual measure vanishes outside `omegaDualCone C`. -/
theorem IsGaussDualMeasure.measure_compl_omegaDualCone {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    lam (omegaDualCone C)ᶜ = 0 := by
  have hfin : lam (omegaDualCone C) ≠ ∞ :=
    have := hlam.isFiniteMeasure; measure_ne_top lam (omegaDualCone C)
  have hcompl := measure_compl (isOpen_omegaDualCone C).measurableSet hfin
  rw [hlam.measure_omegaDualCone_eq_univ hdim hsal hint, tsub_self] at hcompl
  exact hcompl

/-- For an admissible Gauss dual measure, `lam (singularDualDirections C K) = 0`. -/
theorem IsGaussDualMeasure.measure_singularDualDirections_eq_zero {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    lam (singularDualDirections C K) = 0 :=
  Convex.measure_singularDualDirections_eq_zero hdim hsal hint hK hlam.2.2.2

/-- For an admissible Gauss dual measure, the boundary of `polarCone C` on the sphere has measure
zero. -/
theorem IsGaussDualMeasure.measure_frontier_polarCone_sphere_eq_zero {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    lam {u : Metric.sphere (0 : E) 1 | u.1 ∈ frontier (polarCone C : Set E)} = 0 :=
  Convex.measure_frontier_polarCone_sphere_eq_zero hdim hsal hint hlam.2.2.2

/-- Equation `(2.x)`: for an admissible Gauss dual measure,
`lam (fullSingularDualDirections C K) = 0`. -/
theorem IsGaussDualMeasure.measure_fullSingularDualDirections_eq_zero {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    lam (fullSingularDualDirections C K) = 0 := by
  refine measure_mono_null (fullSingularDualDirections_subset hsal hK) ?_
  rw [measure_union_null_iff]
  exact ⟨hlam.measure_singularDualDirections_eq_zero hdim hsal hint hK,
    hlam.measure_frontier_polarCone_sphere_eq_zero hdim hsal hint⟩

/-- Almost every dual direction under an admissible Gauss dual measure belongs to
`omegaDualCone C \ singularDualDirections C K`. -/
theorem IsGaussDualMeasure.ae_mem_omegaDualCone_sdiff_singular {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam) :
    ∀ᵐ u ∂lam, u ∈ omegaDualCone C \ singularDualDirections C K := by
  rw [ae_iff]
  have hsub : {u : Metric.sphere (0 : E) 1 | ¬ u ∈ omegaDualCone C \ singularDualDirections C K} ⊆
      (omegaDualCone C)ᶜ ∪ singularDualDirections C K := by
    intro u hu; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_not] at hu
    by_cases h1 : u ∈ omegaDualCone C
    · exact Or.inr (hu h1)
    · exact Or.inl h1
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨hlam.measure_compl_omegaDualCone hdim hsal hint,
    hlam.measure_singularDualDirections_eq_zero hdim hsal hint hK⟩

/-- For every $C$-pseudo-cone `K`, `gaussImageMeasure C lam K` vanishes outside `omegaCone C`. -/
theorem gaussImageMeasure_compl_omegaCone {C : ProperCone ℝ E}
    (lam : Measure (Metric.sphere (0 : E) 1)) {K : Set E} (hK : IsCPseudoCone C K) :
    gaussImageMeasure C lam K (omegaCone C)ᶜ = 0 := by
  rw [gaussImageMeasure_def, Measure.map_apply_of_aemeasurable
    (aemeasurable_revRadialGaussMapPC hK lam) (isOpen_omegaCone C).measurableSet.compl,
    Measure.restrict_apply' (measurableSet_dualActiveDomain hK)]
  have hdisj : revRadialGaussMapPC K ⁻¹' (omegaCone C)ᶜ ∩ dualActiveDomain C K = ∅ := by
    ext u
    refine ⟨fun ⟨hu_pre, hu_act⟩ ↦ ?_, False.elim⟩
    have hact := mem_dualActiveDomain.mp hu_act
    exact hu_pre (revRadialGaussMapPC_mem_omegaCone_of_mem_interior hK hact.1.1 hact.2)
  rw [hdisj, measure_empty]

/-- Every Borel subset `η` has `lam`-null-measurable radial Gauss image `radialGaussImage C K η`
when `lam` is an admissible Gauss dual measure. -/
theorem nullMeasurableSet_radialGaussImage {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)}
    (hη : MeasurableSet η) :
    NullMeasurableSet (radialGaussImage C K η) lam := by
  let S := omegaDualCone C \ singularDualDirections C K
  let B := dualActiveDomain C K ∩ revRadialGaussMapPC K ⁻¹' η
  have hB_meas : MeasurableSet B := by
    have hcont : ContinuousOn (revRadialGaussMapPC K) S := continuousOn_revRadialGaussMapPC hK
    have hB_eq : B = Subtype.val ''
        ((dualActiveDomain C K).domRestrict (revRadialGaussMapPC K) ⁻¹' η) := by
      ext u; simp only [B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image,
        Set.domRestrict_apply, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hB_eq]
    have hsub_cont : Continuous ((dualActiveDomain C K).domRestrict (revRadialGaussMapPC K)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (hcont.mono fun _ hu ↦ (mem_dualActiveDomain.mp hu).1)
    have hemb := MeasurableEmbedding.subtype_coe (measurableSet_dualActiveDomain hK)
    exact hemb.measurableSet_image.mpr (hη.preimage hsub_cont.measurable)
  have hae : (radialGaussImage C K η : Set (Metric.sphere (0 : E) 1)) =ᵐ[lam] B := by
    filter_upwards [hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint hK] with u hu
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmem : u ∈ radialGaussImage C K η ∩ S := ⟨h, hu⟩
      rwa [radialGaussImage_inter_nonsingular_eq_preimage hK η] at hmem
    · have hmem : u ∈ radialGaussImage C K η ∩ S := by
        rwa [radialGaussImage_inter_nonsingular_eq_preimage hK η]
      exact hmem.1
  exact hB_meas.nullMeasurableSet.congr hae.symm

/-- Defining measure property: for any admissible dual measure `lam`, $C$-pseudo-cone `K`, and
Borel set `η`, `gaussImageMeasure C lam K η = lam (radialGaussImage C K η)`. -/
theorem gaussImageMeasure_apply {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)}
    (hη : MeasurableSet η) :
    gaussImageMeasure C lam K η = lam (radialGaussImage C K η) := by
  let S := omegaDualCone C \ singularDualDirections C K
  let B := dualActiveDomain C K ∩ revRadialGaussMapPC K ⁻¹' η
  rw [gaussImageMeasure_def,
    Measure.map_apply_of_aemeasurable (aemeasurable_revRadialGaussMapPC hK lam) hη,
    Measure.restrict_apply' (measurableSet_dualActiveDomain hK), Set.inter_comm]
  refine measure_congr ?_
  filter_upwards [hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint hK] with u hu
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : u ∈ radialGaussImage C K η ∩ S := by
      rwa [radialGaussImage_inter_nonsingular_eq_preimage hK η]
    exact hmem.1
  · have hmem : u ∈ radialGaussImage C K η ∩ S := ⟨h, hu⟩
    rwa [radialGaussImage_inter_nonsingular_eq_preimage hK η] at hmem

/-- Nullity criterion: if `radialGaussImage C K s` is contained in the polar cone boundary union
`singularDualDirections C K`, then `gaussImageMeasure C lam K s = 0`. -/
theorem gaussImageMeasure_eq_zero_of_radialGaussImage_subset {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {s : Set (Metric.sphere (0 : E) 1)}
    (hs : MeasurableSet s)
    (hsub : radialGaussImage C K s ⊆
      {u : Metric.sphere (0 : E) 1 | u.1 ∈ frontier (polarCone C : Set E)} ∪
        singularDualDirections C K) :
    gaussImageMeasure C lam K s = 0 := by
  rw [gaussImageMeasure_apply hdim hsal hint hlam hK hs]
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨hlam.measure_frontier_polarCone_sphere_eq_zero hdim hsal hint,
    hlam.measure_singularDualDirections_eq_zero hdim hsal hint hK⟩

end GaussImageMeasureBorel

end Papers.arxiv_2412_06005
