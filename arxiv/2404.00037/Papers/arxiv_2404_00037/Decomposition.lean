module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja,
"On the structure vector field in lightlike hypersurfaces",
arXiv:2404.00037 (v1), https://arxiv.org/abs/2404.00037v1.
Original paper copyright (c) 2024 Samuel Ssekajja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.Contact.PseudoMetric
public import PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface

import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Frame-Free Decomposition and Screen Adaptation of the Structure Vector Field

This module formalizes the pointwise screen-adaptation existence theorems and the canonical
frame-free decomposition of the ambient structure (Reeb) vector field along a smooth lightlike
hypersurface `L` of a semi-Riemannian almost contact metric manifold `(M', S)`, together with
the induced subbundle `D' = (φ(TM⊥) ⊕ φ(tr(TM)))⊥ ⊓ S(TM)` and its Gram-determinant splitting
criteria.

## Main declarations

* **Pointwise screen adaptation (`Papers.arxiv_2404_00037`)**:
  `map_orthogonal_φ_le_hyperplane`, `disjoint_map_orthogonal_φ_orthogonal`,
  `exists_isScreenSubspace_phi_adapted`, `exists_isScreenSubspace_phi_adapted_and_ξ_mem`.
* **Frame-free canonical decomposition (`Papers.arxiv_2404_00037`)**:
  `isCompl_transversalSubspace_tangentSubspace`, `reebScreenVec`, `reebTransversalVec`,
  `reebNormalVec`, `reebAB`, `reeb_eq_add`, `eq_reebScreenVec_and_normal_and_transversal_of_eq`,
  `reebScreenVec_eq_ambientScreenProj`, `reebNormalVec_eq_smul`, `reebTransversalVec_eq_smul`,
  `reebAB_eq_mul`, `reeb_eq_reebScreenVec_add_smul`,
  `metric_reebScreenVec_self_add_two_mul_reebAB`,
  `η_eq_metric_reebScreenVec_of_mem_ambientScreenSubspace`.
* **Screen adaptation and subbundle `D'` (`Papers.arxiv_2404_00037`)**:
  `map_normalSubspace_φ_le_tangentSubspace`, `disjoint_map_normalSubspace_φ_normalSubspace`,
  `finrank_map_normalSubspace_φ`, `finrank_map_transversalSubspace_φ`,
  `metric_φ_rad_self`, `metric_φ_transversalVec_self`, `metric_φ_rad_φ_transversalVec`,
  `gram_det_φ_rad_φ_transversalVec`, `IsScreenPhiAdapted`,
  `map_transversalSubspace_φ_le_ambientScreenSubspace`, `phiRadTransSubspace`, `dPrimeSubspace`,
  `reebScreenVec_mem_dPrimeSubspace`, `reeb_phiRadTrans_coeff_relations`,
  `phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace`,
  `nondegenerate_restrict_dPrimeSubspace_of_two_mul_reebAB_ne_one`,
  `phiRadTransSubspace_sup_dPrimeSubspace_sup_normalSubspace_eq_tangentSubspace`,
  `phiRadTransSubspace_sup_dPrimeSubspace_sup_orthogonal_screen_eq_top`.

## Source correspondence

* Section 2 of `arXiv:2404.00037v1`:
  Equations `(\ref{p1})`--`(\ref{n100})` and Gauss--Weingarten preliminaries are provided by
  `PaperLib.Geometry.Contact.PseudoMetric`,
  `PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface`, and
  `PaperLib.Geometry.PseudoRiemannian.LightlikeGaussWeingarten`.
* Section 3 of `arXiv:2404.00037v1`:
  - : `reebScreenVec`, `reebNormalVec`, `reebTransversalVec`, `reebAB`, `reeb_eq_add`,
    `reeb_eq_reebScreenVec_add_smul`, `metric_reebScreenVec_self_add_two_mul_reebAB`.
  - , , , : `IsScreenPhiAdapted`,
    `phiRadTransSubspace`, `dPrimeSubspace`,
    `phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace`,
    `phiRadTransSubspace_sup_dPrimeSubspace_sup_normalSubspace_eq_tangentSubspace`,
    `phiRadTransSubspace_sup_dPrimeSubspace_sup_orthogonal_screen_eq_top`.
  - , , : `reebScreenVec_mem_dPrimeSubspace`,
    `reeb_phiRadTrans_coeff_relations`.

## Formalization Notes

* In `arXiv:2404.00037v1`, the orthogonal splitting `(\ref{p13})` of `S(TM)` into
  `φ(TM⊥) ⊕ φ(tr(TM))` and `D'` holds at `x : M` when `2 * reebAB S L x ≠ 1`, since the Gram
  determinant of `{φ ξ, φ N}` equals `2 * reebAB - 1`. At `2 * reebAB = 1`, `φ(TM⊥)` and
  `φ(tr(TM))` may intersect or degenerate, yet `reebScreenVec` still belongs unconditionally to
  `D'` (`f₁ = f₂ = 0`).
-/

public section

noncomputable section

open Bundle ContactGeometry FiberBundle Filter Function Manifold Module PseudoRiemannian
  Set TauCeti.AlmostContactStructure TauCeti.Manifold Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2404_00037

/-! ### 1. Pointwise Screen Adaptation in Almost Contact Semi-Riemannian Spaces -/

section PointwiseScreenAdaptation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {S₀ : TauCeti.AlmostContactStructure V} {g : LinearMap.BilinForm ℝ V}

private theorem exists_isCompl_ge_of_disjoint {W : Type*} [AddCommGroup W] [Module ℝ W]
    {P₀ R₀ : Submodule ℝ W} (hdisj : Disjoint P₀ R₀) :
    ∃ K : Submodule ℝ W, IsCompl K R₀ ∧ P₀ ≤ K := by
  obtain ⟨Q, hQ⟩ := (P₀ ⊔ R₀).exists_isCompl
  refine ⟨P₀ ⊔ Q, ⟨Submodule.disjoint_def.mpr fun u huPQ huR ↦ ?_, codisjoint_iff.mpr ?_⟩,
    le_sup_left⟩
  · obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp huPQ
    have hq0 : q = 0 := Submodule.disjoint_def.mp hQ.disjoint q
      (by simpa using (P₀ ⊔ R₀).sub_mem (Submodule.mem_sup_right huR) (Submodule.mem_sup_left hp))
      hq
    rw [hq0, add_zero] at huR ⊢
    exact Submodule.disjoint_def.mp hdisj p hp huR
  · exact (by ac_rfl : (P₀ ⊔ Q) ⊔ R₀ = (P₀ ⊔ R₀) ⊔ Q).trans hQ.sup_eq_top

omit [FiniteDimensional ℝ V] in
private theorem exists_screen_ge_of_le_of_disjoint {H P : Submodule ℝ V}
    (hH : g.IsLightlikeHyperplane H) (hPH : P ≤ H) (hdisj : Disjoint P (g.orthogonal H)) :
    ∃ S_sub : Submodule ℝ V, g.IsScreenSubspace H S_sub ∧ P ≤ S_sub := by
  let P₀ : Submodule ℝ H := P.comap H.subtype
  let R₀ : Submodule ℝ H := (g.orthogonal H).comap H.subtype
  have hdisj₀ : Disjoint P₀ R₀ := Submodule.disjoint_def.mpr fun u huP huR ↦
    Subtype.ext (Submodule.disjoint_def.mp hdisj u huP huR)
  obtain ⟨K, hCompl, hPK⟩ := exists_isCompl_ge_of_disjoint hdisj₀
  have hmapR : R₀.map H.subtype = g.orthogonal H :=
    Submodule.map_comap_eq_self (H.range_subtype.symm ▸ hH.orthogonal_le)
  have hmapP : P₀.map H.subtype = P :=
    Submodule.map_comap_eq_self (H.range_subtype.symm ▸ hPH)
  refine ⟨K.map H.subtype, g.isScreenSubspace_iff H (K.map H.subtype) |>.mpr
    ⟨hH, Submodule.map_subtype_le H K, ?_, ?_⟩, hmapP ▸ Submodule.map_mono hPK⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨u, huK, rfl⟩ huO
    simp [Submodule.disjoint_def.mp hCompl.disjoint u huK huO]
  · calc
      K.map H.subtype ⊔ g.orthogonal H = (K ⊔ R₀).map H.subtype := by
        rw [Submodule.map_sup, hmapR]
      _ = (⊤ : Submodule ℝ H).map H.subtype := by rw [hCompl.sup_eq_top]
      _ = H := Submodule.map_subtype_top H

/-- For any lightlike hyperplane `H` of a finite-dimensional semi-Riemannian almost contact metric
space `(V, S₀, g)`, the `φ`-image of the normal radical `g.orthogonal H` lies inside `H`. -/
theorem map_orthogonal_φ_le_hyperplane (hg : S₀.IsPseudoMetric g)
    {H : Submodule ℝ V} (hH : g.IsLightlikeHyperplane H) :
    (g.orthogonal H).map S₀.φ ≤ H := by
  obtain ⟨ξ, hξ, hξ0⟩ := hH.exists_ne_zero_mem_orthogonal
  rw [hH.orthogonal_eq_span_singleton hξ hξ0, Submodule.map_span, Set.image_singleton,
    Submodule.span_le, Set.singleton_subset_iff]
  exact (hH.mem_iff_apply_eq_zero hξ hξ0).mpr (hg.apply_φ_self ξ)

/-- For any lightlike hyperplane `H` of `(V, S₀, g)`, `(g.orthogonal H).map S₀.φ` meets the normal
radical `g.orthogonal H` trivially. -/
theorem disjoint_map_orthogonal_φ_orthogonal (hg : S₀.IsPseudoMetric g)
    {H : Submodule ℝ V} (hH : g.IsLightlikeHyperplane H) :
    Disjoint ((g.orthogonal H).map S₀.φ) (g.orthogonal H) := by
  obtain ⟨ξ, hξ, hξ0⟩ := hH.exists_ne_zero_mem_orthogonal
  rw [hH.orthogonal_eq_span_singleton hξ hξ0, Submodule.map_span, Set.image_singleton,
    Submodule.disjoint_def]
  intro w hwφ hwξ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwφ
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hwξ
  have hli := hg.linearIndependent_pair_φ_of_null hξ0
    (hH.apply_self_eq_zero_of_mem_orthogonal hξ)
  have hrel : (-d) • ξ + c • S₀.φ ξ = 0 := by rw [neg_smul, hd, neg_add_cancel]
  have hc0 : c = 0 := by
    simpa using Fintype.linearIndependent_iff.mp hli ![-d, c]
      (by simpa [Fin.sum_univ_two] using hrel) 1
  rw [hc0, zero_smul]

/-- Every lightlike hyperplane `H` of `(V, S₀, g)` admits a screen subspace `S_sub` containing
`(g.orthogonal H).map S₀.φ`. -/
theorem exists_isScreenSubspace_phi_adapted (hg : S₀.IsPseudoMetric g)
    {H : Submodule ℝ V} (hH : g.IsLightlikeHyperplane H) :
    ∃ S_sub : Submodule ℝ V, g.IsScreenSubspace H S_sub ∧ (g.orthogonal H).map S₀.φ ≤ S_sub :=
  exists_screen_ge_of_le_of_disjoint hH (map_orthogonal_φ_le_hyperplane hg hH)
    (disjoint_map_orthogonal_φ_orthogonal hg hH)

/-- Whenever the characteristic vector `S₀.ξ` belongs to a lightlike hyperplane `H` of `(V, S₀, g)`,
there exists a screen subspace `S_sub` of `H` containing both `(g.orthogonal H).map S₀.φ` and
`S₀.ξ`. -/
theorem exists_isScreenSubspace_phi_adapted_and_ξ_mem (hg : S₀.IsPseudoMetric g)
    {H : Submodule ℝ V} (hH : g.IsLightlikeHyperplane H) (hξH : S₀.ξ ∈ H) :
    ∃ S_sub : Submodule ℝ V,
      g.IsScreenSubspace H S_sub ∧ (g.orthogonal H).map S₀.φ ≤ S_sub ∧ S₀.ξ ∈ S_sub := by
  let P : Submodule ℝ V := (g.orthogonal H).map S₀.φ ⊔ (ℝ ∙ S₀.ξ)
  have hPH : P ≤ H := sup_le (map_orthogonal_φ_le_hyperplane hg hH)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hξH))
  have hdisjP : Disjoint P (g.orthogonal H) := by
    obtain ⟨ξ₀, hξ₀, hξ₀0⟩ := hH.exists_ne_zero_mem_orthogonal
    have hηξ₀ : S₀.η ξ₀ = 0 :=
      hg.apply_ξ_left ξ₀ ▸ (hH.mem_iff_apply_eq_zero hξ₀ hξ₀0).mp hξH
    rw [Submodule.disjoint_def]
    intro u huP huO
    obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp huP
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
      ((hH.orthogonal_eq_span_singleton hξ₀ hξ₀0) ▸ huO)
    have hc0 : c = 0 := by
      simpa [map_add, map_smul, smul_eq_mul, S₀.η_φ, S₀.η_ξ, hηξ₀] using congrArg S₀.η hd.symm
    rw [hc0, zero_smul, add_zero] at huO ⊢
    exact Submodule.disjoint_def.mp (disjoint_map_orthogonal_φ_orthogonal hg hH)
      (S₀.φ z) (Submodule.mem_map_of_mem hz) huO
  obtain ⟨S_sub, hS, hPS⟩ := exists_screen_ge_of_le_of_disjoint hH hPH hdisjP
  exact ⟨S_sub, hS, le_sup_left.trans hPS,
    hPS (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩

end PointwiseScreenAdaptation

/-! ### 2. Frame-Free Canonical Decomposition of the Structure Vector Field -/

section CanonicalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E H_M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H_M' : Type*} [TopologicalSpace H_M'] {I' : ModelWithCorners ℝ E' H_M'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I' ∞ M']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]

/-- At every point `x : M`, `L.transversalSubspace x` and `L.tangentSubspace x` are complementary
subspaces of the ambient tangent space. -/
theorem isCompl_transversalSubspace_tangentSubspace
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    IsCompl (L.transversalSubspace x) (L.tangentSubspace x) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [L.transversalSubspace_def]
  exact (L.isScreenSubspace x).isCompl_hyperplane_transversal.symm

/-- Canonical screen component `W` of `S.ξ (L.immersion x)`, obtained by projecting onto
`L.ambientScreenSubspace x` along its metric orthogonal complement. -/
def reebScreenVec (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) : TangentSpace I' (L.immersion x) :=
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  (L.ambientScreenSubspace x).projection
    ((S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x))
    (L.isScreenSubspace x).isCompl_screen_orthogonal (S.ξ (L.immersion x))

/-- Explicit projection formula for `reebScreenVec`. -/
theorem reebScreenVec_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
    reebScreenVec S L x =
      (L.ambientScreenSubspace x).projection
        ((S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x))
        (L.isScreenSubspace x).isCompl_screen_orthogonal (S.ξ (L.immersion x)) := by
  rfl

/-- Canonical lightlike transversal component `b N` of `S.ξ (L.immersion x)`, obtained by
projecting onto `L.transversalSubspace x` along `L.tangentSubspace x`. -/
def reebTransversalVec (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) : TangentSpace I' (L.immersion x) :=
  (L.transversalSubspace x).projection (L.tangentSubspace x)
    (isCompl_transversalSubspace_tangentSubspace S L x) (S.ξ (L.immersion x))

/-- Explicit projection formula for `reebTransversalVec`. -/
theorem reebTransversalVec_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    reebTransversalVec S L x =
      (L.transversalSubspace x).projection (L.tangentSubspace x)
        (isCompl_transversalSubspace_tangentSubspace S L x) (S.ξ (L.immersion x)) := by
  rfl

/-- Canonical normal radical component `a ξ` of `S.ξ (L.immersion x)` along `L.normalSubspace x`. -/
def reebNormalVec (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) : TangentSpace I' (L.immersion x) :=
  S.ξ (L.immersion x) - reebScreenVec S L x - reebTransversalVec S L x

/-- Explicit formula for `reebNormalVec`. -/
theorem reebNormalVec_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    reebNormalVec S L x =
      S.ξ (L.immersion x) - reebScreenVec S L x - reebTransversalVec S L x := by
  rfl

/-- Frame-invariant scalar product `a b = g'(reebNormalVec, reebTransversalVec)` of the normal and
transversal components of the Reeb vector field at `x : M`. -/
def reebAB (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) : ℝ :=
  S.metric (L.immersion x) (reebNormalVec S L x) (reebTransversalVec S L x)

/-- Explicit formula for `reebAB`. -/
theorem reebAB_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    reebAB S L x =
      S.metric (L.immersion x) (reebNormalVec S L x) (reebTransversalVec S L x) := by
  rfl

/-- `reebScreenVec S L x` belongs to `L.ambientScreenSubspace x`. -/
theorem reebScreenVec_mem_ambientScreenSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    reebScreenVec S L x ∈ L.ambientScreenSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [reebScreenVec_def]
  exact Submodule.projection_apply_mem _ _

/-- `reebTransversalVec S L x` belongs to `L.transversalSubspace x`. -/
theorem reebTransversalVec_mem_transversalSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    reebTransversalVec S L x ∈ L.transversalSubspace x := by
  rw [reebTransversalVec_def]
  exact Submodule.projection_apply_mem _ _

/-- `reebNormalVec S L x` belongs to `L.normalSubspace x`. -/
theorem reebNormalVec_mem_normalSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    reebNormalVec S L x ∈ L.normalSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have horth : S.ξ (L.immersion x) - reebScreenVec S L x ∈
      (S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x) := by
    rw [reebScreenVec_def]
    exact Submodule.sub_projection_mem (L.isScreenSubspace x).isCompl_screen_orthogonal _
  rw [← (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen,
    ← L.normalSubspace_def, ← L.transversalSubspace_def] at horth
  obtain ⟨n, hn, t, ht, hnt⟩ := Submodule.mem_sup.mp horth
  have hζ : S.ξ (L.immersion x) = (reebScreenVec S L x + n) + t := by
    calc
      S.ξ (L.immersion x) = reebScreenVec S L x + (S.ξ (L.immersion x) - reebScreenVec S L x) :=
        (add_sub_cancel _ _).symm
      _ = reebScreenVec S L x + (n + t) := by rw [← hnt]
      _ = (reebScreenVec S L x + n) + t := (add_assoc _ _ _).symm
  have hn_tan : n ∈ L.tangentSubspace x :=
    (L.isLightlikeHyperplane x).orthogonal_le (by rwa [← L.normalSubspace_def])
  have htan : reebScreenVec S L x + n ∈ L.tangentSubspace x :=
    (L.tangentSubspace x).add_mem
      ((L.isScreenSubspace x).le (reebScreenVec_mem_ambientScreenSubspace S L x)) hn_tan
  have htr : reebTransversalVec S L x = t := by
    rw [reebTransversalVec_def, hζ, map_add,
      Submodule.projection_apply_of_mem_right _ htan,
      Submodule.projection_apply_of_mem_left _ ht, zero_add]
  have hnorm : reebNormalVec S L x = n := by
    rw [reebNormalVec_def, ← hnt, htr, add_sub_cancel_right]
  exact hnorm ▸ hn

/-- Frame-free global decomposition `ζ = reebScreenVec + reebNormalVec + reebTransversalVec` at
every point `x : M`. -/
theorem reeb_eq_add (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    S.ξ (L.immersion x) =
      reebScreenVec S L x + reebNormalVec S L x + reebTransversalVec S L x := by
  rw [reebNormalVec_def]; abel

/-- Uniqueness of the three components of `S.ξ (L.immersion x)` in
`ambientScreenSubspace ⊕ normalSubspace ⊕ transversalSubspace`. -/
theorem eq_reebScreenVec_and_normal_and_transversal_of_eq
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {w n t : TangentSpace I' (L.immersion x)}
    (hw : w ∈ L.ambientScreenSubspace x) (hn : n ∈ L.normalSubspace x)
    (ht : t ∈ L.transversalSubspace x) (hζ : S.ξ (L.immersion x) = w + n + t) :
    w = reebScreenVec S L x ∧ n = reebNormalVec S L x ∧ t = reebTransversalVec S L x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hnt_orth : n + t ∈
      (S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x) := by
    rw [← (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen,
      ← L.normalSubspace_def, ← L.transversalSubspace_def]
    exact Submodule.add_mem_sup hn ht
  have hw_eq : w = reebScreenVec S L x := by
    rw [reebScreenVec_def, hζ, add_assoc, map_add,
      Submodule.projection_apply_of_mem_left _ hw,
      Submodule.projection_apply_of_mem_right _ hnt_orth, add_zero]
  have hn_tan : n ∈ L.tangentSubspace x :=
    (L.isLightlikeHyperplane x).orthogonal_le (by rwa [← L.normalSubspace_def])
  have hwn_tan : w + n ∈ L.tangentSubspace x :=
    (L.tangentSubspace x).add_mem ((L.isScreenSubspace x).le hw) hn_tan
  have ht_eq : t = reebTransversalVec S L x := by
    rw [reebTransversalVec_def, hζ, map_add,
      Submodule.projection_apply_of_mem_right _ hwn_tan,
      Submodule.projection_apply_of_mem_left _ ht, zero_add]
  refine ⟨hw_eq, ?_, ht_eq⟩
  rw [reebNormalVec_def, ← hw_eq, ← ht_eq, hζ]; abel

private theorem reeb_components_eq_of_rad (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
    reebScreenVec S L x = (L.isScreenSubspace x).ambientScreenProj ξ (S.ξ (L.immersion x)) ∧
      reebNormalVec S L x = S.η (L.immersion x) (L.transversalVec x ξ) • ξ ∧
      reebTransversalVec S L x = S.η (L.immersion x) ξ • L.transversalVec x ξ := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  have hdecomp := (L.isScreenSubspace x).eq_ambientScreenProj_add ξ (S.ξ (L.immersion x))
  have hw := (L.isScreenSubspace x).ambientScreenProj_mem_screen hξ' hξ0 (S.ξ (L.immersion x))
  have hn : (S.metric (L.immersion x)) (S.ξ (L.immersion x))
      ((L.isScreenSubspace x).lightlikeTransversalVec ξ) • ξ ∈ L.normalSubspace x :=
    (L.normalSubspace x).smul_mem _ hξ
  have ht : (S.metric (L.immersion x)) (S.ξ (L.immersion x)) ξ •
      (L.isScreenSubspace x).lightlikeTransversalVec ξ ∈ L.transversalSubspace x := by
    rw [L.transversalSubspace_def,
      (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨hw_eq, hn_eq, ht_eq⟩ :=
    eq_reebScreenVec_and_normal_and_transversal_of_eq S L x hw hn ht hdecomp
  refine ⟨hw_eq.symm, ?_, ?_⟩
  · rw [← hn_eq, ← L.transversalVec_def x ξ]; simp only [S.metric_ξ_apply]
  · rw [← ht_eq, ← L.transversalVec_def x ξ]; simp only [S.metric_ξ_apply]

/-- Local `ξ`-frame formula identifying `reebScreenVec S L x` with `ambientScreenProj ξ (S.ξ _)`. -/
theorem reebScreenVec_eq_ambientScreenProj (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
    reebScreenVec S L x = (L.isScreenSubspace x).ambientScreenProj ξ (S.ξ (L.immersion x)) :=
  (reeb_components_eq_of_rad S L x hξ hξ0).1

/-- Local `ξ`-frame formula `reebNormalVec S L x = η(N) • ξ` for any nonzero normal vector `ξ`. -/
theorem reebNormalVec_eq_smul (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    reebNormalVec S L x = S.η (L.immersion x) (L.transversalVec x ξ) • ξ :=
  (reeb_components_eq_of_rad S L x hξ hξ0).2.1

/-- Local `ξ`-frame formula `reebTransversalVec S L x = η(ξ) • N` for any nonzero normal `ξ`. -/
theorem reebTransversalVec_eq_smul (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    reebTransversalVec S L x = S.η (L.immersion x) ξ • L.transversalVec x ξ :=
  (reeb_components_eq_of_rad S L x hξ hξ0).2.2

/-- Local `ξ`-frame formula `reebAB S L x = η(N) * η(ξ)` for any nonzero normal vector `ξ`. -/
theorem reebAB_eq_mul (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    reebAB S L x = S.η (L.immersion x) (L.transversalVec x ξ) * S.η (L.immersion x) ξ := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  rw [reebAB_def, reebNormalVec_eq_smul S L x hξ hξ0, reebTransversalVec_eq_smul S L x hξ hξ0]
  have hξN : S.metric (L.immersion x) ξ (L.transversalVec x ξ) = 1 := by
    rw [L.transversalVec_def]
    exact (L.isScreenSubspace x).apply_lightlikeTransversalVec hξ' hξ0
  simp only [map_smul, smul_apply, smul_eq_mul, hξN, mul_one]; ring

/-- Explicit local `ξ`-frame decomposition `ζ = W + η(N) • ξ + η(ξ) • N` of the Reeb vector. -/
theorem reeb_eq_reebScreenVec_add_smul (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    S.ξ (L.immersion x) =
      reebScreenVec S L x + S.η (L.immersion x) (L.transversalVec x ξ) • ξ +
        S.η (L.immersion x) ξ • L.transversalVec x ξ := by
  rw [← reebNormalVec_eq_smul S L x hξ hξ0, ← reebTransversalVec_eq_smul S L x hξ hξ0,
    ← reeb_eq_add S L x]

/-- Frame-free unit-norm identity `g'(W, W) + 2 (a b) = 1` for the screen component of `ζ`. -/
theorem metric_reebScreenVec_self_add_two_mul_reebAB
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    S.metric (L.immersion x) (reebScreenVec S L x) (reebScreenVec S L x) +
      2 * reebAB S L x = 1 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  have hq := (L.isScreenSubspace x).apply_self_eq_ambientScreenProj hξ' hξ0 (S.ξ (L.immersion x))
  rw [← reebScreenVec_eq_ambientScreenProj S L x hξ hξ0, ← L.transversalVec_def x ξ] at hq
  simp only [ContinuousLinearMap.toBilinForm_apply, S.metric_ξ_ξ, S.metric_ξ_apply] at hq
  rw [reebAB_eq_mul S L x hξ hξ0]; linarith

/-- When `reebScreenVec S L x = 0`, `2 * reebAB S L x = 1`. -/
theorem two_mul_reebAB_eq_one_of_reebScreenVec_eq_zero
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) (hW0 : reebScreenVec S L x = 0) :
    2 * reebAB S L x = 1 := by
  simpa [hW0] using metric_reebScreenVec_self_add_two_mul_reebAB S L x

/-- On `L.ambientScreenSubspace x`, the contact form `η` coincides with metric pairing against
`reebScreenVec S L x`. -/
theorem η_eq_metric_reebScreenVec_of_mem_ambientScreenSubspace
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {z : TangentSpace I' (L.immersion x)} (hz : z ∈ L.ambientScreenSubspace x) :
    S.η (L.immersion x) z = S.metric (L.immersion x) z (reebScreenVec S L x) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hnt_orth : reebNormalVec S L x + reebTransversalVec S L x ∈
      (S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x) := by
    rw [← (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen,
      ← L.normalSubspace_def, ← L.transversalSubspace_def]
    exact Submodule.add_mem_sup (reebNormalVec_mem_normalSubspace S L x)
      (reebTransversalVec_mem_transversalSubspace S L x)
  have hz_orth : S.metric (L.immersion x) z (reebNormalVec S L x + reebTransversalVec S L x) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp hnt_orth z hz
  rw [← S.metric_apply_ξ, reeb_eq_add S L x, add_assoc, map_add, hz_orth, add_zero]

/-! ### 3. Screen Adaptation, Gram Pairing Identities, and Canonical Subbundle `D'` -/

/-- Unconditional tangency `φ(TM⊥) ≤ TM` at every point `x : M`. -/
theorem map_normalSubspace_φ_le_tangentSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    (L.normalSubspace x).map (S.φ (L.immersion x)) ≤ L.tangentSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [L.normalSubspace_def, S.φ_def]
  exact map_orthogonal_φ_le_hyperplane (S.isPseudoMetric (L.immersion x))
    (L.isLightlikeHyperplane x)

/-- At every point `x : M`, `φ(TM⊥)` and `TM⊥` intersect trivially. -/
theorem disjoint_map_normalSubspace_φ_normalSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    Disjoint ((L.normalSubspace x).map (S.φ (L.immersion x))) (L.normalSubspace x) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [L.normalSubspace_def, S.φ_def]
  exact disjoint_map_orthogonal_φ_orthogonal (S.isPseudoMetric (L.immersion x))
    (L.isLightlikeHyperplane x)

/-- The image `(L.normalSubspace x).map (S.φ (L.immersion x))` has dimension `1`. -/
theorem finrank_map_normalSubspace_φ (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    Module.finrank ℝ ((L.normalSubspace x).map (S.φ (L.immersion x))) = 1 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ, hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  rw [L.normalSubspace_def, (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ hξ0,
    Submodule.map_span, Set.image_singleton, S.φ_def]
  exact finrank_span_singleton <| (S.isPseudoMetric (L.immersion x)).φ_ne_zero_of_null hξ0
    ((L.isLightlikeHyperplane x).apply_self_eq_zero_of_mem_orthogonal hξ)

/-- The image `(L.transversalSubspace x).map (S.φ (L.immersion x))` has dimension `1`. -/
theorem finrank_map_transversalSubspace_φ (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    Module.finrank ℝ ((L.transversalSubspace x).map (S.φ (L.immersion x))) = 1 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ, hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  rw [L.transversalSubspace_def,
    (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ hξ0,
    Submodule.map_span, Set.image_singleton, S.φ_def]
  exact finrank_span_singleton <| (S.isPseudoMetric (L.immersion x)).φ_ne_zero_of_null
    ((L.isScreenSubspace x).lightlikeTransversalVec_ne_zero hξ hξ0)
    ((L.isScreenSubspace x).apply_self_lightlikeTransversalVec hξ hξ0)

/-- Self-pairing `g'(φ ξ, φ ξ) = -(η ξ)^2` for any normal vector `ξ ∈ L.normalSubspace x`. -/
theorem metric_φ_rad_self (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) :
    S.metric (L.immersion x) (S.φ (L.immersion x) ξ) (S.φ (L.immersion x) ξ) =
      -(S.η (L.immersion x) ξ) ^ 2 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  have h0 : S.metric (L.immersion x) ξ ξ = 0 :=
    (L.isLightlikeHyperplane x).apply_self_eq_zero_of_mem_orthogonal hξ'
  rw [S.metric_φ_φ', h0, zero_sub, sq]

/-- Self-pairing `g'(φ N, φ N) = -(η N)^2` for the lightlike transversal `N` of a nonzero normal
vector `ξ`. -/
theorem metric_φ_transversalVec_self (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ))
        (S.φ (L.immersion x) (L.transversalVec x ξ)) =
      -(S.η (L.immersion x) (L.transversalVec x ξ)) ^ 2 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  have h0 : S.metric (L.immersion x) (L.transversalVec x ξ) (L.transversalVec x ξ) = 0 := by
    rw [L.transversalVec_def]
    exact (L.isScreenSubspace x).apply_self_lightlikeTransversalVec hξ' hξ0
  rw [S.metric_φ_φ', h0, zero_sub, sq]

/-- Cross-pairing `g'(φ ξ, φ N) = 1 - reebAB` for any nonzero normal vector `ξ`. -/
theorem metric_φ_rad_φ_transversalVec (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    S.metric (L.immersion x) (S.φ (L.immersion x) ξ)
        (S.φ (L.immersion x) (L.transversalVec x ξ)) =
      1 - reebAB S L x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  have hξN : S.metric (L.immersion x) ξ (L.transversalVec x ξ) = 1 := by
    rw [L.transversalVec_def]
    exact (L.isScreenSubspace x).apply_lightlikeTransversalVec hξ' hξ0
  rw [S.metric_φ_φ', hξN, reebAB_eq_mul S L x hξ hξ0, mul_comm]

/-- Gram determinant identity `g'(φ ξ, φ ξ) g'(φ N, φ N) - g'(φ ξ, φ N)^2 = 2 reebAB - 1` for
any nonzero normal vector `ξ`. -/
theorem gram_det_φ_rad_φ_transversalVec (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    S.metric (L.immersion x) (S.φ (L.immersion x) ξ) (S.φ (L.immersion x) ξ) *
        S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ))
          (S.φ (L.immersion x) (L.transversalVec x ξ)) -
      (S.metric (L.immersion x) (S.φ (L.immersion x) ξ)
        (S.φ (L.immersion x) (L.transversalVec x ξ))) ^ 2 =
      2 * reebAB S L x - 1 := by
  rw [metric_φ_rad_self S L x hξ, metric_φ_transversalVec_self S L x hξ hξ0,
    metric_φ_rad_φ_transversalVec S L x hξ hξ0, reebAB_eq_mul S L x hξ hξ0]
  ring

/-- A lightlike hypersurface `L` has a **φ-adapted screen distribution** with respect to `S` if
`φ(TM⊥) ≤ S(TM)` at every point `x : M`. -/
def IsScreenPhiAdapted (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) : Prop :=
  ∀ x : M, (L.normalSubspace x).map (S.φ (L.immersion x)) ≤ L.ambientScreenSubspace x

/-- Explicit unfolding of `IsScreenPhiAdapted`. -/
theorem isScreenPhiAdapted_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsScreenPhiAdapted S L ↔
      ∀ x : M, (L.normalSubspace x).map (S.φ (L.immersion x)) ≤ L.ambientScreenSubspace x :=
  Iff.rfl

@[simp, grind =]
theorem isScreenPhiAdapted_iff (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsScreenPhiAdapted S L ↔
      ∀ x : M, (L.normalSubspace x).map (S.φ (L.immersion x)) ≤ L.ambientScreenSubspace x :=
  Iff.rfl

/-- When `L` is `φ`-screen-adapted, `φ(tr(TM))` also lies in `S(TM)` at every point `x : M`. -/
theorem map_transversalSubspace_φ_le_ambientScreenSubspace
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M) :
    (L.transversalSubspace x).map (S.φ (L.immersion x)) ≤ L.ambientScreenSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  rw [L.transversalSubspace_def,
    (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
    Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff]
  suffices hmem : S.φ (L.immersion x) ((L.isScreenSubspace x).lightlikeTransversalVec ξ) ∈
      (S.metric (L.immersion x)).toBilinForm.orthogonal
        ((S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x)) by
    rwa [(S.metric (L.immersion x)).toBilinForm.orthogonal_orthogonal
      (S.metric.nondegenerate _) (S.metric.symm _).isRefl] at hmem
  rw [← (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen,
    (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0,
    (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
    LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  have hφξ_mem : S.φ (L.immersion x) ξ ∈ L.ambientScreenSubspace x :=
    hφS x (Submodule.mem_map_of_mem hξ)
  have hξ_φN : S.metric (L.immersion x) ξ
      (S.φ (L.immersion x) ((L.isScreenSubspace x).lightlikeTransversalVec ξ)) = 0 := by
    rw [S.metric_φ_right, S.metric.apply_comm]
    exact neg_eq_zero.mpr (((L.isScreenSubspace x).lightlikeTransversalVec_spec hξ' hξ0).2.2 _
      hφξ_mem)
  have hN_φN : S.metric (L.immersion x) ((L.isScreenSubspace x).lightlikeTransversalVec ξ)
      (S.φ (L.immersion x) ((L.isScreenSubspace x).lightlikeTransversalVec ξ)) = 0 :=
    S.metric_self_φ _ _
  change S.metric (L.immersion x) (c₁ • ξ + c₂ • (L.isScreenSubspace x).lightlikeTransversalVec ξ)
    (S.φ (L.immersion x) ((L.isScreenSubspace x).lightlikeTransversalVec ξ)) = 0
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hξ_φN, hN_φN, mul_zero,
    add_zero]

/-- The subspace `φ(TM⊥) ⊔ φ(tr(TM))` of `T_{ι(x)} M'` at `x : M`. -/
def phiRadTransSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    Submodule ℝ (TangentSpace I' (L.immersion x)) :=
  (L.normalSubspace x).map (S.φ (L.immersion x)) ⊔
    (L.transversalSubspace x).map (S.φ (L.immersion x))

/-- Explicit formula for `phiRadTransSubspace`. -/
theorem phiRadTransSubspace_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    phiRadTransSubspace S L x =
      (L.normalSubspace x).map (S.φ (L.immersion x)) ⊔
        (L.transversalSubspace x).map (S.φ (L.immersion x)) := by
  rfl

/-- Under `IsScreenPhiAdapted`, `phiRadTransSubspace S L x ≤ L.ambientScreenSubspace x`. -/
theorem phiRadTransSubspace_le_ambientScreenSubspace
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M) :
    phiRadTransSubspace S L x ≤ L.ambientScreenSubspace x :=
  sup_le (hφS x) (map_transversalSubspace_φ_le_ambientScreenSubspace hφS x)

/-- For any nonzero normal vector `ξ`, `phiRadTransSubspace S L x` is spanned by `φ ξ` and `φ N`. -/
theorem phiRadTransSubspace_eq_sup_span (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    phiRadTransSubspace S L x =
      (ℝ ∙ S.φ (L.immersion x) ξ) ⊔ (ℝ ∙ S.φ (L.immersion x) (L.transversalVec x ξ)) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  rw [phiRadTransSubspace_def, L.normalSubspace_def,
    (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0,
    L.transversalSubspace_def, (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
    ← L.transversalVec_def x ξ, Submodule.map_span, Submodule.map_span,
    Set.image_singleton, Set.image_singleton]

/-- The canonical subbundle fibre `D'_x = (φ(TM⊥) ⊔ φ(tr(TM)))⊥ ⊓ S(TM)` inside the ambient
screen subspace at `x : M`. -/
def dPrimeSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    Submodule ℝ (TangentSpace I' (L.immersion x)) :=
  (S.metric (L.immersion x)).toBilinForm.orthogonal (phiRadTransSubspace S L x) ⊓
    L.ambientScreenSubspace x

/-- Explicit formula for `dPrimeSubspace`. -/
theorem dPrimeSubspace_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    dPrimeSubspace S L x =
      (S.metric (L.immersion x)).toBilinForm.orthogonal (phiRadTransSubspace S L x) ⊓
        L.ambientScreenSubspace x := by
  rfl

@[simp, grind =]
theorem mem_dPrimeSubspace_iff (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {v : TangentSpace I' (L.immersion x)} :
    v ∈ dPrimeSubspace S L x ↔
      (∀ u ∈ phiRadTransSubspace S L x, S.metric (L.immersion x) u v = 0) ∧
        v ∈ L.ambientScreenSubspace x := by
  rw [dPrimeSubspace_def, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

/-- `dPrimeSubspace S L x` is contained in `L.ambientScreenSubspace x`. -/
theorem dPrimeSubspace_le_ambientScreenSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    dPrimeSubspace S L x ≤ L.ambientScreenSubspace x :=
  inf_le_right

/-- Unconditional membership `reebScreenVec S L x ∈ dPrimeSubspace S L x` under
`IsScreenPhiAdapted S L`, valid at every point `x : M` regardless of the value of `2 * reebAB`. -/
theorem reebScreenVec_mem_dPrimeSubspace {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M) :
    reebScreenVec S L x ∈ dPrimeSubspace S L x := by
  rw [mem_dPrimeSubspace_iff]
  refine ⟨fun u hu ↦ ?_, reebScreenVec_mem_ambientScreenSubspace S L x⟩
  have huS : u ∈ L.ambientScreenSubspace x :=
    phiRadTransSubspace_le_ambientScreenSubspace hφS x hu
  rw [← η_eq_metric_reebScreenVec_of_mem_ambientScreenSubspace S L x huS]
  rw [phiRadTransSubspace_def] at hu
  obtain ⟨_, ⟨n₀, _, rfl⟩, _, ⟨t₀, _, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
  simp [map_add, S.η_φ]

/-- Coupled scalar relations for any decomposition
`ζ = W' + f₁ • φ N + f₂ • φ ξ + a • ξ + b • N` with `W' ∈ D'_x`:
`a = η(N)`, `b = η(ξ)`, `b^2 * f₂ = f₁ * (1 - a * b)`, `a^2 * f₁ = f₂ * (1 - a * b)`,
`(2 * a * b - 1) * f₁ = 0`, and `(2 * a * b - 1) * f₂ = 0`. -/
theorem reeb_phiRadTrans_coeff_relations {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    {ξ W' : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0)
    (hW' : W' ∈ dPrimeSubspace S L x) {f₁ f₂ a b : ℝ}
    (hζ : S.ξ (L.immersion x) =
      W' + f₁ • S.φ (L.immersion x) (L.transversalVec x ξ) +
        f₂ • S.φ (L.immersion x) ξ + a • ξ + b • L.transversalVec x ξ) :
    a = S.η (L.immersion x) (L.transversalVec x ξ) ∧
      b = S.η (L.immersion x) ξ ∧
      b ^ 2 * f₂ = f₁ * (1 - a * b) ∧
      a ^ 2 * f₁ = f₂ * (1 - a * b) ∧
      (2 * a * b - 1) * f₁ = 0 ∧
      (2 * a * b - 1) * f₂ = 0 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  have hφξ_rad : S.φ (L.immersion x) ξ ∈ phiRadTransSubspace S L x := by
    rw [phiRadTransSubspace_def]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hξ)
  have hφN_rad : S.φ (L.immersion x) (L.transversalVec x ξ) ∈ phiRadTransSubspace S L x := by
    rw [phiRadTransSubspace_def]
    refine Submodule.mem_sup_right (Submodule.mem_map_of_mem ?_)
    rw [L.transversalSubspace_def,
      (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
      ← L.transversalVec_def x ξ]
    exact Submodule.mem_span_singleton_self _
  have hwS : W' + f₁ • S.φ (L.immersion x) (L.transversalVec x ξ) +
      f₂ • S.φ (L.immersion x) ξ ∈ L.ambientScreenSubspace x :=
    (L.ambientScreenSubspace x).add_mem
      ((L.ambientScreenSubspace x).add_mem (dPrimeSubspace_le_ambientScreenSubspace S L x hW')
        ((L.ambientScreenSubspace x).smul_mem f₁
          (phiRadTransSubspace_le_ambientScreenSubspace hφS x hφN_rad)))
      ((L.ambientScreenSubspace x).smul_mem f₂
        (phiRadTransSubspace_le_ambientScreenSubspace hφS x hφξ_rad))
  have hζ' : S.ξ (L.immersion x) =
      (W' + f₁ • S.φ (L.immersion x) (L.transversalVec x ξ) + f₂ • S.φ (L.immersion x) ξ) +
        a • ξ + b • (L.isScreenSubspace x).lightlikeTransversalVec ξ := by
    rwa [← L.transversalVec_def x ξ]
  have hcoeff := (L.isScreenSubspace x).eq_ambientScreenProj_and_coeff_of_eq hξ' hξ0 hwS hζ'
  have ha : a = S.η (L.immersion x) (L.transversalVec x ξ) := by
    rw [L.transversalVec_def, ← S.metric_ξ_apply]; exact hcoeff.2.1
  have hb : b = S.η (L.immersion x) ξ := by rw [← S.metric_ξ_apply]; exact hcoeff.2.2
  have hW'_φξ : S.metric (L.immersion x) (S.φ (L.immersion x) ξ) W' = 0 :=
    ((mem_dPrimeSubspace_iff S L x).mp hW').1 _ hφξ_rad
  have hW'_φN : S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ)) W' = 0 :=
    ((mem_dPrimeSubspace_iff S L x).mp hW').1 _ hφN_rad
  have hφξ_N : S.metric (L.immersion x) (S.φ (L.immersion x) ξ) (L.transversalVec x ξ) = 0 := by
    rw [S.metric.apply_comm, L.transversalVec_def]
    exact ((L.isScreenSubspace x).lightlikeTransversalVec_spec hξ' hξ0).2.2 _
      (phiRadTransSubspace_le_ambientScreenSubspace hφS x hφξ_rad)
  have hφN_ξ : S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ)) ξ = 0 :=
    (L.isScreenSubspace x).apply_eq_zero_of_mem_screen_of_mem_orthogonal _
      (phiRadTransSubspace_le_ambientScreenSubspace hφS x hφN_rad) ξ hξ'
  have hcomm_φ : S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ))
      (S.φ (L.immersion x) ξ) = 1 - a * b := by
    rw [S.metric.apply_comm, metric_φ_rad_φ_transversalVec S L x hξ hξ0,
      reebAB_eq_mul S L x hξ hξ0, ← ha, ← hb]
  have hpair1 := congrArg (fun v ↦ S.metric (L.immersion x) (S.φ (L.immersion x) ξ) v) hζ
  simp only [map_add, map_smul, smul_eq_mul, S.metric_apply_ξ, S.η_φ, hW'_φξ,
    metric_φ_rad_φ_transversalVec S L x hξ hξ0, metric_φ_rad_self S L x hξ,
    S.metric_φ_self, hφξ_N, reebAB_eq_mul S L x hξ hξ0, ← ha, ← hb] at hpair1
  have hpair2 := congrArg
    (fun v ↦ S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ)) v) hζ
  simp only [map_add, map_smul, smul_eq_mul, S.metric_apply_ξ, S.η_φ, hW'_φN, hcomm_φ,
    metric_φ_transversalVec_self S L x hξ hξ0, hφN_ξ, S.metric_φ_self, ← ha] at hpair2
  have h1 : b ^ 2 * f₂ = f₁ * (1 - a * b) := by linarith
  have h2 : a ^ 2 * f₁ = f₂ * (1 - a * b) := by linarith
  refine ⟨ha, hb, h1, h2, ?_, ?_⟩
  · linear_combination b ^ 2 * h2 + (1 - a * b) * h1
  · linear_combination a ^ 2 * h1 + (1 - a * b) * h2

/-- Coefficient vanishing on `φ ξ` and `φ N` from vanishing pairings when `2 * reebAB ≠ 1`. -/
theorem coeff_eq_zero_of_phiRadTrans_pairings
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    (h2ab : 2 * reebAB S L x ≠ 1) {ξ : TangentSpace I' (L.immersion x)}
    (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) {c₁ c₂ : ℝ}
    (hp₁ : S.metric (L.immersion x)
      (c₁ • S.φ (L.immersion x) ξ + c₂ • S.φ (L.immersion x) (L.transversalVec x ξ))
      (S.φ (L.immersion x) ξ) = 0)
    (hp₂ : S.metric (L.immersion x)
      (c₁ • S.φ (L.immersion x) ξ + c₂ • S.φ (L.immersion x) (L.transversalVec x ξ))
      (S.φ (L.immersion x) (L.transversalVec x ξ)) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let a := S.η (L.immersion x) (L.transversalVec x ξ)
  let b := S.η (L.immersion x) ξ
  have hab : reebAB S L x = a * b := reebAB_eq_mul S L x hξ hξ0
  have hcomm_φ : S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ))
      (S.φ (L.immersion x) ξ) = 1 - a * b := by
    rw [S.metric.apply_comm, metric_φ_rad_φ_transversalVec S L x hξ hξ0, hab]
  have hself_ξ : S.metric (L.immersion x) (S.φ (L.immersion x) ξ) (S.φ (L.immersion x) ξ) =
      -b ^ 2 := metric_φ_rad_self S L x hξ
  have hself_N : S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ))
      (S.φ (L.immersion x) (L.transversalVec x ξ)) = -a ^ 2 :=
    metric_φ_transversalVec_self S L x hξ hξ0
  have hcross : S.metric (L.immersion x) (S.φ (L.immersion x) ξ)
      (S.φ (L.immersion x) (L.transversalVec x ξ)) = 1 - a * b := by
    rw [metric_φ_rad_φ_transversalVec S L x hξ hξ0, hab]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hself_ξ, hself_N, hcross, hcomm_φ] at hp₁ hp₂
  have hne : 2 * a * b - 1 ≠ 0 := fun h0 ↦ h2ab (by rw [hab]; linarith)
  have hc₁ : (2 * a * b - 1) * c₁ = 0 := by linear_combination -a ^ 2 * hp₁ - (1 - a * b) * hp₂
  have hc₂ : (2 * a * b - 1) * c₂ = 0 := by linear_combination -(1 - a * b) * hp₁ - b ^ 2 * hp₂
  exact ⟨(mul_eq_zero.mp hc₁).resolve_left hne, (mul_eq_zero.mp hc₂).resolve_left hne⟩

/-- When `2 * reebAB S L x ≠ 1`, `φ(TM⊥)` and `φ(tr(TM))` meet trivially at `x : M`. -/
theorem disjoint_map_normalSubspace_φ_map_transversalSubspace_φ_of_two_mul_reebAB_ne_one
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) (h2ab : 2 * reebAB S L x ≠ 1) :
    Disjoint ((L.normalSubspace x).map (S.φ (L.immersion x)))
      ((L.transversalSubspace x).map (S.φ (L.immersion x))) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  rw [L.normalSubspace_def, (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0,
    L.transversalSubspace_def, (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
    ← L.transversalVec_def x ξ, Submodule.map_span, Submodule.map_span,
    Set.image_singleton, Set.image_singleton, Submodule.disjoint_def]
  intro w hw₁ hw₂
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hw₂
  have hsum : c₁ • S.φ (L.immersion x) ξ +
      (-c₂) • S.φ (L.immersion x) (L.transversalVec x ξ) = 0 := by
    rw [neg_smul, hc₂, add_neg_cancel]
  have hpair := coeff_eq_zero_of_phiRadTrans_pairings S L x h2ab hξ hξ0
    (c₁ := c₁) (c₂ := -c₂)
    (by rw [hsum, map_zero, zero_apply])
    (by rw [hsum, map_zero, zero_apply])
  rw [hpair.1, zero_smul]

/-- When `2 * reebAB S L x ≠ 1`, `phiRadTransSubspace S L x` has dimension `2`. -/
theorem finrank_phiRadTransSubspace_of_two_mul_reebAB_ne_one
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) (h2ab : 2 * reebAB S L x ≠ 1) :
    Module.finrank ℝ (phiRadTransSubspace S L x) = 2 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [phiRadTransSubspace_def]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    ((L.normalSubspace x).map (S.φ (L.immersion x)))
    ((L.transversalSubspace x).map (S.φ (L.immersion x)))
  rw [(disjoint_map_normalSubspace_φ_map_transversalSubspace_φ_of_two_mul_reebAB_ne_one
    S L x h2ab).eq_bot, finrank_bot, add_zero, finrank_map_normalSubspace_φ S L x,
    finrank_map_transversalSubspace_φ S L x] at hsup
  exact hsup

/-- When `2 * reebAB S L x ≠ 1`, the ambient metric restricts nondegenerately to
`phiRadTransSubspace S L x`. -/
theorem nondegenerate_restrict_phiRadTransSubspace_of_two_mul_reebAB_ne_one
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) (h2ab : 2 * reebAB S L x ≠ 1) :
    (((S.metric (L.immersion x)).toBilinForm).restrict (phiRadTransSubspace S L x)).Nondegenerate :=
  by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  have hSymm :
      (((S.metric (L.immersion x)).toBilinForm).restrict (phiRadTransSubspace S L x)).IsSymm :=
    ⟨fun u v ↦ S.metric.apply_comm (L.immersion x) u v⟩
  have hLeft : ∀ u : phiRadTransSubspace S L x,
      (∀ v : phiRadTransSubspace S L x,
        ((S.metric (L.immersion x)).toBilinForm).restrict (phiRadTransSubspace S L x) u v = 0) →
        u = 0 := by
    intro ⟨u, hu⟩ hall
    have hu' := hu
    rw [phiRadTransSubspace_eq_sup_span S L x hξ hξ0] at hu'
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hu'
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hφξ_mem : S.φ (L.immersion x) ξ ∈ phiRadTransSubspace S L x := by
      rw [phiRadTransSubspace_eq_sup_span S L x hξ hξ0]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have hφN_mem : S.φ (L.immersion x) (L.transversalVec x ξ) ∈ phiRadTransSubspace S L x := by
      rw [phiRadTransSubspace_eq_sup_span S L x hξ hξ0]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hpair := coeff_eq_zero_of_phiRadTrans_pairings S L x h2ab hξ hξ0
      (hall ⟨_, hφξ_mem⟩) (hall ⟨_, hφN_mem⟩)
    exact Subtype.ext (by simp [hpair.1, hpair.2])
  exact ⟨hLeft, fun v hv ↦ hLeft v fun u ↦ by rw [hSymm.eq]; exact hv u⟩

/-- When `2 * reebAB S L x ≠ 1`, `phiRadTransSubspace S L x` and `dPrimeSubspace S L x` are
disjoint. -/
theorem disjoint_phiRadTransSubspace_dPrimeSubspace_of_two_mul_reebAB_ne_one
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) (h2ab : 2 * reebAB S L x ≠ 1) :
    Disjoint (phiRadTransSubspace S L x) (dPrimeSubspace S L x) := by
  rw [dPrimeSubspace_def]
  exact (LinearMap.BilinForm.disjoint_orthogonal_of_restrict_nondegenerate
    (nondegenerate_restrict_phiRadTransSubspace_of_two_mul_reebAB_ne_one S L x h2ab)).mono_right
    inf_le_left

/-- Under `IsScreenPhiAdapted S L` and `2 * reebAB S L x ≠ 1`, `L.ambientScreenSubspace x` splits
as the orthogonal direct sum `(φ(TM⊥) ⊕ φ(tr(TM))) ⊥ D'_x`. -/
theorem phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    (h2ab : 2 * reebAB S L x ≠ 1) :
    phiRadTransSubspace S L x ⊔ dPrimeSubspace S L x = L.ambientScreenSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  apply le_antisymm
    (sup_le (phiRadTransSubspace_le_ambientScreenSubspace hφS x)
      (dPrimeSubspace_le_ambientScreenSubspace S L x))
  intro s hs
  have hCompl := (S.metric (L.immersion x)).toBilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (S.metric.symm (L.immersion x)).isRefl
    (nondegenerate_restrict_phiRadTransSubspace_of_two_mul_reebAB_ne_one S L x h2ab)
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    (hCompl.sup_eq_top ▸ (Submodule.mem_top : s ∈ ⊤))
  have hvS : v ∈ L.ambientScreenSubspace x := by
    simpa using (L.ambientScreenSubspace x).sub_mem hs
      (phiRadTransSubspace_le_ambientScreenSubspace hφS x hu)
  rw [dPrimeSubspace_def]
  exact Submodule.add_mem_sup hu ⟨hv, hvS⟩

/-- Under `IsScreenPhiAdapted S L` and `2 * reebAB S L x ≠ 1`, the ambient metric restricts
nondegenerately to `dPrimeSubspace S L x`. -/
theorem nondegenerate_restrict_dPrimeSubspace_of_two_mul_reebAB_ne_one
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    (h2ab : 2 * reebAB S L x ≠ 1) :
    (((S.metric (L.immersion x)).toBilinForm).restrict (dPrimeSubspace S L x)).Nondegenerate := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  apply (S.metric (L.immersion x)).toBilinForm.nondegenerate_restrict_of_disjoint_orthogonal
    (S.metric.symm (L.immersion x)).isRefl
  rw [Submodule.disjoint_def]
  intro w hwD hwO
  obtain ⟨hw_rad, hw_scr⟩ := (mem_dPrimeSubspace_iff S L x).mp hwD
  have hwS_orth : w ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal
      (L.ambientScreenSubspace x) := by
    rw [← phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace hφS x h2ab,
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    change S.metric (L.immersion x) (u + v) w = 0
    rw [map_add, add_apply, hw_rad u hu, zero_add]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hwO v hv
  exact Submodule.disjoint_def.mp (L.isScreenSubspace x).isCompl_screen_orthogonal.disjoint
    w hw_scr hwS_orth

/-- Under `IsScreenPhiAdapted S L` and `2 * reebAB S L x ≠ 1`, the tangent hyperplane splits as
`(φ(TM⊥) ⊕ φ(tr(TM))) ⊥ D'_x ⊥ TM⊥`. -/
theorem phiRadTransSubspace_sup_dPrimeSubspace_sup_normalSubspace_eq_tangentSubspace
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    (h2ab : 2 * reebAB S L x ≠ 1) :
    phiRadTransSubspace S L x ⊔ dPrimeSubspace S L x ⊔ L.normalSubspace x =
      L.tangentSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace hφS x h2ab,
    L.normalSubspace_def, (L.isScreenSubspace x).sup_eq]

/-- Under `IsScreenPhiAdapted S L` and `2 * reebAB S L x ≠ 1`, the ambient tangent space splits as
`(φ(TM⊥) ⊕ φ(tr(TM))) ⊥ D'_x ⊥ (TM⊥ ⊕ tr(TM))`. -/
theorem phiRadTransSubspace_sup_dPrimeSubspace_sup_orthogonal_screen_eq_top
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    (h2ab : 2 * reebAB S L x ≠ 1) :
    phiRadTransSubspace S L x ⊔ dPrimeSubspace S L x ⊔
        (L.normalSubspace x ⊔ L.transversalSubspace x) = ⊤ := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [phiRadTransSubspace_sup_dPrimeSubspace_eq_ambientScreenSubspace hφS x h2ab,
    L.normalSubspace_def, L.transversalSubspace_def,
    (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen,
    (L.isScreenSubspace x).isCompl_screen_orthogonal.sup_eq_top]

end CanonicalDecomposition

end Papers.arxiv_2404_00037

end
