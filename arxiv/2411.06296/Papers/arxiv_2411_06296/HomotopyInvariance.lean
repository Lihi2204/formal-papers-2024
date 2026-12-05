module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Petrov, "The Essence of de Rham
   Cohomology", arXiv:2411.06296, https://arxiv.org/abs/2411.06296. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.DeRham.KunnethMap
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2411_06296.DeRhamCohomology
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.DeRham.Map

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Papers.arxiv_2411_06296.MayerVietoris
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Homotopy Invariance and the Poincaré Lemma

This module formalizes Section 2.2 (`sections/tools/homotopy_invariance.tex`) and Section 3.2
(`sections/proofs/homotopy_invariance_proof.tex`) of Alice Petrov, *The Essence of de Rham
Cohomology* (`arXiv:2411.06296`), using canonical manifold, de Rham cohomology, and homotopy
invariance carriers from `Mathlib`, `TauCeti`, `PaperLib`, and `Papers.arxiv_2411_06296`.

## Main declarations

* `Papers.arxiv_2411_06296.zeroSectionMap`, `oneSectionMap`, `thm_3_2_section_reduction`:
  reduction of smooth homotopies to the `0`- and `1`-sections of `M × [0, 1]`.
* `Papers.arxiv_2411_06296.thm_3_2_homotopy_axiom`: smoothly homotopic maps induce equal maps
  on de Rham cohomology in every degree.
* `Papers.arxiv_2411_06296.deRhamAlgebraMap_id`, `deRhamAlgebraMap_comp`,
  `deRhamAlgebraMap_eq_of_homotopy`, `cor_3_2_1_homotopy_equivalence_degree`,
  `cor_3_2_1_homotopy_equivalence`: smooth homotopy equivalences induce degreewise linear
  isomorphisms and graded `ℝ`-algebra isomorphisms on de Rham cohomology.
* `Papers.arxiv_2411_06296.cor_3_2_2_poincare_lemma_euclidean`,
  `Papers.arxiv_2411_06296.cor_3_2_2_poincare_lemma_contractible`: the Poincaré lemma for `ℝⁿ`
  and for any smoothly contractible manifold.
* `Papers.arxiv_2411_06296.puncturedPlaneAt`, `puncturedPlaneAtDiffeomorph`,
  `puncturedPlaneRadialRetract`, `puncturedPlaneRadialHomotopy`,
  `puncturedPlaneAt_equiv_circle`, `puncturedPlaneAt_deRhamAlgebraEquiv_circle`,
  `example_puncturedPlaneAt_cohomology`, `example_puncturedPlaneAt_finrank`: cohomology of the
  punctured plane `ℝ² \ {p}` via translation and radial deformation retraction onto `S¹`.

## Source correspondence

- `sections/tools/homotopy_invariance.tex`: Theorem 3.2 (Homotopy
  Axiom), Corollary 3.2.1 (Homotopy Equivalence), Corollary 3.2.2 (Poincaré Lemma), and the
  example `M = ℝ² \ {p}`.
- `sections/proofs/homotopy_invariance_proof.tex`: reduction of
  homotopy invariance to the `0`-section and `1`-section of `M × [0, 1]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06296

open Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

/-! ### Section Reduction and Theorem 3.2: Homotopy Axiom -/

section HomotopyAxiom

/-- The `0`-section map `x ↦ (x, 0)` from `M` into the product cylinder `M × [0, 1]`. -/
def zeroSectionMap (M : Type*) : M → M × Icc (0 : ℝ) 1 := fun x ↦ (x, (0 : Icc (0 : ℝ) 1))

/-- Unapplied definitional equation for `zeroSectionMap`. -/
theorem zeroSectionMap_def (M : Type*) :
    zeroSectionMap M = fun x ↦ (x, (0 : Icc (0 : ℝ) 1)) := by
  funext x; rw [zeroSectionMap]

/-- Evaluation of the `0`-section map. -/
@[simp]
theorem zeroSectionMap_apply (M : Type*) (x : M) :
    zeroSectionMap M x = (x, (0 : Icc (0 : ℝ) 1)) := by
  rw [zeroSectionMap]

/-- The `1`-section map `x ↦ (x, 1)` from `M` into the product cylinder `M × [0, 1]`. -/
def oneSectionMap (M : Type*) : M → M × Icc (0 : ℝ) 1 := fun x ↦ (x, (1 : Icc (0 : ℝ) 1))

/-- Unapplied definitional equation for `oneSectionMap`. -/
theorem oneSectionMap_def (M : Type*) :
    oneSectionMap M = fun x ↦ (x, (1 : Icc (0 : ℝ) 1)) := by
  funext x; rw [oneSectionMap]

/-- Evaluation of the `1`-section map. -/
@[simp]
theorem oneSectionMap_apply (M : Type*) (x : M) :
    oneSectionMap M x = (x, (1 : Icc (0 : ℝ) 1)) := by
  rw [oneSectionMap]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The `0`-section `M → M × [0, 1]` is smooth. -/
theorem contMDiff_zeroSectionMap : ContMDiff I (I.prod (𝓡∂ 1)) ∞ (zeroSectionMap M) := by
  rw [zeroSectionMap_def]
  exact contMDiff_id.prodMk contMDiff_const

/-- The `1`-section `M → M × [0, 1]` is smooth. -/
theorem contMDiff_oneSectionMap : ContMDiff I (I.prod (𝓡∂ 1)) ∞ (oneSectionMap M) := by
  rw [oneSectionMap_def]
  exact contMDiff_id.prodMk contMDiff_const

/-- **Section reduction for homotopy invariance**: the `0`-section and `1`-section of
`M × [0, 1]` induce the same pullback map on de Rham cohomology in every degree `k`. -/
theorem thm_3_2_section_reduction [IsManifold I ∞ M] (k : ℕ) :
    deRhamCohomology.map (zeroSectionMap M) (contMDiff_zeroSectionMap I M) k =
      deRhamCohomology.map (oneSectionMap M) (contMDiff_oneSectionMap I M) k := by
  simpa only [zeroSectionMap_def, oneSectionMap_def] using
    deRhamCohomology.map_prodMk_left_zero_eq_map_prodMk_left_one (I := I) (M := M) k

variable {I M}
variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 2 N]

/-- **Theorem 3.2 (Homotopy Axiom)**: smoothly homotopic maps `f, g : M → N` induce the same
pullback map `f* = g* : H^k(N) →ₗ[ℝ] H^k(M)` on de Rham cohomology in every degree `k`. -/
theorem thm_3_2_homotopy_axiom [IsManifold I ∞ M] {f g : M → N} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff I J ∞ g) {F : M × Icc (0 : ℝ) 1 → N}
    (hF : ContMDiff (I.prod (𝓡∂ 1)) J ∞ F) (h₀ : ∀ x, F (x, 0) = f x)
    (h₁ : ∀ x, F (x, 1) = g x) (k : ℕ) :
    deRhamCohomology.map f hf k = deRhamCohomology.map g hg k :=
  deRhamCohomology.map_eq_of_homotopy hf hg hF h₀ h₁ k

end HomotopyAxiom

/-! ### Corollary 3.2.1: Homotopy Equivalence -/

section AlgebraMapProperties

variable {E H E' H' E'' H'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 2 P]

/-- The identity map induces the identity `ℝ`-algebra homomorphism on `deRhamAlgebra`. -/
theorem deRhamAlgebraMap_id :
    Manifold.DeRham.deRhamAlgebraMap (I := I) (I' := I) (M := M) (M' := M) id contMDiff_id =
      AlgHom.id ℝ (deRhamAlgebra I M) := by
  refine AlgHom.ext fun x ↦ DFinsupp.ext fun k ↦ ?_
  simp only [AlgHom.id_apply, Manifold.DeRham.deRhamAlgebraMap_apply_degree,
    deRhamCohomology.map_id, LinearMap.id_apply]

/-- Composition of smooth maps corresponds to contravariant composition on `deRhamAlgebra`. -/
theorem deRhamAlgebraMap_comp (f : M → N) (g : N → P)
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J K ∞ g) :
    Manifold.DeRham.deRhamAlgebraMap (g ∘ f) (hg.comp hf) =
      (Manifold.DeRham.deRhamAlgebraMap f hf).comp
        (Manifold.DeRham.deRhamAlgebraMap g hg) := by
  refine AlgHom.ext fun x ↦ DFinsupp.ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, Manifold.DeRham.deRhamAlgebraMap_apply_degree]
  rw [deRhamCohomology.map_comp f g hf hg k, LinearMap.comp_apply]

end AlgebraMapProperties

section HomotopyAlgebra

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

/-- Smoothly homotopic maps induce equal homomorphisms on the graded de Rham algebra. -/
theorem deRhamAlgebraMap_eq_of_homotopy {f g : M → N}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) {F : M × Icc (0 : ℝ) 1 → N}
    (hF : ContMDiff (I.prod (𝓡∂ 1)) J ∞ F) (h₀ : ∀ x, F (x, 0) = f x)
    (h₁ : ∀ x, F (x, 1) = g x) :
    Manifold.DeRham.deRhamAlgebraMap f hf = Manifold.DeRham.deRhamAlgebraMap g hg := by
  refine AlgHom.ext fun x ↦ DFinsupp.ext fun k ↦ ?_
  simp only [Manifold.DeRham.deRhamAlgebraMap_apply_degree]
  rw [thm_3_2_homotopy_axiom hf hg hF h₀ h₁ k]

end HomotopyAlgebra

section HomotopyEquivalence

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Corollary 3.2.1 (Degreewise Homotopy Equivalence)**: a smooth homotopy equivalence
`(f, g, F, G)` induces a linear isomorphism `H^k(N) ≃ₗ[ℝ] H^k(M)` in every degree `k`. -/
def cor_3_2_1_homotopy_equivalence_degree {f : M → N} {g : N → M}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : N × Icc (0 : ℝ) 1 → N} (hG : ContMDiff (J.prod (𝓡∂ 1)) J ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) (k : ℕ) :
    deRhamCohomology J N k ≃ₗ[ℝ] deRhamCohomology I M k :=
  deRhamCohomology.equivOfHomotopy hf hg hF hF₀ hF₁ hG hG₀ hG₁ k

/-- Application of `cor_3_2_1_homotopy_equivalence_degree` is pullback along `f`. -/
@[simp]
theorem cor_3_2_1_homotopy_equivalence_degree_apply {f : M → N} {g : N → M}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : N × Icc (0 : ℝ) 1 → N} (hG : ContMDiff (J.prod (𝓡∂ 1)) J ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) (k : ℕ)
    (c : deRhamCohomology J N k) :
    cor_3_2_1_homotopy_equivalence_degree hf hg hF hF₀ hF₁ hG hG₀ hG₁ k c =
      deRhamCohomology.map f hf k c := by
  rw [cor_3_2_1_homotopy_equivalence_degree, deRhamCohomology.equivOfHomotopy_apply]

/-- Inverse of `cor_3_2_1_homotopy_equivalence_degree` is pullback along `g`. -/
@[simp]
theorem cor_3_2_1_homotopy_equivalence_degree_symm_apply {f : M → N} {g : N → M}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : N × Icc (0 : ℝ) 1 → N} (hG : ContMDiff (J.prod (𝓡∂ 1)) J ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) (k : ℕ)
    (c : deRhamCohomology I M k) :
    (cor_3_2_1_homotopy_equivalence_degree hf hg hF hF₀ hF₁ hG hG₀ hG₁ k).symm c =
      deRhamCohomology.map g hg k c := by
  rw [cor_3_2_1_homotopy_equivalence_degree, deRhamCohomology.equivOfHomotopy_symm_apply]

/-- **Corollary 3.2.1 (Homotopy Equivalence)**: a smooth homotopy equivalence `f : M → N` with
homotopy inverse `g : N → M` induces a graded `ℝ`-algebra isomorphism
`f* : H^*(N) ≃ₐ[ℝ] H^*(M)`. -/
def cor_3_2_1_homotopy_equivalence {f : M → N} {g : N → M}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : N × Icc (0 : ℝ) 1 → N} (hG : ContMDiff (J.prod (𝓡∂ 1)) J ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) :
    deRhamAlgebra J N ≃ₐ[ℝ] deRhamAlgebra I M :=
  AlgEquiv.ofAlgHom
    (Manifold.DeRham.deRhamAlgebraMap f hf)
    (Manifold.DeRham.deRhamAlgebraMap g hg)
    (by
      rw [← deRhamAlgebraMap_comp f g hf hg]
      exact (deRhamAlgebraMap_eq_of_homotopy (hg.comp hf) contMDiff_id hF hF₀ hF₁).trans
        deRhamAlgebraMap_id)
    (by
      rw [← deRhamAlgebraMap_comp g f hg hf]
      exact (deRhamAlgebraMap_eq_of_homotopy (hf.comp hg) contMDiff_id hG hG₀ hG₁).trans
        deRhamAlgebraMap_id)

/-- Application of `cor_3_2_1_homotopy_equivalence` is `deRhamAlgebraMap f hf`. -/
@[simp]
theorem cor_3_2_1_homotopy_equivalence_apply {f : M → N} {g : N → M}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : N × Icc (0 : ℝ) 1 → N} (hG : ContMDiff (J.prod (𝓡∂ 1)) J ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y)
    (x : deRhamAlgebra J N) :
    cor_3_2_1_homotopy_equivalence hf hg hF hF₀ hF₁ hG hG₀ hG₁ x =
      Manifold.DeRham.deRhamAlgebraMap f hf x := by
  rw [cor_3_2_1_homotopy_equivalence]
  rfl

/-- Inverse of `cor_3_2_1_homotopy_equivalence` is `deRhamAlgebraMap g hg`. -/
@[simp]
theorem cor_3_2_1_homotopy_equivalence_symm_apply {f : M → N} {g : N → M}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : N × Icc (0 : ℝ) 1 → N} (hG : ContMDiff (J.prod (𝓡∂ 1)) J ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y)
    (x : deRhamAlgebra I M) :
    (cor_3_2_1_homotopy_equivalence hf hg hF hF₀ hF₁ hG hG₀ hG₁).symm x =
      Manifold.DeRham.deRhamAlgebraMap g hg x := by
  rw [cor_3_2_1_homotopy_equivalence]
  rfl

end HomotopyEquivalence

/-! ### Corollary 3.2.2: Poincaré Lemma -/

section PoincareLemma

/-- **Corollary 3.2.2 (Poincaré Lemma for `ℝⁿ`)**: Euclidean space `EuclideanSpace ℝ (Fin n)`
satisfies `H⁰(ℝⁿ) ≃ₗ[ℝ] ℝ` and `H^{k+1}(ℝⁿ) = 0` for all `k`. -/
theorem cor_3_2_2_poincare_lemma_euclidean (n : ℕ) :
    Nonempty
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) 0 ≃ₗ[ℝ] ℝ) ∧
      ∀ k : ℕ, Subsingleton
        (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) (k + 1)) :=
  ⟨⟨cor_2_1_1_connected_degree_zero 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))⟩,
    fun k ↦ TauCeti.subsingleton_deRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin n)) k⟩

/-- Dimension formula for the de Rham cohomology of `EuclideanSpace ℝ (Fin n)`. -/
theorem cor_3_2_2_poincare_lemma_euclidean_finrank (n k : ℕ) :
    Module.finrank ℝ
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) k) =
        if k = 0 then 1 else 0 := by
  obtain ⟨⟨h0⟩, hpos⟩ := cor_3_2_2_poincare_lemma_euclidean n
  cases k with
  | zero => simp only [↓reduceIte]; rw [h0.finrank_eq, Module.finrank_self]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have := hpos k
    exact Module.finrank_zero_of_subsingleton

private theorem connectedSpace_of_smooth_contractible {M : Type*} [TopologicalSpace M]
    (x₀ : M) (H : M × Icc (0 : ℝ) 1 → M) (hH : Continuous H)
    (hH₀ : ∀ x, H (x, 0) = x) (hH₁ : ∀ x, H (x, 1) = x₀) :
    ConnectedSpace M := by
  have pathTo (x : M) : Path x x₀ :=
    { toFun := fun t ↦ H (x, t)
      continuous_toFun := hH.comp (continuous_const.prodMk continuous_id)
      source' := hH₀ x
      target' := hH₁ x }
  have hpc : PathConnectedSpace M :=
    { nonempty := ⟨x₀⟩
      joined := fun x y ↦
        have hx : Joined x x₀ := ⟨pathTo x⟩
        have hy : Joined y x₀ := ⟨pathTo y⟩
        hx.trans hy.symm }
  exact @PathConnectedSpace.connectedSpace M _ hpc

/-- **Corollary 3.2.2 (Poincaré Lemma for Contractible Manifolds)**: any smoothly contractible
manifold `M` (admitting a smooth homotopy `H : M × [0, 1] → M` from `id` to a constant map `x₀`)
is connected and has the cohomology of a point: `H⁰(M) ≃ₗ[ℝ] ℝ` and `H^{k+1}(M) = 0`. -/
theorem cor_3_2_2_poincare_lemma_contractible {E H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    (x₀ : M) (H : M × Icc (0 : ℝ) 1 → M) (hH : ContMDiff (I.prod (𝓡∂ 1)) I ∞ H)
    (hH₀ : ∀ x, H (x, 0) = x) (hH₁ : ∀ x, H (x, 1) = x₀) :
    ConnectedSpace M ∧
      Nonempty (deRhamCohomology I M 0 ≃ₗ[ℝ] ℝ) ∧
      ∀ k : ℕ, Subsingleton (deRhamCohomology I M (k + 1)) := by
  have hc : ConnectedSpace M :=
    connectedSpace_of_smooth_contractible x₀ H hH.continuous hH₀ hH₁
  refine ⟨hc, ⟨cor_2_1_1_connected_degree_zero I M⟩, fun k ↦ ?_⟩
  refine _root_.subsingleton_of_forall_eq 0 fun c ↦ ?_
  have hid : deRhamCohomology.map (I := I) (I' := I) id contMDiff_id (k + 1) =
      deRhamCohomology.map (fun _ : M ↦ x₀) contMDiff_const (k + 1) :=
    thm_3_2_homotopy_axiom contMDiff_id contMDiff_const hH hH₀ hH₁ (k + 1)
  have hfact : (fun _ : M ↦ x₀) =
      (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x₀) ∘
        (fun _ : M ↦ (0 : EuclideanSpace ℝ (Fin 0))) := rfl
  have hzeroPt : Subsingleton
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) (k + 1)) :=
    (cor_3_2_2_poincare_lemma_euclidean 0).2 k
  calc
    c = deRhamCohomology.map (I := I) (I' := I) id contMDiff_id (k + 1) c := by
      rw [deRhamCohomology.map_id, LinearMap.id_apply]
    _ = deRhamCohomology.map (fun _ : M ↦ x₀) contMDiff_const (k + 1) c := by rw [hid]
    _ = deRhamCohomology.map (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
          (fun _ : M ↦ (0 : EuclideanSpace ℝ (Fin 0))) contMDiff_const (k + 1)
          (deRhamCohomology.map (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
            (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x₀) contMDiff_const (k + 1) c) := by
      rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
      exact LinearMap.congr_fun
        (Manifold.DeRham.deRhamCohomology_map_congr hfact contMDiff_const _ (k + 1)) c
    _ = 0 := by
      rw [Subsingleton.elim (deRhamCohomology.map (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
        (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x₀) contMDiff_const (k + 1) c) 0, map_zero]

end PoincareLemma

/-! ### Example: De Rham Cohomology of the Punctured Plane `ℝ² \ {p}` -/

section PuncturedPlaneExample

attribute [local instance] finrank_real_complex_fact'

/-- The punctured plane `ℝ² \ {p}` as an open submanifold of `EuclideanSpace ℝ (Fin 2)`. -/
def puncturedPlaneAt (p : EuclideanSpace ℝ (Fin 2)) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p}ᶜ, isOpen_compl_singleton⟩

/-- Membership in `puncturedPlaneAt p` is non-equality with `p`. -/
@[simp]
theorem mem_puncturedPlaneAt_iff {p z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ puncturedPlaneAt p ↔ z ≠ p := by
  rw [puncturedPlaneAt]; rfl

/-- Translation `x ↦ x - p` gives a `C^∞` diffeomorphism `ℝ² \ {p} ≃ₘ ℝ² \ {0}`. -/
def puncturedPlaneAtDiffeomorph (p : EuclideanSpace ℝ (Fin 2)) :
    ↥(puncturedPlaneAt p) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ↥puncturedPlane where
  toFun x :=
    ⟨x.1 - p, (mem_puncturedPlane_iff).mpr (sub_ne_zero.mpr ((mem_puncturedPlaneAt_iff).mp x.2))⟩
  invFun y := ⟨y.1 + p, (mem_puncturedPlaneAt_iff).mpr fun h ↦
    (mem_puncturedPlane_iff).mp y.2 (by rw [← add_sub_cancel_right y.1 p, h, sub_self])⟩
  left_inv x := Subtype.ext (sub_add_cancel x.1 p)
  right_inv y := Subtype.ext (add_sub_cancel_right y.1 p)
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_subtype_val)

/-- Forward action of `puncturedPlaneAtDiffeomorph p` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem puncturedPlaneAtDiffeomorph_apply_coe (p : EuclideanSpace ℝ (Fin 2))
    (x : ↥(puncturedPlaneAt p)) :
    ((puncturedPlaneAtDiffeomorph p x : ↥puncturedPlane) : EuclideanSpace ℝ (Fin 2)) =
      x.1 - p := by
  rw [puncturedPlaneAtDiffeomorph]; rfl

/-- Inverse action of `puncturedPlaneAtDiffeomorph p` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem puncturedPlaneAtDiffeomorph_symm_apply_coe (p : EuclideanSpace ℝ (Fin 2))
    (y : ↥puncturedPlane) :
    (((puncturedPlaneAtDiffeomorph p).symm y : ↥(puncturedPlaneAt p)) :
        EuclideanSpace ℝ (Fin 2)) = y.1 + p := by
  rw [puncturedPlaneAtDiffeomorph]; rfl

private theorem euclidean2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private theorem complex_pair_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, euclidean2_norm_sq]; simp [sq]

private def euclidean2ToComplexLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  invFun z := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
  map_add' x y := by simp [Complex.ofReal_add]; ring
  map_smul' c x := by simp [Complex.real_smul, Complex.ofReal_mul]; ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := by simp [Complex.re_add_im]
  norm_map' x := by rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]; exact complex_pair_norm_sq x

private theorem euclidean2ToComplexLIE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclidean2ToComplexLIE x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
  rfl

/-- Radial retraction `x ↦ x / ‖x‖` from `ℝ² \ {0}` onto the unit circle `S¹`. -/
def puncturedPlaneRadialRetract (x : ↥puncturedPlane) : Circle :=
  ⟨(‖x.1‖⁻¹ : ℂ) * ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I), by
    have hpos : 0 < ‖x.1‖ := norm_pos_iff.mpr ((mem_puncturedPlane_iff).mp x.2)
    have hnorm : ‖(x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I‖ = ‖x.1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hpos.le]; exact complex_pair_norm_sq x.1
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, hnorm, inv_mul_cancel₀ hpos.ne']⟩

/-- Complex value of `puncturedPlaneRadialRetract`. -/
@[simp]
theorem puncturedPlaneRadialRetract_coe (x : ↥puncturedPlane) :
    (puncturedPlaneRadialRetract x : ℂ) =
      (‖x.1‖⁻¹ : ℂ) * ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) := by
  rw [puncturedPlaneRadialRetract]

/-- The radial retraction `ℝ² \ {0} → S¹` is smooth. -/
theorem contMDiff_puncturedPlaneRadialRetract :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ puncturedPlaneRadialRetract := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  let U0 : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{(0 : EuclideanSpace ℝ (Fin 2))}ᶜ, isOpen_compl_singleton⟩
  let toCompl : ↥puncturedPlane → U0 := fun x ↦ ⟨x.1, (mem_puncturedPlane_iff).mp x.2⟩
  have htoCompl : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      toCompl :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U0 toCompl).mp contMDiff_subtype_val
  let normSphere : ↥puncturedPlane → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (fun y : U0 ↦ ⟨NormedSpace.normalize (y : EuclideanSpace ℝ (Fin 2)),
      mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 y.2)⟩) ∘ toCompl
  have hnormSphere : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ normSphere :=
    (TauCeti.contMDiff_normalize_sphere (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).comp htoCompl
  have hisom : ContMDiff (𝓡 1) (𝓡 1) ∞
      (euclidean2ToComplexLIE.toLinearIsometry.unitSphereMap) :=
    (LinearIsometry.isSmoothEmbedding_unitSphereMap
      euclidean2ToComplexLIE.toLinearIsometry).contMDiff
  have heq : puncturedPlaneRadialRetract =
      euclidean2ToComplexLIE.toLinearIsometry.unitSphereMap ∘ normSphere := by
    funext x; apply Subtype.ext
    simp only [puncturedPlaneRadialRetract_coe, Function.comp_apply,
      LinearIsometry.coe_unitSphereMap_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      normSphere, toCompl, NormedSpace.normalize, map_smul, Complex.real_smul,
      euclidean2ToComplexLIE_apply, Complex.ofReal_inv]
  rw [heq]; exact hisom.comp hnormSphere

/-- Radial retraction is a left inverse to `circleToPuncturedPlane : S¹ ↪ ℝ² \ {0}`. -/
@[simp]
theorem puncturedPlaneRadialRetract_circleToPuncturedPlane (z : Circle) :
    puncturedPlaneRadialRetract (circleToPuncturedPlane z) = z := by
  apply Subtype.ext
  have hnormSq : ‖(circleToPuncturedPlane z).1‖ ^ 2 = 1 := by
    rw [euclidean2_norm_sq, circleToPuncturedPlane_coe_zero, circleToPuncturedPlane_coe_one]
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  have hnorm : ‖(circleToPuncturedPlane z).1‖ = 1 := by
    nlinarith [norm_nonneg (circleToPuncturedPlane z).1]
  simp [puncturedPlaneRadialRetract_coe, hnorm, Complex.re_add_im]

private theorem radialHomotopy_coeff_pos (x : ↥puncturedPlane) (t : Icc (0 : ℝ) 1) :
    0 < (1 - (t : ℝ)) + (t : ℝ) * ‖x.1‖⁻¹ := by
  have hnorm : 0 < ‖x.1‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr ((mem_puncturedPlane_iff).mp x.2))
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · simp [ht1, (mem_puncturedPlane_iff).mp x.2]
  · have h1 : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
    have h2 : 0 ≤ (t : ℝ) * ‖x.1‖⁻¹ := mul_nonneg t.2.1 hnorm.le
    linarith [h1, h2]

/-- Smooth straight-line homotopy on `ℝ² \ {0}` from `id` to `circleToPuncturedPlane ∘ r`. -/
def puncturedPlaneRadialHomotopy : ↥puncturedPlane × Icc (0 : ℝ) 1 → ↥puncturedPlane :=
  fun p ↦
    ⟨((1 - (p.2 : ℝ)) + (p.2 : ℝ) * ‖p.1.1‖⁻¹) • p.1.1,
      (mem_puncturedPlane_iff).mpr
        (smul_ne_zero (radialHomotopy_coeff_pos p.1 p.2).ne'
          ((mem_puncturedPlane_iff).mp p.1.2))⟩

/-- Ambient coordinates of `puncturedPlaneRadialHomotopy`. -/
@[simp]
theorem puncturedPlaneRadialHomotopy_coe (x : ↥puncturedPlane) (t : Icc (0 : ℝ) 1) :
    (puncturedPlaneRadialHomotopy (x, t) : EuclideanSpace ℝ (Fin 2)) =
      ((1 - (t : ℝ)) + (t : ℝ) * ‖x.1‖⁻¹) • x.1 := by
  rw [puncturedPlaneRadialHomotopy]

/-- At `t = 0`, `puncturedPlaneRadialHomotopy` equals the identity map on `ℝ² \ {0}`. -/
@[simp]
theorem puncturedPlaneRadialHomotopy_zero (x : ↥puncturedPlane) :
    puncturedPlaneRadialHomotopy (x, 0) = x := by
  apply Subtype.ext; simp

/-- At `t = 1`, `puncturedPlaneRadialHomotopy` equals `circleToPuncturedPlane ∘ r`. -/
@[simp]
theorem puncturedPlaneRadialHomotopy_one (x : ↥puncturedPlane) :
    puncturedPlaneRadialHomotopy (x, 1) =
      circleToPuncturedPlane (puncturedPlaneRadialRetract x) := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Complex.mul_re, Complex.mul_im]

/-- The straight-line homotopy `puncturedPlaneRadialHomotopy` is smooth. -/
theorem contMDiff_puncturedPlaneRadialHomotopy :
    ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ puncturedPlaneRadialHomotopy := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff puncturedPlane puncturedPlaneRadialHomotopy]
  intro p
  have hx : ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ↥puncturedPlane × Icc (0 : ℝ) 1 ↦ q.1.1) p :=
    (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt
  have ht : ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, ℝ) ∞ (fun q : ↥puncturedPlane × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) p :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
  have hnorm0 : ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, ℝ) ∞ (fun q : ↥puncturedPlane × Icc (0 : ℝ) 1 ↦ ‖q.1.1‖) p :=
    (contDiffAt_norm ℝ ((mem_puncturedPlane_iff).mp p.1.2)).contMDiffAt.comp p hx
  have hnorm : ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, ℝ) ∞ (fun q : ↥puncturedPlane × Icc (0 : ℝ) 1 ↦ ‖q.1.1‖⁻¹) p :=
    (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr ((mem_puncturedPlane_iff).mp p.1.2))).contMDiffAt.comp
      p hnorm0
  have hmul : ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, ℝ) ∞ (fun q : ↥puncturedPlane × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ) * ‖q.1.1‖⁻¹) p :=
    ht.smul hnorm
  have hcoeff : ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, ℝ) ∞ (fun q : ↥puncturedPlane × Icc (0 : ℝ) 1 ↦
        (1 - (q.2 : ℝ)) + (q.2 : ℝ) * ‖q.1.1‖⁻¹) p :=
    (contMDiffAt_const.sub ht).add hmul
  exact hcoeff.smul hx

private def unitIntervalSymm : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  fun t ↦ ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩

private theorem contMDiff_unitIntervalSymm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitIntervalSymm :=
  contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _,
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc⟩

private def puncturedPlaneRadialHomotopyRev :
    ↥puncturedPlane × Icc (0 : ℝ) 1 → ↥puncturedPlane :=
  fun p ↦ puncturedPlaneRadialHomotopy (p.1, unitIntervalSymm p.2)

private theorem contMDiff_puncturedPlaneRadialHomotopyRev :
    ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ puncturedPlaneRadialHomotopyRev :=
  contMDiff_puncturedPlaneRadialHomotopy.comp (contMDiff_fst.prodMk
    (contMDiff_unitIntervalSymm.comp contMDiff_snd))

private theorem puncturedPlaneRadialHomotopyRev_zero (x : ↥puncturedPlane) :
    puncturedPlaneRadialHomotopyRev (x, 0) =
      circleToPuncturedPlane (puncturedPlaneRadialRetract x) := by
  change puncturedPlaneRadialHomotopy (x, unitIntervalSymm 0) = _
  have h1 : unitIntervalSymm (0 : Icc (0 : ℝ) 1) = 1 := Subtype.ext (by simp [unitIntervalSymm])
  rw [h1, puncturedPlaneRadialHomotopy_one]

private theorem puncturedPlaneRadialHomotopyRev_one (x : ↥puncturedPlane) :
    puncturedPlaneRadialHomotopyRev (x, 1) = x := by
  change puncturedPlaneRadialHomotopy (x, unitIntervalSymm 1) = _
  have h0 : unitIntervalSymm (1 : Icc (0 : ℝ) 1) = 0 := Subtype.ext (by simp [unitIntervalSymm])
  rw [h0, puncturedPlaneRadialHomotopy_zero]

/-- Degreewise cohomology isomorphism `H^k(ℝ² \ {0}) ≃ₗ[ℝ] H^k(S¹)`. -/
def puncturedPlane_equiv_circle (k : ℕ) :
    deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane k ≃ₗ[ℝ]
      deRhamCohomology (𝓡 1) Circle k :=
  cor_3_2_1_homotopy_equivalence_degree
    contMDiff_circleToPuncturedPlane contMDiff_puncturedPlaneRadialRetract
    contMDiff_fst (fun z ↦ (puncturedPlaneRadialRetract_circleToPuncturedPlane z).symm)
    (fun _ ↦ rfl) contMDiff_puncturedPlaneRadialHomotopyRev
    puncturedPlaneRadialHomotopyRev_zero puncturedPlaneRadialHomotopyRev_one k

/-- **Punctured plane cohomology isomorphism**: `H^k(ℝ² \ {p}) ≃ₗ[ℝ] H^k(S¹)` for any point
`p ∈ ℝ²` and every degree `k : ℕ`. -/
def puncturedPlaneAt_equiv_circle (p : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥(puncturedPlaneAt p) k ≃ₗ[ℝ]
      deRhamCohomology (𝓡 1) Circle k :=
  (deRhamCohomology.equivOfDiffeomorph (puncturedPlaneAtDiffeomorph p) k).symm.trans
    (puncturedPlane_equiv_circle k)

/-- **Punctured plane cohomology ring isomorphism**: `H^*(ℝ² \ {p}) ≃ₐ[ℝ] H^*(S¹)` as graded
`ℝ`-algebras for any point `p ∈ ℝ²`. -/
def puncturedPlaneAt_deRhamAlgebraEquiv_circle (p : EuclideanSpace ℝ (Fin 2)) :
    deRhamAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥(puncturedPlaneAt p) ≃ₐ[ℝ]
      deRhamAlgebra (𝓡 1) Circle :=
  (deRhamAlgebraEquivOfDiffeomorph (puncturedPlaneAtDiffeomorph p)).symm.trans
    (cor_3_2_1_homotopy_equivalence
      contMDiff_circleToPuncturedPlane contMDiff_puncturedPlaneRadialRetract
      contMDiff_fst (fun z ↦ (puncturedPlaneRadialRetract_circleToPuncturedPlane z).symm)
      (fun _ ↦ rfl) contMDiff_puncturedPlaneRadialHomotopyRev
      puncturedPlaneRadialHomotopyRev_zero puncturedPlaneRadialHomotopyRev_one)

/-- **Example (`M = ℝ² \ {p}`)**: `H⁰(ℝ² \ {p}) ≃ₗ[ℝ] ℝ`, `H¹(ℝ² \ {p}) ≃ₗ[ℝ] ℝ`, and
`H^k(ℝ² \ {p}) = 0` for all `k ≥ 2`. -/
theorem example_puncturedPlaneAt_cohomology (p : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (k = 0 → Nonempty
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥(puncturedPlaneAt p) k ≃ₗ[ℝ] ℝ)) ∧
      (k = 1 → Nonempty
        (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥(puncturedPlaneAt p) k ≃ₗ[ℝ] ℝ)) ∧
      (2 ≤ k → Subsingleton
        (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥(puncturedPlaneAt p) k)) := by
  let e := puncturedPlaneAt_equiv_circle p k
  rcases example_circle_cohomology k with ⟨h0, h1, h2⟩
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨c⟩ := h0 hk; exact ⟨e.trans c⟩
  · obtain ⟨c⟩ := h1 hk; exact ⟨e.trans c⟩
  · exact e.toEquiv.subsingleton_congr.mpr (h2 hk)

/-- **Dimension formula for `M = ℝ² \ {p}`**: `dim H^k(ℝ² \ {p}) = 1` for `k = 0, 1`, and `0`
otherwise. -/
theorem example_puncturedPlaneAt_finrank (p : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Module.finrank ℝ
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥(puncturedPlaneAt p) k) =
        if k = 0 ∨ k = 1 then 1 else 0 := by
  rw [(puncturedPlaneAt_equiv_circle p k).finrank_eq, example_circle_finrank k]

end PuncturedPlaneExample

end Papers.arxiv_2411_06296
