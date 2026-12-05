module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Petrov, "The Essence of de Rham
   Cohomology", arXiv:2411.06296, https://arxiv.org/abs/2411.06296. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.DeRham.Kunneth
public import PaperLib.Geometry.Manifold.DeRham.KunnethCounterexample
public import PaperLib.Geometry.Manifold.DeRham.KunnethMap
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Instances.Sigma

import Mathlib.Topology.Compactness.SigmaCompact
import Papers.arxiv_2411_06296.MayerVietoris
import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.DeRham.DegreeZero

/-!
# The Künneth Formula

Formalizes Section 2.4 (`sections/tools/kunneth_formula.tex`) and Section 3.4
(`sections/proofs/kunneth_formula_proof.tex`) of Alice Petrov, *The Essence of de Rham Cohomology*
(`arXiv:2411.06296`) under standard Lean axioms, using canonical manifold, differential form,
de Rham cohomology, and Künneth carriers from `Mathlib`, `TauCeti`, `PaperLib`, and
`Papers.arxiv_2411_06296`.

## Main declarations

* `kunnethFormCrossProduct`, `kunneth_cross_product`, `kunneth_degree_map`, `kunneth_algebra_hom`:
  the cross-product `α ⊗ β ↦ π₁^* α ∧ π₂^* β` on forms and cohomology, the degree-`k` Künneth
  map, and the graded `ℝ`-algebra Künneth homomorphism.
* `sigma_real_standing_hypotheses`, `thm_3_4_unconditioned_counterexample`: joint
  standing-hypothesis witness for `Σ _ : ℕ, ℝ` and non-surjectivity / non-bijectivity of the
  unconditioned Künneth maps in degree `0`.
* `thm_3_4_kunneth_formula`, `thm_3_4_kunneth_formula_left`, `thm_3_4_kunneth_algebra`,
  `thm_3_4_kunneth_algebra_left`, and compact-factor corollaries: repaired Theorem 3.4 under
  degreewise finite-dimensional cohomology or compactness of a factor.
* `Torus`, `example_torus_H0`, `example_torus_H1`, `example_torus_H2`,
  `example_torus_poincare_symmetry`, `example_torus_above_two`, `example_torus_cohomology`,
  `example_torus_finrank`: de Rham cohomology of `T² = S¹ × S¹`.

## Source correspondence & errata

- `sections/tools/kunneth_formula.tex`: Theorem 3.4 (`3–9`) and the `T² = S¹ × S¹` example
  (`11–25`); `sections/proofs/kunneth_formula_proof.tex`: cross-product and finite good covers
  (`1–12`).
- Erratum 1 (`sections/tools/kunneth_formula.tex:3-9`): Theorem 3.4 omits the finiteness
  hypothesis (though `kunneth_formula_proof.tex:1` assumes finite good covers);
  `M = N = Σ _ : ℕ, ℝ` refutes unconditioned surjectivity in degree `0`.
- Erratum 2 (`sections/tools/kunneth_formula.tex:14`): prints the typo `H^0(S^1) = 0`, whereas
  lines `16–22` compute with `H^0(S^1) = ℝ` (`example_circle_H0_nontrivial`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06296

open Set TopologicalSpace Topology TauCeti Manifold.DeRham
open scoped ContDiff Manifold DirectSum TensorProduct

/-! ### Cross-Product and Künneth Map -/

section CrossProductAndMap

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

/-- Form-level cross-product `α ⊗ β ↦ π₁^* α ∧ π₂^* β` mapping
`Ω^p(M) ⊗_ℝ Ω^q(N) →ₗ[ℝ] Ω^{p+q}(M × N)`. -/
def kunnethFormCrossProduct (p q : ℕ) :
    SmoothForm I M ℝ p ⊗[ℝ] SmoothForm J N ℝ q →ₗ[ℝ]
      SmoothForm (I.prod J) (M × N) ℝ (p + q) :=
  TensorProduct.lift <| LinearMap.compl₂
    ((SmoothForm.wedge (I := I.prod J) (M := M × N) (k := p) (l := q)).comp
      (SmoothForm.mpullback (I := I.prod J) (I' := I) (F := ℝ) (k := p) Prod.fst
        contMDiff_fst))
    (SmoothForm.mpullback (I := I.prod J) (I' := J) (F := ℝ) (k := q) Prod.snd contMDiff_snd)

/-- Unapplied definitional equation for `kunnethFormCrossProduct`. -/
theorem kunnethFormCrossProduct_def (p q : ℕ) :
    kunnethFormCrossProduct I J M N p q =
      TensorProduct.lift (LinearMap.compl₂
        ((SmoothForm.wedge (I := I.prod J) (M := M × N) (k := p) (l := q)).comp
          (SmoothForm.mpullback (I := I.prod J) (I' := I) (F := ℝ) (k := p) Prod.fst
            contMDiff_fst))
        (SmoothForm.mpullback (I := I.prod J) (I' := J) (F := ℝ) (k := q) Prod.snd
          contMDiff_snd)) := by
  rfl

/-- Evaluation of `kunnethFormCrossProduct` on `α ⊗ₜ β` is `π₁^* α ∧ π₂^* β`. -/
@[simp]
theorem kunnethFormCrossProduct_tmul (p q : ℕ)
    (α : SmoothForm I M ℝ p) (β : SmoothForm J N ℝ q) :
    kunnethFormCrossProduct I J M N p q (α ⊗ₜ[ℝ] β) =
      SmoothForm.wedge
        (SmoothForm.mpullback (I := I.prod J) (I' := I) Prod.fst contMDiff_fst α)
        (SmoothForm.mpullback (I := I.prod J) (I' := J) Prod.snd contMDiff_snd β) := by
  rw [kunnethFormCrossProduct_def, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply]

/-- Cohomology cross-product `α ⊗ β ↦ π₁^* α ∧ π₂^* β` from `H^p(M) ⊗_ℝ H^q(N)` to
`H^{p+q}(M × N)`. -/
def kunneth_cross_product (p q : ℕ) :
    deRhamCohomology I M p ⊗[ℝ] deRhamCohomology J N q →ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) (p + q) :=
  TensorProduct.lift (crossWedge I J M N p q)

/-- Unapplied definitional equation for `kunneth_cross_product`. -/
theorem kunneth_cross_product_def (p q : ℕ) :
    kunneth_cross_product I J M N p q = TensorProduct.lift (crossWedge I J M N p q) := by rfl

/-- Action of `kunneth_cross_product` on a pure tensor `a ⊗ₜ b` as `π₁^* a ∧ π₂^* b`. -/
@[simp]
theorem kunneth_cross_product_tmul (p q : ℕ)
    (a : deRhamCohomology I M p) (b : deRhamCohomology J N q) :
    kunneth_cross_product I J M N p q (a ⊗ₜ[ℝ] b) =
      deRhamCohomology.wedge (I.prod J) (M × N) p q
        (deRhamCohomology.map Prod.fst contMDiff_fst p a)
        (deRhamCohomology.map Prod.snd contMDiff_snd q b) := by
  rw [kunneth_cross_product_def, TensorProduct.lift.tmul, crossWedge_apply]

/-- Compatibility between `kunnethFormCrossProduct` and `kunneth_cross_product` on closed forms. -/
theorem kunneth_cross_product_mk (p q : ℕ) (φ : closedForms I M p) (ψ : closedForms J N q) :
    kunneth_cross_product I J M N p q
        (deRhamCohomology.mk I p φ ⊗ₜ[ℝ] deRhamCohomology.mk J q ψ) =
      deRhamCohomology.mk (I.prod J) (p + q)
        ⟨kunnethFormCrossProduct I J M N p q (φ.1 ⊗ₜ[ℝ] ψ.1), by
          rw [kunnethFormCrossProduct_tmul,
            ← closedForms.coe_mpullback (I := I.prod J) Prod.fst contMDiff_fst p φ,
            ← closedForms.coe_mpullback (I := I.prod J) Prod.snd contMDiff_snd q ψ]
          exact SmoothForm.wedge_mem_closedForms
            (closedForms.mpullback (I := I.prod J) Prod.fst contMDiff_fst p φ).2
            (closedForms.mpullback (I := I.prod J) Prod.snd contMDiff_snd q ψ).2⟩ := by
  rw [kunneth_cross_product_tmul, deRhamCohomology.map_mk, deRhamCohomology.map_mk,
    deRhamCohomology.wedge_mk]
  congr 1; apply Subtype.ext; dsimp only
  rw [kunnethFormCrossProduct_tmul, closedForms.coe_mpullback, closedForms.coe_mpullback]

/-- Degree-`k` de Rham Künneth map `⨁_{p+q=k} H^p(M) ⊗_ℝ H^q(N) → H^k(M × N)`. -/
def kunneth_degree_map (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) →ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  kunnethDegreeMap I J M N k

/-- Unapplied definitional equation for `kunneth_degree_map`. -/
theorem kunneth_degree_map_def (k : ℕ) :
    kunneth_degree_map I J M N k = kunnethDegreeMap I J M N k := by rfl

/-- Action of `kunneth_degree_map` on a pure tensor in the `p`-th direct summand. -/
@[simp]
theorem kunneth_degree_map_lof_tmul (k : ℕ) (p : Fin (k + 1))
    (a : deRhamCohomology I M p.1) (b : deRhamCohomology J N (k - p.1)) :
    kunneth_degree_map I J M N k (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b)) =
      LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (M × N))
        (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
        (deRhamCohomology.wedge (I.prod J) (M × N) p.1 (k - p.1)
          (deRhamCohomology.map Prod.fst contMDiff_fst p.1 a)
          (deRhamCohomology.map Prod.snd contMDiff_snd (k - p.1) b)) := by
  rw [kunneth_degree_map_def, kunnethDegreeMap_lof_tmul, crossWedge_apply]

/-- Graded `ℝ`-algebra Künneth homomorphism `ψ : H^*(M) ⊗_ℝ H^*(N) →ₐ[ℝ] H^*(M × N)`. -/
def kunneth_algebra_hom :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) →ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  kunnethAlgHom I J M N

/-- Unapplied definitional equation for `kunneth_algebra_hom`. -/
theorem kunneth_algebra_hom_def :
    kunneth_algebra_hom I J M N = kunnethAlgHom I J M N := by rfl

/-- Action of `kunneth_algebra_hom` on a pure graded tensor `a ᵍ⊗ₜ b` as `π₁^* a * π₂^* b`. -/
@[simp]
theorem kunneth_algebra_hom_tmul (a : deRhamAlgebra I M) (b : deRhamAlgebra J N) :
    kunneth_algebra_hom I J M N (GradedTensorProduct.tmul (R := ℝ) (𝒜 := deRhamSubmodule I M)
        (ℬ := deRhamSubmodule J N) a b) =
      deRhamAlgebraMap (I := I.prod J) (I' := I) Prod.fst contMDiff_fst a *
        deRhamAlgebraMap (I := I.prod J) (I' := J) Prod.snd contMDiff_snd b := by
  rw [kunneth_algebra_hom_def, kunnethAlgHom_tmul]

/-- Action of `kunneth_algebra_hom` on homogeneous classes `a ∈ H^p(M)` and `b ∈ H^q(N)`. -/
theorem kunneth_algebra_hom_of_tmul (p q : ℕ)
    (a : deRhamCohomology I M p) (b : deRhamCohomology J N q) :
    kunneth_algebra_hom I J M N (GradedTensorProduct.tmul (R := ℝ) (𝒜 := deRhamSubmodule I M)
        (ℬ := deRhamSubmodule J N) (DirectSum.of (deRhamCohomology I M) p a)
        (DirectSum.of (deRhamCohomology J N) q b)) =
      DirectSum.of (deRhamCohomology (I.prod J) (M × N)) (p + q)
        (deRhamCohomology.wedge (I.prod J) (M × N) p q
          (deRhamCohomology.map Prod.fst contMDiff_fst p a)
          (deRhamCohomology.map Prod.snd contMDiff_snd q b)) := by
  rw [kunneth_algebra_hom_tmul, deRhamAlgebraMap_of, deRhamAlgebraMap_of, DirectSum.of_mul_of,
    deRhamAlgebra.gMul_mul]

end CrossProductAndMap

/-! ### Counterexample to Unconditioned Theorem 3.4 -/

section Counterexample

/-- **Joint standing-hypothesis witness for `M := Σ _ : ℕ, ℝ`**: `M` is nonempty, Hausdorff,
σ-compact, second-countable, and a boundaryless `C^∞` `1`-manifold modelled on `ℝ`. -/
theorem sigma_real_standing_hypotheses :
    Nonempty (Σ _ : ℕ, ℝ) ∧ T2Space (Σ _ : ℕ, ℝ) ∧ SigmaCompactSpace (Σ _ : ℕ, ℝ) ∧
      SecondCountableTopology (Σ _ : ℕ, ℝ) ∧ IsManifold 𝓘(ℝ, ℝ) ∞ (Σ _ : ℕ, ℝ) ∧
      BoundarylessManifold 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) ∧ Module.finrank ℝ ℝ = 1 := by
  have hsc : SigmaCompactSpace (Σ _ : ℕ, ℝ) := by
    refine SigmaCompactSpace_iff_exists_compact_covering.mpr ?_
    refine ⟨fun m ↦ Sigma.mk m.unpair.1 '' Set.Icc (-(m.unpair.2 : ℝ)) m.unpair.2,
      fun m ↦ isCompact_Icc.image continuous_sigmaMk, ?_⟩
    refine Set.eq_univ_iff_forall.mpr fun ⟨n, x⟩ ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨Nat.pair n k, x, abs_le.mp (by rw [Nat.unpair_pair]; exact hk),
      by simp [Nat.unpair_pair]⟩
  exact ⟨⟨⟨0, 0⟩⟩, inferInstance, hsc, inferInstance, inferInstance, inferInstance,
    Module.finrank_self ℝ⟩

section Helpers
variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} (M N : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

private def kunnethDeg0Proj :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) →ₗ[ℝ]
      (⨁ p : Fin 1, deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (0 - p.1)) :=
  ((DirectSum.lof ℝ (Fin 1) _ 0).comp
    (TensorProduct.map (DirectSum.component ℝ ℕ (deRhamCohomology I M) 0)
      (DirectSum.component ℝ ℕ (deRhamCohomology J N) 0))).comp
    (GradedTensorProduct.of ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)).symm.toLinearMap

private theorem kunnethAlgHom_apply_zero
    (x : GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)) :
    kunnethAlgHom I J M N x 0 = kunnethDegreeMap I J M N 0 (kunnethDeg0Proj M N x) := by
  suffices h :
      (DirectSum.component ℝ ℕ (deRhamCohomology (I.prod J) (M × N)) 0).comp
          (kunnethAlgHom I J M N).toLinearMap =
        (kunnethDegreeMap I J M N 0).comp (kunnethDeg0Proj M N) from
    LinearMap.congr_fun h x
  refine GradedTensorProduct.hom_ext (deRhamSubmodule I M) (deRhamSubmodule J N)
    (TensorProduct.curry_injective ?_)
  refine DirectSum.linearMap_ext ℝ fun p ↦ LinearMap.ext fun u ↦
    DirectSum.linearMap_ext ℝ fun q ↦ LinearMap.ext fun v ↦ ?_
  dsimp only [TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    kunnethDeg0Proj, AlgHom.toLinearMap_apply]
  rw [GradedTensorProduct.of_symm_of, TensorProduct.map_tmul]
  change kunnethAlgHom I J M N (GradedTensorProduct.tmul (R := ℝ) (𝒜 := deRhamSubmodule I M)
      (ℬ := deRhamSubmodule J N) (DirectSum.of (deRhamCohomology I M) p u)
      (DirectSum.of (deRhamCohomology J N) q v)) 0 =
    kunnethDegreeMap I J M N 0 (DirectSum.lof ℝ (Fin 1) _ 0
      (((DirectSum.of (deRhamCohomology I M) p u) 0) ⊗ₜ[ℝ]
        ((DirectSum.of (deRhamCohomology J N) q v) 0)))
  rw [kunnethAlgHom_tmul, deRhamAlgebraMap_of, deRhamAlgebraMap_of, DirectSum.of_mul_of,
    deRhamAlgebra.gMul_mul, kunnethDegreeMap_lof_tmul, crossWedge_apply]
  by_cases hp : p = 0 <;> by_cases hq : q = 0
  · subst hp; subst hq; simp [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne (p + q) 0 _ (by omega), DirectSum.of_eq_of_ne q 0 v (Ne.symm hq)]
    simp
  · rw [DirectSum.of_eq_of_ne (p + q) 0 _ (by omega), DirectSum.of_eq_of_ne p 0 u (Ne.symm hp)]
    simp
  · rw [DirectSum.of_eq_of_ne (p + q) 0 _ (by omega), DirectSum.of_eq_of_ne p 0 u (Ne.symm hp)]
    simp

end Helpers

/-- **Counterexample to unconditioned Theorem 3.4**: without finite-dimensionality or finite good
covers, `kunnethDegreeMap` in degree `0` fails to be surjective on `(Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)`
(specifically, `diagonalSigmaClass` is not in its range), and `kunnethAlgHom` is not bijective. -/
theorem thm_3_4_unconditioned_counterexample :
    ¬ Function.Surjective
        (kunnethDegreeMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (Σ _ : ℕ, ℝ) 0) ∧
      diagonalSigmaClass ∉
        Set.range (kunnethDegreeMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (Σ _ : ℕ, ℝ) 0) ∧
      ¬ Function.Bijective
        (kunnethAlgHom 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (Σ _ : ℕ, ℝ)) := by
  refine ⟨kunnethDegreeMap_not_surjective_sigma, diagonalSigmaClass_notMem_range_kunnethDegreeMap,
    fun hbij ↦ ?_⟩
  let ω₀ : deRhamAlgebra (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ)) :=
    DirectSum.of (deRhamCohomology (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((Σ _ : ℕ, ℝ) × (Σ _ : ℕ, ℝ))) 0
      diagonalSigmaClass
  obtain ⟨x, hx⟩ := hbij.2 ω₀
  have hx0 : kunnethAlgHom 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) (Σ _ : ℕ, ℝ) x 0 =
      diagonalSigmaClass := by
    rw [hx]; exact DirectSum.of_eq_same 0 diagonalSigmaClass
  rw [kunnethAlgHom_apply_zero] at hx0
  exact diagonalSigmaClass_notMem_range_kunnethDegreeMap ⟨kunnethDeg0Proj _ _ x, hx0⟩

end Counterexample

/-! ### Repaired Theorem 3.4: The Künneth Formula -/

section KunnethTheorem

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- **Theorem 3.4 (Künneth Formula, Degreewise — Right Factor Finite-Dimensional)**. -/
def thm_3_4_kunneth_formula [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)] (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k := kunnethDegreeEquiv I J M N k

/-- Application of `thm_3_4_kunneth_formula` is `kunnethDegreeMap I J M N k`. -/
@[simp] theorem thm_3_4_kunneth_formula_apply [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)] (k : ℕ)
    (x : ⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) :
    thm_3_4_kunneth_formula I J M N k x = kunnethDegreeMap I J M N k x := by
  rw [thm_3_4_kunneth_formula, kunnethDegreeEquiv_apply]

/-- **Theorem 3.4 (Künneth Formula, Degreewise — Left Factor Finite-Dimensional)**. -/
def thm_3_4_kunneth_formula_left [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ p, Module.Finite ℝ (deRhamCohomology I M p)] (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  LinearEquiv.ofBijective (kunnethDegreeMap I J M N k) (kunnethDegreeMap_bijective_left I J M N k)

/-- Application of `thm_3_4_kunneth_formula_left` is `kunnethDegreeMap I J M N k`. -/
@[simp] theorem thm_3_4_kunneth_formula_left_apply [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ p, Module.Finite ℝ (deRhamCohomology I M p)] (k : ℕ)
    (x : ⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) :
    thm_3_4_kunneth_formula_left I J M N k x = kunnethDegreeMap I J M N k x := by
  rw [thm_3_4_kunneth_formula_left, LinearEquiv.ofBijective_apply]

/-- **Theorem 3.4 (Künneth Formula, Graded Algebra — Right Factor Finite-Dimensional)**. -/
def thm_3_4_kunneth_algebra [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) := kunnethAlgEquiv I J M N

/-- Application of `thm_3_4_kunneth_algebra` is `kunnethAlgHom I J M N`. -/
@[simp] theorem thm_3_4_kunneth_algebra_apply [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)]
    (x : GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)) :
    thm_3_4_kunneth_algebra I J M N x = kunnethAlgHom I J M N x := by
  rw [thm_3_4_kunneth_algebra, kunnethAlgEquiv_apply]

/-- **Theorem 3.4 (Künneth Formula, Graded Algebra — Left Factor Finite-Dimensional)**. -/
def thm_3_4_kunneth_algebra_left [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ p, Module.Finite ℝ (deRhamCohomology I M p)] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  AlgEquiv.ofBijective (kunnethAlgHom I J M N)
    (kunnethAlgHom_bijective_of_degreewise (kunnethDegreeMap_bijective_left I J M N))

/-- Application of `thm_3_4_kunneth_algebra_left` is `kunnethAlgHom I J M N`. -/
@[simp] theorem thm_3_4_kunneth_algebra_left_apply [SigmaCompactSpace M] [SigmaCompactSpace N]
    [∀ p, Module.Finite ℝ (deRhamCohomology I M p)]
    (x : GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)) :
    thm_3_4_kunneth_algebra_left I J M N x = kunnethAlgHom I J M N x := by
  rw [thm_3_4_kunneth_algebra_left, AlgEquiv.ofBijective_apply]

/-- Degreewise Künneth isomorphism when `M` is compact (admitting a finite good cover). -/
def thm_3_4_kunneth_formula_compact_left [CompactSpace M] [SigmaCompactSpace N] (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  have := finiteDimensional_deRhamCohomology_of_compact (M := M) I
  thm_3_4_kunneth_formula_left I J M N k

/-- Application of `thm_3_4_kunneth_formula_compact_left` is `kunnethDegreeMap I J M N k`. -/
@[simp] theorem thm_3_4_kunneth_formula_compact_left_apply [CompactSpace M] [SigmaCompactSpace N]
    (k : ℕ)
    (x : ⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) :
    thm_3_4_kunneth_formula_compact_left I J M N k x = kunnethDegreeMap I J M N k x := by
  rw [thm_3_4_kunneth_formula_compact_left, thm_3_4_kunneth_formula_left_apply]

/-- Degreewise Künneth isomorphism when `N` is compact. -/
def thm_3_4_kunneth_formula_compact_right [SigmaCompactSpace M] [CompactSpace N] (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  have := finiteDimensional_deRhamCohomology_of_compact (M := N) J
  thm_3_4_kunneth_formula I J M N k

/-- Application of `thm_3_4_kunneth_formula_compact_right` is `kunnethDegreeMap I J M N k`. -/
@[simp] theorem thm_3_4_kunneth_formula_compact_right_apply [SigmaCompactSpace M] [CompactSpace N]
    (k : ℕ)
    (x : ⨁ p : Fin (k + 1), deRhamCohomology I M p.1 ⊗[ℝ] deRhamCohomology J N (k - p.1)) :
    thm_3_4_kunneth_formula_compact_right I J M N k x = kunnethDegreeMap I J M N k x := by
  rw [thm_3_4_kunneth_formula_compact_right, thm_3_4_kunneth_formula_apply]

/-- Graded-algebra Künneth isomorphism when `M` is compact. -/
def thm_3_4_kunneth_algebra_compact_left [CompactSpace M] [SigmaCompactSpace N] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  have := finiteDimensional_deRhamCohomology_of_compact (M := M) I
  thm_3_4_kunneth_algebra_left I J M N

/-- Application of `thm_3_4_kunneth_algebra_compact_left` is `kunnethAlgHom I J M N`. -/
@[simp] theorem thm_3_4_kunneth_algebra_compact_left_apply [CompactSpace M] [SigmaCompactSpace N]
    (x : GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)) :
    thm_3_4_kunneth_algebra_compact_left I J M N x = kunnethAlgHom I J M N x := by
  rw [thm_3_4_kunneth_algebra_compact_left, thm_3_4_kunneth_algebra_left_apply]

/-- Graded-algebra Künneth isomorphism when `N` is compact. -/
def thm_3_4_kunneth_algebra_compact_right [SigmaCompactSpace M] [CompactSpace N] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  have := finiteDimensional_deRhamCohomology_of_compact (M := N) J
  thm_3_4_kunneth_algebra I J M N

/-- Application of `thm_3_4_kunneth_algebra_compact_right` is `kunnethAlgHom I J M N`. -/
@[simp] theorem thm_3_4_kunneth_algebra_compact_right_apply [SigmaCompactSpace M] [CompactSpace N]
    (x : GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)) :
    thm_3_4_kunneth_algebra_compact_right I J M N x = kunnethAlgHom I J M N x := by
  rw [thm_3_4_kunneth_algebra_compact_right, thm_3_4_kunneth_algebra_apply]

end KunnethTheorem

/-- Both the degreewise Künneth map and the graded Künneth algebra homomorphism are bijective when
`M` and `N` are compact Hausdorff manifolds (matching Section 3.4's finite good covers). -/
theorem thm_3_4_kunneth_bijective_of_compact {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N] :
    (∀ k, Function.Bijective (kunnethDegreeMap I J M N k)) ∧
      Function.Bijective (kunnethAlgHom I J M N) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa only [show (kunnethDegreeMap I J M N k : _ → _) =
        thm_3_4_kunneth_formula_compact_right I J M N k from
      funext fun x ↦ (thm_3_4_kunneth_formula_compact_right_apply I J M N k x).symm] using
      (thm_3_4_kunneth_formula_compact_right I J M N k).bijective
  · simpa only [show (kunnethAlgHom I J M N : _ → _) =
        thm_3_4_kunneth_algebra_compact_right I J M N from
      funext fun x ↦ (thm_3_4_kunneth_algebra_compact_right_apply I J M N x).symm] using
      (thm_3_4_kunneth_algebra_compact_right I J M N).bijective

/-! ### Example: Cohomology of the Torus `T² = S¹ × S¹` -/

section TorusExample

/-- The 2-torus `T² = S¹ × S¹` (`Circle × Circle`). -/
abbrev Torus : Type := Circle × Circle

private theorem circle_deRhamCohomology_finite (q : ℕ) :
    Module.Finite ℝ (deRhamCohomology (𝓡 1) Circle q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · obtain ⟨e⟩ := (example_circle_cohomology 0).1 rfl
    exact e.symm.finiteDimensional
  · rcases eq_or_ne q 1 with rfl | hq1
    · exact finite_deRhamCohomology_circle_one
    · have := (example_circle_cohomology q).2.2 (by omega)
      exact inferInstance

private theorem tensorProduct_subsingleton_of_left {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [Subsingleton A] : Subsingleton (A ⊗[ℝ] B) := by
  refine _root_.subsingleton_of_forall_eq 0 fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

private theorem tensorProduct_subsingleton_of_right {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [Subsingleton B] : Subsingleton (A ⊗[ℝ] B) := by
  refine _root_.subsingleton_of_forall_eq 0 fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Note on `sections/tools/kunneth_formula.tex:14`: `H⁰(S¹)` is `ℝ` (dimension `1`), not `0`. -/
theorem example_circle_H0_nontrivial :
    Nontrivial (deRhamCohomology (𝓡 1) Circle 0) ∧
      Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle 0) = 1 := by
  obtain ⟨e⟩ := (example_circle_cohomology 0).1 rfl
  exact ⟨e.symm.injective.nontrivial, by rw [example_circle_finrank 0]; simp⟩

/-- **Degree-`0` cohomology of the torus**: `H⁰(T²) ≃ₗ[ℝ] ℝ` and `dim H⁰(T²) = 1`. -/
theorem example_torus_H0 :
    Nonempty (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 0 ≃ₗ[ℝ] ℝ) ∧
      Module.finrank ℝ (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 0) = 1 := by
  have := circle_deRhamCohomology_finite
  obtain ⟨e₀⟩ := (example_circle_cohomology 0).1 rfl
  let F : Fin 1 → Type _ := fun p ↦
    deRhamCohomology (𝓡 1) Circle p.1 ⊗[ℝ] deRhamCohomology (𝓡 1) Circle (0 - p.1)
  let eFin : (∀ p : Fin 1, F p) ≃ₗ[ℝ] F 0 :=
    { toFun := fun f ↦ f 0, invFun := fun x p ↦ (Fin.eq_zero p).symm ▸ x,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun f ↦ funext fun p ↦ by rw [Fin.eq_zero p], right_inv := fun _ ↦ rfl }
  let eT : deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 0 ≃ₗ[ℝ] ℝ :=
    (thm_3_4_kunneth_formula (𝓡 1) (𝓡 1) Circle Circle 0).symm.trans <|
      (DirectSum.linearEquivFunOnFintype ℝ (Fin 1) F).trans <|
        eFin.trans <| (TensorProduct.congr e₀ e₀).trans (TensorProduct.lid ℝ ℝ)
  exact ⟨⟨eT⟩, by rw [eT.finrank_eq, Module.finrank_self]⟩

/-- **Degree-`1` cohomology of the torus**: `H¹(T²) ≃ₗ[ℝ] ℝ × ℝ` and `dim H¹(T²) = 2`. -/
theorem example_torus_H1 :
    Nonempty (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 ≃ₗ[ℝ] ℝ × ℝ) ∧
      Module.finrank ℝ (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) = 2 := by
  have := circle_deRhamCohomology_finite
  obtain ⟨e₀⟩ := (example_circle_cohomology 0).1 rfl
  obtain ⟨e₁⟩ := (example_circle_cohomology 1).2.1 rfl
  let F : Fin 2 → Type _ := fun p ↦
    deRhamCohomology (𝓡 1) Circle p.1 ⊗[ℝ] deRhamCohomology (𝓡 1) Circle (1 - p.1)
  let eFin : (∀ p : Fin 2, F p) ≃ₗ[ℝ] F 0 × F 1 :=
    { toFun := fun f ↦ (f 0, f 1),
      invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl, right_inv := fun _ ↦ rfl }
  let e01 : F 0 ≃ₗ[ℝ] ℝ := (TensorProduct.congr e₀ e₁).trans (TensorProduct.lid ℝ ℝ)
  let e10 : F 1 ≃ₗ[ℝ] ℝ := (TensorProduct.congr e₁ e₀).trans (TensorProduct.lid ℝ ℝ)
  let eT : deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 ≃ₗ[ℝ] ℝ × ℝ :=
    (thm_3_4_kunneth_formula (𝓡 1) (𝓡 1) Circle Circle 1).symm.trans <|
      (DirectSum.linearEquivFunOnFintype ℝ (Fin 2) F).trans <|
        eFin.trans (LinearEquiv.prodCongr e01 e10)
  exact ⟨⟨eT⟩, by rw [eT.finrank_eq, Module.finrank_prod, Module.finrank_self]⟩

/-- **Degree-`2` cohomology of the torus**: `H²(T²) ≃ₗ[ℝ] ℝ` and `dim H²(T²) = 1`. -/
theorem example_torus_H2 :
    Nonempty (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2 ≃ₗ[ℝ] ℝ) ∧
      Module.finrank ℝ (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2) = 1 := by
  have := circle_deRhamCohomology_finite
  obtain ⟨e₁⟩ := (example_circle_cohomology 1).2.1 rfl
  have hS2 : Subsingleton (deRhamCohomology (𝓡 1) Circle 2) :=
    (example_circle_cohomology 2).2.2 le_rfl
  let F : Fin 3 → Type _ := fun p ↦
    deRhamCohomology (𝓡 1) Circle p.1 ⊗[ℝ] deRhamCohomology (𝓡 1) Circle (2 - p.1)
  have hF0 : Subsingleton (F 0) := @tensorProduct_subsingleton_of_right _ _ _ _ _ _ hS2
  have hF2 : Subsingleton (F 2) := @tensorProduct_subsingleton_of_left _ _ _ _ _ _ hS2
  let eFin : (∀ p : Fin 3, F p) ≃ₗ[ℝ] F 1 :=
    { toFun := fun f ↦ f 1, invFun := fun y p ↦ if hp : p = 1 then hp ▸ y else 0,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun f ↦ funext fun p ↦ by
        fin_cases p
        · exact @Subsingleton.elim _ hF0 _ _
        · rfl
        · exact @Subsingleton.elim _ hF2 _ _
      right_inv := fun y ↦ by simp }
  let eT : deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2 ≃ₗ[ℝ] ℝ :=
    (thm_3_4_kunneth_formula (𝓡 1) (𝓡 1) Circle Circle 2).symm.trans <|
      (DirectSum.linearEquivFunOnFintype ℝ (Fin 3) F).trans <|
        eFin.trans <| (TensorProduct.congr e₁ e₁).trans (TensorProduct.lid ℝ ℝ)
  exact ⟨⟨eT⟩, by rw [eT.finrank_eq, Module.finrank_self]⟩

/-- **Poincaré duality symmetry for the 2-torus**: `H²(T²) ≃ₗ[ℝ] H⁰(T²)`. -/
theorem example_torus_poincare_symmetry :
    Nonempty
      (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2 ≃ₗ[ℝ]
        deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 0) := by
  obtain ⟨⟨e0⟩, -⟩ := example_torus_H0
  obtain ⟨⟨e2⟩, -⟩ := example_torus_H2
  exact ⟨e2.trans e0.symm⟩

/-- **Vanishing above dimension `2` for `T²`**: `H^k(T²) = 0` and `dim H^k(T²) = 0` for `3 ≤ k`. -/
theorem example_torus_above_two {k : ℕ} (hk : 3 ≤ k) :
    Subsingleton (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) k) ∧
      Module.finrank ℝ (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) k) = 0 := by
  have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) < k := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; omega
  have := subsingleton_deRhamCohomology_of_finrank_lt ((𝓡 1).prod (𝓡 1)) (Circle × Circle) hlt
  exact ⟨this, Module.finrank_zero_of_subsingleton⟩

/-- **Combined de Rham cohomology of `T² = S¹ × S¹`**: `H⁰(T²) ≃ ℝ`, `H¹(T²) ≃ ℝ × ℝ`,
`H²(T²) ≃ ℝ`, and `H^k(T²) = 0` for `k ≥ 3`. -/
theorem example_torus_cohomology (k : ℕ) :
    (k = 0 → Nonempty (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) k ≃ₗ[ℝ] ℝ)) ∧
      (k = 1 →
        Nonempty (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) k ≃ₗ[ℝ] ℝ × ℝ)) ∧
      (k = 2 → Nonempty (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) k ≃ₗ[ℝ] ℝ)) ∧
      (3 ≤ k → Subsingleton (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) k)) :=
  ⟨by rintro rfl; exact example_torus_H0.1, by rintro rfl; exact example_torus_H1.1,
    by rintro rfl; exact example_torus_H2.1, fun hk ↦ (example_torus_above_two hk).1⟩

/-- **Betti-number formula for `T² = S¹ × S¹`**: `dim H⁰ = 1`, `dim H¹ = 2`, `dim H² = 1`. -/
theorem example_torus_finrank (k : ℕ) :
    Module.finrank ℝ (deRhamCohomology ((𝓡 1).prod (𝓡 1)) (Circle × Circle) k) =
      if k = 0 ∨ k = 2 then 1 else if k = 1 then 2 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [true_or, ↓reduceIte]; exact example_torus_H0.2
  · rcases eq_or_ne k 2 with rfl | hk2
    · simp only [or_true, ↓reduceIte]; exact example_torus_H2.2
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte]
        exact example_torus_H1.2
      · simp only [hk0, hk2, or_self, ↓reduceIte, hk1]
        exact (example_torus_above_two (by omega)).2

end TorusExample

end Papers.arxiv_2411_06296
