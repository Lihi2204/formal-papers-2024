module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v1),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Embedding
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2402_01218.ComplexMeasureFoundations

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Kolmogorov Extension Theorem for Complex Measures

This module formalizes the Kolmogorov extension theorem for consistent families of complex Borel
measures on arbitrary products of compact metric spaces, following the functional-analytic proof
in Lonigro, Sakuldee, Cywiński, Chruściński, and Szańkowski, *Double or nothing: a Kolmogorov
extension theorem for multitime (bi)probabilities in quantum mechanics* (`arXiv:2402.01218v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01218.coordProj`, `Papers.arxiv_2402_01218.coordProjContinuous`,
  `Papers.arxiv_2402_01218.pi_le_borel`, `Papers.arxiv_2402_01218.pushforward_eq_iff_cylinder`:
  finite-coordinate projections on product spaces, measurability and continuity, inclusion of the
  product `σ`-algebra in the Borel `σ`-algebra, and the pushforward characterization of cylinder
  matching.
* `Papers.arxiv_2402_01218.IsConsistentComplexFamily`,
  `Papers.arxiv_2402_01218.HasUniformlyBoundedVariation`,
  `Papers.arxiv_2402_01218.IsConsistentComplexFamily.map_perm`,
  `Papers.arxiv_2402_01218.IsConsistentComplexFamily.map_castSucc`,
  `Papers.arxiv_2402_01218.IsConsistentComplexFamily.map_comp_embedding`,
  `Papers.arxiv_2402_01218.IsConsistentComplexFamily.integral_comp_embedding`:
  consistent families of finite-dimensional complex measures, uniform boundedness of total
  variation, pushforward compatibility along arbitrary index embeddings, and coordinate-addition
  invariance of complex-measure integrals.
* `Papers.arxiv_2402_01218.finCoordSubalgebra`,
  `Papers.arxiv_2402_01218.finCoordSubalgebra_separatesPoints`,
  `Papers.arxiv_2402_01218.dense_finCoordSubalgebra`:
  the complex `⋆`-subalgebra of continuous functions depending on finitely many coordinates and
  its uniform density in `C(∀ s, M s, ℂ)` via the Stone–Weierstrass theorem.
* `Papers.arxiv_2402_01218.complexMeasure_pi_eq_of_cylinder_eq`,
  `Papers.arxiv_2402_01218.kolmogorov_extension_complex_borel`,
  `Papers.arxiv_2402_01218.kolmogorov_extension_complex`,
  `Papers.arxiv_2402_01218.kolmogorov_extension_complex_positive`,
  `Papers.arxiv_2402_01218.kolmogorov_extension_complex_variation_le`:
  Dynkin `π`-`λ` cylinder uniqueness, the regular Borel and product-`σ`-algebra Kolmogorov extension
  theorems for complex measures, preservation of positivity, and the total variation bound.

## Source correspondence

* Source paper: `arXiv:2402.01218v1` (`manuscript.tex`).
* Appendix A.2 ↔ `IsConsistentComplexFamily`, `HasUniformlyBoundedVariation`,
  `IsConsistentComplexFamily.map_perm`, `IsConsistentComplexFamily.map_castSucc`,
  `IsConsistentComplexFamily.map_comp_embedding`,
  `IsConsistentComplexFamily.integral_comp_embedding`, `kolmogorov_extension_complex_borel`,
  `kolmogorov_extension_complex`, `kolmogorov_extension_complex_positive`, and
  `kolmogorov_extension_complex_variation_le`.
* Appendix A.3 ↔ `coordProj`,
  `coordProjContinuous`, `pushforward_eq_iff_cylinder`, `finCoordSubalgebra`,
  `finCoordSubalgebra_separatesPoints`, `dense_finCoordSubalgebra`, and
  `complexMeasure_pi_eq_of_cylinder_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01218

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

section CoordinateProjections

variable {ι : Type*} {M : ι → Type*}

/-- Projection from the full product space `∀ s : ι, M s` onto the finite-index product
`∀ i : Fin n, M (t i)` determined by a tuple `t : Fin n → ι`. -/
def coordProj {n : ℕ} (t : Fin n → ι) (f : ∀ s : ι, M s) : ∀ i : Fin n, M (t i) :=
  fun i ↦ f (t i)

/-- Unfolding identity for `coordProj`. -/
theorem coordProj_def {n : ℕ} (t : Fin n → ι) :
    coordProj (M := M) t = fun f i ↦ f (t i) := by
  rfl

/-- Coordinatewise evaluation of `coordProj`. -/
@[simp]
theorem coordProj_apply {n : ℕ} (t : Fin n → ι) (f : ∀ s : ι, M s) (i : Fin n) :
    coordProj t f i = f (t i) := by
  rfl

/-- Finite-coordinate projections are measurable with respect to the product `σ`-algebras. -/
theorem measurable_coordProj [∀ s, MeasurableSpace (M s)] {n : ℕ} (t : Fin n → ι) :
    Measurable (coordProj (M := M) t) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (t i)

/-- Finite-coordinate projections are continuous with respect to the product topologies. -/
theorem continuous_coordProj [∀ s, TopologicalSpace (M s)] {n : ℕ} (t : Fin n → ι) :
    Continuous (coordProj (M := M) t) :=
  continuous_pi fun i ↦ continuous_apply (t i)

/-- The finite-coordinate projection packaged as a continuous map. -/
def coordProjContinuous [∀ s, TopologicalSpace (M s)] {n : ℕ} (t : Fin n → ι) :
    C(∀ s : ι, M s, ∀ i : Fin n, M (t i)) :=
  ⟨coordProj t, continuous_coordProj t⟩

/-- Evaluation of `coordProjContinuous` agrees with `coordProj`. -/
@[simp]
theorem coordProjContinuous_apply [∀ s, TopologicalSpace (M s)] {n : ℕ} (t : Fin n → ι)
    (f : ∀ s : ι, M s) :
    coordProjContinuous t f = coordProj t f := by
  rfl

/-- The product `σ`-algebra on an arbitrary product of Borel spaces is contained in the Borel
`σ`-algebra of the product topology. -/
theorem pi_le_borel [∀ s, TopologicalSpace (M s)] [∀ s, MeasurableSpace (M s)]
    [∀ s, BorelSpace (M s)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ s : ι, M s)) ≤ borel (∀ s : ι, M s) :=
  pi_le_borel_pi

/-- Pushforward characterization of cylinder matching: pushing a complex measure on the product
space forward along `coordProj t` yields `μ` if and only if `μ` agrees with `ν` on all preimages
of measurable sets under `coordProj t`. -/
theorem pushforward_eq_iff_cylinder [∀ s, MeasurableSpace (M s)]
    (ν : ComplexMeasure (∀ s : ι, M s)) {n : ℕ} (t : Fin n → ι)
    (μ : ComplexMeasure (∀ i : Fin n, M (t i))) :
    ν.map (coordProj t) = μ ↔
      ∀ A : Set (∀ i : Fin n, M (t i)), MeasurableSet A → μ A = ν (coordProj t ⁻¹' A) := by
  rw [VectorMeasure.ext_iff]
  refine forall₂_congr fun A hA ↦ ?_
  rw [ν.map_apply (measurable_coordProj t) hA, eq_comm]

end CoordinateProjections

section ConsistentFamily

variable {ι : Type*} {M : ι → Type*}

/-- A family of finite-dimensional complex measures indexed by injective finite tuples
`t : Fin (n + 1) ↪ ι` is consistent if it is invariant under coordinate permutations on measurable
rectangles and compatible with marginalization of the last coordinate. -/
def IsConsistentComplexFamily [∀ s, MeasurableSpace (M s)]
    (ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))) : Prop :=
  (∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (σ : Equiv.Perm (Fin (n + 1)))
    (A : ∀ i : Fin (n + 1), Set (M (t i))),
    (∀ i, MeasurableSet (A i)) →
    ν n t (Set.univ.pi A) =
      ν n (σ.toEmbedding.trans t) (Set.univ.pi fun i ↦ A (σ i))) ∧
  (∀ (n : ℕ) (t : Fin (n + 2) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i.castSucc))),
    MeasurableSet A →
    ν n (Fin.castSuccEmb.trans t) A =
      ν (n + 1) t ((fun y (i : Fin (n + 1)) ↦ y i.castSucc) ⁻¹' A))

/-- Unfolding characterization of `IsConsistentComplexFamily`. -/
@[simp, grind =]
theorem isConsistentComplexFamily_iff [∀ s, MeasurableSpace (M s)]
    {ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))} :
    IsConsistentComplexFamily ν ↔
      (∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (σ : Equiv.Perm (Fin (n + 1)))
        (A : ∀ i : Fin (n + 1), Set (M (t i))),
        (∀ i, MeasurableSet (A i)) →
        ν n t (Set.univ.pi A) =
          ν n (σ.toEmbedding.trans t) (Set.univ.pi fun i ↦ A (σ i))) ∧
      (∀ (n : ℕ) (t : Fin (n + 2) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i.castSucc))),
        MeasurableSet A →
        ν n (Fin.castSuccEmb.trans t) A =
          ν (n + 1) t ((fun y (i : Fin (n + 1)) ↦ y i.castSucc) ⁻¹' A)) :=
  Iff.rfl

/-- A family of finite-dimensional complex measures has uniformly bounded variation if the total
variations `|ν_t|(M_t)` are bounded above uniformly over all finite injective tuples `t`. -/
def HasUniformlyBoundedVariation [∀ s, MeasurableSpace (M s)]
    (ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))) : Prop :=
  BddAbove { r : ℝ | ∃ (n : ℕ) (t : Fin (n + 1) ↪ ι), r = (ν n t).variation.real Set.univ }

/-- Explicit upper-bound characterization of `HasUniformlyBoundedVariation`. -/
theorem hasUniformlyBoundedVariation_iff [∀ s, MeasurableSpace (M s)]
    {ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))} :
    HasUniformlyBoundedVariation ν ↔
      ∃ C : ℝ, ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), (ν n t).variation.real Set.univ ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun n t ↦ hC ⟨n, t, rfl⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro r ⟨n, t, rfl⟩
    exact hC n t

private lemma pi_preimage_perm [∀ s, MeasurableSpace (M s)] {n : ℕ}
    (t : Fin (n + 1) ↪ ι) (σ : Equiv.Perm (Fin (n + 1)))
    (B : ∀ i : Fin (n + 1), Set (M (t (σ i)))) (hB : ∀ i, MeasurableSet (B i)) :
    ∃ A : ∀ j : Fin (n + 1), Set (M (t j)),
      (∀ j, MeasurableSet (A j)) ∧
      (∀ i, A (σ i) = B i) ∧
      (fun (y : ∀ j : Fin (n + 1), M (t j)) (i : Fin (n + 1)) ↦ y (σ i)) ⁻¹' Set.univ.pi B =
        Set.univ.pi A := by
  let A : ∀ j : Fin (n + 1), Set (M (t j)) := fun j ↦
    cast (congrArg (fun k ↦ Set (M (t k))) (σ.apply_symm_apply j)) (B (σ.symm j))
  have hA_eq : ∀ i, A (σ i) = B i := by
    intro i
    dsimp only [A]
    have hcast : ∀ (k : Fin (n + 1)) (hk : k = i) (hσk : σ k = σ i),
        cast (congrArg (fun u ↦ Set (M (t u))) hσk) (B k) = B i := by
      rintro k rfl hσk
      rfl
    exact hcast (σ.symm (σ i)) (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i))
  have hA_meas : ∀ j, MeasurableSet (A j) := by
    intro j
    have hj : MeasurableSet (A (σ (σ.symm j))) := by
      rw [hA_eq (σ.symm j)]
      exact hB (σ.symm j)
    exact σ.apply_symm_apply j ▸ hj
  refine ⟨A, hA_meas, hA_eq, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_univ_pi]
  constructor
  · intro hy j
    have hj : y (σ (σ.symm j)) ∈ A (σ (σ.symm j)) := by
      rw [hA_eq (σ.symm j)]
      exact hy (σ.symm j)
    exact σ.apply_symm_apply j ▸ hj
  · intro hy i
    rw [← hA_eq i]
    exact hy (σ i)

/-- Full permutation invariance of a consistent family of complex measures: pushing `ν n t`
forward along a coordinate permutation yields `ν n (σ.toEmbedding.trans t)` on all product
measurable sets, deduced from rectangle invariance via Dynkin's `π`-`λ` theorem. -/
theorem IsConsistentComplexFamily.map_perm [∀ s, MeasurableSpace (M s)]
    {ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν)
    {n : ℕ} (t : Fin (n + 1) ↪ ι) (σ : Equiv.Perm (Fin (n + 1))) :
    (ν n t).map (fun (y : ∀ i : Fin (n + 1), M (t i)) (i : Fin (n + 1)) ↦ y (σ i)) =
      ν n (σ.toEmbedding.trans t) := by
  let φ : (∀ i : Fin (n + 1), M (t i)) → ∀ i : Fin (n + 1), M ((σ.toEmbedding.trans t) i) :=
    fun y i ↦ y (σ i)
  have hφ : Measurable φ := Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hrect :
      ∀ S ∈ Set.pi Set.univ ''
          Set.pi Set.univ (fun i : Fin (n + 1) ↦ { s : Set (M ((σ.toEmbedding.trans t) i)) |
            MeasurableSet s }),
        ((ν n t).map φ) S = ν n (σ.toEmbedding.trans t) S := by
    rintro S ⟨B, hB, rfl⟩
    have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
    obtain ⟨A, hA_meas, hA_eq, hpre⟩ := pi_preimage_perm t σ B hB_meas
    rw [(ν n t).map_apply hφ (MeasurableSet.univ_pi hB_meas)]
    change ν n t ((fun y i ↦ y (σ i)) ⁻¹' Set.univ.pi B) = _
    rw [hpre, hcons.1 n t σ A hA_meas]
    exact congrArg (ν n (σ.toEmbedding.trans t)) (congrArg (Set.pi Set.univ) (funext hA_eq))
  refine VectorMeasure.ext_of_generateFrom
    (Set.pi Set.univ '' Set.pi Set.univ fun i : Fin (n + 1) ↦
      { s : Set (M ((σ.toEmbedding.trans t) i)) | MeasurableSet s })
    hrect generateFrom_pi.symm isPiSystem_pi ?_
  refine hrect Set.univ ⟨fun _ ↦ Set.univ, fun _ _ ↦ MeasurableSet.univ, ?_⟩
  ext y
  simp

/-- Marginalization consistency expressed as a pushforward along dropping the last coordinate. -/
theorem IsConsistentComplexFamily.map_castSucc [∀ s, MeasurableSpace (M s)]
    {ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν)
    {n : ℕ} (t : Fin (n + 2) ↪ ι) :
    (ν (n + 1) t).map (fun (y : ∀ i : Fin (n + 2), M (t i)) (i : Fin (n + 1)) ↦ y i.castSucc) =
      ν n (Fin.castSuccEmb.trans t) := by
  ext A hA
  rw [(ν (n + 1) t).map_apply
    (Measurable.of_eval fun (i : Fin (n + 1)) ↦ measurable_pi_apply i.castSucc) hA]
  exact (hcons.2 n t A hA).symm

private lemma IsConsistentComplexFamily.map_castLE [∀ s, MeasurableSpace (M s)]
    {ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν) :
    ∀ {n k : ℕ} (s : Fin (n + k + 1) ↪ ι),
      (ν (n + k) s).map
          (fun (y : ∀ j : Fin (n + k + 1), M (s j)) (i : Fin (n + 1)) ↦
            (y (Fin.castLE (by omega) i) :
              M (((Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans s) i))) =
        ν n ((Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans s)
  | n, 0, s => by
    have hemb : (Fin.castLEEmb (by omega : n + 1 ≤ n + 0 + 1)).trans s = s := by
      ext i
      rfl
    let φ : (∀ j : Fin (n + 0 + 1), M (s j)) →
        ∀ i : Fin (n + 1), M (((Fin.castLEEmb (by omega : n + 1 ≤ n + 0 + 1)).trans s) i) :=
      fun y i ↦ y (Fin.castLE (by omega) i)
    have hφ : Measurable φ :=
      Measurable.of_eval fun (i : Fin (n + 1)) ↦
        measurable_pi_apply (Fin.castLE (by omega : n + 1 ≤ n + 0 + 1) i)
    ext A hA
    rw [(ν (n + 0) s).map_apply hφ hA]
    have hpre : φ ⁻¹' A = A := by
      ext y
      rfl
    rw [hpre]
    have heq : ∀ (t : Fin (n + 1) ↪ ι) (ht : t = s) (B : Set (∀ i : Fin (n + 1), M (t i))),
        ν n s (cast (congrArg (fun u : Fin (n + 1) ↪ ι ↦ Set (∀ i, M (u i))) ht) B) = ν n t B := by
      rintro t rfl B
      rfl
    exact heq _ hemb A
  | n, k + 1, s => by
    let ψ₁ : (∀ j : Fin (n + (k + 1) + 1), M (s j)) →
        ∀ j : Fin (n + k + 1), M ((Fin.castSuccEmb.trans s) j) :=
      fun y j ↦ y j.castSucc
    let ψ₂ : (∀ j : Fin (n + k + 1), M ((Fin.castSuccEmb.trans s) j)) →
        ∀ i : Fin (n + 1), M (((Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans
          (Fin.castSuccEmb.trans s)) i) :=
      fun z i ↦ z (Fin.castLE (by omega) i)
    let φ : (∀ j : Fin (n + (k + 1) + 1), M (s j)) →
        ∀ i : Fin (n + 1), M (((Fin.castLEEmb (by omega : n + 1 ≤ n + (k + 1) + 1)).trans s) i) :=
      fun y i ↦ y (Fin.castLE (by omega) i)
    have hmeas₂ : Measurable ψ₂ :=
      Measurable.of_eval fun (i : Fin (n + 1)) ↦
        measurable_pi_apply (Fin.castLE (by omega : n + 1 ≤ n + k + 1) i)
    have hmeas : Measurable φ :=
      Measurable.of_eval fun (i : Fin (n + 1)) ↦
        measurable_pi_apply (Fin.castLE (by omega : n + 1 ≤ n + (k + 1) + 1) i)
    have hemb :
        (Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans (Fin.castSuccEmb.trans s) =
          (Fin.castLEEmb (by omega : n + 1 ≤ n + (k + 1) + 1)).trans s := by
      ext i
      rfl
    ext A hA
    rw [(ν (n + (k + 1)) s).map_apply hmeas hA]
    have hih := congrArg (fun (μ : ComplexMeasure _) ↦ μ A)
      (hcons.map_castLE (Fin.castSuccEmb.trans s))
    change ((ν (n + k) (Fin.castSuccEmb.trans s)).map ψ₂) A = _ at hih
    rw [(ν (n + k) (Fin.castSuccEmb.trans s)).map_apply hmeas₂ hA] at hih
    have hstep := (hcons.2 (n + k) s (ψ₂ ⁻¹' A) (hmeas₂ hA)).symm
    have hpre : φ ⁻¹' A = ψ₁ ⁻¹' (ψ₂ ⁻¹' A) := by
      ext y
      rfl
    have heq : ∀ (t₁ t₂ : Fin (n + 1) ↪ ι) (ht : t₁ = t₂)
        (B : Set (∀ i : Fin (n + 1), M (t₁ i))),
        ν n t₁ B =
          ν n t₂ (cast (congrArg (fun u : Fin (n + 1) ↪ ι ↦ Set (∀ i, M (u i))) ht) B) := by
      rintro t₁ _ rfl B
      rfl
    exact (congrArg (ν (n + (k + 1)) s) hpre).trans
      (hstep.trans (hih.trans (heq _ _ hemb A)))

private lemma exists_perm_comp_castLE {n m : ℕ} (hnm : n + 1 ≤ m + 1)
    (e : Fin (n + 1) ↪ Fin (m + 1)) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), (Fin.castLEEmb hnm).trans σ.toEmbedding = e := by
  classical
  let A : Set (Fin (m + 1)) := Set.range (Fin.castLE hnm)
  let B : Set (Fin (m + 1)) := Set.range e
  let eA : Fin (n + 1) ≃ A := Equiv.ofInjective (Fin.castLE hnm) (Fin.castLE_injective hnm)
  let eB : Fin (n + 1) ≃ B := Equiv.ofInjective e e.injective
  let e₁ : A ≃ B := eA.symm.trans eB
  have hcardA : Fintype.card { x : Fin (m + 1) // x ∈ A } = n + 1 := by
    simpa [Fintype.card_fin] using (Fintype.card_congr eA).symm
  have hcardB : Fintype.card { x : Fin (m + 1) // x ∈ B } = n + 1 := by
    simpa [Fintype.card_fin] using (Fintype.card_congr eB).symm
  have hcard_compl : Fintype.card (Aᶜ : Set (Fin (m + 1))) =
      Fintype.card (Bᶜ : Set (Fin (m + 1))) := by
    have hA : Fintype.card { x : Fin (m + 1) // x ∉ A } =
        Fintype.card (Fin (m + 1)) - Fintype.card { x : Fin (m + 1) // x ∈ A } :=
      Fintype.card_subtype_compl (p := (· ∈ A))
    have hB : Fintype.card { x : Fin (m + 1) // x ∉ B } =
        Fintype.card (Fin (m + 1)) - Fintype.card { x : Fin (m + 1) // x ∈ B } :=
      Fintype.card_subtype_compl (p := (· ∈ B))
    change Fintype.card { x : Fin (m + 1) // x ∉ A } =
      Fintype.card { x : Fin (m + 1) // x ∉ B }
    omega
  let e₂ : (Aᶜ : Set (Fin (m + 1))) ≃ (Bᶜ : Set (Fin (m + 1))) :=
    Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin (m + 1)) :=
    (Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl B))
  refine ⟨σ, Function.Embedding.ext fun i ↦ ?_⟩
  change σ (Fin.castLE hnm i) = e i
  have hmem : Fin.castLE hnm i ∈ A := ⟨i, rfl⟩
  have hsymm : (Equiv.Set.sumCompl A).symm (Fin.castLE hnm i) = Sum.inl ⟨Fin.castLE hnm i, hmem⟩ :=
    (Equiv.Set.sumCompl A).symm_apply_eq.mpr rfl
  simp only [σ, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.Set.sumCompl_apply_inl]
  change (eB (eA.symm (eA i))).1 = e i
  rw [Equiv.symm_apply_apply]
  rfl

/-- Full pushforward compatibility of a consistent family of complex measures along an arbitrary
index embedding `e : Fin (n + 1) ↪ Fin (m + 1)`. -/
theorem IsConsistentComplexFamily.map_comp_embedding [∀ s, MeasurableSpace (M s)]
    {ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν)
    {m n : ℕ} (s : Fin (m + 1) ↪ ι) (e : Fin (n + 1) ↪ Fin (m + 1)) :
    (ν m s).map (fun (y : ∀ j : Fin (m + 1), M (s j)) (i : Fin (n + 1)) ↦ y (e i)) =
      ν n (e.trans s) := by
  have hle : n + 1 ≤ m + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hle)
  subst hk
  obtain ⟨σ, hσ⟩ := exists_perm_comp_castLE (by omega : n + 1 ≤ n + k + 1) e
  rw [← hσ]
  let ψ₁ : (∀ j : Fin (n + k + 1), M (s j)) →
      ∀ j : Fin (n + k + 1), M ((σ.toEmbedding.trans s) j) :=
    fun y j ↦ y (σ j)
  let ψ₂ : (∀ j : Fin (n + k + 1), M ((σ.toEmbedding.trans s) j)) →
      ∀ i : Fin (n + 1), M (((Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans
        (σ.toEmbedding.trans s)) i) :=
    fun z i ↦ z (Fin.castLE (by omega) i)
  have hmeas₁ : Measurable ψ₁ :=
    Measurable.of_eval fun (j : Fin (n + k + 1)) ↦ measurable_pi_apply (σ j)
  have hmeas₂ : Measurable ψ₂ :=
    Measurable.of_eval fun (i : Fin (n + 1)) ↦
      measurable_pi_apply (Fin.castLE (by omega : n + 1 ≤ n + k + 1) i)
  have hmeas : Measurable (fun (y : ∀ j : Fin (n + k + 1), M (s j)) (i : Fin (n + 1)) ↦
      y (((Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans σ.toEmbedding) i)) :=
    Measurable.of_eval fun (i : Fin (n + 1)) ↦
      measurable_pi_apply (((Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans σ.toEmbedding) i)
  ext A hA
  rw [(ν (n + k) s).map_apply hmeas hA]
  have hperm := congrArg (fun (μ : ComplexMeasure _) ↦ μ (ψ₂ ⁻¹' A)) (hcons.map_perm s σ)
  change ((ν (n + k) s).map ψ₁) (ψ₂ ⁻¹' A) = _ at hperm
  rw [(ν (n + k) s).map_apply hmeas₁ (hmeas₂ hA)] at hperm
  have hcast := congrArg (fun (μ : ComplexMeasure _) ↦ μ A)
    (hcons.map_castLE (σ.toEmbedding.trans s))
  change ((ν (n + k) (σ.toEmbedding.trans s)).map ψ₂) A = _ at hcast
  rw [(ν (n + k) (σ.toEmbedding.trans s)).map_apply hmeas₂ hA] at hcast
  have hpre :
      (fun (y : ∀ j : Fin (n + k + 1), M (s j)) (i : Fin (n + 1)) ↦
        y (((Fin.castLEEmb (by omega : n + 1 ≤ n + k + 1)).trans σ.toEmbedding) i)) ⁻¹' A =
        ψ₁ ⁻¹' (ψ₂ ⁻¹' A) := by
    ext y
    rfl
  exact (congrArg (ν (n + k) s) hpre).trans (hperm.trans hcast)

/-- Coordinate-addition invariance of complex-measure integrals for a consistent family:
integrating a measurable function of the embedded coordinates against `ν m s` agrees with
integrating it against `ν n (e.trans s)`. -/
theorem IsConsistentComplexFamily.integral_comp_embedding [∀ s, MeasurableSpace (M s)]
    {ν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν)
    {m n : ℕ} (s : Fin (m + 1) ↪ ι) (e : Fin (n + 1) ↪ Fin (m + 1))
    {X : (∀ i : Fin (n + 1), M ((e.trans s) i)) → ℂ}
    (hX_meas : Measurable X)
    (hX_int : (ν m s).Integrable (fun y ↦ X (fun i ↦ y (e i)))) :
    ∫ᵛ y, X (fun i ↦ y (e i)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν m s] =
      ∫ᵛ z, X z ∂[ContinuousLinearMap.mul ℝ ℂ; ν n (e.trans s)] := by
  rw [← hcons.map_comp_embedding s e]
  exact (VectorMeasure.integral_map
    (Measurable.of_eval fun i ↦ measurable_pi_apply (e i))
    hX_meas.aestronglyMeasurable hX_int).symm

end ConsistentFamily

section FiniteCoordinateAlgebra

variable {ι : Type*} {M : ι → Type*}

private lemma exists_common_embedding {n₁ n₂ : ℕ}
    (t₁ : Fin (n₁ + 1) ↪ ι) (t₂ : Fin (n₂ + 1) ↪ ι) :
    ∃ (m : ℕ) (s : Fin (m + 1) ↪ ι)
      (e₁ : Fin (n₁ + 1) ↪ Fin (m + 1)) (e₂ : Fin (n₂ + 1) ↪ Fin (m + 1)),
      e₁.trans s = t₁ ∧ e₂.trans s = t₂ := by
  classical
  let F : Finset ι := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨t₁ 0,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))⟩
  let m : ℕ := F.card - 1
  have hm : F.card = m + 1 := (Nat.sub_add_cancel hF_pos).symm
  let eF : Fin (m + 1) ≃ F := (F.equivFin.trans (finCongr hm)).symm
  let s : Fin (m + 1) ↪ ι := eF.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  let e₁ : Fin (n₁ + 1) ↪ Fin (m + 1) :=
    { toFun := fun i ↦ eF.symm ⟨t₁ i,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      inj' := fun i j hij ↦ by
        have h1 := eF.symm.injective hij
        exact t₁.injective (congrArg Subtype.val h1) }
  let e₂ : Fin (n₂ + 1) ↪ Fin (m + 1) :=
    { toFun := fun i ↦ eF.symm ⟨t₂ i,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      inj' := fun i j hij ↦ by
        have h2 := eF.symm.injective hij
        exact t₂.injective (congrArg Subtype.val h2) }
  refine ⟨m, s, e₁, e₂, ?_, ?_⟩
  · ext i
    change (eF (eF.symm ⟨t₁ i, _⟩)).1 = t₁ i
    simp
  · ext i
    change (eF (eF.symm ⟨t₂ i, _⟩)).1 = t₂ i
    simp

private def finCoordLift [∀ s, TopologicalSpace (M s)] {m n : ℕ}
    (s : Fin (m + 1) ↪ ι) (e : Fin (n + 1) ↪ Fin (m + 1))
    (Y : C(∀ i : Fin (n + 1), M ((e.trans s) i), ℂ)) :
    C(∀ j : Fin (m + 1), M (s j), ℂ) :=
  Y.comp ⟨fun y i ↦ y (e i), continuous_pi fun i ↦ continuous_apply (e i)⟩

/-- The complex `⋆`-subalgebra of `C(∀ s : ι, M s, ℂ)` consisting of continuous functions that
depend on only finitely many coordinates. -/
def finCoordSubalgebra [Nonempty ι] [∀ s, TopologicalSpace (M s)] :
    StarSubalgebra ℂ C(∀ s : ι, M s, ℂ) where
  carrier := { X | ∃ (n : ℕ) (t : Fin (n + 1) ↪ ι) (Y : C(∀ i : Fin (n + 1), M (t i), ℂ)),
    X = Y.comp (coordProjContinuous t) }
  mul_mem' := by
    rintro X₁ X₂ ⟨n₁, t₁, Y₁, rfl⟩ ⟨n₂, t₂, Y₂, rfl⟩
    obtain ⟨m, s, e₁, e₂, rfl, rfl⟩ := exists_common_embedding t₁ t₂
    refine ⟨m, s, finCoordLift s e₁ Y₁ * finCoordLift s e₂ Y₂, ?_⟩
    ext f
    rfl
  add_mem' := by
    rintro X₁ X₂ ⟨n₁, t₁, Y₁, rfl⟩ ⟨n₂, t₂, Y₂, rfl⟩
    obtain ⟨m, s, e₁, e₂, rfl, rfl⟩ := exists_common_embedding t₁ t₂
    refine ⟨m, s, finCoordLift s e₁ Y₁ + finCoordLift s e₂ Y₂, ?_⟩
    ext f
    rfl
  algebraMap_mem' := fun c ↦ by
    let s₀ : ι := Classical.arbitrary ι
    let t : Fin 1 ↪ ι := ⟨fun _ ↦ s₀, fun a b _ ↦ Subsingleton.elim a b⟩
    refine ⟨0, t, ContinuousMap.const _ c, ?_⟩
    ext f
    rfl
  star_mem' := by
    rintro X ⟨n, t, Y, rfl⟩
    refine ⟨n, t, star Y, ?_⟩
    ext f
    rfl

/-- Membership characterization for `finCoordSubalgebra`. -/
theorem mem_finCoordSubalgebra_iff [Nonempty ι] [∀ s, TopologicalSpace (M s)]
    {X : C(∀ s : ι, M s, ℂ)} :
    X ∈ finCoordSubalgebra (M := M) ↔
      ∃ (n : ℕ) (t : Fin (n + 1) ↪ ι) (Y : C(∀ i : Fin (n + 1), M (t i), ℂ)),
        X = Y.comp (coordProjContinuous t) :=
  Iff.rfl

/-- On a product of metric spaces, the finite-coordinate subalgebra separates points. -/
theorem finCoordSubalgebra_separatesPoints [Nonempty ι] [∀ s, MetricSpace (M s)] :
    (finCoordSubalgebra (M := M)).SeparatesPoints := by
  intro f₁ f₂ hne
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne
  let t : Fin 1 ↪ ι := ⟨fun _ ↦ s₀, fun a b _ ↦ Subsingleton.elim a b⟩
  let Y : C(∀ i : Fin 1, M (t i), ℂ) :=
    ⟨fun y ↦ ((dist (y 0) (f₁ s₀) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((continuous_apply (0 : Fin 1)).dist continuous_const)⟩
  let X : C(∀ s : ι, M s, ℂ) := Y.comp (coordProjContinuous t)
  refine ⟨X, ⟨X, ⟨0, t, Y, rfl⟩, rfl⟩, ?_⟩
  change ((dist (f₁ s₀) (f₁ s₀) : ℝ) : ℂ) ≠ ((dist (f₂ s₀) (f₁ s₀) : ℝ) : ℂ)
  rw [dist_self, Complex.ofReal_zero]
  exact Ne.symm (Complex.ofReal_ne_zero.mpr (dist_ne_zero.mpr (Ne.symm hs₀)))

/-- By the Stone–Weierstrass theorem, the finite-coordinate `⋆`-subalgebra is uniformly dense in
`C(∀ s : ι, M s, ℂ)` for any nonempty product of compact metric spaces. -/
theorem dense_finCoordSubalgebra [Nonempty ι]
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)] :
    Dense ((finCoordSubalgebra (M := M) : Set C(∀ s : ι, M s, ℂ))) := by
  have htop : (finCoordSubalgebra (M := M)).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (finCoordSubalgebra (M := M)) finCoordSubalgebra_separatesPoints
  intro X
  have hmem : X ∈ (finCoordSubalgebra (M := M)).topologicalClosure := by
    rw [htop]
    trivial
  exact hmem

end FiniteCoordinateAlgebra

section BorelHelpers

private theorem borel_riesz_markov_complex {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ℰ : StrongDual ℂ C(X, ℂ)) :
    ∃! ν : @ComplexMeasure X (borel X),
      @Measure.Regular X (borel X) _ ν.variation ∧
      (∀ f : C(X, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) ∧
      (IsPositiveFunctional ℰ ↔ @IsPositiveComplexMeasure X (borel X) ν) ∧
      ‖ℰ‖ = ν.variation.real Set.univ := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact riesz_markov_complex ℰ

private theorem borel_continuous_integral {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ν : @ComplexMeasure X (borel X)) (hreg : @Measure.Regular X (borel X) _ ν.variation) :
    ∃! ℰ : StrongDual ℂ C(X, ℂ),
      (∀ f : C(X, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) ∧
      (IsPositiveFunctional ℰ ↔ @IsPositiveComplexMeasure X (borel X) ν) ∧
      ‖ℰ‖ = ν.variation.real Set.univ := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : ν.variation.Regular := hreg
  exact continuous_integral_of_regular_complexMeasure ν

private theorem borel_ext_of_integral_continuous {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ν₁ ν₂ : @ComplexMeasure X (borel X)}
    (h₁ : @Measure.Regular X (borel X) _ ν₁.variation)
    (h₂ : @Measure.Regular X (borel X) _ ν₂.variation)
    (h : ∀ f : C(X, ℂ),
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν₁] =
        ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν₂]) :
    ν₁ = ν₂ := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : ν₁.variation.Regular := h₁
  have : ν₂.variation.Regular := h₂
  exact VectorMeasure.ext_of_integral_eq_on_continuousMap h

private theorem borel_integral_map_continuous {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : @ComplexMeasure X (borel X)) {φ : X → Y} (hφ : Continuous φ) (f : C(Y, ℂ)) :
    ∫ᵛ y, f y ∂[ContinuousLinearMap.mul ℝ ℂ; ν.map φ] =
      ∫ᵛ x, f (φ x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : IsFiniteMeasure ν.variation := VectorMeasure.isFiniteMeasure_variation ν
  exact VectorMeasure.integral_map hφ.measurable f.continuous.measurable.aestronglyMeasurable
    ((f.continuous.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem borel_map_apply_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : @ComplexMeasure X (borel X)) {φ : X → Y} (hφ : Continuous φ)
    {A : Set Y} (hA : MeasurableSet A) :
    ν.map φ A = ν (φ ⁻¹' A) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact ν.map_apply hφ.measurable hA

private theorem borel_variation_zero {X : Type*} [TopologicalSpace X] :
    (0 : @ComplexMeasure X (borel X)).variation = 0 := by
  let _ : MeasurableSpace X := borel X
  exact VectorMeasure.variation_zero

private theorem borel_isPositive_zero {X : Type*} [TopologicalSpace X] :
    @IsPositiveComplexMeasure X (borel X) 0 := by
  let _ : MeasurableSpace X := borel X
  refine isPositiveComplexMeasure_iff.mpr fun s _ ↦ ?_
  rw [zero_apply]

end BorelHelpers

section KolmogorovExtension

variable {ι : Type*} {M : ι → Type*}

/-- Standalone Dynkin `π`-`λ` uniqueness on the product `σ`-algebra: two complex measures on
`(∀ s : ι, M s, MeasurableSpace.pi)` that agree on all finite-dimensional measurable cylinders
are equal. -/
theorem complexMeasure_pi_eq_of_cylinder_eq [Nonempty ι] [∀ s, MeasurableSpace (M s)]
    {ν₁ ν₂ : ComplexMeasure (∀ s : ι, M s)}
    (h : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i))),
      MeasurableSet A → ν₁ (coordProj t ⁻¹' A) = ν₂ (coordProj t ⁻¹' A)) :
    ν₁ = ν₂ := by
  let s₀ : ι := Classical.arbitrary ι
  let t₀ : Fin 1 ↪ ι := ⟨fun _ ↦ s₀, fun a b _ ↦ Subsingleton.elim a b⟩
  have huniv : ν₁ Set.univ = ν₂ Set.univ := by
    simpa only [Set.preimage_univ] using h 0 t₀ Set.univ MeasurableSet.univ
  refine VectorMeasure.ext_of_generateFrom (measurableCylinders M) ?_
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders huniv
  intro S hS
  rw [mem_measurableCylinders] at hS
  obtain ⟨I, T, hT, rfl⟩ := hS
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · rw [cylinder_empty, VectorMeasure.empty, VectorMeasure.empty]
    · have hTuniv : T = Set.univ := by
        ext z
        simp only [Set.mem_univ, iff_true]
        have hzy : z = y := by
          ext ⟨j, hj⟩
          exact False.elim (Finset.notMem_empty j hj)
        rwa [hzy]
      rw [hTuniv, cylinder_univ]
      exact huniv
  · have hIpos : 0 < I.card := Finset.card_pos.mpr hIne
    let n : ℕ := I.card - 1
    have hn : I.card = n + 1 := (Nat.sub_add_cancel hIpos).symm
    let eI : Fin (n + 1) ≃ I := (I.equivFin.trans (finCongr hn)).symm
    let t : Fin (n + 1) ↪ ι := eI.toEmbedding.trans (Function.Embedding.subtype (· ∈ I))
    let ψ : (∀ i : Fin (n + 1), M (t i)) → ∀ j : I, M j := fun y j ↦
      cast (congrArg (fun k : I ↦ M k.1) (eI.apply_symm_apply j)) (y (eI.symm j))
    have hψ_meas : Measurable ψ := by
      refine Measurable.of_eval fun j ↦ ?_
      have h : ∀ (k : I) (i : Fin (n + 1)) (hk : eI i = k),
          Measurable (fun y : ∀ r : Fin (n + 1), M (t r) ↦
            cast (congrArg (fun u : I ↦ M u.1) hk) (y i)) := by
        rintro k i rfl
        exact measurable_pi_apply i
      exact h j (eI.symm j) (eI.apply_symm_apply j)
    have hcyl : cylinder I T = coordProj t ⁻¹' (ψ ⁻¹' T) := by
      ext f
      simp only [mem_cylinder, Set.mem_preimage]
      have hrestrict : ψ (coordProj t f) = I.restrict f := by
        ext j
        have h : ∀ (k : I) (i : Fin (n + 1)) (hk : eI i = k),
            cast (congrArg (fun u : I ↦ M u.1) hk) (f (eI i).1) = f k.1 := by
          rintro k i rfl
          rfl
        exact h j (eI.symm j) (eI.apply_symm_apply j)
      rw [hrestrict]
    rw [hcyl]
    exact h n t (ψ ⁻¹' T) (hψ_meas hT)

private lemma coordProj_surjective [hne : Nonempty (∀ s : ι, M s)] {n : ℕ}
    (t : Fin (n + 1) ↪ ι) :
    Function.Surjective (coordProj (M := M) t) := by
  classical
  obtain ⟨f₀⟩ := hne
  intro y
  let f : ∀ s : ι, M s := fun s ↦
    if h : ∃ i : Fin (n + 1), t i = s then
      cast (congrArg M h.choose_spec) (y h.choose)
    else
      f₀ s
  refine ⟨f, ?_⟩
  ext i
  have h : ∃ j : Fin (n + 1), t j = t i := ⟨i, rfl⟩
  change (if h : ∃ j : Fin (n + 1), t j = t i then
      cast (congrArg M h.choose_spec) (y h.choose)
    else
      f₀ (t i)) = y i
  simp only [h, ↓reduceDIte]
  have hcast : ∀ (j : Fin (n + 1)) (hj : j = i) (htj : t j = t i),
      cast (congrArg M htj) (y j) = y i := by
    rintro j rfl htj
    rfl
  exact hcast h.choose (t.injective h.choose_spec) h.choose_spec

private lemma norm_comp_coordProjContinuous [Nonempty (∀ s : ι, M s)]
    [∀ s, TopologicalSpace (M s)] [∀ s, CompactSpace (M s)] {n : ℕ}
    (t : Fin (n + 1) ↪ ι) (Y : C(∀ i : Fin (n + 1), M (t i), ℂ)) :
    ‖Y.comp (coordProjContinuous t)‖ = ‖Y‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg Y)).mpr fun f ↦ ?_
    exact ContinuousMap.norm_coe_le_norm Y (coordProj t f)
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ ?_
    obtain ⟨f, rfl⟩ := coordProj_surjective t y
    exact ContinuousMap.norm_coe_le_norm (Y.comp (coordProjContinuous t)) f

private lemma secondCountable_of_compact_metric (X : Type*) [MetricSpace X] [CompactSpace X] :
    SecondCountableTopology X :=
  EMetric.secondCountable_of_sigmaCompact X

private lemma borelSpace_finPi [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    {n : ℕ} (t : Fin (n + 1) ↪ ι) :
    BorelSpace (∀ i : Fin (n + 1), M (t i)) := by
  have : ∀ i : Fin (n + 1), SecondCountableTopology (M (t i)) := fun i ↦
    secondCountable_of_compact_metric (M (t i))
  exact Pi.borelSpace

private lemma regular_variation_finPi [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    {n : ℕ} (t : Fin (n + 1) ↪ ι) (μ : ComplexMeasure (∀ i : Fin (n + 1), M (t i))) :
    μ.variation.Regular := by
  have : BorelSpace (∀ i : Fin (n + 1), M (t i)) := borelSpace_finPi t
  have : IsFiniteMeasure μ.variation := VectorMeasure.isFiniteMeasure_variation μ
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ.variation

private lemma integral_comp_embedding_continuous
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    {ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν_fam)
    {m n : ℕ} (s : Fin (m + 1) ↪ ι) (e : Fin (n + 1) ↪ Fin (m + 1))
    (Y : C(∀ i : Fin (n + 1), M ((e.trans s) i), ℂ)) :
    ∫ᵛ y, Y (fun i ↦ y (e i)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam m s] =
      ∫ᵛ z, Y z ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam n (e.trans s)] := by
  have : BorelSpace (∀ i : Fin (n + 1), M ((e.trans s) i)) := borelSpace_finPi (e.trans s)
  have : BorelSpace (∀ j : Fin (m + 1), M (s j)) := borelSpace_finPi s
  have : IsFiniteMeasure (ν_fam m s).variation := VectorMeasure.isFiniteMeasure_variation _
  have hcont : Continuous (fun (y : ∀ j : Fin (m + 1), M (s j)) ↦ Y (fun i ↦ y (e i))) :=
    Y.continuous.comp (continuous_pi fun i ↦ continuous_apply (e i))
  exact hcons.integral_comp_embedding s e Y.continuous.measurable
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private lemma integral_eq_of_comp_coordProj_eq [Nonempty (∀ s : ι, M s)]
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    {ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν_fam)
    {n₁ n₂ : ℕ} {t₁ : Fin (n₁ + 1) ↪ ι} {t₂ : Fin (n₂ + 1) ↪ ι}
    {Y₁ : C(∀ i : Fin (n₁ + 1), M (t₁ i), ℂ)} {Y₂ : C(∀ i : Fin (n₂ + 1), M (t₂ i), ℂ)}
    (hEq : Y₁.comp (coordProjContinuous t₁) = Y₂.comp (coordProjContinuous t₂)) :
    ∫ᵛ z, Y₁ z ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam n₁ t₁] =
      ∫ᵛ z, Y₂ z ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam n₂ t₂] := by
  obtain ⟨m, s, e₁, e₂, rfl, rfl⟩ := exists_common_embedding t₁ t₂
  rw [← integral_comp_embedding_continuous hcons s e₁ Y₁,
    ← integral_comp_embedding_continuous hcons s e₂ Y₂]
  have hfun :
      (fun (y : ∀ j : Fin (m + 1), M (s j)) ↦ Y₁ (fun i ↦ y (e₁ i))) =
      (fun (y : ∀ j : Fin (m + 1), M (s j)) ↦ Y₂ (fun i ↦ y (e₂ i))) := by
    funext y
    obtain ⟨f, rfl⟩ := coordProj_surjective s y
    exact DFunLike.congr_fun hEq f
  rw [hfun]

private lemma complexMeasure_eq_zero_of_isEmpty {α : Type*} [MeasurableSpace α] [IsEmpty α]
    (μ : ComplexMeasure α) : μ = 0 := by
  ext s _
  rw [Set.eq_empty_of_isEmpty s, VectorMeasure.empty, zero_apply]

private lemma consistent_eq_zero_of_isEmpty [∀ s, MeasurableSpace (M s)]
    (hEmpty : IsEmpty (∀ s : ι, M s))
    {ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν_fam) (n : ℕ) (t : Fin (n + 1) ↪ ι) :
    ν_fam n t = 0 := by
  have hnot : ¬ ∀ s : ι, Nonempty (M s) := fun h ↦
    hEmpty.false (fun s ↦ Classical.choice (h s))
  push Not at hnot
  obtain ⟨s₀, hs₀⟩ := hnot
  by_cases hmem : s₀ ∈ Set.range t
  · obtain ⟨i₀, hi₀⟩ := hmem
    have : IsEmpty (∀ i : Fin (n + 1), M (t i)) :=
      ⟨fun y ↦ IsEmpty.false (hi₀ ▸ y i₀)⟩
    exact complexMeasure_eq_zero_of_isEmpty (ν_fam n t)
  · let t' : Fin (n + 2) ↪ ι :=
      { toFun := Fin.snoc t s₀
        inj' := fun a b hab ↦ by
          revert hab
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hb ↦ ?_) b
            rw [Fin.snoc_last, Fin.snoc_castSucc] at hb
            exact False.elim (hmem ⟨b', hb.symm⟩)
          · refine Fin.lastCases (fun hb ↦ ?_) (fun b' hb ↦ ?_) b
            · rw [Fin.snoc_castSucc, Fin.snoc_last] at hb
              exact False.elim (hmem ⟨a', hb⟩)
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hb
              exact congrArg Fin.castSucc (t.injective hb) }
    have ht' : Fin.castSuccEmb.trans t' = t := by
      ext i
      exact Fin.snoc_castSucc (α := fun _ ↦ ι) s₀ (⇑t) i
    have hlast : t' (Fin.last (n + 1)) = s₀ :=
      Fin.snoc_last (α := fun _ ↦ ι) s₀ (⇑t)
    have : IsEmpty (∀ j : Fin (n + 2), M (t' j)) :=
      ⟨fun y ↦ IsEmpty.false (hlast ▸ y (Fin.last (n + 1)))⟩
    have hzero : ν_fam (n + 1) t' = 0 := complexMeasure_eq_zero_of_isEmpty (ν_fam (n + 1) t')
    have hmap := hcons.map_castSucc t'
    rw [hzero, VectorMeasure.map_zero] at hmap
    rw [← ht']
    exact hmap.symm

private lemma isClosed_nonneg_complex : IsClosed { z : ℂ | (0 : ℂ) ≤ z } := by
  have hset : { z : ℂ | (0 : ℂ) ≤ z } = { z : ℂ | 0 ≤ z.re } ∩ { z : ℂ | z.im = 0 } := by
    ext z
    simp [Complex.nonneg_iff, eq_comm]
  rw [hset]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)

private lemma exists_kolmogorov_extension_borel_full [Nonempty ι]
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    (ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i)))
    (hcons : IsConsistentComplexFamily ν_fam)
    {C : ℝ} (hC : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), (ν_fam n t).variation.real Set.univ ≤ C) :
    ∃ ν : @ComplexMeasure (∀ s : ι, M s) (borel (∀ s : ι, M s)),
      @Measure.Regular (∀ s : ι, M s) (borel (∀ s : ι, M s)) _ ν.variation ∧
      (∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i))),
        MeasurableSet A → ν_fam n t A = ν (coordProj t ⁻¹' A)) ∧
      ν.variation.real Set.univ ≤ C ∧
      ((∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), IsPositiveComplexMeasure (ν_fam n t)) →
        @IsPositiveComplexMeasure (∀ s : ι, M s) (borel (∀ s : ι, M s)) ν) := by
  let s₀ : ι := Classical.arbitrary ι
  let t₀ : Fin 1 ↪ ι := ⟨fun _ ↦ s₀, fun a b _ ↦ Subsingleton.elim a b⟩
  have hC_nonneg : 0 ≤ C := le_trans measureReal_nonneg (hC 0 t₀)
  by_cases hne : Nonempty (∀ s : ι, M s)
  · have : Nonempty (∀ s : ι, M s) := hne
    let A : Submodule ℂ C(∀ s : ι, M s, ℂ) := (finCoordSubalgebra (M := M)).toSubmodule
    let ℰ₀_fun : A → ℂ := fun x ↦
      let hx : ∃ (n : ℕ) (t : Fin (n + 1) ↪ ι) (Y : C(∀ i : Fin (n + 1), M (t i), ℂ)),
          x.1 = Y.comp (coordProjContinuous t) := x.2
      ∫ᵛ z, hx.choose_spec.choose_spec.choose z
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam hx.choose hx.choose_spec.choose]
    have hℰ₀_eval : ∀ {n : ℕ} (t : Fin (n + 1) ↪ ι) (Y : C(∀ i : Fin (n + 1), M (t i), ℂ))
        (hx : Y.comp (coordProjContinuous t) ∈ A),
        ℰ₀_fun ⟨Y.comp (coordProjContinuous t), hx⟩ =
          ∫ᵛ z, Y z ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam n t] := by
      intro n t Y hx
      dsimp only [ℰ₀_fun]
      exact integral_eq_of_comp_coordProj_eq hcons hx.choose_spec.choose_spec.choose_spec.symm
    let ℰ₀ : A →ₗ[ℂ] ℂ :=
      { toFun := ℰ₀_fun
        map_add' := fun x₁ x₂ ↦ by
          rcases x₁ with ⟨X₁, ⟨n₁, t₁, Y₁, rfl⟩⟩
          rcases x₂ with ⟨X₂, ⟨n₂, t₂, Y₂, rfl⟩⟩
          obtain ⟨m, s, e₁, e₂, rfl, rfl⟩ := exists_common_embedding t₁ t₂
          have hsum_eq :
              Y₁.comp (coordProjContinuous (e₁.trans s)) +
                Y₂.comp (coordProjContinuous (e₂.trans s)) =
              (finCoordLift s e₁ Y₁ + finCoordLift s e₂ Y₂).comp (coordProjContinuous s) := by
            ext f
            rfl
          have hmem_sum :
              (finCoordLift s e₁ Y₁ + finCoordLift s e₂ Y₂).comp (coordProjContinuous s) ∈ A :=
            ⟨m, s, finCoordLift s e₁ Y₁ + finCoordLift s e₂ Y₂, rfl⟩
          have hsub_add :
              (⟨Y₁.comp (coordProjContinuous (e₁.trans s)), ⟨n₁, e₁.trans s, Y₁, rfl⟩⟩ : A) +
              (⟨Y₂.comp (coordProjContinuous (e₂.trans s)), ⟨n₂, e₂.trans s, Y₂, rfl⟩⟩ : A) =
              ⟨(finCoordLift s e₁ Y₁ + finCoordLift s e₂ Y₂).comp (coordProjContinuous s),
                hmem_sum⟩ :=
            Subtype.ext hsum_eq
          rw [hsub_add, hℰ₀_eval s (finCoordLift s e₁ Y₁ + finCoordLift s e₂ Y₂) hmem_sum,
            hℰ₀_eval (e₁.trans s) Y₁ ⟨n₁, e₁.trans s, Y₁, rfl⟩,
            hℰ₀_eval (e₂.trans s) Y₂ ⟨n₂, e₂.trans s, Y₂, rfl⟩]
          have : BorelSpace (∀ j : Fin (m + 1), M (s j)) := borelSpace_finPi s
          have : IsFiniteMeasure (ν_fam m s).variation := VectorMeasure.isFiniteMeasure_variation _
          have hint₁ : (ν_fam m s).Integrable (fun y ↦ finCoordLift s e₁ Y₁ y) :=
            (finCoordLift s e₁ Y₁).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint₂ : (ν_fam m s).Integrable (fun y ↦ finCoordLift s e₂ Y₂ y) :=
            (finCoordLift s e₂ Y₂).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hadd := VectorMeasure.integral_fun_add (B := ContinuousLinearMap.mul ℝ ℂ) hint₁ hint₂
          change ∫ᵛ y, finCoordLift s e₁ Y₁ y + finCoordLift s e₂ Y₂ y
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam m s] = _
          rw [hadd]
          exact congrArg₂ (· + ·)
            (integral_comp_embedding_continuous hcons s e₁ Y₁)
            (integral_comp_embedding_continuous hcons s e₂ Y₂)
        map_smul' := fun c x ↦ by
          rcases x with ⟨X, ⟨n, t, Y, rfl⟩⟩
          have hsmul_eq :
              c • Y.comp (coordProjContinuous t) = (c • Y).comp (coordProjContinuous t) := by
            ext f
            rfl
          have hmem_smul : (c • Y).comp (coordProjContinuous t) ∈ A := ⟨n, t, c • Y, rfl⟩
          have hsub_smul :
              c • (⟨Y.comp (coordProjContinuous t), ⟨n, t, Y, rfl⟩⟩ : A) =
                ⟨(c • Y).comp (coordProjContinuous t), hmem_smul⟩ :=
            Subtype.ext hsmul_eq
          rw [hsub_smul, hℰ₀_eval t (c • Y) hmem_smul,
            hℰ₀_eval t Y ⟨n, t, Y, rfl⟩, RingHom.id_apply, smul_eq_mul]
          simpa [ContinuousMap.smul_apply, smul_eq_mul] using
            VectorMeasure.integral_const_mul (ν_fam n t) c (fun z ↦ Y z) }
    have hℰ₀_bound : ∀ x : A, ‖ℰ₀ x‖ ≤ C * ‖A.subtype x‖ := by
      rintro ⟨X, ⟨n, t, Y, rfl⟩⟩
      change ‖ℰ₀_fun ⟨Y.comp (coordProjContinuous t), ⟨n, t, Y, rfl⟩⟩‖ ≤
        C * ‖Y.comp (coordProjContinuous t)‖
      rw [hℰ₀_eval t Y ⟨n, t, Y, rfl⟩, norm_comp_coordProjContinuous t Y]
      have : BorelSpace (∀ i : Fin (n + 1), M (t i)) := borelSpace_finPi t
      have : IsFiniteMeasure (ν_fam n t).variation := VectorMeasure.isFiniteMeasure_variation _
      calc
        ‖∫ᵛ z, Y z ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam n t]‖
            ≤ ∫ z, ‖Y z‖ ∂(ν_fam n t).variation :=
              norm_complexMeasure_integral_le (ν_fam n t) (fun z ↦ Y z)
        _ ≤ ∫ _ : ∀ i : Fin (n + 1), M (t i), ‖Y‖ ∂(ν_fam n t).variation := by
              refine integral_mono
                (Y.continuous.norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const ‖Y‖)
                (fun z ↦ ContinuousMap.norm_coe_le_norm Y z)
        _ = ‖Y‖ * (ν_fam n t).variation.real Set.univ := by
              rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ‖Y‖ * C := mul_le_mul_of_nonneg_left (hC n t) (norm_nonneg Y)
        _ = C * ‖Y‖ := mul_comm _ _
    have hdense : DenseRange A.subtype := by
      rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype]
      exact dense_finCoordSubalgebra (M := M)
    let ℰ : StrongDual ℂ C(∀ s : ι, M s, ℂ) := ℰ₀.extendOfNorm A.subtype
    have hℰ_eval : ∀ {n : ℕ} (t : Fin (n + 1) ↪ ι) (Y : C(∀ i : Fin (n + 1), M (t i), ℂ)),
        ℰ (Y.comp (coordProjContinuous t)) =
          ∫ᵛ z, Y z ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam n t] := by
      intro n t Y
      let x : A := ⟨Y.comp (coordProjContinuous t), ⟨n, t, Y, rfl⟩⟩
      change ℰ (A.subtype x) = _
      rw [LinearMap.extendOfNorm_eq hdense ⟨C, hℰ₀_bound⟩ x]
      exact hℰ₀_eval t Y ⟨n, t, Y, rfl⟩
    have hℰ_norm : ‖ℰ‖ ≤ C :=
      LinearMap.opNorm_extendOfNorm_le hdense hC_nonneg hℰ₀_bound
    obtain ⟨ν, ⟨hreg, hrepr, hpos_iff, hnorm_eq⟩, _⟩ := borel_riesz_markov_complex ℰ
    refine ⟨ν, hreg, ?_, ?_, ?_⟩
    · intro n t
      have : BorelSpace (∀ i : Fin (n + 1), M (t i)) := borelSpace_finPi t
      let μ₂ : ComplexMeasure (∀ i : Fin (n + 1), M (t i)) := ν.map (coordProj t)
      have : (ν_fam n t).variation.Regular := regular_variation_finPi t (ν_fam n t)
      have : μ₂.variation.Regular := regular_variation_finPi t μ₂
      have heq_meas : ν_fam n t = μ₂ := by
        refine eq_of_integral_continuous_real_eq fun g ↦ ?_
        let Y : C(∀ i : Fin (n + 1), M (t i), ℂ) :=
          ⟨fun y ↦ (g y : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
        have h1 : ∫ᵛ y, (g y : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν_fam n t] =
            ℰ (Y.comp (coordProjContinuous t)) := (hℰ_eval t Y).symm
        have h2 := hrepr (Y.comp (coordProjContinuous t))
        have h3 := borel_integral_map_continuous ν (continuous_coordProj t) Y
        exact h1.trans (h2.trans h3.symm)
      intro A hA
      rw [heq_meas]
      exact borel_map_apply_continuous ν (continuous_coordProj t) hA
    · rw [← hnorm_eq]
      exact hℰ_norm
    · intro hpos
      refine hpos_iff.mp (isPositiveFunctional_iff.mpr fun f hf ↦ ?_)
      let h_fun : C(∀ s : ι, M s, ℂ) :=
        ⟨fun x ↦ ((Real.sqrt (f x).re : ℝ) : ℂ),
          Complex.continuous_ofReal.comp
            (Real.continuous_sqrt.comp (Complex.continuous_re.comp f.continuous))⟩
      have hh_sq : h_fun * star h_fun = f := by
        ext x
        have hx := Complex.nonneg_iff.mp (hf x)
        change ((Real.sqrt (f x).re : ℝ) : ℂ) * star ((Real.sqrt (f x).re : ℝ) : ℂ) = f x
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hx.1]
        exact Complex.ext rfl (by simp [hx.2.symm])
      obtain ⟨p, hp_mem, hp_tend⟩ :=
        mem_closure_iff_seq_limit.mp (dense_finCoordSubalgebra (M := M) h_fun)
      have hp_sq_tend : Filter.Tendsto (fun k ↦ p k * star (p k)) Filter.atTop (nhds f) := by
        rw [← hh_sq]
        exact hp_tend.mul hp_tend.star
      have hℰ_tend :
          Filter.Tendsto (fun k ↦ ℰ (p k * star (p k))) Filter.atTop (nhds (ℰ f)) :=
        (ℰ.continuous.tendsto f).comp hp_sq_tend
      refine isClosed_nonneg_complex.mem_of_tendsto hℰ_tend (Filter.Eventually.of_forall fun k ↦ ?_)
      obtain ⟨n, t, Y, hpk⟩ := hp_mem k
      have hsq : p k * star (p k) = (Y * star Y).comp (coordProjContinuous t) := by
        ext x
        rw [hpk]
        rfl
      rw [hsq, hℰ_eval t (Y * star Y),
        complexMeasure_integral_eq_variation_of_isPositive (hpos n t)]
      have hreal : (fun z ↦ (Y * star Y) z) = fun z ↦ ((‖Y z‖ ^ 2 : ℝ) : ℂ) := by
        funext z
        change Y z * star (Y z) = ((‖Y z‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hreal, integral_complex_ofReal]
      exact Complex.zero_le_real.mpr (integral_nonneg fun z ↦ sq_nonneg _)
  · have hEmpty : IsEmpty (∀ s : ι, M s) := not_nonempty_iff.mp hne
    refine ⟨(0 : @ComplexMeasure (∀ s : ι, M s) (borel (∀ s : ι, M s))), ?_, ?_, ?_, ?_⟩
    · rw [borel_variation_zero]
      exact @Measure.Regular.zero (∀ s : ι, M s) (borel (∀ s : ι, M s)) _
    · intro n t A _
      rw [consistent_eq_zero_of_isEmpty hEmpty hcons n t, zero_apply, zero_apply]
    · rw [borel_variation_zero]
      simpa using hC_nonneg
    · intro _
      exact borel_isPositive_zero

/-- Regular Borel Kolmogorov extension theorem for complex measures: every consistent family of
complex Borel measures on finite subproducts of a nonempty family of compact metric spaces with
uniformly bounded total variation extends uniquely to a regular complex Borel measure on the
product space. -/
theorem kolmogorov_extension_complex_borel [Nonempty ι]
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    (ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i)))
    (hcons : IsConsistentComplexFamily ν_fam)
    (hbdd : HasUniformlyBoundedVariation ν_fam) :
    ∃! ν : @ComplexMeasure (∀ s : ι, M s) (borel (∀ s : ι, M s)),
      @Measure.Regular (∀ s : ι, M s) (borel (∀ s : ι, M s)) _ ν.variation ∧
      ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i))),
        MeasurableSet A → ν_fam n t A = ν (coordProj t ⁻¹' A) := by
  obtain ⟨C, hC⟩ := hasUniformlyBoundedVariation_iff.mp hbdd
  obtain ⟨ν, hreg, hcyl, _, _⟩ := exists_kolmogorov_extension_borel_full ν_fam hcons hC
  refine ⟨ν, ⟨hreg, hcyl⟩, ?_⟩
  rintro ν' ⟨hreg', hcyl'⟩
  obtain ⟨ℰ, ⟨hrepr, _, _⟩, _⟩ := borel_continuous_integral ν hreg
  obtain ⟨ℰ', ⟨hrepr', _, _⟩, _⟩ := borel_continuous_integral ν' hreg'
  have hℰ_eq_on : Set.EqOn ℰ' ℰ (finCoordSubalgebra (M := M) : Set C(∀ s : ι, M s, ℂ)) := by
    rintro X ⟨n, t, Y, rfl⟩
    have : BorelSpace (∀ i : Fin (n + 1), M (t i)) := borelSpace_finPi t
    have hmap : ν.map (coordProj t) = ν_fam n t := by
      ext A hA
      rw [borel_map_apply_continuous ν (continuous_coordProj t) hA]
      exact (hcyl n t A hA).symm
    have hmap' : ν'.map (coordProj t) = ν_fam n t := by
      ext A hA
      rw [borel_map_apply_continuous ν' (continuous_coordProj t) hA]
      exact (hcyl' n t A hA).symm
    have h1 := borel_integral_map_continuous ν (continuous_coordProj t) Y
    have h1' := borel_integral_map_continuous ν' (continuous_coordProj t) Y
    rw [hmap] at h1
    rw [hmap'] at h1'
    rw [hrepr' (Y.comp (coordProjContinuous t)), hrepr (Y.comp (coordProjContinuous t))]
    exact h1'.symm.trans h1
  have hℰ_eq : ℰ' = ℰ :=
    DFunLike.coe_injective
      (Continuous.ext_on (dense_finCoordSubalgebra (M := M)) ℰ'.continuous ℰ.continuous hℰ_eq_on)
  refine borel_ext_of_integral_continuous hreg' hreg fun f ↦ ?_
  rw [← hrepr' f, ← hrepr f, hℰ_eq]

/-- Product-`σ`-algebra Kolmogorov extension theorem for complex measures: every consistent family
of complex Borel measures on finite subproducts of a nonempty family of compact metric spaces with
uniformly bounded total variation extends uniquely to a complex measure on the product space
endowed with `MeasurableSpace.pi`. -/
theorem kolmogorov_extension_complex [Nonempty ι]
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    (ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i)))
    (hcons : IsConsistentComplexFamily ν_fam)
    (hbdd : HasUniformlyBoundedVariation ν_fam) :
    ∃! ν : ComplexMeasure (∀ s : ι, M s),
      ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i))),
        MeasurableSet A → ν_fam n t A = ν (coordProj t ⁻¹' A) := by
  obtain ⟨ν_borel, ⟨_, hcyl_borel⟩, _⟩ := kolmogorov_extension_complex_borel ν_fam hcons hbdd
  let ν : ComplexMeasure (∀ s : ι, M s) := trimComplexMeasure pi_le_borel ν_borel
  have hcyl : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i))),
      MeasurableSet A → ν_fam n t A = ν (coordProj t ⁻¹' A) := by
    intro n t A hA
    rw [trimComplexMeasure_apply pi_le_borel ν_borel (measurable_coordProj t hA)]
    exact hcyl_borel n t A hA
  refine ⟨ν, hcyl, fun ν' hcyl' ↦ ?_⟩
  exact complexMeasure_pi_eq_of_cylinder_eq fun n t A hA ↦ by
    rw [← hcyl' n t A hA, hcyl n t A hA]

/-- Positivity preservation for the Kolmogorov extension of complex measures: if every
finite-dimensional complex measure in a consistent uniformly bounded family is positive, then the
unique extending complex measure on the product `σ`-algebra is also positive. -/
theorem kolmogorov_extension_complex_positive [Nonempty ι]
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    {ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν_fam)
    (hbdd : HasUniformlyBoundedVariation ν_fam)
    (hpos : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), IsPositiveComplexMeasure (ν_fam n t))
    {ν : ComplexMeasure (∀ s : ι, M s)}
    (hν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i))),
      MeasurableSet A → ν_fam n t A = ν (coordProj t ⁻¹' A)) :
    IsPositiveComplexMeasure ν := by
  obtain ⟨C, hC⟩ := hasUniformlyBoundedVariation_iff.mp hbdd
  obtain ⟨ν_borel, _, hcyl_borel, _, hpos_borel⟩ :=
    exists_kolmogorov_extension_borel_full ν_fam hcons hC
  let ν' : ComplexMeasure (∀ s : ι, M s) := trimComplexMeasure pi_le_borel ν_borel
  have hEq : ν = ν' := complexMeasure_pi_eq_of_cylinder_eq fun n t A hA ↦ by
    rw [← hν n t A hA, trimComplexMeasure_apply pi_le_borel ν_borel (measurable_coordProj t hA),
      hcyl_borel n t A hA]
  rw [hEq]
  exact isPositiveComplexMeasure_trimComplexMeasure pi_le_borel (hpos_borel hpos)

/-- Total variation bound for the Kolmogorov extension of complex measures: if every
finite-dimensional complex measure in a consistent family has total variation at most `C`, then
the unique extending complex measure on the product `σ`-algebra also has total variation at most
`C`. -/
theorem kolmogorov_extension_complex_variation_le [Nonempty ι]
    [∀ s, MetricSpace (M s)] [∀ s, CompactSpace (M s)]
    [∀ s, MeasurableSpace (M s)] [∀ s, BorelSpace (M s)]
    {ν_fam : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), ComplexMeasure (∀ i : Fin (n + 1), M (t i))}
    (hcons : IsConsistentComplexFamily ν_fam)
    {C : ℝ} (hC : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι), (ν_fam n t).variation.real Set.univ ≤ C)
    {ν : ComplexMeasure (∀ s : ι, M s)}
    (hν : ∀ (n : ℕ) (t : Fin (n + 1) ↪ ι) (A : Set (∀ i : Fin (n + 1), M (t i))),
      MeasurableSet A → ν_fam n t A = ν (coordProj t ⁻¹' A)) :
    ν.variation.real Set.univ ≤ C := by
  obtain ⟨ν_borel, _, hcyl_borel, hvar_borel, _⟩ :=
    exists_kolmogorov_extension_borel_full ν_fam hcons hC
  let ν' : ComplexMeasure (∀ s : ι, M s) := trimComplexMeasure pi_le_borel ν_borel
  have hEq : ν = ν' := complexMeasure_pi_eq_of_cylinder_eq fun n t A hA ↦ by
    rw [← hν n t A hA, trimComplexMeasure_apply pi_le_borel ν_borel (measurable_coordProj t hA),
      hcyl_borel n t A hA]
  rw [hEq]
  exact (trimComplexMeasure_variation_real_univ_le pi_le_borel ν_borel).trans hvar_borel

end KolmogorovExtension

end Papers.arxiv_2402_01218
