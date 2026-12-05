module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler J. Evans, Alice Fialowski, Yong Yang,
   "On the cohomology of restricted Heisenberg Lie algebras", arXiv:2402.14249,
   https://arxiv.org/abs/2402.14249, DOI: https://doi.org/10.1016/j.laa.2024.06.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SchurMultiplier.HeisenbergCohomology
public import PaperLib.RepresentationTheory.Lie.RestrictedCohomology
public import Papers.arxiv_2402_14249.Defs

/-!
# Ordinary Cohomology Transport to `RestrictedHeisenberg` (`arXiv:2402.14249`)

Transport of ordinary first and second scalar cohomology between `RestrictedHeisenberg p F m lam`
and `Heisenberg F m`, together with the resulting low-degree dimension formulas used in Section 4 of
Evans--Fialowski--Yang (`arXiv:2402.14249`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_14249.trivialModEquiv`,
  `Papers.arxiv_2402_14249.scalarFirstCohomologyEquivHeisenberg`,
  `Papers.arxiv_2402_14249.toDual_scalarFirstCohomologyEquivHeisenberg`,
  `Papers.arxiv_2402_14249.scalarSecondCohomologyEquivHeisenberg`,
  `Papers.arxiv_2402_14249.scalarSecondCohomologyEquivHeisenberg_mk`,
  `Papers.arxiv_2402_14249.finrank_scalarFirstCohomology_heisenberg`,
  `Papers.arxiv_2402_14249.finrank_scalarSecondCohomology_heisenberg`,
  `Papers.arxiv_2402_14249.finrank_scalarSecondCohomology_heisenberg_one`:
  transport of ordinary cohomology to `RestrictedHeisenberg p F m lam` and low-degree dimensions.
-/

public section

namespace Papers.arxiv_2402_14249

open LieAlgebra.RestrictedCohomology LieAlgebra.SymplecticHeisenbergLie

/-! ### Transport of Ordinary Cohomology to `RestrictedHeisenberg` -/

section Transport

/-- Canonical linear equivalence identifying trivial coefficient modules for
`RestrictedHeisenberg p F m lam` and `Heisenberg F m`. -/
def trivialModEquiv (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) :
    TrivialLieModule F (RestrictedHeisenberg p F m lam) F ≃ₗ[F]
      TrivialLieModule F (Heisenberg F m) F :=
  (TrivialLieModule.equiv F (RestrictedHeisenberg p F m lam) F).trans
    (TrivialLieModule.equiv F (Heisenberg F m) F).symm

@[simp]
theorem trivialModEquiv_apply {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)}
    (x : TrivialLieModule F (RestrictedHeisenberg p F m lam) F) :
    TrivialLieModule.equiv F (Heisenberg F m) F (trivialModEquiv p F m lam x) =
      TrivialLieModule.equiv F (RestrictedHeisenberg p F m lam) F x := by
  simp [trivialModEquiv]

/-- Transport of ordinary first scalar cohomology along `toHeisenbergEquiv`. -/
def scalarFirstCohomologyEquivHeisenberg (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) :
    ScalarFirstCohomology F (RestrictedHeisenberg p F m lam) ≃ₗ[F]
      ScalarFirstCohomology F (Heisenberg F m) where
  toFun ψ :=
    ⟨(toDual F (Heisenberg F m)).symm
        ((toDual F (RestrictedHeisenberg p F m lam) ψ.1).comp
          (toHeisenbergEquiv p F m lam).symm.toLinearMap),
      (mem_scalarFirstCohomology_iff F (Heisenberg F m) _).mpr fun x y ↦ by
        rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
        have h := (mem_scalarFirstCohomology_iff F (RestrictedHeisenberg p F m lam) ψ.1).mp
          ψ.2 (ofHeisenberg x) (ofHeisenberg y)
        simpa using h⟩
  invFun φ :=
    ⟨(toDual F (RestrictedHeisenberg p F m lam)).symm
        ((toDual F (Heisenberg F m) φ.1).comp (toHeisenbergEquiv p F m lam).toLinearMap),
      (mem_scalarFirstCohomology_iff F (RestrictedHeisenberg p F m lam) _).mpr fun x y ↦ by
        rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
        have h := (mem_scalarFirstCohomology_iff F (Heisenberg F m) φ.1).mp
          φ.2 x.toHeisenberg y.toHeisenberg
        simpa using h⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext
    apply (toDual F (Heisenberg F m)).injective
    ext x
    simp
  map_smul' a ψ := by
    apply Subtype.ext
    apply (toDual F (Heisenberg F m)).injective
    ext x
    simp
  left_inv ψ := by
    apply Subtype.ext
    apply (toDual F (RestrictedHeisenberg p F m lam)).injective
    ext x
    simp
  right_inv φ := by
    apply Subtype.ext
    apply (toDual F (Heisenberg F m)).injective
    ext x
    simp

theorem toDual_scalarFirstCohomologyEquivHeisenberg {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)}
    (ψ : ScalarFirstCohomology F (RestrictedHeisenberg p F m lam)) (x : Heisenberg F m) :
    toDual F (Heisenberg F m) (scalarFirstCohomologyEquivHeisenberg p F m lam ψ).1 x =
      toDual F (RestrictedHeisenberg p F m lam) ψ.1 (ofHeisenberg x) := by
  change toDual F (Heisenberg F m) ((toDual F (Heisenberg F m)).symm _) x = _
  rw [LinearEquiv.apply_symm_apply]
  simp

/-- Transport of ordinary second scalar cohomology along `toHeisenbergEquiv`. -/
def scalarSecondCohomologyEquivHeisenberg (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) :
    ScalarSecondCohomology F (RestrictedHeisenberg p F m lam) ≃ₗ[F]
      ScalarSecondCohomology F (Heisenberg F m) :=
  LieModule.Cohomology.secondCohomologyEquiv
    (trivialModEquiv p F m lam) (toHeisenbergEquiv p F m lam).symm

/-- Explicit action of `scalarSecondCohomologyEquivHeisenberg` on cocycle classes. -/
@[simp]
theorem scalarSecondCohomologyEquivHeisenberg_mk {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)}
    (c : ScalarTwoCocycle F (RestrictedHeisenberg p F m lam)) :
    scalarSecondCohomologyEquivHeisenberg p F m lam
        (LieModule.Cohomology.secondCohomologyMk F (RestrictedHeisenberg p F m lam)
          (TrivialLieModule F (RestrictedHeisenberg p F m lam) F) c) =
      LieModule.Cohomology.secondCohomologyMk F (Heisenberg F m)
        (TrivialLieModule F (Heisenberg F m) F)
        (LieModule.Cohomology.twoCocycleMap (trivialModEquiv p F m lam).toLinearMap
          (toHeisenbergEquiv p F m lam).symm.toLieHom c) :=
  LieModule.Cohomology.secondCohomologyEquiv_mk
    (trivialModEquiv p F m lam) (toHeisenbergEquiv p F m lam).symm c

/-- Over any field `F` and `1 ≤ m`, `dim H^1(h_m^λ) = 2 * m`. -/
theorem finrank_scalarFirstCohomology_heisenberg (p : ℕ) (F : Type*) [Field F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    Module.finrank F (ScalarFirstCohomology F (RestrictedHeisenberg p F m lam)) = 2 * m := by
  rw [(scalarFirstCohomologyEquivHeisenberg p F m lam).finrank_eq,
    (scalarFirstCohomologyEquivTauCeti F (Heisenberg F m)).finrank_eq,
    finrank_firstCohomology (F := F) m hm]

/-- Over any field `F` and `2 ≤ m`, `dim H^2(h_m^λ) = 2 * m ^ 2 - m - 1`. -/
theorem finrank_scalarSecondCohomology_heisenberg (p : ℕ) (F : Type*) [Field F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    Module.finrank F (ScalarSecondCohomology F (RestrictedHeisenberg p F m lam)) =
      2 * m ^ 2 - m - 1 := by
  rw [(scalarSecondCohomologyEquivHeisenberg p F m lam).finrank_eq,
    finrank_secondCohomology (F := F) m hm]

/-- Over any field `F`, `dim H^2(h_1^λ) = 2`. -/
theorem finrank_scalarSecondCohomology_heisenberg_one (p : ℕ) (F : Type*) [Field F]
    (lam : Module.Dual F (Heisenberg F 1)) :
    Module.finrank F (ScalarSecondCohomology F (RestrictedHeisenberg p F 1 lam)) = 2 := by
  rw [(scalarSecondCohomologyEquivHeisenberg p F 1 lam).finrank_eq,
    finrank_secondCohomology_one (F := F)]

end Transport

end Papers.arxiv_2402_14249
