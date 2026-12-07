module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Chen, Chuangchuang Kang, Jiafeng Lü,
   "Universal enveloping algebras of weighted differential Poisson algebras", arXiv:2411.03046
   (v1), https://arxiv.org/abs/2411.03046. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03046.AlgebraCohomology
public import Papers.arxiv_2411_03046.ModuleDefs

import Papers.arxiv_2411_03046.ModulesBasic

/-!
# Cohomology Modules of Weighted Differential Poisson Modules

This module formalizes the cohomology module construction (Proposition 2.20, Section 2.2 of
`arXiv:2411.03046v1`) for left `λ`-differential Poisson (`λ`-DP) and modified `λ`-differential
Poisson (`λ`-mDP) modules over `(A, B, dA)`, together with functoriality, isomorphism invariance,
counterexamples for the omitted complex hypotheses, and the shifted `λ`-mDP module cohomology
construction, proved under standard Lean axioms:

- Differential kernel submodule `kerDiffModSubmodule` and image submodule `imDiffModSubmodule`
  over `kerDiffSubalgebra lam dA hdA` under `dM ∘ₗ dM = 0`.
- Cohomology module `cohomologyModule` equipped with its module action over `cohomologyAlgebra`,
  induced Poisson module connection `cohomologyConn`, and zero differential `cohomologyModDiff`
  (agreeing with `dM m + im dM` on `m ∈ ker dM`), proving `IsLeftLambdaDPMod.cohomology`.
- Functoriality (`cohomologyModHom`) and isomorphism invariance (`cohomologyModEquiv`,
  `IsLambdaDPModIso.cohomology`).
- Shifted cohomology module `modCohomologyModule` for left `λ`-mDP modules under
  `(dA + lam • id)^2 = 0` and `(dM + lam • id)^2 = 0`, carrying an `IsLeftModLambdaDPMod` structure
  over `(modCohomologyAlgebra, modCohomologyBracket, modCohomologyDiff)` with differential
  `modCohomologyModDiff = -(lam • id)` (`= dM m + im(dM + lam • id)` on cocycles).
- Counterexamples showing that (i) even when `dA^2 = 0` holds, `IsLeftLambdaDPMod (0 : K)` does not
  imply `dM^2 = 0` or `im dM ≤ ker dM`, and (ii) for `lam ≠ 0`, `IsLeftModLambdaDiffMod lam 0 0`
  cannot hold on any nontrivial module over a unital algebra; paired with a non-vacuity witness on
  the regular module of `MvPolynomial (Fin 1 ⊕ Fin 1) K ⊗[K] TrivSqZeroExt K (K × K)`.

## Main declarations

- `kerDiffModSubmodule`, `imDiffModSubmodule`, `cohomologyModule`, `cohomologyModMk`,
  `cohomologyModLiftQ`, `cohomologyAlgebraAction`, `cohomologyConn`, `cohomologyModDiff`,
  `IsLeftLambdaDPMod.cohomology`
- `cohomologyModHom`, `IsLambdaDPModHom.cohomology`, `cohomologyModEquiv`,
  `IsLambdaDPModIso.cohomology`
- `modCohomologyModule`, `modCohomologyModMk`, `modCohomologyConn`, `modCohomologyModDiff`,
  `IsLeftModLambdaDPMod.modCohomology`, `modCohomologyModHom`, `IsLambdaDPModHom.modCohomology`,
  `IsLambdaDPModIso.modCohomology`
- `exists_isLeftLambdaDPMod_zero_comp_ne_zero`, `not_cohoMod_modLambdaDP_naive`,
  `nonvacuity_modCohomologyMod_darbouxTensorSquareZero`

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Section 2.2 (`main.tex:1266-1278`): Proposition 2.20 (cohomology `λ`-DP and `λ`-mDP modules
  over `H(A)` and isomorphism invariance).

## Formalization Notes

See `README.md#formalization-notes`. Proposition 2.20 omits the complex
hypotheses `dA^2 = 0` and `dM^2 = 0` and writes formulas for all `a ∈ A`, `m ∈ M` rather than
`a ∈ ker dA`, `m ∈ ker dM`; moreover, in the modified case `lam ≠ 0`, `dA^2 = 0` fails on every
nontrivial unital algebra and zero differentials on nontrivial `(H(A), H(M))` violate the module
Leibniz axiom, requiring the shifted complexes `dA + λ • id` and `dM + λ • id`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Differential kernel/image submodules and `λ`-DP module cohomology -/

section CohomologyModuleDef

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]

/-- The kernel `{m : M | dM m = 0}` of a left `λ`-differential module operator `dM`, as a
submodule over `kerDiffSubalgebra lam dA hdA`. -/
def kerDiffModSubmodule (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM) :
    Submodule (kerDiffSubalgebra lam dA hdA) M where
  carrier := {m : M | dM m = 0}
  zero_mem' := map_zero dM
  add_mem' {m₁ m₂} hm₁ hm₂ := by
    have h₁ : dM m₁ = 0 := hm₁
    have h₂ : dM m₂ = 0 := hm₂
    change dM (m₁ + m₂) = 0
    rw [map_add, h₁, h₂, add_zero]
  smul_mem' a {m} hm := by
    have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
    have hm' : dM m = 0 := hm
    change dM (a.1 • m) = 0
    rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a.1 m, ha, hm']
    simp

/-- Membership in `kerDiffModSubmodule`. -/
@[simp, grind =]
theorem mem_kerDiffModSubmodule_iff (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM) (m : M) :
    m ∈ kerDiffModSubmodule lam dA dM hdA hModDiff ↔ dM m = 0 := Iff.rfl

/-- Under `dM ∘ₗ dM = 0`, the image `{m ∈ ker dM | ∃ u : M, dM u = m}` of `dM` is a submodule of
`kerDiffModSubmodule` over `kerDiffSubalgebra lam dA hdA`. -/
def imDiffModSubmodule (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (_hdM2 : dM ∘ₗ dM = 0) :
    Submodule (kerDiffSubalgebra lam dA hdA) (kerDiffModSubmodule lam dA dM hdA hModDiff) where
  carrier := {m : kerDiffModSubmodule lam dA dM hdA hModDiff | ∃ u : M, dM u = m.1}
  zero_mem' := ⟨0, map_zero dM⟩
  add_mem' := by
    rintro m₁ m₂ ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    rw [map_add, hu, hv]
    rfl
  smul_mem' a {m} hm := by
    obtain ⟨u, hu⟩ := hm
    refine ⟨a.1 • u, ?_⟩
    have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
    change dM (a.1 • u) = a.1 • m.1
    rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a.1 u, ha, zero_smul, zero_add,
      zero_smul, smul_zero, add_zero, hu]

/-- Membership in `imDiffModSubmodule`. -/
@[simp, grind =]
theorem mem_imDiffModSubmodule_iff (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (m : kerDiffModSubmodule lam dA dM hdA hModDiff) :
    m ∈ imDiffModSubmodule lam dA dM hdA hModDiff hdM2 ↔ ∃ u : M, dM u = m.1 := Iff.rfl

/-- The cohomology module `ker dM ⧸ im dM` of a left `λ`-differential `A`-module `M` satisfying
`dM ∘ₗ dM = 0`. -/
@[expose] def cohomologyModule (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) : Type _ :=
  kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
    imDiffModSubmodule lam dA dM hdA hModDiff hdM2

/-- Additive commutative group structure on `cohomologyModule`. -/
instance instAddCommGroupCohomologyModule (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) :
    AddCommGroup (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  inferInstanceAs <|
    AddCommGroup
      (kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
        imDiffModSubmodule lam dA dM hdA hModDiff hdM2)

/-- Canonical cohomology class `m + im dM` associated to a cocycle `m : M` with `dM m = 0`. -/
def cohomologyModMk (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (m : M) (hm : dM m = 0) :
    cohomologyModule lam dA dM hdA hModDiff hdM2 :=
  Submodule.Quotient.mk ⟨m, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m).mpr hm⟩

/-- Definitional unfolding of `cohomologyModMk`. -/
theorem cohomologyModMk_def (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (m : M) (hm : dM m = 0) :
    cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm =
      Submodule.Quotient.mk ⟨m, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m).mpr hm⟩ := by
  rfl

/-- Surjectivity of `cohomologyModMk` onto `cohomologyModule`. -/
theorem cohomologyModMk_surjective (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (z : cohomologyModule lam dA dM hdA hModDiff hdM2) :
    ∃ (m : M) (hm : dM m = 0), cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm = z := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (imDiffModSubmodule lam dA dM hdA hModDiff hdM2) z
  exact ⟨m, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m).mp hm, rfl⟩

/-- Equality criterion for cohomology classes in `cohomologyModule`. -/
theorem cohomologyModMk_eq_iff (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) {m₁ m₂ : M} (hm₁ : dM m₁ = 0) (hm₂ : dM m₂ = 0) :
    cohomologyModMk lam dA dM hdA hModDiff hdM2 m₁ hm₁ =
        cohomologyModMk lam dA dM hdA hModDiff hdM2 m₂ hm₂ ↔
      ∃ u : M, dM u = m₁ - m₂ := by
  change (Submodule.Quotient.mk
        ⟨m₁, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m₁).mpr hm₁⟩ :
      kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
        imDiffModSubmodule lam dA dM hdA hModDiff hdM2) =
    Submodule.Quotient.mk
        ⟨m₂, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m₂).mpr hm₂⟩ ↔ _
  rw [Submodule.Quotient.eq, mem_imDiffModSubmodule_iff]
  rfl

@[simp, grind =]
theorem cohomologyModMk_zero (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) :
    cohomologyModMk lam dA dM hdA hModDiff hdM2 0 (map_zero dM) = 0 := by
  change Submodule.Quotient.mk
    (0 : kerDiffModSubmodule lam dA dM hdA hModDiff) = _
  rfl

@[simp, grind =]
theorem cohomologyModMk_add (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) {m₁ m₂ : M} (hm₁ : dM m₁ = 0) (hm₂ : dM m₂ = 0) :
    cohomologyModMk lam dA dM hdA hModDiff hdM2 m₁ hm₁ +
        cohomologyModMk lam dA dM hdA hModDiff hdM2 m₂ hm₂ =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (m₁ + m₂)
        (by rw [map_add, hm₁, hm₂, add_zero]) := by
  let Q := kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
    imDiffModSubmodule lam dA dM hdA hModDiff hdM2
  change (Submodule.Quotient.mk _ : Q) + (Submodule.Quotient.mk _ : Q) = _
  rw [← Submodule.Quotient.mk_add]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Submodule.coe_add _ _))

@[simp, grind =]
theorem cohomologyModMk_neg (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) {m : M} (hm : dM m = 0) :
    -cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (-m)
        (by rw [map_neg, hm, neg_zero]) := by
  let Q := kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
    imDiffModSubmodule lam dA dM hdA hModDiff hdM2
  change -(Submodule.Quotient.mk _ : Q) = _
  rw [← Submodule.Quotient.mk_neg]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Submodule.coe_neg _ _))

@[simp, grind =]
theorem cohomologyModMk_sub (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) {m₁ m₂ : M} (hm₁ : dM m₁ = 0) (hm₂ : dM m₂ = 0) :
    cohomologyModMk lam dA dM hdA hModDiff hdM2 m₁ hm₁ -
        cohomologyModMk lam dA dM hdA hModDiff hdM2 m₂ hm₂ =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (m₁ - m₂)
        (by rw [map_sub, hm₁, hm₂, sub_zero]) := by
  let Q := kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
    imDiffModSubmodule lam dA dM hdA hModDiff hdM2
  change (Submodule.Quotient.mk _ : Q) - (Submodule.Quotient.mk _ : Q) = _
  rw [← Submodule.Quotient.mk_sub]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Submodule.coe_sub _ _ _))

variable [IsScalarTower R A M]

/-- `R`-module structure on `cohomologyModule`. -/
instance instModuleRCohomologyModule (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) :
    Module R (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  inferInstanceAs <|
    Module R
      (kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
        imDiffModSubmodule lam dA dM hdA hModDiff hdM2)

@[simp, grind =]
theorem cohomologyModMk_smul_R (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (r : R) {m : M} (hm : dM m = 0) :
    r • cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (r • m)
        (by rw [map_smul, hm, smul_zero]) := by
  change r • (Submodule.Quotient.mk _ :
      kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
        imDiffModSubmodule lam dA dM hdA hModDiff hdM2) = _
  rw [← Submodule.Quotient.mk_smul]
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (Submodule.coe_smul_of_tower r _)

private def cohoModToQuot (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) :
    cohomologyModule lam dA dM hdA hModDiff hdM2 →ₗ[R]
      (kerDiffModSubmodule lam dA dM hdA hModDiff ⧸
        imDiffModSubmodule lam dA dM hdA hModDiff hdM2) where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cohoModToQuot_mk (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (m : M) (hm : dM m = 0) :
    cohoModToQuot lam dA dM hdA hModDiff hdM2
        (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) =
      Submodule.Quotient.mk ⟨m, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m).mpr hm⟩ :=
  rfl

/-- Universal `R`-linear lift out of `cohomologyModule` for an `R`-linear map out of
`kerDiffModSubmodule` vanishing on `imDiffModSubmodule`. -/
def cohomologyModLiftQ {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M}
    {hdA : IsLambdaDiffOp lam dA} {hModDiff : IsLeftLambdaDiffMod lam dA dM}
    {hdM2 : dM ∘ₗ dM = 0} {P' : Type*} [AddCommGroup P'] [Module R P']
    (f : kerDiffModSubmodule lam dA dM hdA hModDiff →ₗ[R] P')
    (hf : (imDiffModSubmodule lam dA dM hdA hModDiff hdM2).restrictScalars R ≤ LinearMap.ker f) :
    cohomologyModule lam dA dM hdA hModDiff hdM2 →ₗ[R] P' :=
  (((imDiffModSubmodule lam dA dM hdA hModDiff hdM2).restrictScalars R).liftQ f hf ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R
      (imDiffModSubmodule lam dA dM hdA hModDiff hdM2)).symm.toLinearMap) ∘ₗ
    cohoModToQuot lam dA dM hdA hModDiff hdM2

@[simp, grind =]
theorem cohomologyModLiftQ_mk {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M}
    {hdA : IsLambdaDiffOp lam dA} {hModDiff : IsLeftLambdaDiffMod lam dA dM}
    {hdM2 : dM ∘ₗ dM = 0} {P' : Type*} [AddCommGroup P'] [Module R P']
    (f : kerDiffModSubmodule lam dA dM hdA hModDiff →ₗ[R] P')
    (hf : (imDiffModSubmodule lam dA dM hdA hModDiff hdM2).restrictScalars R ≤ LinearMap.ker f)
    (m : M) (hm : dM m = 0) :
    cohomologyModLiftQ f hf (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) =
      f ⟨m, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m).mpr hm⟩ := by
  rw [cohomologyModLiftQ, LinearMap.comp_apply, LinearMap.comp_apply, cohoModToQuot_mk,
    LinearEquiv.coe_toLinearMap, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    Submodule.liftQ_apply]

private def kerDiffSubalgebraEndAux (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (a : kerDiffSubalgebra lam dA hdA) :
    Module.End R (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  cohomologyModLiftQ
    { toFun := fun m ↦
        cohomologyModMk lam dA dM hdA hModDiff hdM2 (a.1 • m.1) (by
          have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
          have hm : dM m.1 = 0 := (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m.1).mp m.2
          rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a.1 m.1, ha, hm]
          simp)
      map_add' := fun m₁ m₂ ↦ by
        simp only [Submodule.coe_add, smul_add, cohomologyModMk_add]
      map_smul' := fun r m ↦ by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_comm a.1 r m.1,
          cohomologyModMk_smul_R] }
    (fun m hm ↦ by
      obtain ⟨u, hu⟩ := (mem_imDiffModSubmodule_iff lam dA dM hdA hModDiff hdM2 m).mp hm
      have ham0 : dM (a.1 • m.1) = 0 := by
        have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
        have hm0 : dM m.1 = 0 := (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m.1).mp m.2
        rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a.1 m.1, ha, hm0]
        simp
      rw [LinearMap.mem_ker]
      change cohomologyModMk lam dA dM hdA hModDiff hdM2 (a.1 • m.1) ham0 = 0
      rw [← cohomologyModMk_zero lam dA dM hdA hModDiff hdM2, cohomologyModMk_eq_iff, sub_zero]
      refine ⟨a.1 • u, ?_⟩
      have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
      rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a.1 u, ha, hu]
      simp)

@[simp]
private theorem kerDiffSubalgebraEndAux_mk (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) (a : kerDiffSubalgebra lam dA hdA) {m : M} (hm : dM m = 0) :
    kerDiffSubalgebraEndAux lam dA dM hdA hModDiff hdM2 a
        (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (a.1 • m) (by
        have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
        rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a.1 m, ha, hm]
        simp) :=
  cohomologyModLiftQ_mk _ _ m hm

private def kerDiffSubalgebraEndAlgHom (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) :
    kerDiffSubalgebra lam dA hdA →ₐ[R]
      Module.End R (cohomologyModule lam dA dM hdA hModDiff hdM2) where
  toFun := kerDiffSubalgebraEndAux lam dA dM hdA hModDiff hdM2
  map_one' := LinearMap.ext fun z ↦ by
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    simp only [kerDiffSubalgebraEndAux_mk, OneMemClass.coe_one, one_smul, one_apply_eq_self]
  map_mul' a b := LinearMap.ext fun z ↦ by
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    simp only [mul_apply_eq_comp, kerDiffSubalgebraEndAux_mk, Subalgebra.coe_mul, mul_smul]
  map_zero' := LinearMap.ext fun z ↦ by
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    simp only [kerDiffSubalgebraEndAux_mk, ZeroMemClass.coe_zero, zero_smul, cohomologyModMk_zero,
      LinearMap.zero_apply]
  map_add' a b := LinearMap.ext fun z ↦ by
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    simp only [kerDiffSubalgebraEndAux_mk, Subalgebra.coe_add, add_smul, cohomologyModMk_add,
      LinearMap.add_apply]
  commutes' r := LinearMap.ext fun z ↦ by
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    rw [Module.algebraMap_end_apply]
    simp only [kerDiffSubalgebraEndAux_mk, Algebra.algebraMap_eq_smul_one, SetLike.val_smul,
      OneMemClass.coe_one, smul_assoc, one_smul, cohomologyModMk_smul_R]

/-- Canonical `R`-algebra action of `cohomologyAlgebra lam dA hdA hdA2` on `cohomologyModule` as
endomorphisms in `Module.End R`, lifted via `cohomologyLiftₐ`. -/
def cohomologyAlgebraAction (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0) :
    cohomologyAlgebra lam dA hdA hdA2 →ₐ[R]
      Module.End R (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  cohomologyLiftₐ (kerDiffSubalgebraEndAlgHom lam dA dM hdA hModDiff hdM2) fun a ha ↦ by
    obtain ⟨u, hu⟩ := (mem_imDiffIdeal_iff lam dA hdA hdA2 a).mp ha
    apply LinearMap.ext
    intro z
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    change kerDiffSubalgebraEndAux lam dA dM hdA hModDiff hdM2 a
        (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) = 0
    rw [kerDiffSubalgebraEndAux_mk, ← cohomologyModMk_zero lam dA dM hdA hModDiff hdM2,
      cohomologyModMk_eq_iff, sub_zero]
    refine ⟨u • m, ?_⟩
    rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff u m, hm, hu]
    simp

/-- Evaluation of `cohomologyAlgebraAction` on cocycle cosets `cohomologyMk ... a ha` acting on
`cohomologyModMk ... m hm`. -/
@[simp, grind =]
theorem cohomologyAlgebraAction_mk_mk (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    {a : A} (ha : dA a = 0) {m : M} (hm : dM m = 0) :
    cohomologyAlgebraAction lam dA dM hdA hdA2 hModDiff hdM2
        (cohomologyMk lam dA hdA hdA2 a ha)
        (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (a • m) (by
        rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a m, ha, hm]
        simp) := by
  rw [cohomologyAlgebraAction, cohomologyLiftₐ_mk]
  exact kerDiffSubalgebraEndAux_mk lam dA dM hdA hModDiff hdM2
    ⟨a, (mem_kerDiffSubalgebra_iff lam dA hdA a).mpr ha⟩ hm

/-- Canonical `cohomologyAlgebra lam dA hdA hdA2`-module structure on `cohomologyModule`. -/
instance instModuleCohomologyAlgebra (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0) :
    Module (cohomologyAlgebra lam dA hdA hdA2)
      (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  Module.compHom (cohomologyModule lam dA dM hdA hModDiff hdM2)
    (cohomologyAlgebraAction lam dA dM hdA hdA2 hModDiff hdM2).toRingHom

/-- Scalar-tower compatibility between `R` and `cohomologyAlgebra lam dA hdA hdA2` on
`cohomologyModule`. -/
instance instIsScalarTowerCohomologyModule (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0) :
    IsScalarTower R (cohomologyAlgebra lam dA hdA hdA2)
      (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  IsScalarTower.of_algebraMap_smul fun r z ↦ by
    change cohomologyAlgebraAction lam dA dM hdA hdA2 hModDiff hdM2
        (algebraMap R (cohomologyAlgebra lam dA hdA hdA2) r) z = r • z
    rw [AlgHom.commutes]
    rfl

/-- Scalar multiplication of cocycle cosets in `cohomologyModule` over `cohomologyAlgebra`. -/
@[simp, grind =]
theorem cohomologyModMk_smul (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    {a : A} (ha : dA a = 0) {m : M} (hm : dM m = 0) :
    cohomologyMk lam dA hdA hdA2 a ha • cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (a • m) (by
        rw [(isLeftLambdaDiffMod_iff lam dA dM).mp hModDiff a m, ha, hm]
        simp) :=
  cohomologyAlgebraAction_mk_mk lam dA dM hdA hdA2 hModDiff hdM2 ha hm

private def cohomologyConnKerAux {lam : R} {dA : A →ₗ[R] A} {conn : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} (hdA : IsLambdaDiffOp lam dA)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m))
    (hdM2 : dM ∘ₗ dM = 0) (a : kerDiffSubalgebra lam dA hdA) :
    Module.End R (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  cohomologyModLiftQ
    { toFun := fun m ↦
        cohomologyModMk lam dA dM hdA hModDiff hdM2 (conn a.1 m.1) (by
          have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
          have hm : dM m.1 = 0 := (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m.1).mp m.2
          rw [hdConn a.1 m.1, ha, hm]
          simp)
      map_add' := fun m₁ m₂ ↦ by
        simp only [Submodule.coe_add, map_add, cohomologyModMk_add]
      map_smul' := fun r m ↦ by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul,
          cohomologyModMk_smul_R] }
    (fun m hm ↦ by
      obtain ⟨u, hu⟩ := (mem_imDiffModSubmodule_iff lam dA dM hdA hModDiff hdM2 m).mp hm
      have hdm0 : dM (conn a.1 m.1) = 0 := by
        have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
        have hm0 : dM m.1 = 0 := (mem_kerDiffModSubmodule_iff lam dA dM hdA hModDiff m.1).mp m.2
        rw [hdConn a.1 m.1, ha, hm0]
        simp
      rw [LinearMap.mem_ker]
      change cohomologyModMk lam dA dM hdA hModDiff hdM2 (conn a.1 m.1) hdm0 = 0
      rw [← cohomologyModMk_zero lam dA dM hdA hModDiff hdM2, cohomologyModMk_eq_iff, sub_zero]
      refine ⟨conn a.1 u, ?_⟩
      have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
      rw [hdConn a.1 u, ha, hu]
      simp)

@[simp]
private theorem cohomologyConnKerAux_mk {lam : R} {dA : A →ₗ[R] A}
    {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m))
    (hdM2 : dM ∘ₗ dM = 0) (a : kerDiffSubalgebra lam dA hdA) {m : M} (hm : dM m = 0) :
    cohomologyConnKerAux hdA hModDiff hdConn hdM2 a
        (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (conn a.1 m) (by
        have ha : dA a.1 = 0 := (mem_kerDiffSubalgebra_iff lam dA hdA a.1).mp a.2
        rw [hdConn a.1 m, ha, hm]
        simp) :=
  cohomologyModLiftQ_mk _ _ m hm

private def cohomologyConnKer {lam : R} {dA : A →ₗ[R] A} {conn : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} (hdA : IsLambdaDiffOp lam dA)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m))
    (hdM2 : dM ∘ₗ dM = 0) :
    kerDiffSubalgebra lam dA hdA →ₗ[R]
      Module.End R (cohomologyModule lam dA dM hdA hModDiff hdM2) where
  toFun := cohomologyConnKerAux hdA hModDiff hdConn hdM2
  map_add' a₁ a₂ := LinearMap.ext fun z ↦ by
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    simp only [LinearMap.add_apply, cohomologyConnKerAux_mk, Subalgebra.coe_add, map_add,
      cohomologyModMk_add]
  map_smul' r a := LinearMap.ext fun z ↦ by
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
    simp only [RingHom.id_apply, LinearMap.smul_apply, cohomologyConnKerAux_mk,
      SetLike.val_smul, map_smul, cohomologyModMk_smul_R]

omit [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] in
private def cohoAlgToQuot (lam : R) (dA : A →ₗ[R] A) (hdA : IsLambdaDiffOp lam dA)
    (hdA2 : dA ∘ₗ dA = 0) :
    cohomologyAlgebra lam dA hdA hdA2 →ₗ[R]
      (kerDiffSubalgebra lam dA hdA ⧸ imDiffIdeal lam dA hdA hdA2) where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] in
private theorem cohoAlgToQuot_mk (lam : R) (dA : A →ₗ[R] A) (hdA : IsLambdaDiffOp lam dA)
    (hdA2 : dA ∘ₗ dA = 0) (a : A) (ha : dA a = 0) :
    cohoAlgToQuot lam dA hdA hdA2 (cohomologyMk lam dA hdA hdA2 a ha) =
      Submodule.Quotient.mk ⟨a, (mem_kerDiffSubalgebra_iff lam dA hdA a).mpr ha⟩ := by
  rw [cohoAlgToQuot, cohomologyMk_def]
  rfl

/-- Induced `R`-linear Poisson module connection on `cohomologyModule` over `cohomologyAlgebra`,
sending `(a + im dA, m + im dM) ↦ conn a m + im dM`. -/
def cohomologyConn (lam : R) (dA : A →ₗ[R] A) (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m))
    (hdM2 : dM ∘ₗ dM = 0) :
    cohomologyAlgebra lam dA hdA hdA2 →ₗ[R]
      Module.End R (cohomologyModule lam dA dM hdA hModDiff hdM2) :=
  (((imDiffIdeal lam dA hdA hdA2).restrictScalars R).liftQ
      (cohomologyConnKer hdA hModDiff hdConn hdM2)
      (fun a ha ↦ by
        obtain ⟨u, hu⟩ := (mem_imDiffIdeal_iff lam dA hdA hdA2 a).mp ha
        rw [LinearMap.mem_ker]
        apply LinearMap.ext
        intro z
        obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModDiff hdM2 z
        change cohomologyConnKerAux hdA hModDiff hdConn hdM2 a
            (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) = 0
        rw [cohomologyConnKerAux_mk, ← cohomologyModMk_zero lam dA dM hdA hModDiff hdM2,
          cohomologyModMk_eq_iff, sub_zero]
        refine ⟨conn u m, ?_⟩
        rw [hdConn u m, hm, hu]
        simp) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (imDiffIdeal lam dA hdA hdA2)).symm.toLinearMap) ∘ₗ
    cohoAlgToQuot lam dA hdA hdA2

/-- Evaluation of `cohomologyConn` on cocycle cosets. -/
@[simp, grind =]
theorem cohomologyConn_mk (lam : R) (dA : A →ₗ[R] A) (conn : A →ₗ[R] Module.End R M)
    (dM : M →ₗ[R] M) (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m))
    (hdM2 : dM ∘ₗ dM = 0) {a : A} (ha : dA a = 0) {m : M} (hm : dM m = 0) :
    cohomologyConn lam dA conn dM hdA hdA2 hModDiff hdConn hdM2
        (cohomologyMk lam dA hdA hdA2 a ha)
        (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (conn a m) (by
        rw [hdConn a m, ha, hm]
        simp) := by
  rw [cohomologyConn, LinearMap.comp_apply, LinearMap.comp_apply, cohoAlgToQuot_mk,
    LinearEquiv.coe_toLinearMap, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    Submodule.liftQ_apply]
  exact cohomologyConnKerAux_mk hdA hModDiff hdConn hdM2
    ⟨a, (mem_kerDiffSubalgebra_iff lam dA hdA a).mpr ha⟩ hm

/-- Induced `R`-linear differential operator on `cohomologyModule` (identically zero on `λ`-DP
cohomology classes). -/
def cohomologyModDiff (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) :
    cohomologyModule lam dA dM hdA hModDiff hdM2 →ₗ[R]
      cohomologyModule lam dA dM hdA hModDiff hdM2 := 0

/-- On cocycle cosets, `cohomologyModDiff` acts by `m + im dM ↦ dM m + im dM (= 0)`. -/
@[simp, grind =]
theorem cohomologyModDiff_mk (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsLambdaDiffOp lam dA) (hModDiff : IsLeftLambdaDiffMod lam dA dM)
    (hdM2 : dM ∘ₗ dM = 0) {m : M} (hm : dM m = 0) :
    cohomologyModDiff lam dA dM hdA hModDiff hdM2
        (cohomologyModMk lam dA dM hdA hModDiff hdM2 m hm) =
      cohomologyModMk lam dA dM hdA hModDiff hdM2 (dM m) (by rw [hm, map_zero]) := by
  rw [cohomologyModDiff, LinearMap.zero_apply]
  symm
  rw [← cohomologyModMk_zero lam dA dM hdA hModDiff hdM2, cohomologyModMk_eq_iff, sub_zero]
  refine ⟨0, ?_⟩
  rw [map_zero, hm]

/-- Cohomology module theorem for `λ`-DP modules: if `(M, conn, dM)` is a left `λ`-DP module over
`(A, B, dA)` with `dA ∘ₗ dA = 0` and `dM ∘ₗ dM = 0`, then `cohomologyModule` is a left `λ`-DP
module over `(cohomologyAlgebra, cohomologyBracket, cohomologyDiff)`, proved under standard Lean
axioms. -/
theorem IsLeftLambdaDPMod.cohomology {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hA : IsLambdaDP lam B dA) (hMod : IsLeftLambdaDPMod lam B dA conn dM)
    (hdA2 : dA ∘ₗ dA = 0) (hdM2 : dM ∘ₗ dM = 0) :
    let hdA := ((isLambdaDP_iff lam B dA).mp hA).2.1
    let hdB := ((isLambdaDP_iff lam B dA).mp hA).2.2
    let hMod' := (isLeftLambdaDPMod_iff lam B dA conn dM).mp hMod
    IsLeftLambdaDPMod lam
      (cohomologyBracket lam B dA hA.isPoissonBracket hdA hdB hdA2)
      (cohomologyDiff lam dA hdA hdA2)
      (cohomologyConn lam dA conn dM hdA hdA2 hMod'.2.1 hMod'.2.2 hdM2)
      (cohomologyModDiff lam dA dM hdA hMod'.2.1 hdM2) := by
  intro hdA hdB hMod'
  rw [isLeftLambdaDPMod_iff]
  refine ⟨?_, ?_, fun z₁ z₂ ↦ ?_⟩
  · rw [LinearMap.isPoissonModule_iff]
    refine ⟨fun z₁ z₂ w ↦ ?_, fun z₁ z₂ w ↦ ?_, fun z₁ z₂ w ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₁
      obtain ⟨b, hb, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₂
      obtain ⟨m, hm, rfl⟩ :=
        cohomologyModMk_surjective lam dA dM hdA hMod'.2.1 hdM2 w
      change cohomologyConn lam dA conn dM hdA hdA2 hMod'.2.1 hMod'.2.2 hdM2
          (cohomologyMk lam dA hdA hdA2 a ha)
          (cohomologyConn lam dA conn dM hdA hdA2 hMod'.2.1 hMod'.2.2 hdM2
            (cohomologyMk lam dA hdA hdA2 b hb)
            (cohomologyModMk lam dA dM hdA hMod'.2.1 hdM2 m hm)) -
        cohomologyConn lam dA conn dM hdA hdA2 hMod'.2.1 hMod'.2.2 hdM2
          (cohomologyMk lam dA hdA hdA2 b hb)
          (cohomologyConn lam dA conn dM hdA hdA2 hMod'.2.1 hMod'.2.2 hdM2
            (cohomologyMk lam dA hdA hdA2 a ha)
            (cohomologyModMk lam dA dM hdA hMod'.2.1 hdM2 m hm)) =
        cohomologyConn lam dA conn dM hdA hdA2 hMod'.2.1 hMod'.2.2 hdM2
          (cohomologyBracket lam B dA hA.isPoissonBracket hdA hdB hdA2
            (cohomologyMk lam dA hdA hdA2 a ha) (cohomologyMk lam dA hdA hdA2 b hb))
          (cohomologyModMk lam dA dM hdA hMod'.2.1 hdM2 m hm)
      simp only [cohomologyConn_mk, cohomologyBracket_mk, cohomologyModMk_sub]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact hMod'.1.commutator_apply a b m
    · obtain ⟨a, ha, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₁
      obtain ⟨b, hb, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₂
      obtain ⟨m, hm, rfl⟩ :=
        cohomologyModMk_surjective lam dA dM hdA hMod'.2.1 hdM2 w
      simp only [cohomologyModMk_smul, cohomologyConn_mk, cohomologyBracket_mk,
        cohomologyModMk_add]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact hMod'.1.leibniz_smul a b m
    · obtain ⟨a, ha, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₁
      obtain ⟨b, hb, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₂
      obtain ⟨m, hm, rfl⟩ :=
        cohomologyModMk_surjective lam dA dM hdA hMod'.2.1 hdM2 w
      simp only [cohomologyMk_mul, cohomologyConn_mk, cohomologyModMk_smul,
        cohomologyModMk_add]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact hMod'.1.map_mul_apply a b m
  · rw [isLeftLambdaDiffMod_iff]
    intro z₁ z₂
    rw [cohomologyDiff_def, cohomologyModDiff]
    simp only [LinearMap.zero_apply, zero_smul, smul_zero, add_zero]
  · rw [cohomologyDiff_def, cohomologyModDiff]
    simp only [LinearMap.zero_apply, map_zero, smul_zero, add_zero]

end CohomologyModuleDef

/-! ### 2. Functoriality and isomorphism invariance of `cohomologyModule` -/

section CohomologyModuleFunctor

variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]

private def cohomologyModHomRaw {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hdA : IsLambdaDiffOp lam dA)
    (hModM : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDiffMod lam dA dN) (hdN2 : dN ∘ₗ dN = 0)
    (f : M →ₗ[A] N) (hf : ∀ m : M, f (dM m) = dN (f m)) :
    cohomologyModule lam dA dM hdA hModM hdM2 →ₗ[R]
      cohomologyModule lam dA dN hdA hModN hdN2 :=
  cohomologyModLiftQ
    { toFun := fun m ↦
        cohomologyModMk lam dA dN hdA hModN hdN2 (f m.1) (by
          rw [← hf m.1, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModM m.1).mp m.2, map_zero])
      map_add' := fun m₁ m₂ ↦ by
        simp only [Submodule.coe_add, map_add, cohomologyModMk_add]
      map_smul' := fun r m ↦ by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, LinearMap.map_smul_of_tower,
          cohomologyModMk_smul_R] }
    (fun m hm ↦ by
      obtain ⟨u, hu⟩ := (mem_imDiffModSubmodule_iff lam dA dM hdA hModM hdM2 m).mp hm
      have hfm0 : dN (f m.1) = 0 := by
        rw [← hf m.1, (mem_kerDiffModSubmodule_iff lam dA dM hdA hModM m.1).mp m.2, map_zero]
      rw [LinearMap.mem_ker]
      change cohomologyModMk lam dA dN hdA hModN hdN2 (f m.1) hfm0 = 0
      rw [← cohomologyModMk_zero lam dA dN hdA hModN hdN2, cohomologyModMk_eq_iff, sub_zero]
      refine ⟨f u, ?_⟩
      rw [← hf u, hu])

@[simp]
private theorem cohomologyModHomRaw_mk {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hdA : IsLambdaDiffOp lam dA)
    (hModM : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDiffMod lam dA dN) (hdN2 : dN ∘ₗ dN = 0)
    (f : M →ₗ[A] N) (hf : ∀ m : M, f (dM m) = dN (f m))
    (m : M) (hm : dM m = 0) :
    cohomologyModHomRaw hdA hModM hdM2 hModN hdN2 f hf
        (cohomologyModMk lam dA dM hdA hModM hdM2 m hm) =
      cohomologyModMk lam dA dN hdA hModN hdN2 (f m) (by rw [← hf m, hm, map_zero]) :=
  cohomologyModLiftQ_mk _ _ m hm

/-- Functorial `cohomologyAlgebra lam dA hdA hdA2`-linear map on cohomology modules induced by an
`A`-linear map `f : M →ₗ[A] N` intertwining `dM` and `dN`. -/
def cohomologyModHom {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModM : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDiffMod lam dA dN) (hdN2 : dN ∘ₗ dN = 0)
    (f : M →ₗ[A] N) (hf : ∀ m : M, f (dM m) = dN (f m)) :
    cohomologyModule lam dA dM hdA hModM hdM2 →ₗ[cohomologyAlgebra lam dA hdA hdA2]
      cohomologyModule lam dA dN hdA hModN hdN2 where
  toFun := cohomologyModHomRaw hdA hModM hdM2 hModN hdN2 f hf
  map_add' := (cohomologyModHomRaw hdA hModM hdM2 hModN hdN2 f hf).map_add
  map_smul' z w := by
    obtain ⟨a, ha, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModM hdM2 w
    simp only [RingHom.id_apply, cohomologyModMk_smul, cohomologyModHomRaw_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact f.map_smul a m

/-- Evaluation of `cohomologyModHom` on cocycle cosets. -/
@[simp, grind =]
theorem cohomologyModHom_mk {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModM : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDiffMod lam dA dN) (hdN2 : dN ∘ₗ dN = 0)
    (f : M →ₗ[A] N) (hf : ∀ m : M, f (dM m) = dN (f m)) (m : M) (hm : dM m = 0) :
    cohomologyModHom hdA hdA2 hModM hdM2 hModN hdN2 f hf
        (cohomologyModMk lam dA dM hdA hModM hdM2 m hm) =
      cohomologyModMk lam dA dN hdA hModN hdN2 (f m) (by rw [← hf m, hm, map_zero]) :=
  cohomologyModHomRaw_mk hdA hModM hdM2 hModN hdN2 f hf m hm

/-- `cohomologyModHom` preserves identity homomorphisms. -/
@[simp]
theorem cohomologyModHom_id {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModM : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0) :
    cohomologyModHom hdA hdA2 hModM hdM2 hModM hdM2 (LinearMap.id : M →ₗ[A] M)
      (fun _ ↦ rfl) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModM hdM2 z
  simp

/-- `cohomologyModHom` respects composition of differential `A`-module homomorphisms. -/
theorem cohomologyModHom_comp {lam : R} {dA : A →ₗ[R] A}
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dP : P →ₗ[R] P}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModM : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDiffMod lam dA dN) (hdN2 : dN ∘ₗ dN = 0)
    (hModP : IsLeftLambdaDiffMod lam dA dP) (hdP2 : dP ∘ₗ dP = 0)
    {g : N →ₗ[A] P} {f : M →ₗ[A] N}
    (hg : ∀ n : N, g (dN n) = dP (g n)) (hf : ∀ m : M, f (dM m) = dN (f m)) :
    cohomologyModHom hdA hdA2 hModM hdM2 hModP hdP2 (g ∘ₗ f)
      (fun m ↦ by simp only [LinearMap.comp_apply, hf m, hg (f m)]) =
      (cohomologyModHom hdA hdA2 hModN hdN2 hModP hdP2 g hg) ∘ₗ
        (cohomologyModHom hdA hdA2 hModM hdM2 hModN hdN2 f hf) := by
  apply LinearMap.ext
  intro z
  obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModM hdM2 z
  simp

/-- Every left `λ`-DP module homomorphism `f : M →ₗ[A] N` induces a left `λ`-DP
`cohomologyAlgebra`-module homomorphism `cohomologyModHom` on cohomology modules, proved under
standard Lean axioms. -/
theorem IsLambdaDPModHom.cohomology {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N}
    (hA : IsLambdaDP lam B dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModM : IsLeftLambdaDPMod lam B dA connM dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDPMod lam B dA connN dN) (hdN2 : dN ∘ₗ dN = 0)
    {f : M →ₗ[A] N} (hf : IsLambdaDPModHom connM dM connN dN f) :
    let hdA := ((isLambdaDP_iff lam B dA).mp hA).2.1
    let hM' := (isLeftLambdaDPMod_iff lam B dA connM dM).mp hModM
    let hN' := (isLeftLambdaDPMod_iff lam B dA connN dN).mp hModN
    let hf' := (isLambdaDPModHom_iff connM dM connN dN f).mp hf
    IsLambdaDPModHom
      (cohomologyConn lam dA connM dM hdA hdA2 hM'.2.1 hM'.2.2 hdM2)
      (cohomologyModDiff lam dA dM hdA hM'.2.1 hdM2)
      (cohomologyConn lam dA connN dN hdA hdA2 hN'.2.1 hN'.2.2 hdN2)
      (cohomologyModDiff lam dA dN hdA hN'.2.1 hdN2)
      (cohomologyModHom hdA hdA2 hM'.2.1 hdM2 hN'.2.1 hdN2 f hf'.2) := by
  intro hdA hM' hN' hf'
  rw [isLambdaDPModHom_iff]
  refine ⟨(LinearMap.isPoissonModuleHom_iff _ _ _).mpr fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := cohomologyMk_surjective lam dA hdA hdA2 z₁
    obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hM'.2.1 hdM2 z₂
    simp only [cohomologyConn_mk, cohomologyModHom_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact (LinearMap.isPoissonModuleHom_iff connM connN f).mp hf'.1 a m
  · simp [cohomologyModDiff]

/-- Canonical `cohomologyAlgebra`-linear equivalence between cohomology modules induced by a
differential `A`-module equivalence `e : M ≃ₗ[A] N`. -/
def cohomologyModEquiv {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hdA : IsLambdaDiffOp lam dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModM : IsLeftLambdaDiffMod lam dA dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDiffMod lam dA dN) (hdN2 : dN ∘ₗ dN = 0)
    (e : M ≃ₗ[A] N) (he : ∀ m : M, e (dM m) = dN (e m)) :
    cohomologyModule lam dA dM hdA hModM hdM2 ≃ₗ[cohomologyAlgebra lam dA hdA hdA2]
      cohomologyModule lam dA dN hdA hModN hdN2 :=
  have heSymm : ∀ n : N, e.symm (dN n) = dM (e.symm n) := fun n ↦ e.injective <| by
    have h := he (e.symm n)
    simp only [LinearEquiv.apply_symm_apply] at h ⊢
    exact h.symm
  LinearEquiv.ofLinearMap
    (cohomologyModHom hdA hdA2 hModM hdM2 hModN hdN2 e.toLinearMap he)
    (cohomologyModHom hdA hdA2 hModN hdN2 hModM hdM2 e.symm.toLinearMap heSymm)
    (LinearMap.ext fun z ↦ by
      obtain ⟨n, hn, rfl⟩ := cohomologyModMk_surjective lam dA dN hdA hModN hdN2 z
      simp)
    (LinearMap.ext fun z ↦ by
      obtain ⟨m, hm, rfl⟩ := cohomologyModMk_surjective lam dA dM hdA hModM hdM2 z
      simp)

/-- Isomorphism invariance for `λ`-DP cohomology modules: if `f : M →ₗ[A] N` is an isomorphism of
left `λ`-DP `A`-modules with `dA^2 = 0`, `dM^2 = 0`, and `dN^2 = 0`, then `cohomologyModHom` is an
`IsLambdaDPModIso` over `cohomologyAlgebra`, proved under standard Lean axioms. -/
theorem IsLambdaDPModIso.cohomology {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N}
    (hA : IsLambdaDP lam B dA) (hdA2 : dA ∘ₗ dA = 0)
    (hModM : IsLeftLambdaDPMod lam B dA connM dM) (hdM2 : dM ∘ₗ dM = 0)
    (hModN : IsLeftLambdaDPMod lam B dA connN dN) (hdN2 : dN ∘ₗ dN = 0)
    {f : M →ₗ[A] N} (hf : IsLambdaDPModIso connM dM connN dN f) :
    let hdA := ((isLambdaDP_iff lam B dA).mp hA).2.1
    let hM' := (isLeftLambdaDPMod_iff lam B dA connM dM).mp hModM
    let hN' := (isLeftLambdaDPMod_iff lam B dA connN dN).mp hModN
    let hf' := (isLambdaDPModIso_iff connM dM connN dN f).mp hf
    let hf'' := (isLambdaDPModHom_iff connM dM connN dN f).mp hf'.1
    IsLambdaDPModIso
      (cohomologyConn lam dA connM dM hdA hdA2 hM'.2.1 hM'.2.2 hdM2)
      (cohomologyModDiff lam dA dM hdA hM'.2.1 hdM2)
      (cohomologyConn lam dA connN dN hdA hdA2 hN'.2.1 hN'.2.2 hdN2)
      (cohomologyModDiff lam dA dN hdA hN'.2.1 hdN2)
      (cohomologyModHom hdA hdA2 hM'.2.1 hdM2 hN'.2.1 hdN2 f hf''.2) := by
  intro hdA hM' hN' hf' hf''
  have heDiff : ∀ m : M, (LinearEquiv.ofBijective f hf'.2).toLinearMap (dM m) =
      dN ((LinearEquiv.ofBijective f hf'.2).toLinearMap m) := hf''.2
  have heq :
      cohomologyModHom hdA hdA2 hM'.2.1 hdM2 hN'.2.1 hdN2 f hf''.2 =
        (cohomologyModEquiv hdA hdA2 hM'.2.1 hdM2 hN'.2.1 hdN2
          (LinearEquiv.ofBijective f hf'.2) heDiff).toLinearMap := rfl
  rw [isLambdaDPModIso_iff]
  refine ⟨hf'.1.cohomology hA hdA2 hModM hdM2 hModN hdN2, ?_⟩
  rw [heq]
  exact (cohomologyModEquiv hdA hdA2 hM'.2.1 hdM2 hN'.2.1 hdN2
    (LinearEquiv.ofBijective f hf'.2) heDiff).bijective

end CohomologyModuleFunctor

/-! ### 3. Shifted `λ`-mDP module cohomology under `(dA + lam • id)^2 = 0` -/

section ModCohomologyModule

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

private lemma add_smul_id_comm {X Y : Type*} [AddCommGroup X] [Module R X] [Module A X]
    [IsScalarTower R A X] [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower R A Y]
    (lam : R) {dX : X →ₗ[R] X} {dY : Y →ₗ[R] Y} {f : X →ₗ[A] Y}
    (hf : ∀ x : X, f (dX x) = dY (f x)) (x : X) :
    f ((dX + lam • (LinearMap.id : X →ₗ[R] X)) x) =
      (dY + lam • (LinearMap.id : Y →ₗ[R] Y)) (f x) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    LinearMap.map_smul_of_tower, hf x]

/-- Cohomology module `ker(dM + lam • id) ⧸ im(dM + lam • id)` attached to a modified
`λ`-differential module whose shifted differentials square to zero. -/
abbrev modCohomologyModule (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsModLambdaDiffOp lam dA) (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0) : Type _ :=
  cohomologyModule (0 : R)
    (dA + lam • (LinearMap.id : A →ₗ[R] A))
    (dM + lam • (LinearMap.id : M →ₗ[R] M))
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA)
    ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hModDiff)
    hShiftM2

/-- Canonical cohomology class `m + im(dM + lam • id)` for `m` with `(dM + lam • id) m = 0`. -/
def modCohomologyModMk (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsModLambdaDiffOp lam dA) (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    (m : M) (hm : (dM + lam • (LinearMap.id : M →ₗ[R] M)) m = 0) :
    modCohomologyModule lam dA dM hdA hModDiff hShiftM2 :=
  cohomologyModMk (0 : R)
    (dA + lam • (LinearMap.id : A →ₗ[R] A))
    (dM + lam • (LinearMap.id : M →ₗ[R] M))
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA)
    ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hModDiff)
    hShiftM2 m hm

/-- Definitional unfolding of `modCohomologyModMk`. -/
theorem modCohomologyModMk_def (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsModLambdaDiffOp lam dA) (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    (m : M) (hm : (dM + lam • (LinearMap.id : M →ₗ[R] M)) m = 0) :
    modCohomologyModMk lam dA dM hdA hModDiff hShiftM2 m hm =
      cohomologyModMk (0 : R)
        (dA + lam • (LinearMap.id : A →ₗ[R] A))
        (dM + lam • (LinearMap.id : M →ₗ[R] M))
        ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA)
        ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hModDiff)
        hShiftM2 m hm := by rfl

/-- Induced Poisson module connection on `modCohomologyModule` over `modCohomologyAlgebra`. -/
def modCohomologyConn (lam : R) (dA : A →ₗ[R] A) (conn : A →ₗ[R] Module.End R M)
    (dM : M →ₗ[R] M) (hdA : IsModLambdaDiffOp lam dA)
    (hShiftA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0) :
    modCohomologyAlgebra lam dA hdA hShiftA2 →ₗ[R]
      Module.End R (modCohomologyModule lam dA dM hdA hModDiff hShiftM2) :=
  cohomologyConn (0 : R) (dA + lam • (LinearMap.id : A →ₗ[R] A)) conn
    (dM + lam • (LinearMap.id : M →ₗ[R] M))
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA) hShiftA2
    ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hModDiff)
    (fun a m ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul, zero_smul, add_zero]
      rw [hdConn a m]
      abel)
    hShiftM2

/-- Definitional unfolding of `modCohomologyConn`. -/
theorem modCohomologyConn_def (lam : R) (dA : A →ₗ[R] A) (conn : A →ₗ[R] Module.End R M)
    (dM : M →ₗ[R] M) (hdA : IsModLambdaDiffOp lam dA)
    (hShiftA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0) :
    modCohomologyConn lam dA conn dM hdA hShiftA2 hModDiff hdConn hShiftM2 =
      cohomologyConn (0 : R) (dA + lam • (LinearMap.id : A →ₗ[R] A)) conn
        (dM + lam • (LinearMap.id : M →ₗ[R] M))
        ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA) hShiftA2
        ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hModDiff)
        (fun a m ↦ by
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
            map_smul, zero_smul, add_zero]
          rw [hdConn a m]
          abel)
        hShiftM2 := by rfl

/-- Evaluation of `modCohomologyConn` on shifted cocycle cosets. -/
@[simp, grind =]
theorem modCohomologyConn_mk (lam : R) (dA : A →ₗ[R] A) (conn : A →ₗ[R] Module.End R M)
    (dM : M →ₗ[R] M) (hdA : IsModLambdaDiffOp lam dA)
    (hShiftA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hdConn : ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    {a : A} (ha : (dA + lam • (LinearMap.id : A →ₗ[R] A)) a = 0)
    {m : M} (hm : (dM + lam • (LinearMap.id : M →ₗ[R] M)) m = 0) :
    modCohomologyConn lam dA conn dM hdA hShiftA2 hModDiff hdConn hShiftM2
        (modCohomologyMk lam dA hdA hShiftA2 a ha)
        (modCohomologyModMk lam dA dM hdA hModDiff hShiftM2 m hm) =
      modCohomologyModMk lam dA dM hdA hModDiff hShiftM2 (conn a m) (by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at ha hm ⊢
        have ha' : dA a = -(lam • a) := eq_neg_of_add_eq_zero_left ha
        have hm' : dM m = -(lam • m) := eq_neg_of_add_eq_zero_left hm
        rw [hdConn a m, ha', hm', map_neg, map_smul, map_neg, LinearMap.neg_apply,
          map_smul, LinearMap.smul_apply]
        abel) := by
  rw [modCohomologyConn_def, modCohomologyMk_def, modCohomologyModMk_def, modCohomologyModMk_def]
  exact cohomologyConn_mk (0 : R) (dA + lam • (LinearMap.id : A →ₗ[R] A)) conn
    (dM + lam • (LinearMap.id : M →ₗ[R] M))
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA) hShiftA2
    ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hModDiff) _ hShiftM2 ha hm

/-- Induced modified `λ`-differential operator `-(lam • id)` on `modCohomologyModule`, which
coincides with `m + im(dM + lam • id) ↦ dM m + im(dM + lam • id)` on `ker(dM + lam • id)`. -/
def modCohomologyModDiff (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsModLambdaDiffOp lam dA) (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0) :
    modCohomologyModule lam dA dM hdA hModDiff hShiftM2 →ₗ[R]
      modCohomologyModule lam dA dM hdA hModDiff hShiftM2 :=
  -(lam • LinearMap.id)

/-- Pointwise evaluation of `modCohomologyModDiff`. -/
@[simp, grind =]
theorem modCohomologyModDiff_apply (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsModLambdaDiffOp lam dA) (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    (z : modCohomologyModule lam dA dM hdA hModDiff hShiftM2) :
    modCohomologyModDiff lam dA dM hdA hModDiff hShiftM2 z = -(lam • z) := by
  rw [modCohomologyModDiff, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- On cocycles `m ∈ ker(dM + lam • id)`, `modCohomologyModDiff` evaluates to
`modCohomologyModMk (dM m)`, proved under standard Lean axioms. -/
theorem modCohomologyModDiff_mk (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M)
    (hdA : IsModLambdaDiffOp lam dA) (hModDiff : IsLeftModLambdaDiffMod lam dA dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    {m : M} (hm : (dM + lam • (LinearMap.id : M →ₗ[R] M)) m = 0) :
    modCohomologyModDiff lam dA dM hdA hModDiff hShiftM2
        (modCohomologyModMk lam dA dM hdA hModDiff hShiftM2 m hm) =
      modCohomologyModMk lam dA dM hdA hModDiff hShiftM2 (dM m) (by
        have hsum : dM m + lam • m = 0 := hm
        have hdm : dM m = -(lam • m) := eq_neg_of_add_eq_zero_left hsum
        have hstep : (dM + lam • (LinearMap.id : M →ₗ[R] M)) (-(lam • m)) = 0 := by
          rw [map_neg, map_smul, hm, smul_zero, neg_zero]
        rwa [← hdm] at hstep) := by
  have hsum : dM m + lam • m = 0 := hm
  have hdm : dM m = -(lam • m) := eq_neg_of_add_eq_zero_left hsum
  change -(lam • cohomologyModMk (0 : R) (dA + lam • (LinearMap.id : A →ₗ[R] A))
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) _ _ hShiftM2 m hm) =
    cohomologyModMk (0 : R) (dA + lam • (LinearMap.id : A →ₗ[R] A))
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) _ _ hShiftM2 (dM m) _
  rw [← neg_smul, cohomologyModMk_smul_R]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change (-lam) • m = dM m
  rw [neg_smul, hdm]

/-- Repaired modified cohomology module theorem: for any `λ`-mDP algebra `(A, B, dA)` and left
`λ`-mDP module `(M, conn, dM)` satisfying `(dA + lam • id)^2 = 0` and `(dM + lam • id)^2 = 0`,
`modCohomologyModule` is a left `λ`-mDP module over `(modCohomologyAlgebra, modCohomologyBracket,
modCohomologyDiff)`, proved under standard Lean axioms. -/
theorem IsLeftModLambdaDPMod.modCohomology {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hA : IsModLambdaDP lam B dA) (hMod : IsLeftModLambdaDPMod lam B dA conn dM)
    (hShiftA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0) :
    let hdA := ((isModLambdaDP_iff lam B dA).mp hA).2.1
    let hdB := ((isModLambdaDP_iff lam B dA).mp hA).2.2
    let hMod' := (isLeftModLambdaDPMod_iff lam B dA conn dM).mp hMod
    IsLeftModLambdaDPMod lam
      (modCohomologyBracket lam B dA hA.isPoissonBracket hdA hdB hShiftA2)
      (modCohomologyDiff lam dA hdA hShiftA2)
      (modCohomologyConn lam dA conn dM hdA hShiftA2 hMod'.2.1 hMod'.2.2 hShiftM2)
      (modCohomologyModDiff lam dA dM hdA hMod'.2.1 hShiftM2) := by
  intro hdA hdB hMod'
  have hcoho := ((isLeftModLambdaDPMod_iff_add_smul_id lam B dA conn dM).mp hMod).cohomology
    ((isModLambdaDP_iff_add_smul_id lam B dA).mp hA) hShiftA2 hShiftM2
  dsimp only at hcoho
  rw [cohomologyDiff_def, cohomologyModDiff] at hcoho
  rw [isLeftModLambdaDPMod_iff_add_smul_id, modCohomologyBracket_def, modCohomologyDiff_def,
    modCohomologyConn_def, modCohomologyModDiff, neg_add_cancel, neg_add_cancel]
  exact hcoho

/-- Functorial `modCohomologyAlgebra`-linear map on `modCohomologyModule` induced by a
differential `A`-module homomorphism `f : M →ₗ[A] N`. -/
def modCohomologyModHom {lam : R} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hdA : IsModLambdaDiffOp lam dA)
    (hShiftA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hModM : IsLeftModLambdaDiffMod lam dA dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    (hModN : IsLeftModLambdaDiffMod lam dA dN)
    (hShiftN2 :
      (dN + lam • (LinearMap.id : N →ₗ[R] N)) ∘ₗ
        (dN + lam • (LinearMap.id : N →ₗ[R] N)) = 0)
    (f : M →ₗ[A] N) (hf : ∀ m : M, f (dM m) = dN (f m)) :
    modCohomologyModule lam dA dM hdA hModM hShiftM2 →ₗ[modCohomologyAlgebra lam dA hdA hShiftA2]
      modCohomologyModule lam dA dN hdA hModN hShiftN2 :=
  cohomologyModHom
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA) hShiftA2
    ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hModM) hShiftM2
    ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dN).mp hModN) hShiftN2
    f (add_smul_id_comm lam hf)

/-- Every left `λ`-mDP module homomorphism `f : M →ₗ[A] N` induces a left `λ`-mDP
`modCohomologyAlgebra`-module homomorphism `modCohomologyModHom`, proved under standard Lean
axioms. -/
theorem IsLambdaDPModHom.modCohomology {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N}
    (hA : IsModLambdaDP lam B dA)
    (hShiftA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hModM : IsLeftModLambdaDPMod lam B dA connM dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    (hModN : IsLeftModLambdaDPMod lam B dA connN dN)
    (hShiftN2 :
      (dN + lam • (LinearMap.id : N →ₗ[R] N)) ∘ₗ
        (dN + lam • (LinearMap.id : N →ₗ[R] N)) = 0)
    {f : M →ₗ[A] N} (hf : IsLambdaDPModHom connM dM connN dN f) :
    let hdA := ((isModLambdaDP_iff lam B dA).mp hA).2.1
    let hM' := (isLeftModLambdaDPMod_iff lam B dA connM dM).mp hModM
    let hN' := (isLeftModLambdaDPMod_iff lam B dA connN dN).mp hModN
    let hf' := (isLambdaDPModHom_iff connM dM connN dN f).mp hf
    IsLambdaDPModHom
      (modCohomologyConn lam dA connM dM hdA hShiftA2 hM'.2.1 hM'.2.2 hShiftM2)
      (modCohomologyModDiff lam dA dM hdA hM'.2.1 hShiftM2)
      (modCohomologyConn lam dA connN dN hdA hShiftA2 hN'.2.1 hN'.2.2 hShiftN2)
      (modCohomologyModDiff lam dA dN hdA hN'.2.1 hShiftN2)
      (modCohomologyModHom hdA hShiftA2 hM'.2.1 hShiftM2 hN'.2.1 hShiftN2 f hf'.2) := by
  intro hdA hM' hN' hf'
  have h0 := IsLambdaDPModHom.cohomology
    ((isModLambdaDP_iff_add_smul_id lam B dA).mp hA) hShiftA2
    ((isLeftModLambdaDPMod_iff_add_smul_id lam B dA connM dM).mp hModM) hShiftM2
    ((isLeftModLambdaDPMod_iff_add_smul_id lam B dA connN dN).mp hModN) hShiftN2
    ((isLambdaDPModHom_iff connM _ connN _ f).mpr ⟨hf'.1, add_smul_id_comm lam hf'.2⟩)
  refine (isLambdaDPModHom_iff _ _ _ _ _).mpr
    ⟨((isLambdaDPModHom_iff _ _ _ _ _).mp h0).1, fun z ↦ ?_⟩
  simp [modCohomologyModDiff]

/-- Isomorphism invariance for shifted `λ`-mDP cohomology modules, proved under standard Lean
axioms. -/
theorem IsLambdaDPModIso.modCohomology {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N}
    (hA : IsModLambdaDP lam B dA)
    (hShiftA2 :
      (dA + lam • (LinearMap.id : A →ₗ[R] A)) ∘ₗ
        (dA + lam • (LinearMap.id : A →ₗ[R] A)) = 0)
    (hModM : IsLeftModLambdaDPMod lam B dA connM dM)
    (hShiftM2 :
      (dM + lam • (LinearMap.id : M →ₗ[R] M)) ∘ₗ
        (dM + lam • (LinearMap.id : M →ₗ[R] M)) = 0)
    (hModN : IsLeftModLambdaDPMod lam B dA connN dN)
    (hShiftN2 :
      (dN + lam • (LinearMap.id : N →ₗ[R] N)) ∘ₗ
        (dN + lam • (LinearMap.id : N →ₗ[R] N)) = 0)
    {f : M →ₗ[A] N} (hf : IsLambdaDPModIso connM dM connN dN f) :
    let hdA := ((isModLambdaDP_iff lam B dA).mp hA).2.1
    let hM' := (isLeftModLambdaDPMod_iff lam B dA connM dM).mp hModM
    let hN' := (isLeftModLambdaDPMod_iff lam B dA connN dN).mp hModN
    let hf' := (isLambdaDPModIso_iff connM dM connN dN f).mp hf
    let hf'' := (isLambdaDPModHom_iff connM dM connN dN f).mp hf'.1
    IsLambdaDPModIso
      (modCohomologyConn lam dA connM dM hdA hShiftA2 hM'.2.1 hM'.2.2 hShiftM2)
      (modCohomologyModDiff lam dA dM hdA hM'.2.1 hShiftM2)
      (modCohomologyConn lam dA connN dN hdA hShiftA2 hN'.2.1 hN'.2.2 hShiftN2)
      (modCohomologyModDiff lam dA dN hdA hN'.2.1 hShiftN2)
      (modCohomologyModHom hdA hShiftA2 hM'.2.1 hShiftM2 hN'.2.1 hShiftN2 f hf''.2) := by
  intro hdA hM' hN' hf' hf''
  have hiso0 := IsLambdaDPModIso.cohomology
    ((isModLambdaDP_iff_add_smul_id lam B dA).mp hA) hShiftA2
    ((isLeftModLambdaDPMod_iff_add_smul_id lam B dA connM dM).mp hModM) hShiftM2
    ((isLeftModLambdaDPMod_iff_add_smul_id lam B dA connN dN).mp hModN) hShiftN2
    ((isLambdaDPModIso_iff connM _ connN _ f).mpr
      ⟨(isLambdaDPModHom_iff connM _ connN _ f).mpr ⟨hf''.1, add_smul_id_comm lam hf''.2⟩,
        hf'.2⟩)
  refine (isLambdaDPModIso_iff _ _ _ _ _).mpr
    ⟨hf'.1.modCohomology hA hShiftA2 hModM hShiftM2 hModN hShiftN2,
      ((isLambdaDPModIso_iff _ _ _ _ _).mp hiso0).2⟩

end ModCohomologyModule

/-! ### 4. Discrepancy #3 module counterexamples and non-vacuity witness -/

section ModuleCounterexamplesAndWitness

/-- Counterexample showing that even when `dA^2 = 0` holds trivially on `(K, 0, 0)`, a left
`0`-DP `K`-module `(Polynomial K, 0, Polynomial.derivative)` over any characteristic-zero field `K`
need not satisfy `dM ∘ₗ dM = 0` or `im dM ≤ ker dM`, proved under standard Lean axioms. -/
theorem exists_isLeftLambdaDPMod_zero_comp_ne_zero (K : Type*) [Field K] [CharZero K] :
    let dA : K →ₗ[K] K := 0
    let dM : Polynomial K →ₗ[K] Polynomial K := Polynomial.derivative
    IsLambdaDP (0 : K) (0 : K →ₗ[K] K →ₗ[K] K) dA ∧
      dA ∘ₗ dA = 0 ∧
      IsLeftLambdaDPMod (0 : K) (0 : K →ₗ[K] K →ₗ[K] K) dA
        (0 : K →ₗ[K] Module.End K (Polynomial K)) dM ∧
      dM ∘ₗ dM ≠ 0 ∧
      ∃ u : Polynomial K, dM u ∉ LinearMap.ker dM := by
  intro dA dM
  have hdd : dM (dM (Polynomial.X ^ 2)) = (2 : Polynomial K) := by
    change Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 2)) = 2
    rw [Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Polynomial.derivative_X,
      mul_one, Nat.cast_ofNat, Polynomial.C_ofNat]
  have h2ne0 : (2 : Polynomial K) ≠ 0 := fun h ↦ by
    have hev := congrArg (Polynomial.eval (0 : K)) h
    simp only [Polynomial.eval_ofNat, Polynomial.eval_zero] at hev
    exact two_ne_zero hev
  refine ⟨?_, by simp [dA], ?_, fun hcomp ↦ ?_, Polynomial.X ^ 2, fun hmem ↦ ?_⟩
  · rw [isLambdaDP_iff]
    exact ⟨LinearMap.isPoissonBracket_zero, isLambdaDiffOp_zero 0,
      (isLambdaDiffBracket_iff _ _ _).mpr fun _ _ ↦ by simp⟩
  · rw [isLeftLambdaDPMod_iff, isLeftLambdaDiffMod_iff]
    refine ⟨LinearMap.isPoissonModule_zero, fun r p ↦ ?_, fun _ _ ↦ by simp⟩
    change Polynomial.derivative (r • p) = 0 • p + r • Polynomial.derivative p +
      (0 : K) • (0 • Polynomial.derivative p)
    rw [map_smul, zero_smul, zero_add, zero_smul, add_zero]
  · have h2 := LinearMap.congr_fun hcomp (Polynomial.X ^ 2)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hdd] at h2; exact h2ne0 h2
  · rw [LinearMap.mem_ker, hdd] at hmem; exact h2ne0 hmem

/-- Obstruction showing why naive zero-differential module cohomology fails in the modified `λ`-DP
case for `lam ≠ 0` over any field `K`: for any nontrivial unital `K`-algebra `HA` and nontrivial
`HA`-module `HM`, the naive zero differential pair `(0, 0)` fails `IsLeftModLambdaDiffMod lam`, and
on any nontrivial `λ`-mDP algebra `(A, B, dA)` viewed as a regular module, `(dA ∘ₗ dA) 1 ≠ 0` and
`1 ∉ ker dA`, proved under standard Lean axioms. -/
theorem not_cohoMod_modLambdaDP_naive (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    [Nontrivial A] {lam : K} (hlam : lam ≠ 0) {B : A →ₗ[K] A →ₗ[K] A} {dA : A →ₗ[K] A}
    (h : IsLeftModLambdaDPMod lam B dA B dA) :
    (dA ∘ₗ dA) 1 = (lam * lam) • (1 : A) ∧
      dA ∘ₗ dA ≠ 0 ∧
      (1 : A) ∉ LinearMap.ker dA ∧
      ∀ (HA : Type*) [CommRing HA] [Algebra K HA] (HM : Type*) [AddCommGroup HM] [Module K HM]
        [Module HA HM] [Nontrivial HM],
        ¬ IsLeftModLambdaDiffMod lam (0 : HA →ₗ[K] HA) (0 : HM →ₗ[K] HM) := by
  have hdA : IsModLambdaDiffOp lam dA := by
    rw [isModLambdaDiffOp_iff]; intro a b
    simpa only [smul_eq_mul] using
      (isLeftModLambdaDiffMod_iff lam dA dA).mp ((isLeftModLambdaDPMod_iff lam B dA B dA).mp h).2.1
        a b
  have hd1 : dA 1 = -(lam • (1 : A)) := hdA.map_one
  have hdd1 : (dA ∘ₗ dA) 1 = (lam * lam) • (1 : A) := by
    rw [LinearMap.comp_apply, hd1, map_neg, map_smul, hd1, smul_neg, neg_neg, smul_smul]
  have h1ne : (lam • (1 : A)) ≠ 0 := fun hz ↦
    one_ne_zero ((smul_eq_zero.mp hz).resolve_left hlam)
  have h2ne : (lam * lam) • (1 : A) ≠ 0 := fun hz ↦
    one_ne_zero ((smul_eq_zero.mp hz).resolve_left (mul_ne_zero hlam hlam))
  refine ⟨hdd1, fun hcomp ↦ h2ne ?_, fun hker ↦ h1ne ?_, fun HA _ _ HM _ _ _ _ hmod ↦ ?_⟩
  · have := LinearMap.congr_fun hcomp 1; rwa [LinearMap.zero_apply, hdd1] at this
  · rw [LinearMap.mem_ker, hd1, neg_eq_zero] at hker; exact hker
  · obtain ⟨z, hz⟩ := exists_ne (0 : HM)
    have h0 := (isLeftModLambdaDiffMod_iff lam (0 : HA →ₗ[K] HA) (0 : HM →ₗ[K] HM)).mp hmod 1 z
    simp only [LinearMap.zero_apply, zero_smul, one_smul, zero_add] at h0
    exact hz ((smul_eq_zero.mp h0.symm).resolve_left hlam)

private def tszeModDiff (K : Type*) [Field K] :
    TrivSqZeroExt K (K × K) →ₗ[K] TrivSqZeroExt K (K × K) where
  toFun x := TrivSqZeroExt.inr (0, x.snd.1)
  map_add' _ _ := TrivSqZeroExt.ext (by simp) (Prod.ext (by simp) (by simp))
  map_smul' _ _ := TrivSqZeroExt.ext (by simp) (Prod.ext (by simp) (by simp))

private lemma tszeModDiff_apply {K : Type*} [Field K] (x : TrivSqZeroExt K (K × K)) :
    tszeModDiff K x = TrivSqZeroExt.inr (0, x.snd.1) := rfl

private lemma tszeModDiff_isDiffOp (K : Type*) [Field K] : IsDiffOp (tszeModDiff K) := by
  rw [isDiffOp_iff]; intro x y
  refine TrivSqZeroExt.ext (by simp [tszeModDiff_apply])
    (Prod.ext (by simp [tszeModDiff_apply, op_smul_eq_smul]) ?_)
  simp only [tszeModDiff_apply, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, op_smul_eq_smul, zero_smul, add_zero,
    zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma tszeModDiff_comp_self (K : Type*) [Field K] :
    tszeModDiff K ∘ₗ tszeModDiff K = 0 :=
  LinearMap.ext fun _ ↦ TrivSqZeroExt.ext (by simp [tszeModDiff_apply])
    (Prod.ext (by simp [tszeModDiff_apply]) (by simp [tszeModDiff_apply]))

private noncomputable def darTSZEDiff (K : Type*) [Field K] (lam : K) :
    (MvPolynomial (Fin 1 ⊕ Fin 1) K ⊗[K] TrivSqZeroExt K (K × K)) →ₗ[K]
      (MvPolynomial (Fin 1 ⊕ Fin 1) K ⊗[K] TrivSqZeroExt K (K × K)) :=
  tensorModLambdaDiffMap lam (-(lam • LinearMap.id)) (tszeModDiff K - lam • LinearMap.id)

private lemma darTSZEDiff_isModLambdaDP (K : Type*) [Field K] (lam : K) :
    IsModLambdaDP lam
      ((MvPolynomial.darbouxBracket K (Fin 1)).tensorPoisson
        (0 : TrivSqZeroExt K (K × K) →ₗ[K] TrivSqZeroExt K (K × K) →ₗ[K]
          TrivSqZeroExt K (K × K)))
      (darTSZEDiff K lam) := by
  have h1 : IsModLambdaDP lam (MvPolynomial.darbouxBracket K (Fin 1)) (-(lam • LinearMap.id)) := by
    rw [isModLambdaDP_iff_add_smul_id, neg_add_cancel]
    exact (isLambdaDP_iff _ _ _).mpr ⟨MvPolynomial.isPoissonBracket_darbouxBracket K (Fin 1),
      isLambdaDiffOp_zero 0, (isLambdaDiffBracket_iff _ _ _).mpr fun _ _ ↦ by simp⟩
  have h2 : IsModLambdaDP lam
      (0 : TrivSqZeroExt K (K × K) →ₗ[K] TrivSqZeroExt K (K × K) →ₗ[K] TrivSqZeroExt K (K × K))
      (tszeModDiff K - lam • LinearMap.id) := by
    rw [isModLambdaDP_iff_add_smul_id, sub_add_cancel]
    exact (isLambdaDP_iff _ _ _).mpr ⟨LinearMap.isPoissonBracket_zero,
      (isDiffOp_def (tszeModDiff K)).mp (tszeModDiff_isDiffOp K),
      (isLambdaDiffBracket_iff _ _ _).mpr fun _ _ ↦ by simp⟩
  exact IsModLambdaDP.tensor h1 h2

private lemma darTSZEDiff_shift (K : Type*) [Field K] (lam : K) :
    darTSZEDiff K lam + lam • LinearMap.id =
      TensorProduct.map (LinearMap.id : MvPolynomial (Fin 1 ⊕ Fin 1) K →ₗ[K] _)
        (tszeModDiff K) := by
  apply TensorProduct.ext'; intro p u
  simp only [darTSZEDiff, tensorModLambdaDiffMap_add_smul_id, neg_add_cancel, sub_add_cancel,
    tensorLambdaDiffMap_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_smul,
    add_zero, zero_add, TensorProduct.map_tmul, LinearMap.id_apply]

private lemma darTSZEDiff_shift2 (K : Type*) [Field K] (lam : K) :
    (darTSZEDiff K lam + lam • LinearMap.id) ∘ₗ
      (darTSZEDiff K lam + lam • LinearMap.id) = 0 := by
  rw [darTSZEDiff_shift]; apply TensorProduct.ext'; intro p u
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.zero_apply]
  rw [← LinearMap.comp_apply (f := tszeModDiff K), tszeModDiff_comp_self K,
    LinearMap.zero_apply, TensorProduct.tmul_zero]

private lemma darTSZEDiff_ne_neg_smul {K : Type*} [Field K] (lam : K) :
    let P := MvPolynomial (Fin 1 ⊕ Fin 1) K
    let T := TrivSqZeroExt K (K × K)
    darTSZEDiff K lam ≠ -(lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) := by
  intro P T hd_scal
  let evalSnd2 : (P ⊗[K] T) →ₗ[K] K := (Algebra.TensorProduct.lid K K).toLinearMap ∘ₗ
    TensorProduct.map (MvPolynomial.aeval (fun _ : Fin 1 ⊕ Fin 1 ↦ (0 : K))).toLinearMap
      ((LinearMap.snd K K K) ∘ₗ TrivSqZeroExt.sndHom K (K × K))
  have hw : (darTSZEDiff K lam + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T)))
      ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((1 : K), (0 : K))) =
      (1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((0 : K), (1 : K)) := by
    rw [darTSZEDiff_shift, TensorProduct.map_tmul, LinearMap.id_apply, tszeModDiff_apply,
      TrivSqZeroExt.snd_inr]
  have h0 : (darTSZEDiff K lam + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T)))
      ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((1 : K), (0 : K))) = 0 := by
    have := LinearMap.congr_fun
      (congrArg (· + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) hd_scal)
      ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((1 : K), (0 : K)))
    rwa [neg_add_cancel, LinearMap.zero_apply] at this
  have hev := congrArg evalSnd2 (hw.symm.trans h0)
  have hlhs : evalSnd2 ((1 : P) ⊗ₜ[K] TrivSqZeroExt.inr ((0 : K), (1 : K))) = (1 : K) := by
    simp only [evalSnd2, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      map_one, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap]
    exact (Algebra.TensorProduct.lid_tmul (1 : K) 1).trans (mul_one 1)
  rw [hlhs, map_zero] at hev; exact one_ne_zero hev

private lemma darTSZEDiff_coho_witness {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0) :
    let P := MvPolynomial (Fin 1 ⊕ Fin 1) K
    let T := TrivSqZeroExt K (K × K)
    let B : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) :=
      (MvPolynomial.darbouxBracket K (Fin 1)).tensorPoisson (0 : T →ₗ[K] T →ₗ[K] T)
    let d := darTSZEDiff K lam
    let hmDP := darTSZEDiff_isModLambdaDP K lam
    let hMod := hmDP.isLeftModLambdaDPMod_self
    let hShift2 := darTSZEDiff_shift2 K lam
    Nontrivial (modCohomologyModule lam d d ((isModLambdaDP_iff lam B d).mp hmDP).2.1
      ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1 hShift2) ∧
      modCohomologyConn lam d B d ((isModLambdaDP_iff lam B d).mp hmDP).2.1 hShift2
        ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1
        ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.2 hShift2 ≠ 0 ∧
      modCohomologyModDiff lam d d ((isModLambdaDP_iff lam B d).mp hmDP).2.1
        ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1 hShift2 ≠ 0 := by
  intro P T B d hmDP hMod hShift2
  let counit : (P ⊗[K] T) →ₐ[K] P := Algebra.TensorProduct.lift (AlgHom.id K P)
    ((Algebra.ofId K P).comp (TrivSqZeroExt.fstHom K K (K × K))) (fun _ _ ↦ Commute.all _ _)
  have hcounit_tmul (p : P) (u : T) : counit (p ⊗ₜ[K] u) = p * algebraMap K P u.fst :=
    Algebra.TensorProduct.lift_tmul _ _ _ p u
  have hcounit_shift (z : P ⊗[K] T) :
      counit ((d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) z) = 0 := by
    rw [darTSZEDiff_shift]
    induction z using TensorProduct.inductionOn with
    | tmul p u =>
      change counit (p ⊗ₜ[K] tszeModDiff K u) = 0
      rw [hcounit_tmul, tszeModDiff_apply, TrivSqZeroExt.fst_inr, map_zero, mul_zero]
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  have hdA := ((isModLambdaDP_iff lam B d).mp hmDP).2.1
  have hModDiff := ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1
  let HM := modCohomologyModule lam d d hdA hModDiff hShift2
  let dShift : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) :=
    d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))
  let hdShift := (isModLambdaDiffOp_iff_add_smul_id lam d).mp hdA
  let hModShift := (isLeftModLambdaDiffMod_iff_add_smul_id lam d d).mp hModDiff
  let π : HM →ₗ[K] P := cohomologyModLiftQ (counit.toLinearMap ∘ₗ
      (kerDiffModSubmodule (0 : K) dShift dShift hdShift hModShift).subtype.restrictScalars K)
    fun m hm ↦ by
      obtain ⟨z, hz⟩ :=
        (mem_imDiffModSubmodule_iff (0 : K) dShift dShift hdShift hModShift hShift2 m).mp hm
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.subtype_apply, AlgHom.toLinearMap_apply, ← hz]
      exact hcounit_shift z
  have htmulOne (p : P) :
      (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) (p ⊗ₜ[K] (1 : T)) = 0 := by
    rw [darTSZEDiff_shift, TensorProduct.map_tmul, LinearMap.id_apply, tszeModDiff_apply]
    change p ⊗ₜ[K] TrivSqZeroExt.inr (0 : K × K) = 0
    rw [TrivSqZeroExt.inr_zero, TensorProduct.tmul_zero]
  let oneHM : HM := modCohomologyModMk lam d d hdA hModDiff hShift2 (1 : P ⊗[K] T) (htmulOne 1)
  have hπone : π oneHM = 1 := by
    change cohomologyModLiftQ _ _ (cohomologyModMk _ _ _ _ _ _ (1 : P ⊗[K] T) (htmulOne 1)) = 1
    rw [cohomologyModLiftQ_mk]; exact map_one counit
  have h10 : oneHM ≠ 0 := fun h0 ↦ by
    have h := congrArg π h0; rw [hπone, map_zero] at h; exact one_ne_zero h
  refine ⟨⟨⟨oneHM, 0, h10⟩⟩, fun hConn0 ↦ ?_, fun hdH0 ↦ ?_⟩
  · let qT : P ⊗[K] T := MvPolynomial.X (Sum.inl 0) ⊗ₜ[K] (1 : T)
    let pT : P ⊗[K] T := MvPolynomial.X (Sum.inr 0) ⊗ₜ[K] (1 : T)
    have hbr := LinearMap.congr_fun
      (LinearMap.congr_fun hConn0 (modCohomologyMk lam d hdA hShift2 qT (htmulOne _)))
      (modCohomologyModMk lam d d hdA hModDiff hShift2 pT (htmulOne _))
    simp only [modCohomologyConn_mk, LinearMap.zero_apply] at hbr
    have hπ := congrArg π hbr; rw [map_zero] at hπ
    change cohomologyModLiftQ _ _ (cohomologyModMk _ _ _ _ _ _ (B qT pT) _) = 0 at hπ
    rw [cohomologyModLiftQ_mk] at hπ; change counit (B qT pT) = 0 at hπ
    simp only [B, qT, pT, LinearMap.tensorPoisson_tmul, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero, MvPolynomial.darbouxBracket_X_inl_X_inr_self, mul_one,
      hcounit_tmul, TrivSqZeroExt.fst_one, map_one] at hπ
    exact one_ne_zero hπ
  · have h1 : -(lam • oneHM) = 0 := by
      simpa only [modCohomologyModDiff_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun hdH0 oneHM
    exact h10 ((smul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left hlam)

/-- Joint intended-domain non-vacuity witness for repaired `λ`-mDP module cohomology over any
field `K` and nonzero weight `lam ≠ 0`: taking `A = M = K[q, p] ⊗[K] TrivSqZeroExt K (K × K)` as
its regular left `λ`-mDP module with Poisson bracket `B = darbouxBracket ⊗ 0` and non-scalar
differential `d ≠ -(lam • id)` satisfying `(d + lam • id)^2 = 0`, the shifted cohomology module
`modCohomologyModule` is a nontrivial left `λ`-mDP module over `modCohomologyAlgebra` with nonzero
bracket connection `modCohomologyConn` and nonzero differential `modCohomologyModDiff`, proved under
standard Lean axioms. -/
theorem nonvacuity_modCohomologyMod_darbouxTensorSquareZero (K : Type*) [Field K] {lam : K}
    (hlam : lam ≠ 0) :
    let P := MvPolynomial (Fin 1 ⊕ Fin 1) K
    let T := TrivSqZeroExt K (K × K)
    let B : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) →ₗ[K] (P ⊗[K] T) :=
      (MvPolynomial.darbouxBracket K (Fin 1)).tensorPoisson (0 : T →ₗ[K] T →ₗ[K] T)
    ∃ (d : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))
      (hmDP : IsModLambdaDP lam B d) (hMod : IsLeftModLambdaDPMod lam B d B d)
      (hShift2 :
        (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) ∘ₗ
          (d + lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) = 0),
      d ≠ -(lam • (LinearMap.id : (P ⊗[K] T) →ₗ[K] (P ⊗[K] T))) ∧
        IsLeftModLambdaDPMod lam
          (modCohomologyBracket lam B d hmDP.isPoissonBracket
            ((isModLambdaDP_iff lam B d).mp hmDP).2.1
            ((isModLambdaDP_iff lam B d).mp hmDP).2.2 hShift2)
          (modCohomologyDiff lam d ((isModLambdaDP_iff lam B d).mp hmDP).2.1 hShift2)
          (modCohomologyConn lam d B d ((isModLambdaDP_iff lam B d).mp hmDP).2.1 hShift2
            ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1
            ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.2 hShift2)
          (modCohomologyModDiff lam d d ((isModLambdaDP_iff lam B d).mp hmDP).2.1
            ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1 hShift2) ∧
        Nontrivial (modCohomologyModule lam d d ((isModLambdaDP_iff lam B d).mp hmDP).2.1
          ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1 hShift2) ∧
        modCohomologyConn lam d B d ((isModLambdaDP_iff lam B d).mp hmDP).2.1 hShift2
          ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1
          ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.2 hShift2 ≠ 0 ∧
        modCohomologyModDiff lam d d ((isModLambdaDP_iff lam B d).mp hmDP).2.1
          ((isLeftModLambdaDPMod_iff lam B d B d).mp hMod).2.1 hShift2 ≠ 0 := by
  intro P T B
  let hmDP := darTSZEDiff_isModLambdaDP K lam
  let hMod := hmDP.isLeftModLambdaDPMod_self
  let hShift2 := darTSZEDiff_shift2 K lam
  refine ⟨darTSZEDiff K lam, hmDP, hMod, hShift2, darTSZEDiff_ne_neg_smul lam,
    hMod.modCohomology hmDP hShift2 hShift2, darTSZEDiff_coho_witness hlam⟩

end ModuleCounterexamplesAndWitness

end Papers.arxiv_2411_03046
