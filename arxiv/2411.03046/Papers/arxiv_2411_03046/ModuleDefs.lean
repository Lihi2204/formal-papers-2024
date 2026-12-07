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

public import PaperLib.RingTheory.Poisson.Module.Basic

import Papers.arxiv_2411_03046.Defs
import TauCeti.Algebra.TensorProduct.Module

/-!
# Modules over Weighted and Modified Differential Poisson Algebras: Core Definitions

This module defines the module-theoretic structures introduced in Section 2.2 of
`arXiv:2411.03046v1`, built on `LinearMap.IsPoissonModule`, `LinearMap.IsPoissonSubmodule`, and
`LinearMap.IsPoissonModuleHom` (`PaperLib.RingTheory.Poisson.Module.Basic`) together with
`TauCeti.BialgebraModule.tensorPairAction` (`TauCeti.Algebra.TensorProduct.Module`), under
standard Lean axioms:

- Left `λ`-differential and modified `λ`-differential modules over associative and Lie algebras.
- Left and right `λ`-DP and `λ`-mDP modules, submodules (with restricted and quotient
  differentials), simplicity, and module homomorphisms (monomorphisms, epimorphisms,
  isomorphisms).
- Tensor-product `(A ⊗[R] B)`-module structure `tensorPairModule` and Poisson connection
  `tensorPoissonModuleConn` on `M ⊗[R] N`.

## Main declarations

- `IsLeftLambdaDiffMod`, `IsLeftModLambdaDiffMod`, `isLeftModLambdaDiffMod_iff_add_smul_id`
- `IsLeftLambdaDiffLieMod`, `IsLeftModLambdaDiffLieMod`
- `IsLeftLambdaDPMod`, `IsLeftModLambdaDPMod`, `isLeftModLambdaDPMod_iff_add_smul_id`
- `IsRightLambdaDPMod`, `IsRightModLambdaDPMod`
- `IsLambdaDPSubmodule`, `IsLambdaDPSubmodule.restrictDiff`, `IsLambdaDPSubmodule.quotientDiff`,
  `IsSimpleLambdaDPMod`
- `IsLambdaDPModHom`, `IsLambdaDPModMono`, `IsLambdaDPModEpi`, `IsLambdaDPModIso`
- `tensorPairModule`, `tensorPoissonModuleConn`

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Section 2.2 (`main.tex:1159-1197`): Definition 2.12 (left and right `λ`-DP / `λ`-mDP modules),
  submodule, simplicity, and module homomorphism definitions.
- Section 2.2 (`main.tex:1211-1249`): underlying carrier operations for tensor-product and
  quotient `λ`-DP / `λ`-mDP modules.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Left and right `λ`-DP and `λ`-mDP modules -/

section DPModules

variable {R A M N : Type*} [CommRing R]

/-- Left `λ`-differential `A`-module compatibility for `dM : M →ₗ[R] M` over `(A, dA)`. -/
def IsLeftLambdaDiffMod [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) : Prop :=
  ∀ (a : A) (m : M), dM (a • m) = dA a • m + a • dM m + lam • (dA a • dM m)

/-- Definitional unfolding of `IsLeftLambdaDiffMod`. -/
theorem isLeftLambdaDiffMod_def [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) :
    IsLeftLambdaDiffMod lam dA dM =
      (∀ (a : A) (m : M), dM (a • m) = dA a • m + a • dM m + lam • (dA a • dM m)) := by rfl

/-- Characterization of `IsLeftLambdaDiffMod`. -/
@[simp, grind =]
theorem isLeftLambdaDiffMod_iff [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) :
    IsLeftLambdaDiffMod lam dA dM ↔
      ∀ (a : A) (m : M), dM (a • m) = dA a • m + a • dM m + lam • (dA a • dM m) := by rfl

/-- Left modified `λ`-differential `A`-module compatibility for `dM : M →ₗ[R] M` over `(A, dA)`. -/
def IsLeftModLambdaDiffMod [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) : Prop :=
  ∀ (a : A) (m : M), dM (a • m) = dA a • m + a • dM m + lam • (a • m)

/-- Definitional unfolding of `IsLeftModLambdaDiffMod`. -/
theorem isLeftModLambdaDiffMod_def [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) :
    IsLeftModLambdaDiffMod lam dA dM =
      (∀ (a : A) (m : M), dM (a • m) = dA a • m + a • dM m + lam • (a • m)) := by rfl

/-- Characterization of `IsLeftModLambdaDiffMod`. -/
@[simp, grind =]
theorem isLeftModLambdaDiffMod_iff [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (lam : R) (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) :
    IsLeftModLambdaDiffMod lam dA dM ↔
      ∀ (a : A) (m : M), dM (a • m) = dA a • m + a • dM m + lam • (a • m) := by rfl

/-- Shifting a modified `λ`-differential module by `+ lam • id` is equivalent to an unweighted
(`0`-)differential module over `(A, dA + lam • id)`. -/
theorem isLeftModLambdaDiffMod_iff_add_smul_id [Ring A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] (lam : R)
    (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) :
    IsLeftModLambdaDiffMod lam dA dM ↔
      IsLeftLambdaDiffMod (0 : R) (dA + lam • LinearMap.id) (dM + lam • LinearMap.id) := by
  have hcomm : ∀ (a : A) (m : M), a • (lam • m) = lam • (a • m) := fun a m ↦ by
    rw [← algebraMap_smul A lam m, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]
  simp only [isLeftModLambdaDiffMod_iff, isLeftLambdaDiffMod_iff, zero_smul, add_zero,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_smul, smul_add,
    smul_assoc, hcomm]
  constructor
  · intro h a m
    rw [h a m]
    abel
  · intro h a m
    have ham := h a m
    calc dM (a • m) = (dM (a • m) + lam • (a • m)) - lam • (a • m) := by abel
      _ = dA a • m + a • dM m + lam • (a • m) := by rw [ham]; abel

/-- Left `λ`-differential Lie `A`-module structure for a bracket `B` on `A` and action
`conn : A →ₗ[R] Module.End R M`. -/
def IsLeftLambdaDiffLieMod [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) : Prop :=
  (∀ (a b : A) (m : M), ⁅conn a, conn b⁆ m = conn (B a b) m) ∧
    ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m)

/-- Characterization of `IsLeftLambdaDiffLieMod`. -/
@[simp, grind =]
theorem isLeftLambdaDiffLieMod_iff [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLeftLambdaDiffLieMod lam B dA conn dM ↔
      (∀ (a b : A) (m : M), ⁅conn a, conn b⁆ m = conn (B a b) m) ∧
        ∀ (a : A) (m : M),
          dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m) := by rfl

/-- Left modified `λ`-differential Lie `A`-module structure for a bracket `B` on `A` and action
`conn : A →ₗ[R] Module.End R M`. -/
def IsLeftModLambdaDiffLieMod [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) : Prop :=
  (∀ (a b : A) (m : M), ⁅conn a, conn b⁆ m = conn (B a b) m) ∧
    ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m

/-- Characterization of `IsLeftModLambdaDiffLieMod`. -/
@[simp, grind =]
theorem isLeftModLambdaDiffLieMod_iff [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLeftModLambdaDiffLieMod lam B dA conn dM ↔
      (∀ (a b : A) (m : M), ⁅conn a, conn b⁆ m = conn (B a b) m) ∧
        ∀ (a : A) (m : M),
          dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m := by rfl

/-- Left `λ`-DP `A`-module structure on an `A`-module `M`, stated on the canonical
`LinearMap.IsPoissonModule B conn` predicate together with `λ`-differential compatibility for both
the scalar action and the Poisson bracket action. -/
def IsLeftLambdaDPMod [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) : Prop :=
  B.IsPoissonModule conn ∧ IsLeftLambdaDiffMod lam dA dM ∧
    ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m)

/-- Definitional unfolding of `IsLeftLambdaDPMod`. -/
theorem isLeftLambdaDPMod_def [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLeftLambdaDPMod lam B dA conn dM =
      (B.IsPoissonModule conn ∧ IsLeftLambdaDiffMod lam dA dM ∧
        ∀ (a : A) (m : M),
          dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m)) := by rfl

/-- Characterization of `IsLeftLambdaDPMod`. -/
@[simp, grind =]
theorem isLeftLambdaDPMod_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLeftLambdaDPMod lam B dA conn dM ↔
      B.IsPoissonModule conn ∧ IsLeftLambdaDiffMod lam dA dM ∧
        ∀ (a : A) (m : M),
          dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn (dA a) (dM m) := by rfl

/-- Left modified `λ`-DP `A`-module structure on an `A`-module `M`, stated on
`LinearMap.IsPoissonModule B conn` with modified `λ`-differential compatibility. -/
def IsLeftModLambdaDPMod [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) : Prop :=
  B.IsPoissonModule conn ∧ IsLeftModLambdaDiffMod lam dA dM ∧
    ∀ (a : A) (m : M),
      dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m

/-- Definitional unfolding of `IsLeftModLambdaDPMod`. -/
theorem isLeftModLambdaDPMod_def [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLeftModLambdaDPMod lam B dA conn dM =
      (B.IsPoissonModule conn ∧ IsLeftModLambdaDiffMod lam dA dM ∧
        ∀ (a : A) (m : M),
          dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m) := by rfl

/-- Characterization of `IsLeftModLambdaDPMod`. -/
@[simp, grind =]
theorem isLeftModLambdaDPMod_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLeftModLambdaDPMod lam B dA conn dM ↔
      B.IsPoissonModule conn ∧ IsLeftModLambdaDiffMod lam dA dM ∧
        ∀ (a : A) (m : M),
          dM (conn a m) = conn (dA a) m + conn a (dM m) + lam • conn a m := by rfl

/-- Shifting a left `λ`-mDP module by `+ lam • id` is equivalent to a left `0`-DP module over
`(A, B, dA + lam • id)`. -/
theorem isLeftModLambdaDPMod_iff_add_smul_id [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLeftModLambdaDPMod lam B dA conn dM ↔
      IsLeftLambdaDPMod (0 : R) B (dA + lam • LinearMap.id) conn (dM + lam • LinearMap.id) := by
  simp only [isLeftModLambdaDPMod_iff, isLeftLambdaDPMod_iff,
    isLeftModLambdaDiffMod_iff_add_smul_id, zero_smul, add_zero, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a m ↦ ?_, fun h a m ↦ ?_⟩
  · rw [h a m]; abel
  · have ham := h a m
    calc dM (conn a m) = (dM (conn a m) + lam • conn a m) - lam • conn a m := by abel
      _ = conn (dA a) m + conn a (dM m) + lam • conn a m := by rw [ham]; abel

/-- Right `λ`-DP `A`-module structure on a right `A`-module `[Module Aᵐᵒᵖ M]` equipped with a
right bracket `rconn : M →ₗ[R] A →ₗ[R] M` (written `{m, a}_M`) and differential `dM`, matching
the regular right module `(A, *, B, dA)`. -/
def IsRightLambdaDPMod [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (rconn : M →ₗ[R] A →ₗ[R] M) (dM : M →ₗ[R] M) : Prop :=
  (∀ (m : M) (a b : A), rconn (rconn m a) b - rconn (rconn m b) a = rconn m (B a b)) ∧
    (∀ (m : M) (a b : A),
      rconn (MulOpposite.op b • m) a =
        MulOpposite.op (B b a) • m + MulOpposite.op b • rconn m a) ∧
    (∀ (m : M) (a b : A),
      rconn m (a * b) = MulOpposite.op a • rconn m b + MulOpposite.op b • rconn m a) ∧
    (∀ (m : M) (a : A),
      dM (MulOpposite.op a • m) =
        MulOpposite.op (dA a) • m + MulOpposite.op a • dM m +
          lam • (MulOpposite.op (dA a) • dM m)) ∧
    (∀ (m : M) (a : A),
      dM (rconn m a) = rconn (dM m) a + rconn m (dA a) + lam • rconn (dM m) (dA a))

/-- Right modified `λ`-DP `A`-module structure on a right `A`-module `[Module Aᵐᵒᵖ M]`. -/
def IsRightModLambdaDPMod [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
    (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (rconn : M →ₗ[R] A →ₗ[R] M) (dM : M →ₗ[R] M) : Prop :=
  (∀ (m : M) (a b : A), rconn (rconn m a) b - rconn (rconn m b) a = rconn m (B a b)) ∧
    (∀ (m : M) (a b : A),
      rconn (MulOpposite.op b • m) a =
        MulOpposite.op (B b a) • m + MulOpposite.op b • rconn m a) ∧
    (∀ (m : M) (a b : A),
      rconn m (a * b) = MulOpposite.op a • rconn m b + MulOpposite.op b • rconn m a) ∧
    (∀ (m : M) (a : A),
      dM (MulOpposite.op a • m) =
        MulOpposite.op (dA a) • m + MulOpposite.op a • dM m +
          lam • (MulOpposite.op a • m)) ∧
    (∀ (m : M) (a : A),
      dM (rconn m a) = rconn (dM m) a + rconn m (dA a) + lam • rconn m a)

/-- Characterization of `IsRightLambdaDPMod`. -/
@[simp, grind =]
theorem isRightLambdaDPMod_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module Aᵐᵒᵖ M] (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (rconn : M →ₗ[R] A →ₗ[R] M) (dM : M →ₗ[R] M) :
    IsRightLambdaDPMod lam B dA rconn dM ↔
      (∀ (m : M) (a b : A), rconn (rconn m a) b - rconn (rconn m b) a = rconn m (B a b)) ∧
        (∀ (m : M) (a b : A),
          rconn (MulOpposite.op b • m) a =
            MulOpposite.op (B b a) • m + MulOpposite.op b • rconn m a) ∧
        (∀ (m : M) (a b : A),
          rconn m (a * b) = MulOpposite.op a • rconn m b + MulOpposite.op b • rconn m a) ∧
        (∀ (m : M) (a : A),
          dM (MulOpposite.op a • m) =
            MulOpposite.op (dA a) • m + MulOpposite.op a • dM m +
              lam • (MulOpposite.op (dA a) • dM m)) ∧
        (∀ (m : M) (a : A),
          dM (rconn m a) = rconn (dM m) a + rconn m (dA a) + lam • rconn (dM m) (dA a)) := by rfl

/-- Characterization of `IsRightModLambdaDPMod`. -/
@[simp, grind =]
theorem isRightModLambdaDPMod_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module Aᵐᵒᵖ M] (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (rconn : M →ₗ[R] A →ₗ[R] M) (dM : M →ₗ[R] M) :
    IsRightModLambdaDPMod lam B dA rconn dM ↔
      (∀ (m : M) (a b : A), rconn (rconn m a) b - rconn (rconn m b) a = rconn m (B a b)) ∧
        (∀ (m : M) (a b : A),
          rconn (MulOpposite.op b • m) a =
            MulOpposite.op (B b a) • m + MulOpposite.op b • rconn m a) ∧
        (∀ (m : M) (a b : A),
          rconn m (a * b) = MulOpposite.op a • rconn m b + MulOpposite.op b • rconn m a) ∧
        (∀ (m : M) (a : A),
          dM (MulOpposite.op a • m) =
            MulOpposite.op (dA a) • m + MulOpposite.op a • dM m +
              lam • (MulOpposite.op a • m)) ∧
        (∀ (m : M) (a : A),
          dM (rconn m a) = rconn (dM m) a + rconn m (dA a) + lam • rconn m a) := by rfl

/-- A left `λ`-DP (or `λ`-mDP) `A`-submodule is a Poisson submodule `S : Submodule A M`
invariant under `dM`. -/
def IsLambdaDPSubmodule [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) (S : Submodule A M) : Prop :=
  LinearMap.IsPoissonSubmodule conn S ∧ ∀ m ∈ S, dM m ∈ S

/-- Characterization of `IsLambdaDPSubmodule`. -/
@[simp, grind =]
theorem isLambdaDPSubmodule_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) (S : Submodule A M) :
    IsLambdaDPSubmodule conn dM S ↔
      LinearMap.IsPoissonSubmodule conn S ∧ ∀ m ∈ S, dM m ∈ S := by rfl

/-- Restricted `R`-linear differential operator on a `λ`-DP submodule `S : Submodule A M`. -/
def IsLambdaDPSubmodule.restrictDiff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {S : Submodule A M} (hS : IsLambdaDPSubmodule conn dM S) : S →ₗ[R] S where
  toFun m := ⟨dM m.1, hS.2 m.1 m.2⟩
  map_add' m₁ m₂ := Subtype.ext (map_add dM m₁.1 m₂.1)
  map_smul' r m := Subtype.ext (map_smul dM r m.1)

@[simp, grind =]
theorem IsLambdaDPSubmodule.coe_restrictDiff_apply [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] {conn : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} {S : Submodule A M} (hS : IsLambdaDPSubmodule conn dM S) (m : S) :
    (hS.restrictDiff m : M) = dM m.1 := by rfl

/-- Induced `R`-linear differential operator on the quotient `A`-module `M ⧸ S` modulo a `λ`-DP
submodule `S`. -/
def IsLambdaDPSubmodule.quotientDiff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {S : Submodule A M} (hS : IsLambdaDPSubmodule conn dM S) : (M ⧸ S) →ₗ[R] (M ⧸ S) :=
  (Submodule.Quotient.restrictScalarsEquiv R S).toLinearMap ∘ₗ
    (S.restrictScalars R).mapQ (S.restrictScalars R) dM (fun m hm ↦ hS.2 m hm) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R S).symm.toLinearMap

@[simp, grind =]
theorem IsLambdaDPSubmodule.quotientDiff_mk [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] {conn : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} {S : Submodule A M} (hS : IsLambdaDPSubmodule conn dM S) (m : M) :
    hS.quotientDiff (Submodule.Quotient.mk m) = Submodule.Quotient.mk (dM m) := by rfl

/-- The bottom submodule `⊥` is always a `λ`-DP submodule. -/
theorem isLambdaDPSubmodule_bot [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLambdaDPSubmodule conn dM ⊥ :=
  ⟨LinearMap.isPoissonSubmodule_bot conn, fun m hm ↦ by
    rw [Submodule.mem_bot] at hm ⊢; rw [hm, map_zero]⟩

/-- The top submodule `⊤` is always a `λ`-DP submodule. -/
theorem isLambdaDPSubmodule_top [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsLambdaDPSubmodule conn dM ⊤ :=
  ⟨LinearMap.isPoissonSubmodule_top conn, fun _ _ ↦ Submodule.mem_top⟩

/-- A left `λ`-DP (or `λ`-mDP) `A`-module is simple if `M` is nontrivial and its only `λ`-DP
submodules are `⊥` and `⊤`. -/
def IsSimpleLambdaDPMod [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) : Prop :=
  Nontrivial M ∧ ∀ S : Submodule A M, IsLambdaDPSubmodule conn dM S → S = ⊥ ∨ S = ⊤

/-- Characterization of `IsSimpleLambdaDPMod`. -/
@[simp, grind =]
theorem isSimpleLambdaDPMod_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] (conn : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M) :
    IsSimpleLambdaDPMod conn dM ↔
      Nontrivial M ∧ ∀ S : Submodule A M, IsLambdaDPSubmodule conn dM S → S = ⊥ ∨ S = ⊤ := by rfl

/-- A left `λ`-DP (or `λ`-mDP) `A`-module homomorphism `f : M →ₗ[A] N` preserves both the Poisson
action and the differential operator. -/
def IsLambdaDPModHom [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) : Prop :=
  LinearMap.IsPoissonModuleHom connM connN f ∧ ∀ m : M, f (dM m) = dN (f m)

/-- Characterization of `IsLambdaDPModHom`. -/
@[simp, grind =]
theorem isLambdaDPModHom_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) :
    IsLambdaDPModHom connM dM connN dN f ↔
      LinearMap.IsPoissonModuleHom connM connN f ∧ ∀ m : M, f (dM m) = dN (f m) := by rfl

/-- A left `λ`-DP (or `λ`-mDP) `A`-module monomorphism has trivial kernel. -/
def IsLambdaDPModMono [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) : Prop :=
  IsLambdaDPModHom connM dM connN dN f ∧ LinearMap.ker f = ⊥

/-- Characterization of `IsLambdaDPModMono` in terms of injectivity. -/
theorem isLambdaDPModMono_iff_injective [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) :
    IsLambdaDPModMono connM dM connN dN f ↔
      IsLambdaDPModHom connM dM connN dN f ∧ Function.Injective f := by
  simp only [IsLambdaDPModMono, LinearMap.ker_eq_bot]

/-- A left `λ`-DP (or `λ`-mDP) `A`-module epimorphism has full range. -/
def IsLambdaDPModEpi [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) : Prop :=
  IsLambdaDPModHom connM dM connN dN f ∧ LinearMap.range f = ⊤

/-- Characterization of `IsLambdaDPModEpi` in terms of surjectivity. -/
theorem isLambdaDPModEpi_iff_surjective [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) :
    IsLambdaDPModEpi connM dM connN dN f ↔
      IsLambdaDPModHom connM dM connN dN f ∧ Function.Surjective f := by
  simp only [IsLambdaDPModEpi, LinearMap.range_eq_top]

/-- A left `λ`-DP (or `λ`-mDP) `A`-module isomorphism is a bijective `λ`-DP module homomorphism. -/
def IsLambdaDPModIso [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) : Prop :=
  IsLambdaDPModHom connM dM connN dN f ∧ Function.Bijective f

/-- Characterization of `IsLambdaDPModIso`. -/
@[simp, grind =]
theorem isLambdaDPModIso_iff [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [AddCommGroup N] [Module R N] [Module A N]
    (connM : A →ₗ[R] Module.End R M) (dM : M →ₗ[R] M)
    (connN : A →ₗ[R] Module.End R N) (dN : N →ₗ[R] N) (f : M →ₗ[A] N) :
    IsLambdaDPModIso connM dM connN dN f ↔
      IsLambdaDPModHom connM dM connN dN f ∧ Function.Bijective f := by rfl

end DPModules

/-! ### 2. Tensor-product `(A ⊗[R] B)`-module structure and Poisson connection -/

section TensorDPModules

variable (R : Type*) {A B : Type*} (M N : Type*) [CommRing R]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]

/-- The canonical `(A ⊗[R] B)`-module structure on `M ⊗[R] N` induced by
`TauCeti.BialgebraModule.tensorPairAction R M N`, satisfying
`(a ⊗ₜ b) • (m ⊗ₜ n) = (a • m) ⊗ₜ (b • n)`. -/
@[instance_reducible]
noncomputable def tensorPairModule : Module (A ⊗[R] B) (M ⊗[R] N) :=
  Module.compHom (M ⊗[R] N) (TauCeti.BialgebraModule.tensorPairAction R M N).toRingHom

/-- Scalar multiplication in `tensorPairModule` acts factorwise on pure tensors. -/
theorem tensorPairModule_smul_tmul (a : A) (b : B) (m : M) (n : N) :
    let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
    (a ⊗ₜ[R] b : A ⊗[R] B) • (m ⊗ₜ[R] n) = (a • m) ⊗ₜ[R] (b • n) := by
  change TauCeti.BialgebraModule.tensorPairAction R M N (a ⊗ₜ[R] b) (m ⊗ₜ[R] n) =
    (a • m) ⊗ₜ[R] (b • n)
  exact TauCeti.BialgebraModule.tensorPairAction_tmul (R := R) (M := M) (N := N) a b m n

/-- Scalar-tower compatibility between `R` and `A ⊗[R] B` on `M ⊗[R] N` for `tensorPairModule`. -/
theorem tensorPairIsScalarTower :
    let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
    IsScalarTower R (A ⊗[R] B) (M ⊗[R] N) := by
  let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
  refine ⟨fun r x z ↦ ?_⟩
  change TauCeti.BialgebraModule.tensorPairAction R M N (r • x) z =
    r • TauCeti.BialgebraModule.tensorPairAction R M N x z
  rw [map_smul, LinearMap.smul_apply]

variable {R M N}

/-- The tensor-product Poisson module connection on `M ⊗[R] N` over `A ⊗[R] B`, sending
`(a ⊗ₜ b, m ⊗ₜ n) ↦ (a • m) ⊗ₜ connN b n + connM a m ⊗ₜ (b • n)`. -/
def tensorPoissonModuleConn (connM : A →ₗ[R] Module.End R M) (connN : B →ₗ[R] Module.End R N) :
    (A ⊗[R] B) →ₗ[R] Module.End R (M ⊗[R] N) :=
  TensorProduct.map₂ (Algebra.lsmul R R M).toLinearMap connN +
    TensorProduct.map₂ connM (Algebra.lsmul R R N).toLinearMap

/-- Definitional unfolding of `tensorPoissonModuleConn`. -/
theorem tensorPoissonModuleConn_def (connM : A →ₗ[R] Module.End R M)
    (connN : B →ₗ[R] Module.End R N) :
    tensorPoissonModuleConn connM connN =
      TensorProduct.map₂ (Algebra.lsmul R R M).toLinearMap connN +
        TensorProduct.map₂ connM (Algebra.lsmul R R N).toLinearMap := by rfl

@[simp, grind =]
theorem tensorPoissonModuleConn_tmul (connM : A →ₗ[R] Module.End R M)
    (connN : B →ₗ[R] Module.End R N) (a : A) (b : B) (m : M) (n : N) :
    tensorPoissonModuleConn connM connN (a ⊗ₜ[R] b) (m ⊗ₜ[R] n) =
      (a • m) ⊗ₜ[R] connN b n + connM a m ⊗ₜ[R] (b • n) := by rfl

end TensorDPModules

end Papers.arxiv_2411_03046
