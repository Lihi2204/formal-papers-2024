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

public import PaperLib.RingTheory.Poisson.Basic.Product
public import PaperLib.RingTheory.Poisson.Polynomial.Darboux
public import Papers.arxiv_2411_03046.ModuleDefs

/-!
# Modules over Weighted and Modified Differential Poisson Algebras: Constructions and Morphisms

This module formalizes the structural results on modules over `λ`-differential Poisson (`λ`-DP)
and modified `λ`-differential Poisson (`λ`-mDP) algebras from Section 2.2 of `arXiv:2411.03046v1`,
proved under standard Lean axioms:

- Regular left and right `λ`-DP / `λ`-mDP module structures on an algebra `(A, B, d)` itself,
  together with restricted module structures on invariant submodules.
- Opposite right module structures over `(A, -B, d)` (with the unnegated bracket `{m, a}^{op} =
  {a, m}`) and over `(A, B, d)` (with the negated bracket `{m, a}^{op} = -{a, m}`), accompanied
  by a characteristic-zero Darboux counterexample showing that the unnegated bracket fails the
  right Leibniz rule over `(A, B, d)`.
- Tensor-product left `λ`-DP and `λ`-mDP module structures on `M ⊗[R] N` over `A ⊗[R] B`.
- Quotient `λ`-DP and `λ`-mDP module structures on `M ⧸ S` modulo an invariant submodule `S`.
- Kernel, image, and the first isomorphism theorem for left `λ`-DP and `λ`-mDP module
  homomorphisms.

## Main declarations

- `IsLambdaDP.isLeftLambdaDPMod_self`, `IsModLambdaDP.isLeftModLambdaDPMod_self`,
  `IsLambdaDP.isRightLambdaDPMod_self`, `IsModLambdaDP.isRightModLambdaDPMod_self`
- `IsLeftLambdaDPMod.restrictSubmodule`, `IsLeftModLambdaDPMod.restrictSubmodule`,
  `IsLambdaDPSubmodule.subtype_isLambdaDPModMono`
- `oppositeRightModule`, `oppModuleConnUnneg`, `oppModuleConnNeg`,
  `IsLeftLambdaDPMod.isRightLambdaDPMod_oppModuleConnUnneg`,
  `IsLeftModLambdaDPMod.isRightModLambdaDPMod_oppModuleConnUnneg`,
  `IsLeftLambdaDPMod.isRightLambdaDPMod_oppModuleConnNeg`,
  `IsLeftModLambdaDPMod.isRightModLambdaDPMod_oppModuleConnNeg`,
  `not_isRightLambdaDPMod_oppModuleConnUnneg_darboux`
- `tensorPoissonModuleConn_isPoissonModule`, `IsLeftLambdaDiffMod.tensor`,
  `IsLeftModLambdaDiffMod.tensor`, `IsLeftLambdaDPMod.tensor`, `IsLeftModLambdaDPMod.tensor`
- `IsLeftLambdaDPMod.quotient`, `IsLeftModLambdaDPMod.quotient`,
  `IsLambdaDPSubmodule.mkQ_isLambdaDPModEpi`
- `IsLambdaDPModHom.isLambdaDPSubmodule_ker`, `IsLambdaDPModHom.isLambdaDPSubmodule_map`,
  `IsLambdaDPModHom.isLambdaDPSubmodule_range`,
  `IsLambdaDPModHom.quotKerEquivRange_isLambdaDPModIso`

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Section 2.2 (`main.tex:1201-1209`): `\label{pro:oppo-module}` (opposite right module
  constructions and sign repair).
- Section 2.2 (`main.tex:1211-1238`): `\label{pro:Poi-tensor-modu}` and
  `\label{pro:mPoi-tensor-modu}` (tensor-product `λ`-DP and `λ`-mDP modules).
- Section 2.2 (`main.tex:1240-1249`): `\label{pro:Poi-quotient-modu}` (quotient `λ`-DP and
  `λ`-mDP modules).
- Section 2.2 (`main.tex:1251-1264`): `\label{pro:i'-iii'}` (kernels, images, and the first
  isomorphism theorem for `λ`-DP and `λ`-mDP module homomorphisms).

## Formalization Notes

See `README.md#formalization-notes`. In `\label{pro:oppo-module}`, setting
`{m, a}_M^{op} := {a, m}_M` yields a right `λ`-DP (or `λ`-mDP) module over the bracket-opposite
algebra `(A, -B, d)`, whereas obtaining a right module over `(A, B, d)` itself requires negating
the module bracket to `{m, a}_M^{op} := -{a, m}_M`; see
`not_isRightLambdaDPMod_oppModuleConnUnneg_darboux` for a counterexample over `(A, B, d)`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Regular left and right modules and submodule restriction -/

section RegularAndSubmodules

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Every `λ`-DP algebra `(A, B, d)` is a left `λ`-DP module over itself under standard Lean
axioms. -/
theorem IsLambdaDP.isLeftLambdaDPMod_self {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsLambdaDP lam B d) : IsLeftLambdaDPMod lam B d B d := by
  rw [isLambdaDP_iff] at h
  rw [isLeftLambdaDPMod_iff, isLeftLambdaDiffMod_iff]
  refine ⟨h.1.isPoissonModule_self, fun a m ↦ ?_, (isLambdaDiffBracket_iff lam B d).mp h.2.2⟩
  simpa only [smul_eq_mul] using h.2.1.map_mul a m

/-- Every `λ`-mDP algebra `(A, B, d)` is a left `λ`-mDP module over itself under standard Lean
axioms. -/
theorem IsModLambdaDP.isLeftModLambdaDPMod_self {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsModLambdaDP lam B d) : IsLeftModLambdaDPMod lam B d B d := by
  rw [isModLambdaDP_iff] at h
  rw [isLeftModLambdaDPMod_iff, isLeftModLambdaDiffMod_iff]
  refine ⟨h.1.isPoissonModule_self, fun a m ↦ ?_, (isModLambdaDiffBracket_iff lam B d).mp h.2.2⟩
  simpa only [smul_eq_mul] using h.2.1.map_mul a m

/-- Every `λ`-DP algebra `(A, B, d)` is a right `λ`-DP module over itself under standard Lean
axioms. -/
theorem IsLambdaDP.isRightLambdaDPMod_self {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsLambdaDP lam B d) : IsRightLambdaDPMod lam B d B d := by
  rw [isLambdaDP_iff] at h
  rw [isRightLambdaDPMod_iff]
  refine ⟨fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a ↦ ?_,
    (isLambdaDiffBracket_iff lam B d).mp h.2.2⟩
  · rw [h.1.leibniz_bracket m a b, h.1.skew a (B m b)]
    abel
  · simp only [op_smul_eq_smul, smul_eq_mul, h.1.leibniz_left]
    ring
  · simp only [op_smul_eq_smul, smul_eq_mul, h.1.leibniz_right]
    ring
  · simp only [op_smul_eq_smul, smul_eq_mul, h.2.1.map_mul]

/-- Every `λ`-mDP algebra `(A, B, d)` is a right `λ`-mDP module over itself under standard Lean
axioms. -/
theorem IsModLambdaDP.isRightModLambdaDPMod_self {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsModLambdaDP lam B d) : IsRightModLambdaDPMod lam B d B d := by
  rw [isModLambdaDP_iff] at h
  rw [isRightModLambdaDPMod_iff]
  refine ⟨fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a ↦ ?_,
    (isModLambdaDiffBracket_iff lam B d).mp h.2.2⟩
  · rw [h.1.leibniz_bracket m a b, h.1.skew a (B m b)]
    abel
  · simp only [op_smul_eq_smul, smul_eq_mul, h.1.leibniz_left]
    ring
  · simp only [op_smul_eq_smul, smul_eq_mul, h.1.leibniz_right]
    ring
  · simp only [op_smul_eq_smul, smul_eq_mul, h.2.1.map_mul]

section SubmoduleRestrict

variable [AddCommGroup M] [Module R M] [Module A M]

/-- Underlying Poisson submodule property of an invariant `λ`-DP (or `λ`-mDP) submodule. -/
theorem IsLambdaDPSubmodule.isPoissonSubmodule {conn : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} {S : Submodule A M} (hS : IsLambdaDPSubmodule conn dM S) :
    LinearMap.IsPoissonSubmodule conn S :=
  ((isLambdaDPSubmodule_iff conn dM S).mp hS).1

variable [IsScalarTower R A M]

/-- Restricting a left `λ`-DP `A`-module `(M, conn, dM)` to an invariant submodule `S` yields a
left `λ`-DP `A`-module under standard Lean axioms. -/
theorem IsLeftLambdaDPMod.restrictSubmodule {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hMod : IsLeftLambdaDPMod lam B dA conn dM) {S : Submodule A M}
    (hS : IsLambdaDPSubmodule conn dM S) :
    IsLeftLambdaDPMod lam B dA hS.isPoissonSubmodule.restrict hS.restrictDiff := by
  rw [isLeftLambdaDPMod_iff] at hMod ⊢
  refine ⟨hMod.1.restrictSubmodule hS.isPoissonSubmodule, ?_, fun a m ↦ Subtype.ext ?_⟩
  · rw [isLeftLambdaDiffMod_iff]
    intro a m
    apply Subtype.ext
    simpa only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_smul_of_tower,
      IsLambdaDPSubmodule.coe_restrictDiff_apply] using
      (isLeftLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m.1
  · simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower,
      IsLambdaDPSubmodule.coe_restrictDiff_apply,
      LinearMap.IsPoissonSubmodule.coe_restrict_apply] using hMod.2.2 a m.1

/-- Restricting a left `λ`-mDP `A`-module `(M, conn, dM)` to an invariant submodule `S` yields a
left `λ`-mDP `A`-module under standard Lean axioms. -/
theorem IsLeftModLambdaDPMod.restrictSubmodule {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hMod : IsLeftModLambdaDPMod lam B dA conn dM) {S : Submodule A M}
    (hS : IsLambdaDPSubmodule conn dM S) :
    IsLeftModLambdaDPMod lam B dA hS.isPoissonSubmodule.restrict hS.restrictDiff := by
  rw [isLeftModLambdaDPMod_iff] at hMod ⊢
  refine ⟨hMod.1.restrictSubmodule hS.isPoissonSubmodule, ?_, fun a m ↦ Subtype.ext ?_⟩
  · rw [isLeftModLambdaDiffMod_iff]
    intro a m
    apply Subtype.ext
    simpa only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_smul_of_tower,
      IsLambdaDPSubmodule.coe_restrictDiff_apply] using
      (isLeftModLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m.1
  · simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower,
      IsLambdaDPSubmodule.coe_restrictDiff_apply,
      LinearMap.IsPoissonSubmodule.coe_restrict_apply] using hMod.2.2 a m.1

/-- The canonical inclusion `S.subtype` of an invariant submodule `S` is a left `λ`-DP (or
`λ`-mDP) module monomorphism under standard Lean axioms. -/
theorem IsLambdaDPSubmodule.subtype_isLambdaDPModMono {conn : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} {S : Submodule A M} (hS : IsLambdaDPSubmodule conn dM S) :
    IsLambdaDPModMono hS.isPoissonSubmodule.restrict hS.restrictDiff conn dM S.subtype := by
  rw [isLambdaDPModMono_iff_injective, isLambdaDPModHom_iff]
  exact ⟨⟨hS.isPoissonSubmodule.isPoissonModuleHom_subtype, fun m ↦ by simp⟩,
    Subtype.val_injective⟩

end SubmoduleRestrict

end RegularAndSubmodules

/-! ### 2. Opposite right modules and Darboux sign counterexample -/

section OppositeModules

/-- Right `A`-module structure on a left `A`-module `M` over a commutative ring `A`, defined by
`(MulOpposite.op a) • m = a • m`. -/
@[instance_reducible]
def oppositeRightModule (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] :
    Module Aᵐᵒᵖ M :=
  Module.compHom M
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_mul' := fun x y ↦ mul_comm y.unop x.unop
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- Scalar multiplication in `oppositeRightModule A M` acts by `MulOpposite.op a • m = a • m`. -/
theorem oppositeRightModule_smul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (a : A) (m : M) :
    let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
    MulOpposite.op a • m = a • m := by rfl

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Unnegated opposite right bracket `m, a ↦ conn a m` attached to
`conn : A →ₗ[R] Module.End R M`. -/
def oppModuleConnUnneg (conn : A →ₗ[R] Module.End R M) : M →ₗ[R] A →ₗ[R] M :=
  conn.flip

/-- Definitional unfolding of `oppModuleConnUnneg`. -/
theorem oppModuleConnUnneg_def (conn : A →ₗ[R] Module.End R M) :
    oppModuleConnUnneg conn = conn.flip := by rfl

/-- Pointwise evaluation of `oppModuleConnUnneg`. -/
@[simp, grind =]
theorem oppModuleConnUnneg_apply (conn : A →ₗ[R] Module.End R M) (m : M) (a : A) :
    oppModuleConnUnneg conn m a = conn a m := by rfl

/-- Negated opposite right bracket `m, a ↦ -conn a m` attached to
`conn : A →ₗ[R] Module.End R M`. -/
def oppModuleConnNeg (conn : A →ₗ[R] Module.End R M) : M →ₗ[R] A →ₗ[R] M :=
  -oppModuleConnUnneg conn

/-- Definitional unfolding of `oppModuleConnNeg`. -/
theorem oppModuleConnNeg_def (conn : A →ₗ[R] Module.End R M) :
    oppModuleConnNeg conn = -oppModuleConnUnneg conn := by rfl

/-- Pointwise evaluation of `oppModuleConnNeg`. -/
@[simp, grind =]
theorem oppModuleConnNeg_apply (conn : A →ₗ[R] Module.End R M) (m : M) (a : A) :
    oppModuleConnNeg conn m a = -conn a m := by rfl

variable [Module A M]

/-- Over a commutative Poisson algebra `(A, B)`, any left `λ`-DP `A`-module `(M, conn, dM)`
becomes a right `λ`-DP module over the bracket-opposite algebra `(A, -B, dA)` via
`oppositeRightModule A M` and the unnegated bracket `oppModuleConnUnneg conn`, under standard Lean
axioms. -/
theorem IsLeftLambdaDPMod.isRightLambdaDPMod_oppModuleConnUnneg {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A} {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hB : B.IsPoissonBracket) (hMod : IsLeftLambdaDPMod lam B dA conn dM) :
    let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
    IsRightLambdaDPMod lam (-B) dA (oppModuleConnUnneg conn) dM := by
  let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
  rw [isLeftLambdaDPMod_iff] at hMod
  rw [isRightLambdaDPMod_iff]
  refine ⟨fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a ↦ ?_, fun m a ↦ ?_⟩
  · simp only [oppModuleConnUnneg_apply, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
    have hc := hMod.1.commutator_apply a b m
    change conn a (conn b m) - conn b (conn a m) = conn (B a b) m at hc
    rw [← hc]
    abel
  · simp only [oppositeRightModule_smul, oppModuleConnUnneg_apply, LinearMap.neg_apply,
      hMod.1.leibniz_smul a b m, hB.skew b a, neg_neg]
  · simp only [oppositeRightModule_smul, oppModuleConnUnneg_apply, hMod.1.map_mul_apply a b m]
  · simpa only [oppositeRightModule_smul] using
      (isLeftLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m
  · simp only [oppModuleConnUnneg_apply, hMod.2.2 a m]
    abel

/-- Over a commutative Poisson algebra `(A, B)`, any left `λ`-mDP `A`-module `(M, conn, dM)`
becomes a right `λ`-mDP module over the bracket-opposite algebra `(A, -B, dA)` via
`oppositeRightModule A M` and `oppModuleConnUnneg conn`, under standard Lean axioms. -/
theorem IsLeftModLambdaDPMod.isRightModLambdaDPMod_oppModuleConnUnneg {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A} {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hB : B.IsPoissonBracket) (hMod : IsLeftModLambdaDPMod lam B dA conn dM) :
    let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
    IsRightModLambdaDPMod lam (-B) dA (oppModuleConnUnneg conn) dM := by
  let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
  rw [isLeftModLambdaDPMod_iff] at hMod
  rw [isRightModLambdaDPMod_iff]
  refine ⟨fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a ↦ ?_, fun m a ↦ ?_⟩
  · simp only [oppModuleConnUnneg_apply, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
    have hc := hMod.1.commutator_apply a b m
    change conn a (conn b m) - conn b (conn a m) = conn (B a b) m at hc
    rw [← hc]
    abel
  · simp only [oppositeRightModule_smul, oppModuleConnUnneg_apply, LinearMap.neg_apply,
      hMod.1.leibniz_smul a b m, hB.skew b a, neg_neg]
  · simp only [oppositeRightModule_smul, oppModuleConnUnneg_apply, hMod.1.map_mul_apply a b m]
  · simpa only [oppositeRightModule_smul] using
      (isLeftModLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m
  · simp only [oppModuleConnUnneg_apply, hMod.2.2 a m]
    abel

/-- Over `(A, B, dA)` itself, any left `λ`-DP `A`-module `(M, conn, dM)` becomes a right `λ`-DP
`A`-module via `oppositeRightModule A M` and the negated bracket `oppModuleConnNeg conn`, under
standard Lean axioms. -/
theorem IsLeftLambdaDPMod.isRightLambdaDPMod_oppModuleConnNeg {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A} {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hB : B.IsPoissonBracket) (hMod : IsLeftLambdaDPMod lam B dA conn dM) :
    let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
    IsRightLambdaDPMod lam B dA (oppModuleConnNeg conn) dM := by
  let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
  rw [isLeftLambdaDPMod_iff] at hMod
  rw [isRightLambdaDPMod_iff]
  refine ⟨fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a ↦ ?_, fun m a ↦ ?_⟩
  · simp only [oppModuleConnNeg_apply, map_neg, LinearMap.neg_apply]
    have hc := hMod.1.commutator_apply a b m
    change conn a (conn b m) - conn b (conn a m) = conn (B a b) m at hc
    rw [← hc]
    abel
  · simp only [oppositeRightModule_smul, oppModuleConnNeg_apply, hMod.1.leibniz_smul a b m,
      hB.skew b a, smul_neg, neg_smul]
    abel
  · simp only [oppositeRightModule_smul, oppModuleConnNeg_apply, hMod.1.map_mul_apply a b m,
      smul_neg]
    abel
  · simpa only [oppositeRightModule_smul] using
      (isLeftLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m
  · simp only [oppModuleConnNeg_apply, map_neg, hMod.2.2 a m, smul_neg]
    abel

/-- Over `(A, B, dA)` itself, any left `λ`-mDP `A`-module `(M, conn, dM)` becomes a right
`λ`-mDP `A`-module via `oppositeRightModule A M` and `oppModuleConnNeg conn`, under standard Lean
axioms. -/
theorem IsLeftModLambdaDPMod.isRightModLambdaDPMod_oppModuleConnNeg {lam : R}
    {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A} {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hB : B.IsPoissonBracket) (hMod : IsLeftModLambdaDPMod lam B dA conn dM) :
    let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
    IsRightModLambdaDPMod lam B dA (oppModuleConnNeg conn) dM := by
  let _ : Module Aᵐᵒᵖ M := oppositeRightModule A M
  rw [isLeftModLambdaDPMod_iff] at hMod
  rw [isRightModLambdaDPMod_iff]
  refine ⟨fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a b ↦ ?_, fun m a ↦ ?_, fun m a ↦ ?_⟩
  · simp only [oppModuleConnNeg_apply, map_neg, LinearMap.neg_apply]
    have hc := hMod.1.commutator_apply a b m
    change conn a (conn b m) - conn b (conn a m) = conn (B a b) m at hc
    rw [← hc]
    abel
  · simp only [oppositeRightModule_smul, oppModuleConnNeg_apply, hMod.1.leibniz_smul a b m,
      hB.skew b a, smul_neg, neg_smul]
    abel
  · simp only [oppositeRightModule_smul, oppModuleConnNeg_apply, hMod.1.map_mul_apply a b m,
      smul_neg]
    abel
  · simpa only [oppositeRightModule_smul] using
      (isLeftModLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m
  · simp only [oppModuleConnNeg_apply, map_neg, hMod.2.2 a m, smul_neg]
    abel

/-- Characteristic-zero Darboux counterexample showing that the unnegated opposite module bracket
`oppModuleConnUnneg` on the regular module of `(MvPolynomial (Unit ⊕ Unit) K, darbouxBracket, 0)`
satisfies all hypotheses of a left `0`-DP and `0`-mDP module yet fails both `IsRightLambdaDPMod`
and `IsRightModLambdaDPMod` over `(A, B, 0)` under standard Lean axioms. -/
theorem not_isRightLambdaDPMod_oppModuleConnUnneg_darboux (K : Type*) [Field K] [CharZero K] :
    let P := MvPolynomial (Unit ⊕ Unit) K
    let B := MvPolynomial.darbouxBracket K Unit
    let _ : Module Pᵐᵒᵖ P := oppositeRightModule P P
    IsLambdaDP (0 : K) B (0 : P →ₗ[K] P) ∧
      IsLeftLambdaDPMod (0 : K) B (0 : P →ₗ[K] P) B (0 : P →ₗ[K] P) ∧
      ¬ IsRightLambdaDPMod (0 : K) B (0 : P →ₗ[K] P) (oppModuleConnUnneg B) (0 : P →ₗ[K] P) ∧
      ¬ IsRightModLambdaDPMod (0 : K) B (0 : P →ₗ[K] P) (oppModuleConnUnneg B) (0 : P →ₗ[K] P) := by
  intro P B _
  have hB : B.IsPoissonBracket := MvPolynomial.isPoissonBracket_darbouxBracket K Unit
  have hDP : IsLambdaDP (0 : K) B (0 : P →ₗ[K] P) :=
    (isLambdaDP_iff (0 : K) B (0 : P →ₗ[K] P)).mpr
      ⟨hB, isLambdaDiffOp_zero 0, (isLambdaDiffBracket_iff 0 B 0).mpr fun _ _ ↦ by simp⟩
  have hFalse :
      (∀ (m a b : P),
        oppModuleConnUnneg B (MulOpposite.op b • m) a =
          MulOpposite.op (B b a) • m + MulOpposite.op b • oppModuleConnUnneg B m a) → False := by
    intro hleib
    have hq := hleib 1 (MvPolynomial.X (Sum.inr ())) (MvPolynomial.X (Sum.inl ()))
    simp only [oppositeRightModule_smul, oppModuleConnUnneg_apply, smul_eq_mul, mul_one,
      B, MvPolynomial.darbouxBracket_X_inr_X_inl_self,
      MvPolynomial.darbouxBracket_X_inl_X_inr_self, hB.apply_one_right, mul_zero, add_zero] at hq
    have hcoeff := congrArg MvPolynomial.constantCoeff hq
    simp only [map_neg, map_one] at hcoeff
    have h2 : (2 : K) = 0 := by linear_combination -hcoeff
    exact two_ne_zero h2
  exact ⟨hDP, hDP.isLeftLambdaDPMod_self,
    fun hr ↦ hFalse ((isRightLambdaDPMod_iff _ _ _ _ _).mp hr).2.1,
    fun hr ↦ hFalse ((isRightModLambdaDPMod_iff _ _ _ _ _).mp hr).2.1⟩

end OppositeModules

/-! ### 3. Tensor products of `λ`-DP and `λ`-mDP modules -/

section TensorModules

variable {R A B M N : Type*} [CommRing R]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]

private theorem tensorLambdaDiffMap_map₂ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup Y₁] [Module R Y₁]
    [AddCommGroup Z₁] [Module R Z₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Y₂] [Module R Y₂] [AddCommGroup Z₂] [Module R Z₂]
    (lam : R) (dX₁ : X₁ →ₗ[R] X₁) (dY₁ : Y₁ →ₗ[R] Y₁) (dZ₁ : Z₁ →ₗ[R] Z₁)
    (dX₂ : X₂ →ₗ[R] X₂) (dY₂ : Y₂ →ₗ[R] Y₂) (dZ₂ : Z₂ →ₗ[R] Z₂)
    (F : X₁ →ₗ[R] Y₁ →ₗ[R] Z₁) (G : X₂ →ₗ[R] Y₂ →ₗ[R] Z₂)
    (hF : ∀ x y, dZ₁ (F x y) = F (dX₁ x) y + F x (dY₁ y) + lam • F (dX₁ x) (dY₁ y))
    (hG : ∀ x y, dZ₂ (G x y) = G (dX₂ x) y + G x (dY₂ y) + lam • G (dX₂ x) (dY₂ y))
    (x : X₁ ⊗[R] X₂) (y : Y₁ ⊗[R] Y₂) :
    tensorLambdaDiffMap lam dZ₁ dZ₂ (TensorProduct.map₂ F G x y) =
      TensorProduct.map₂ F G (tensorLambdaDiffMap lam dX₁ dX₂ x) y +
        TensorProduct.map₂ F G x (tensorLambdaDiffMap lam dY₁ dY₂ y) +
        lam • TensorProduct.map₂ F G (tensorLambdaDiffMap lam dX₁ dX₂ x)
          (tensorLambdaDiffMap lam dY₁ dY₂ y) := by
  have hmap₂ : ∀ u₁ u₂ v₁ v₂, TensorProduct.map₂ F G (u₁ ⊗ₜ[R] u₂) (v₁ ⊗ₜ[R] v₂) =
      F u₁ v₁ ⊗ₜ[R] G u₂ v₂ := fun _ _ _ _ ↦ rfl
  induction x using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [tensorLambdaDiffMap_tmul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, hmap₂, hF, hG,
        TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
      have hlam : lam * (lam * lam) = lam * lam * lam := by ring
      simp only [hlam]
      abel
    | add y y' ihy ihy' =>
      simp only [map_add, ihy, ihy', smul_add]
      abel
  | add x x' ihx ihx' =>
    simp only [map_add, LinearMap.add_apply, ihx, ihx', smul_add]
    abel

/-- Tensor product of left Poisson modules: if `connM` is a left `(A, BA)`-Poisson module on `M`
and `connN` is a left `(B, BB)`-Poisson module on `N`, then `tensorPoissonModuleConn connM connN`
is a left `(A ⊗[R] B, BA.tensorPoisson BB)`-Poisson module on `M ⊗[R] N`, under standard Lean
axioms. -/
theorem tensorPoissonModuleConn_isPoissonModule
    {BA : A →ₗ[R] A →ₗ[R] A} {BB : B →ₗ[R] B →ₗ[R] B}
    (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket)
    {connM : A →ₗ[R] Module.End R M} {connN : B →ₗ[R] Module.End R N}
    (hM : BA.IsPoissonModule connM) (hN : BB.IsPoissonModule connN) :
    let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
    (BA.tensorPoisson BB).IsPoissonModule (tensorPoissonModuleConn connM connN) := by
  let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
  rw [LinearMap.isPoissonModule_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · refine LinearMap.congr_fun ?_ z
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        apply TensorProduct.ext'
        intro m n
        change tensorPoissonModuleConn connM connN (a₁ ⊗ₜ[R] b₁)
              (tensorPoissonModuleConn connM connN (a₂ ⊗ₜ[R] b₂) (m ⊗ₜ[R] n)) -
            tensorPoissonModuleConn connM connN (a₂ ⊗ₜ[R] b₂)
              (tensorPoissonModuleConn connM connN (a₁ ⊗ₜ[R] b₁) (m ⊗ₜ[R] n)) =
          tensorPoissonModuleConn connM connN
            (BA.tensorPoisson BB (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂)) (m ⊗ₜ[R] n)
        have hcM := hM.commutator_apply a₁ a₂ m
        change connM a₁ (connM a₂ m) - connM a₂ (connM a₁ m) = connM (BA a₁ a₂) m at hcM
        have hcN := hN.commutator_apply b₁ b₂ n
        change connN b₁ (connN b₂ n) - connN b₂ (connN b₁ n) = connN (BB b₁ b₂) n at hcN
        simp only [LinearMap.tensorPoisson_tmul, map_add, LinearMap.add_apply,
          tensorPoissonModuleConn_tmul, smul_smul, hM.leibniz_smul, hN.leibniz_smul,
          hM.map_mul_apply, hN.map_mul_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
        rw [hBA.skew a₂ a₁, hBB.skew b₂ b₁, neg_smul, neg_smul,
          TensorProduct.neg_tmul, TensorProduct.tmul_neg, mul_comm a₂ a₁, mul_comm b₂ b₁,
          ← hcM, ← hcN, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      | add y₁ y₂ ihy₁ ihy₂ =>
        rw [map_add, map_add, map_add, ← ihy₁, ← ihy₂, Ring.lie_def, Ring.lie_def, Ring.lie_def,
          mul_add, add_mul]
        abel
    | add x₁ x₂ ihx₁ ihx₂ =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, ← ihx₁, ← ihx₂,
        Ring.lie_def, Ring.lie_def, Ring.lie_def, add_mul, mul_add]
      abel
  · induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        induction z using TensorProduct.inductionOn with
        | tmul m n =>
          rw [tensorPairModule_smul_tmul]
          simp only [tensorPoissonModuleConn_tmul, LinearMap.tensorPoisson_tmul,
            hM.leibniz_smul, hN.leibniz_smul, smul_smul]
          rw [add_smul, smul_add, tensorPairModule_smul_tmul, tensorPairModule_smul_tmul,
            tensorPairModule_smul_tmul, tensorPairModule_smul_tmul]
          simp only [smul_smul, mul_comm a₂ a₁, mul_comm b₂ b₁,
            TensorProduct.add_tmul, TensorProduct.tmul_add]
          abel
        | add z₁ z₂ ihz₁ ihz₂ =>
          simp only [smul_add, map_add, ihz₁, ihz₂]
          abel
      | add y₁ y₂ ihy₁ ihy₂ =>
        simp only [add_smul, map_add, ihy₁, ihy₂]
        abel
    | add x₁ x₂ ihx₁ ihx₂ =>
      simp only [map_add, LinearMap.add_apply, add_smul, smul_add, ihx₁, ihx₂]
      abel
  · induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        induction z using TensorProduct.inductionOn with
        | tmul m n =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorPoissonModuleConn_tmul,
            hM.map_mul_apply, hN.map_mul_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
          rw [smul_add, smul_add, tensorPairModule_smul_tmul, tensorPairModule_smul_tmul,
            tensorPairModule_smul_tmul, tensorPairModule_smul_tmul]
          simp only [smul_smul, mul_comm a₂ a₁, mul_comm b₂ b₁]
          abel
        | add z₁ z₂ ihz₁ ihz₂ =>
          simp only [map_add, smul_add, ihz₁, ihz₂]
          abel
      | add y₁ y₂ ihy₁ ihy₂ =>
        simp only [mul_add, map_add, LinearMap.add_apply, add_smul, smul_add, ihy₁, ihy₂]
        abel
    | add x₁ x₂ ihx₁ ihx₂ =>
      simp only [add_mul, map_add, LinearMap.add_apply, add_smul, smul_add, ihx₁, ihx₂]
      abel

/-- Tensor product of left `λ`-differential modules under `tensorPairModule` and
`tensorLambdaDiffMap`, proved under standard Lean axioms. -/
theorem IsLeftLambdaDiffMod.tensor {lam : R} {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hM : IsLeftLambdaDiffMod lam dA dM) (hN : IsLeftLambdaDiffMod lam dB dN) :
    let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
    IsLeftLambdaDiffMod lam (tensorLambdaDiffMap lam dA dB) (tensorLambdaDiffMap lam dM dN) := by
  let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
  rw [isLeftLambdaDiffMod_iff]
  have hact : ∀ (x : A ⊗[R] B) (z : M ⊗[R] N),
      x • z = TensorProduct.map₂ (Algebra.lsmul R R M).toLinearMap
        (Algebra.lsmul R R N).toLinearMap x z := by
    intro x z
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      induction z using TensorProduct.inductionOn with
      | tmul m n => exact tensorPairModule_smul_tmul R M N a b m n
      | add z₁ z₂ ih₁ ih₂ => simp only [smul_add, map_add, ih₁, ih₂]
    | add x₁ x₂ ih₁ ih₂ => simp only [add_smul, map_add, LinearMap.add_apply, ih₁, ih₂]
  intro x z
  simp only [hact]
  exact tensorLambdaDiffMap_map₂ lam dA dM dM dB dN dN
    (Algebra.lsmul R R M).toLinearMap (Algebra.lsmul R R N).toLinearMap
    ((isLeftLambdaDiffMod_iff lam dA dM).mp hM)
    ((isLeftLambdaDiffMod_iff lam dB dN).mp hN) x z

/-- Tensor product of left modified `λ`-differential modules under `tensorPairModule` and
`tensorModLambdaDiffMap`, proved under standard Lean axioms. -/
theorem IsLeftModLambdaDiffMod.tensor {lam : R} {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hM : IsLeftModLambdaDiffMod lam dA dM) (hN : IsLeftModLambdaDiffMod lam dB dN) :
    let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
    IsLeftModLambdaDiffMod lam (tensorModLambdaDiffMap lam dA dB)
      (tensorModLambdaDiffMap lam dM dN) := by
  let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
  have _ : IsScalarTower R (A ⊗[R] B) (M ⊗[R] N) := tensorPairIsScalarTower R M N
  rw [isLeftModLambdaDiffMod_iff_add_smul_id, tensorModLambdaDiffMap_add_smul_id,
    tensorModLambdaDiffMap_add_smul_id]
  exact ((isLeftModLambdaDiffMod_iff_add_smul_id lam dA dM).mp hM).tensor
    ((isLeftModLambdaDiffMod_iff_add_smul_id lam dB dN).mp hN)

/-- Tensor product of left `λ`-DP modules: if `(M, connM, dM)` is a left `λ`-DP `(A, BA, dA)`-module
and `(N, connN, dN)` is a left `λ`-DP `(B, BB, dB)`-module, then `M ⊗[R] N` is a left `λ`-DP
module over `A ⊗[R] B` via `tensorPairModule`, `tensorPoissonModuleConn`, and
`tensorLambdaDiffMap`, under standard Lean axioms. -/
theorem IsLeftLambdaDPMod.tensor {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : B →ₗ[R] Module.End R N} {dN : N →ₗ[R] N}
    (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket)
    (hM : IsLeftLambdaDPMod lam BA dA connM dM)
    (hN : IsLeftLambdaDPMod lam BB dB connN dN) :
    let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
    IsLeftLambdaDPMod lam (BA.tensorPoisson BB) (tensorLambdaDiffMap lam dA dB)
      (tensorPoissonModuleConn connM connN) (tensorLambdaDiffMap lam dM dN) := by
  let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
  rw [isLeftLambdaDPMod_iff] at hM hN ⊢
  refine ⟨tensorPoissonModuleConn_isPoissonModule hBA hBB hM.1 hN.1, hM.2.1.tensor hN.2.1,
    fun x z ↦ ?_⟩
  rw [tensorPoissonModuleConn_def]
  simp only [LinearMap.add_apply, map_add, smul_add]
  have h1 := tensorLambdaDiffMap_map₂ lam dA dM dM dB dN dN
    (Algebra.lsmul R R M).toLinearMap connN
    ((isLeftLambdaDiffMod_iff lam dA dM).mp hM.2.1) hN.2.2 x z
  have h2 := tensorLambdaDiffMap_map₂ lam dA dM dM dB dN dN
    connM (Algebra.lsmul R R N).toLinearMap
    hM.2.2 ((isLeftLambdaDiffMod_iff lam dB dN).mp hN.2.1) x z
  rw [h1, h2]
  abel

/-- Tensor product of left `λ`-mDP modules: if `(M, connM, dM)` is a left `λ`-mDP
`(A, BA, dA)`-module and `(N, connN, dN)` is a left `λ`-mDP `(B, BB, dB)`-module, then `M ⊗[R] N`
is a left `λ`-mDP module over `A ⊗[R] B` via `tensorPairModule`, `tensorPoissonModuleConn`, and
`tensorModLambdaDiffMap`, under standard Lean axioms. -/
theorem IsLeftModLambdaDPMod.tensor {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : B →ₗ[R] Module.End R N} {dN : N →ₗ[R] N}
    (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket)
    (hM : IsLeftModLambdaDPMod lam BA dA connM dM)
    (hN : IsLeftModLambdaDPMod lam BB dB connN dN) :
    let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
    IsLeftModLambdaDPMod lam (BA.tensorPoisson BB) (tensorModLambdaDiffMap lam dA dB)
      (tensorPoissonModuleConn connM connN) (tensorModLambdaDiffMap lam dM dN) := by
  let _ : Module (A ⊗[R] B) (M ⊗[R] N) := tensorPairModule R M N
  have _ : IsScalarTower R (A ⊗[R] B) (M ⊗[R] N) := tensorPairIsScalarTower R M N
  rw [isLeftModLambdaDPMod_iff_add_smul_id, tensorModLambdaDiffMap_add_smul_id,
    tensorModLambdaDiffMap_add_smul_id]
  exact IsLeftLambdaDPMod.tensor hBA hBB
    ((isLeftModLambdaDPMod_iff_add_smul_id lam BA dA connM dM).mp hM)
    ((isLeftModLambdaDPMod_iff_add_smul_id lam BB dB connN dN).mp hN)

end TensorModules

/-! ### 4. Quotient `λ`-DP and `λ`-mDP modules -/

section QuotientModules

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Quotient of a left `λ`-DP `A`-module `(M, conn, dM)` modulo an invariant submodule `S` is a
left `λ`-DP `A`-module under standard Lean axioms. -/
theorem IsLeftLambdaDPMod.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hMod : IsLeftLambdaDPMod lam B dA conn dM) {S : Submodule A M}
    (hS : IsLambdaDPSubmodule conn dM S) :
    IsLeftLambdaDPMod lam B dA hS.isPoissonSubmodule.quotient hS.quotientDiff := by
  rw [isLeftLambdaDPMod_iff] at hMod ⊢
  refine ⟨hMod.1.quotient hS.isPoissonSubmodule, ?_, fun a x ↦ ?_⟩
  · rw [isLeftLambdaDiffMod_iff]
    intro a x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S x
    rw [← Submodule.Quotient.mk_smul, hS.quotientDiff_mk,
      (isLeftLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, hS.quotientDiff_mk]
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S x
    rw [LinearMap.IsPoissonSubmodule.quotient_mk, hS.quotientDiff_mk, hMod.2.2 a m,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      hS.quotientDiff_mk, LinearMap.IsPoissonSubmodule.quotient_mk,
      LinearMap.IsPoissonSubmodule.quotient_mk, LinearMap.IsPoissonSubmodule.quotient_mk]

/-- Quotient of a left `λ`-mDP `A`-module `(M, conn, dM)` modulo an invariant submodule `S` is a
left `λ`-mDP `A`-module under standard Lean axioms. -/
theorem IsLeftModLambdaDPMod.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {conn : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    (hMod : IsLeftModLambdaDPMod lam B dA conn dM) {S : Submodule A M}
    (hS : IsLambdaDPSubmodule conn dM S) :
    IsLeftModLambdaDPMod lam B dA hS.isPoissonSubmodule.quotient hS.quotientDiff := by
  rw [isLeftModLambdaDPMod_iff] at hMod ⊢
  refine ⟨hMod.1.quotient hS.isPoissonSubmodule, ?_, fun a x ↦ ?_⟩
  · rw [isLeftModLambdaDiffMod_iff]
    intro a x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S x
    rw [← Submodule.Quotient.mk_smul, hS.quotientDiff_mk,
      (isLeftModLambdaDiffMod_iff lam dA dM).mp hMod.2.1 a m,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, hS.quotientDiff_mk]
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S x
    rw [LinearMap.IsPoissonSubmodule.quotient_mk, hS.quotientDiff_mk, hMod.2.2 a m,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      hS.quotientDiff_mk, LinearMap.IsPoissonSubmodule.quotient_mk,
      LinearMap.IsPoissonSubmodule.quotient_mk]

/-- The canonical quotient projection `S.mkQ : M →ₗ[A] M ⧸ S` onto a quotient `λ`-DP (or `λ`-mDP)
module is an epimorphism under standard Lean axioms. -/
theorem IsLambdaDPSubmodule.mkQ_isLambdaDPModEpi {conn : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} {S : Submodule A M} (hS : IsLambdaDPSubmodule conn dM S) :
    IsLambdaDPModEpi conn dM hS.isPoissonSubmodule.quotient hS.quotientDiff S.mkQ := by
  rw [isLambdaDPModEpi_iff_surjective, isLambdaDPModHom_iff]
  refine ⟨⟨hS.isPoissonSubmodule.isPoissonModuleHom_mkQ, fun m ↦ ?_⟩,
    Submodule.Quotient.mk_surjective S⟩
  simp only [Submodule.mkQ_apply, hS.quotientDiff_mk]

end QuotientModules

/-! ### 5. Homomorphism kernel, image, and the first isomorphism theorem -/

section ModuleHomomorphisms

variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]
  [AddCommGroup N] [Module R N] [Module A N]
  [AddCommGroup P] [Module R P] [Module A P]

/-- Composition of left `λ`-DP (or `λ`-mDP) module homomorphisms under standard Lean axioms. -/
theorem IsLambdaDPModHom.comp {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N}
    {connP : A →ₗ[R] Module.End R P} {dP : P →ₗ[R] P}
    {g : N →ₗ[A] P} {f : M →ₗ[A] N}
    (hg : IsLambdaDPModHom connN dN connP dP g)
    (hf : IsLambdaDPModHom connM dM connN dN f) :
    IsLambdaDPModHom connM dM connP dP (g ∘ₗ f) := by
  rw [isLambdaDPModHom_iff] at hg hf ⊢
  exact ⟨hg.1.comp hf.1, fun m ↦ by simp only [LinearMap.comp_apply, hf.2 m, hg.2 (f m)]⟩

/-- Inverse of an `A`-linear equivalence whose forward map is a `λ`-DP (or `λ`-mDP) module
homomorphism is a `λ`-DP (or `λ`-mDP) module isomorphism under standard Lean axioms. -/
theorem IsLambdaDPModIso.symm_of_linearEquiv {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N} {e : M ≃ₗ[A] N}
    (he : IsLambdaDPModHom connM dM connN dN e.toLinearMap) :
    IsLambdaDPModIso connN dN connM dM e.symm.toLinearMap := by
  rw [isLambdaDPModHom_iff] at he
  rw [isLambdaDPModIso_iff, isLambdaDPModHom_iff]
  refine ⟨⟨he.1.symm, fun n ↦ e.injective ?_⟩, e.symm.bijective⟩
  have h := he.2 (e.symm n)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

/-- The kernel `LinearMap.ker f` of a left `λ`-DP (or `λ`-mDP) module homomorphism is an invariant
submodule under standard Lean axioms. -/
theorem IsLambdaDPModHom.isLambdaDPSubmodule_ker {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N} {f : M →ₗ[A] N}
    (hf : IsLambdaDPModHom connM dM connN dN f) :
    IsLambdaDPSubmodule connM dM (LinearMap.ker f) := by
  rw [isLambdaDPModHom_iff] at hf
  rw [isLambdaDPSubmodule_iff]
  refine ⟨hf.1.isPoissonSubmodule_ker, fun m hm ↦ ?_⟩
  rw [LinearMap.mem_ker] at hm ⊢
  rw [hf.2 m, hm, map_zero]

/-- Forward image `Submodule.map f X` of an invariant submodule `X` under a left `λ`-DP (or
`λ`-mDP) module homomorphism is an invariant submodule under standard Lean axioms. -/
theorem IsLambdaDPModHom.isLambdaDPSubmodule_map {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N} {f : M →ₗ[A] N}
    (hf : IsLambdaDPModHom connM dM connN dN f) {X : Submodule A M}
    (hX : IsLambdaDPSubmodule connM dM X) :
    IsLambdaDPSubmodule connN dN (Submodule.map f X) := by
  rw [isLambdaDPModHom_iff] at hf
  rw [isLambdaDPSubmodule_iff, LinearMap.isPoissonSubmodule_iff] at hX ⊢
  refine ⟨?_, ?_⟩
  · rintro a _ ⟨m, hm, rfl⟩
    exact ⟨connM a m, hX.1 a m hm, (LinearMap.isPoissonModuleHom_iff _ _ _).mp hf.1 a m⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨dM m, hX.2 m hm, hf.2 m⟩

/-- The range `LinearMap.range f` of a left `λ`-DP (or `λ`-mDP) module homomorphism is an
invariant submodule under standard Lean axioms. -/
theorem IsLambdaDPModHom.isLambdaDPSubmodule_range {connM : A →ₗ[R] Module.End R M}
    {dM : M →ₗ[R] M} {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N} {f : M →ₗ[A] N}
    (hf : IsLambdaDPModHom connM dM connN dN f) :
    IsLambdaDPSubmodule connN dN (LinearMap.range f) := by
  rw [isLambdaDPModHom_iff] at hf
  rw [isLambdaDPSubmodule_iff]
  refine ⟨hf.1.isPoissonSubmodule_range, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact ⟨dM m, hf.2 m⟩

/-- First isomorphism theorem for left `λ`-DP (or `λ`-mDP) modules: `f.quotKerEquivRange` is an
isomorphism of left `λ`-DP (or `λ`-mDP) `A`-modules from `M ⧸ LinearMap.ker f` onto
`LinearMap.range f`, under standard Lean axioms. -/
theorem IsLambdaDPModHom.quotKerEquivRange_isLambdaDPModIso
    [IsScalarTower R A M] [IsScalarTower R A N]
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N} {f : M →ₗ[A] N}
    (hf : IsLambdaDPModHom connM dM connN dN f) :
    IsLambdaDPModIso
      hf.isLambdaDPSubmodule_ker.isPoissonSubmodule.quotient
      hf.isLambdaDPSubmodule_ker.quotientDiff
      hf.isLambdaDPSubmodule_range.isPoissonSubmodule.restrict
      hf.isLambdaDPSubmodule_range.restrictDiff
      f.quotKerEquivRange.toLinearMap := by
  have hf' := (isLambdaDPModHom_iff connM dM connN dN f).mp hf
  rw [isLambdaDPModIso_iff, isLambdaDPModHom_iff]
  refine ⟨⟨hf'.1.quotKerEquivRange, fun x ↦ ?_⟩, f.quotKerEquivRange.bijective⟩
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker f) x
  apply Subtype.ext
  rw [IsLambdaDPSubmodule.quotientDiff_mk, IsLambdaDPSubmodule.coe_restrictDiff_apply]
  exact hf'.2 m

/-- Symmetric direction of the first isomorphism theorem for left `λ`-DP (or `λ`-mDP) modules
under standard Lean axioms. -/
theorem IsLambdaDPModHom.quotKerEquivRange_symm_isLambdaDPModIso
    [IsScalarTower R A M] [IsScalarTower R A N]
    {connM : A →ₗ[R] Module.End R M} {dM : M →ₗ[R] M}
    {connN : A →ₗ[R] Module.End R N} {dN : N →ₗ[R] N} {f : M →ₗ[A] N}
    (hf : IsLambdaDPModHom connM dM connN dN f) :
    IsLambdaDPModIso
      hf.isLambdaDPSubmodule_range.isPoissonSubmodule.restrict
      hf.isLambdaDPSubmodule_range.restrictDiff
      hf.isLambdaDPSubmodule_ker.isPoissonSubmodule.quotient
      hf.isLambdaDPSubmodule_ker.quotientDiff
      f.quotKerEquivRange.symm.toLinearMap :=
  IsLambdaDPModIso.symm_of_linearEquiv
    ((isLambdaDPModIso_iff _ _ _ _ _).mp hf.quotKerEquivRange_isLambdaDPModIso).1

end ModuleHomomorphisms

end Papers.arxiv_2411_03046
