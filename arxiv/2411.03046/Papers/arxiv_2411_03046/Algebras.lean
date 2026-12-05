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
public import Papers.arxiv_2411_03046.Defs

/-!
# Subalgebras, Opposite Algebras, Tensor Products, Quotients, and First Isomorphism Theorem

This module develops the structural constructions for `λ`-differential Poisson (`λ`-DP) and
modified `λ`-differential Poisson (`λ`-mDP) algebras in Section 2.1 of `arXiv:2411.03046v1`,
proved under standard Lean axioms:

- Restriction of `λ`-DP and `λ`-mDP algebra structures to `IsLambdaDPSubalgebra`s and the
  monomorphism property of subalgebra inclusions.
- Opposite `λ`-DP and `λ`-mDP algebra structures via bracket negation `(A, -B, d)` and via the
  canonical `MulOpposite` algebra `(Aᵐᵒᵖ, opPoissonBracket B, opLinearDiff d)`, together with the
  isomorphism `opCommAlgEquiv : A ≃ₐ[R] Aᵐᵒᵖ`.
- Tensor-product `λ`-DP and `λ`-mDP algebra structures on `A ⊗[R] B` equipped with
  `LinearMap.tensorPoisson` and `tensorLambdaDiffMap` / `tensorModLambdaDiffMap`, together with
  homomorphism properties of `Algebra.TensorProduct.includeLeft` and
  `Algebra.TensorProduct.includeRight`.
- Quotient `λ`-DP and `λ`-mDP algebra structures on `A ⧸ I` modulo `IsLambdaDPIdeal B d I` and the
  epimorphism property of `Ideal.Quotient.mkₐ R I`.
- Kernel ideal, range subalgebra, and the first isomorphism theorem `(A ⧸ ker f) ≃ₐ[R] f.range`
  as `λ`-DP and `λ`-mDP algebras for any `IsLambdaDPHom`.

## Main declarations

- `IsLambdaDP.restrictSubalgebra`, `IsModLambdaDP.restrictSubalgebra`,
  `IsLambdaDPSubalgebra.isLambdaDPHom_val`, `IsLambdaDPSubalgebra.isLambdaDPMono_val`
- `IsLambdaDP.neg`, `IsModLambdaDP.neg`, `opCommAlgEquiv`, `opPoissonBracket`, `opLinearDiff`,
  `IsLambdaDP.mulOpposite`, `IsModLambdaDP.mulOpposite`, `isLambdaDPIso_opCommAlgEquiv`
- `IsLambdaDiffBracket.tensor`, `IsModLambdaDiffBracket.tensor`, `IsLambdaDP.tensor`,
  `IsModLambdaDP.tensor`, `isLambdaDPHom_includeLeft`, `isLambdaDPHom_includeRight`,
  `isModLambdaDPHom_includeLeft`, `isModLambdaDPHom_includeRight`
- `IsLambdaDP.quotient`, `IsModLambdaDP.quotient`, `IsLambdaDPIdeal.isLambdaDPHom_mkₐ`,
  `IsLambdaDPIdeal.isLambdaDPEpi_mkₐ`
- `IsLambdaDPHom.isLambdaDPIdeal_ker`, `IsLambdaDPHom.isLambdaDPSubalgebra_map`,
  `IsLambdaDPHom.isLambdaDPSubalgebra_range`, `quotientKerAlgEquivRange`,
  `IsLambdaDPHom.isLambdaDPIso_quotientKerAlgEquivRange`

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Section 2.1 (`main.tex:645-660`): Subalgebras, ideals, and homomorphisms of `λ`-DP / `λ`-mDP
  algebras.
- Proposition 2.6, `\label{pro:oppo-alg}` (`main.tex:666-716`): Opposite `λ`-DP and `λ`-mDP
  algebra structures.
- Proposition 2.7, `\label{pro:Poi-tensor-alg}` (`main.tex:718-801`): Tensor product of `λ`-DP
  algebras.
- Proposition 2.8, `\label{pro:mPoi-tensor-alg}` (`main.tex:803-816`): Tensor product of `λ`-mDP
  algebras.
- Proposition 2.9, `\label{pro:Poi-quotient-alg}` (`main.tex:952-993`): Quotient `λ`-DP and
  `λ`-mDP algebras.
- Proposition 2.10, `\label{pro:i-iii}` (`main.tex:995-1052`): Kernel ideal, image subalgebra, and
  first isomorphism theorem `A / ker f ≅ im f`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Projection helpers and subalgebra restriction -/

section Subalgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Underlying Poisson bracket proof of a `λ`-DP algebra, proved under standard Lean axioms. -/
theorem IsLambdaDP.isPoissonBracket {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsLambdaDP lam B d) : B.IsPoissonBracket :=
  ((isLambdaDP_iff lam B d).mp h).1

private theorem IsLambdaDP.isLambdaDiffOp {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsLambdaDP lam B d) : IsLambdaDiffOp lam d :=
  ((isLambdaDP_iff lam B d).mp h).2.1

private theorem IsLambdaDP.isLambdaDiffBracket {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsLambdaDP lam B d) : IsLambdaDiffBracket lam B d :=
  ((isLambdaDP_iff lam B d).mp h).2.2

/-- Underlying Poisson bracket proof of a `λ`-mDP algebra, proved under standard Lean axioms. -/
theorem IsModLambdaDP.isPoissonBracket {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsModLambdaDP lam B d) : B.IsPoissonBracket :=
  ((isModLambdaDP_iff lam B d).mp h).1

private theorem IsModLambdaDP.isModLambdaDiffOp {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (h : IsModLambdaDP lam B d) : IsModLambdaDiffOp lam d :=
  ((isModLambdaDP_iff lam B d).mp h).2.1

private theorem IsModLambdaDP.isModLambdaDiffBracket {lam : R} {B : A →ₗ[R] A →ₗ[R] A}
    {d : A →ₗ[R] A} (h : IsModLambdaDP lam B d) : IsModLambdaDiffBracket lam B d :=
  ((isModLambdaDP_iff lam B d).mp h).2.2

/-- Underlying Poisson subalgebra condition of a `λ`-DP (or `λ`-mDP) subalgebra, proved under
standard Lean axioms. -/
theorem IsLambdaDPSubalgebra.isPoissonSubalgebra {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hS : IsLambdaDPSubalgebra B d S) : B.IsPoissonSubalgebra S :=
  ((isLambdaDPSubalgebra_iff B d S).mp hS).1

private theorem IsLambdaDPSubalgebra.map_mem {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hS : IsLambdaDPSubalgebra B d S) {x : A} (hx : x ∈ S) : d x ∈ S :=
  ((isLambdaDPSubalgebra_iff B d S).mp hS).2 x hx

/-- Underlying Poisson ideal condition of a `λ`-DP (or `λ`-mDP) ideal, proved under standard Lean
axioms. -/
theorem IsLambdaDPIdeal.isPoissonIdeal {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hI : IsLambdaDPIdeal B d I) : B.IsPoissonIdeal I :=
  ((isLambdaDPIdeal_iff B d I).mp hI).1

private theorem IsLambdaDPIdeal.map_mem {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hI : IsLambdaDPIdeal B d I) {x : A} (hx : x ∈ I) : d x ∈ I :=
  ((isLambdaDPIdeal_iff B d I).mp hI).2 x hx

/-- Restricting a `λ`-differential operator to an invariant subalgebra yields a `λ`-differential
operator, proved under standard Lean axioms. -/
theorem IsLambdaDiffOp.restrictSubalgebra {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hd : IsLambdaDiffOp lam d) (hS : IsLambdaDPSubalgebra B d S) :
    IsLambdaDiffOp lam hS.restrictDiff := by
  rw [isLambdaDiffOp_iff]
  refine ⟨Subtype.ext (by simp [hd.map_one]), fun x y ↦ Subtype.ext ?_⟩
  simp [hd.map_mul]

/-- Restricting a modified `λ`-differential operator to an invariant subalgebra yields a modified
`λ`-differential operator, proved under standard Lean axioms. -/
theorem IsModLambdaDiffOp.restrictSubalgebra {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hd : IsModLambdaDiffOp lam d) (hS : IsLambdaDPSubalgebra B d S) :
    IsModLambdaDiffOp lam hS.restrictDiff := by
  rw [isModLambdaDiffOp_iff]
  intro x y
  exact Subtype.ext (by simp [hd.map_mul])

/-- Restricting a `λ`-differential bracket pair `(B, d)` to `S` preserves `IsLambdaDiffBracket`,
proved under standard Lean axioms. -/
theorem IsLambdaDiffBracket.restrictSubalgebra {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hdB : IsLambdaDiffBracket lam B d) (hS : IsLambdaDPSubalgebra B d S) :
    IsLambdaDiffBracket lam (B.restrictSubalgebra S hS.isPoissonSubalgebra) hS.restrictDiff := by
  rw [isLambdaDiffBracket_iff]
  intro x y
  apply Subtype.ext
  have hxy := (isLambdaDiffBracket_iff lam B d).mp hdB x.1 y.1
  simpa using hxy

/-- Restricting a modified `λ`-differential bracket pair `(B, d)` to `S` preserves
`IsModLambdaDiffBracket`, proved under standard Lean axioms. -/
theorem IsModLambdaDiffBracket.restrictSubalgebra {lam : R} {B : A →ₗ[R] A →ₗ[R] A}
    {d : A →ₗ[R] A} {S : Subalgebra R A} (hdB : IsModLambdaDiffBracket lam B d)
    (hS : IsLambdaDPSubalgebra B d S) :
    IsModLambdaDiffBracket lam
      (B.restrictSubalgebra S hS.isPoissonSubalgebra) hS.restrictDiff := by
  rw [isModLambdaDiffBracket_iff]
  intro x y
  apply Subtype.ext
  have hxy := (isModLambdaDiffBracket_iff lam B d).mp hdB x.1 y.1
  simpa using hxy

/-- Every `λ`-DP subalgebra `S` of a `λ`-DP algebra `(A, B, d)` inherits a `λ`-DP algebra
structure, proved under standard Lean axioms. -/
theorem IsLambdaDP.restrictSubalgebra {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hDP : IsLambdaDP lam B d) (hS : IsLambdaDPSubalgebra B d S) :
    IsLambdaDP lam (B.restrictSubalgebra S hS.isPoissonSubalgebra) hS.restrictDiff := by
  rw [isLambdaDP_iff]
  exact ⟨hDP.isPoissonBracket.isPoissonBracket_restrictSubalgebra S hS.isPoissonSubalgebra,
    hDP.isLambdaDiffOp.restrictSubalgebra hS,
    hDP.isLambdaDiffBracket.restrictSubalgebra hS⟩

/-- Every `λ`-mDP subalgebra `S` of a `λ`-mDP algebra `(A, B, d)` inherits a `λ`-mDP algebra
structure, proved under standard Lean axioms. -/
theorem IsModLambdaDP.restrictSubalgebra {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hmDP : IsModLambdaDP lam B d) (hS : IsLambdaDPSubalgebra B d S) :
    IsModLambdaDP lam (B.restrictSubalgebra S hS.isPoissonSubalgebra) hS.restrictDiff := by
  rw [isModLambdaDP_iff]
  exact ⟨hmDP.isPoissonBracket.isPoissonBracket_restrictSubalgebra S hS.isPoissonSubalgebra,
    hmDP.isModLambdaDiffOp.restrictSubalgebra hS,
    hmDP.isModLambdaDiffBracket.restrictSubalgebra hS⟩

/-- The canonical inclusion `S.val : S →ₐ[R] A` of a `λ`-DP (or `λ`-mDP) subalgebra is a
`λ`-DP (or `λ`-mDP) algebra homomorphism, proved under standard Lean axioms. -/
theorem IsLambdaDPSubalgebra.isLambdaDPHom_val {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hS : IsLambdaDPSubalgebra B d S) :
    IsLambdaDPHom (B.restrictSubalgebra S hS.isPoissonSubalgebra) hS.restrictDiff B d S.val := by
  rw [isLambdaDPHom_iff]
  exact ⟨LinearMap.isPoissonAlgHom_subalgebra_val B S hS.isPoissonSubalgebra,
    (isLambdaDiffAlgHom_iff _ _ _).mpr fun x ↦ hS.coe_restrictDiff_apply x⟩

/-- The canonical inclusion `S.val : S →ₐ[R] A` of a `λ`-DP (or `λ`-mDP) subalgebra is a
`λ`-DP (or `λ`-mDP) algebra monomorphism, proved under standard Lean axioms. -/
theorem IsLambdaDPSubalgebra.isLambdaDPMono_val {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {S : Subalgebra R A} (hS : IsLambdaDPSubalgebra B d S) :
    IsLambdaDPMono (B.restrictSubalgebra S hS.isPoissonSubalgebra) hS.restrictDiff B d S.val :=
  (isLambdaDPMono_iff_injective _ _ _ _ _).mpr ⟨hS.isLambdaDPHom_val, Subtype.val_injective⟩

end Subalgebras

/-! ### 2. Opposite `λ`-DP and `λ`-mDP algebras -/

section OppositeAlgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Negating the bracket preserves `IsLambdaDiffBracket`, proved under standard Lean axioms. -/
theorem IsLambdaDiffBracket.neg {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hdB : IsLambdaDiffBracket lam B d) : IsLambdaDiffBracket lam (-B) d := by
  rw [isLambdaDiffBracket_iff]
  intro x y
  have hxy := (isLambdaDiffBracket_iff lam B d).mp hdB x y
  simp only [LinearMap.neg_apply, map_neg, hxy, smul_neg]
  abel

/-- Negating the bracket preserves `IsModLambdaDiffBracket`, proved under standard Lean axioms. -/
theorem IsModLambdaDiffBracket.neg {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hdB : IsModLambdaDiffBracket lam B d) : IsModLambdaDiffBracket lam (-B) d := by
  rw [isModLambdaDiffBracket_iff]
  intro x y
  have hxy := (isModLambdaDiffBracket_iff lam B d).mp hdB x y
  simp only [LinearMap.neg_apply, map_neg, hxy, smul_neg]
  abel

/-- For any `λ`-DP algebra `(A, B, d)`, negating the Poisson bracket while keeping multiplication
and `d` unchanged gives the opposite `λ`-DP algebra `(A, -B, d)`, proved under standard Lean
axioms. -/
theorem IsLambdaDP.neg {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hDP : IsLambdaDP lam B d) : IsLambdaDP lam (-B) d :=
  (isLambdaDP_iff lam (-B) d).mpr
    ⟨hDP.isPoissonBracket.neg, hDP.isLambdaDiffOp, hDP.isLambdaDiffBracket.neg⟩

/-- For any `λ`-mDP algebra `(A, B, d)`, negating the Poisson bracket while keeping multiplication
and `d` unchanged gives the opposite `λ`-mDP algebra `(A, -B, d)`, proved under standard Lean
axioms. -/
theorem IsModLambdaDP.neg {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hmDP : IsModLambdaDP lam B d) : IsModLambdaDP lam (-B) d :=
  (isModLambdaDP_iff lam (-B) d).mpr
    ⟨hmDP.isPoissonBracket.neg, hmDP.isModLambdaDiffOp, hmDP.isModLambdaDiffBracket.neg⟩

section
variable (R A)

/-- Canonical `R`-algebra equivalence `A ≃ₐ[R] Aᵐᵒᵖ` for any commutative `R`-algebra `A`,
identifying `a ·_{op} b = b * a = a * b`. -/
def opCommAlgEquiv : A ≃ₐ[R] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
  map_mul' a b := by simp [← MulOpposite.op_mul, mul_comm]
  map_add' := MulOpposite.op_add
  commutes' _ := rfl

/-- Definitional unfolding of `opCommAlgEquiv` on elements. -/
theorem opCommAlgEquiv_def (a : A) : opCommAlgEquiv R A a = MulOpposite.op a := by rfl

/-- Forward evaluation of `opCommAlgEquiv`. -/
@[simp, grind =]
theorem opCommAlgEquiv_apply (a : A) : opCommAlgEquiv R A a = MulOpposite.op a := by rfl

/-- Inverse evaluation of `opCommAlgEquiv`. -/
@[simp, grind =]
theorem opCommAlgEquiv_symm_apply (x : Aᵐᵒᵖ) :
    (opCommAlgEquiv R A).symm x = MulOpposite.unop x := by rfl

end

/-- Opposite `R`-bilinear bracket on `Aᵐᵒᵖ` sending `(op a, op b) ↦ op (-B a b)`. -/
def opPoissonBracket (B : A →ₗ[R] A →ₗ[R] A) : Aᵐᵒᵖ →ₗ[R] Aᵐᵒᵖ →ₗ[R] Aᵐᵒᵖ :=
  LinearMap.compl₁₂
    (LinearMap.compr₂ (-B) (opCommAlgEquiv R A).toLinearMap)
    (opCommAlgEquiv R A).symm.toLinearMap
    (opCommAlgEquiv R A).symm.toLinearMap

/-- Definitional unfolding of `opPoissonBracket`. -/
theorem opPoissonBracket_def (B : A →ₗ[R] A →ₗ[R] A) :
    opPoissonBracket B =
      LinearMap.compl₁₂
        (LinearMap.compr₂ (-B) (opCommAlgEquiv R A).toLinearMap)
        (opCommAlgEquiv R A).symm.toLinearMap
        (opCommAlgEquiv R A).symm.toLinearMap := by rfl

/-- Evaluation of `opPoissonBracket` on `MulOpposite.op` elements. -/
@[simp, grind =]
theorem opPoissonBracket_op (B : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    opPoissonBracket B (MulOpposite.op a) (MulOpposite.op b) = MulOpposite.op (-B a b) := by rfl

/-- Opposite `R`-linear differential operator on `Aᵐᵒᵖ` sending `op a ↦ op (d a)`. -/
def opLinearDiff (d : A →ₗ[R] A) : Aᵐᵒᵖ →ₗ[R] Aᵐᵒᵖ :=
  (opCommAlgEquiv R A).toLinearMap ∘ₗ d ∘ₗ (opCommAlgEquiv R A).symm.toLinearMap

/-- Definitional unfolding of `opLinearDiff`. -/
theorem opLinearDiff_def (d : A →ₗ[R] A) :
    opLinearDiff d =
      (opCommAlgEquiv R A).toLinearMap ∘ₗ d ∘ₗ (opCommAlgEquiv R A).symm.toLinearMap := by rfl

/-- Evaluation of `opLinearDiff` on `MulOpposite.op` elements. -/
@[simp, grind =]
theorem opLinearDiff_op (d : A →ₗ[R] A) (a : A) :
    opLinearDiff d (MulOpposite.op a) = MulOpposite.op (d a) := by rfl

/-- The canonical equivalence `opCommAlgEquiv R A : A ≃ₐ[R] Aᵐᵒᵖ` is a `λ`-DP (and `λ`-mDP)
algebra isomorphism between `(A, -B, d)` and `(Aᵐᵒᵖ, opPoissonBracket B, opLinearDiff d)`, proved
under standard Lean axioms. -/
theorem isLambdaDPIso_opCommAlgEquiv (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsLambdaDPIso (-B) d (opPoissonBracket B) (opLinearDiff d) (opCommAlgEquiv R A).toAlgHom := by
  rw [isLambdaDPIso_iff, isLambdaDPHom_iff]
  exact ⟨⟨(LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun _ _ ↦ rfl,
    (isLambdaDiffAlgHom_iff _ _ _).mpr fun _ ↦ rfl⟩, (opCommAlgEquiv R A).bijective⟩

/-- For any `λ`-DP algebra `(A, B, d)`, `(Aᵐᵒᵖ, opPoissonBracket B, opLinearDiff d)` is a `λ`-DP
algebra, proved under standard Lean axioms. -/
theorem IsLambdaDP.mulOpposite {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hDP : IsLambdaDP lam B d) : IsLambdaDP lam (opPoissonBracket B) (opLinearDiff d) := by
  have hneg := hDP.neg
  rw [isLambdaDP_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.isPoissonBracket_iff]
    refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
      simp [hDP.isPoissonBracket.apply_self]
    · obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
      obtain ⟨c, rfl⟩ := MulOpposite.op_surjective z
      simpa [← MulOpposite.op_add] using
        congrArg MulOpposite.op (hneg.isPoissonBracket.jacobi a b c)
    · obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
      obtain ⟨c, rfl⟩ := MulOpposite.op_surjective z
      simp only [← MulOpposite.op_mul, mul_comm c b, opPoissonBracket_op,
        hDP.isPoissonBracket.leibniz_right, neg_add, ← MulOpposite.op_add, mul_neg, mul_comm]
  · rw [isLambdaDiffOp_iff]
    refine ⟨?_, fun x y ↦ ?_⟩
    · rw [← MulOpposite.op_one, opLinearDiff_op, hDP.isLambdaDiffOp.map_one, MulOpposite.op_zero]
    · obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
      simp only [← MulOpposite.op_mul, opLinearDiff_op, hDP.isLambdaDiffOp.map_mul,
        ← MulOpposite.op_smul, ← MulOpposite.op_add]
      apply congrArg MulOpposite.op
      abel
  · rw [isLambdaDiffBracket_iff]
    intro x y
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
    have hab := (isLambdaDiffBracket_iff lam (-B) d).mp hneg.isLambdaDiffBracket a b
    simp only [LinearMap.neg_apply, map_neg] at hab
    rw [← map_neg d (B a b)] at hab
    simp only [opPoissonBracket_op, opLinearDiff_op, ← MulOpposite.op_smul, ← MulOpposite.op_add]
    exact congrArg MulOpposite.op hab

/-- For any `λ`-mDP algebra `(A, B, d)`, `(Aᵐᵒᵖ, opPoissonBracket B, opLinearDiff d)` is a `λ`-mDP
algebra, proved under standard Lean axioms. -/
theorem IsModLambdaDP.mulOpposite {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hmDP : IsModLambdaDP lam B d) : IsModLambdaDP lam (opPoissonBracket B) (opLinearDiff d) := by
  rw [isModLambdaDP_iff_add_smul_id]
  have hshift : opLinearDiff d + lam • LinearMap.id = opLinearDiff (d + lam • LinearMap.id) := by
    ext x
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
    simp [MulOpposite.op_add, MulOpposite.op_smul]
  rw [hshift]
  exact ((isModLambdaDP_iff_add_smul_id lam B d).mp hmDP).mulOpposite

end OppositeAlgebras

/-! ### 3. Tensor products of `λ`-DP and `λ`-mDP algebras -/

section TensorAlgebras

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Tensor-product compatibility `IsLambdaDiffBracket` of `tensorLambdaDiffMap lam dA dB` with
`LinearMap.tensorPoisson BA BB` on `A ⊗[R] B`, proved under standard Lean axioms. -/
theorem IsLambdaDiffBracket.tensor {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hdA : IsLambdaDiffOp lam dA) (hdB : IsLambdaDiffOp lam dB)
    (hBA : IsLambdaDiffBracket lam BA dA) (hBB : IsLambdaDiffBracket lam BB dB) :
    IsLambdaDiffBracket lam (LinearMap.tensorPoisson BA BB) (tensorLambdaDiffMap lam dA dB) := by
  rw [isLambdaDiffBracket_iff]
  have hBA' := (isLambdaDiffBracket_iff lam BA dA).mp hBA
  have hBB' := (isLambdaDiffBracket_iff lam BB dB).mp hBB
  intro x y
  induction x using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      simp only [LinearMap.tensorPoisson_tmul, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, tensorLambdaDiffMap_tmul, hBA', hBB', hdA.map_mul, hdB.map_mul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add, smul_smul, smul_mul_assoc, mul_smul_comm]
      have h3 : lam * (lam * lam) = lam * lam * lam := by ring
      simp only [h3]
      abel
    | add y₁ y₂ ihy₁ ihy₂ =>
      simp only [map_add, ihy₁, ihy₂, smul_add]
      abel
  | add x₁ x₂ ihx₁ ihx₂ =>
    simp only [map_add, LinearMap.add_apply, ihx₁, ihx₂, smul_add]
    abel

/-- Tensor-product compatibility `IsModLambdaDiffBracket` of `tensorModLambdaDiffMap lam dA dB`
with `LinearMap.tensorPoisson BA BB` on `A ⊗[R] B`, proved under standard Lean axioms. -/
theorem IsModLambdaDiffBracket.tensor {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hdA : IsModLambdaDiffOp lam dA) (hdB : IsModLambdaDiffOp lam dB)
    (hBA : IsModLambdaDiffBracket lam BA dA) (hBB : IsModLambdaDiffBracket lam BB dB) :
    IsModLambdaDiffBracket lam
      (LinearMap.tensorPoisson BA BB) (tensorModLambdaDiffMap lam dA dB) := by
  rw [isModLambdaDiffBracket_iff_add_smul_id, tensorModLambdaDiffMap_add_smul_id]
  exact IsLambdaDiffBracket.tensor
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA)
    ((isModLambdaDiffOp_iff_add_smul_id lam dB).mp hdB)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BA dA).mp hBA)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BB dB).mp hBB)

/-- The tensor product `(A ⊗[R] B, LinearMap.tensorPoisson BA BB, tensorLambdaDiffMap lam dA dB)`
of two `λ`-DP algebras is a `λ`-DP algebra, proved under standard Lean axioms. -/
theorem IsLambdaDP.tensor {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hA : IsLambdaDP lam BA dA) (hB : IsLambdaDP lam BB dB) :
    IsLambdaDP lam (LinearMap.tensorPoisson BA BB) (tensorLambdaDiffMap lam dA dB) :=
  (isLambdaDP_iff _ _ _).mpr
    ⟨hA.isPoissonBracket.tensorPoisson hB.isPoissonBracket,
      hA.isLambdaDiffOp.tensor hB.isLambdaDiffOp,
      IsLambdaDiffBracket.tensor hA.isLambdaDiffOp hB.isLambdaDiffOp
        hA.isLambdaDiffBracket hB.isLambdaDiffBracket⟩

/-- The tensor product
`(A ⊗[R] B, LinearMap.tensorPoisson BA BB, tensorModLambdaDiffMap lam dA dB)` of two `λ`-mDP
algebras is a `λ`-mDP algebra, proved under standard Lean axioms. -/
theorem IsModLambdaDP.tensor {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hA : IsModLambdaDP lam BA dA) (hB : IsModLambdaDP lam BB dB) :
    IsModLambdaDP lam (LinearMap.tensorPoisson BA BB) (tensorModLambdaDiffMap lam dA dB) :=
  (isModLambdaDP_iff _ _ _).mpr
    ⟨hA.isPoissonBracket.tensorPoisson hB.isPoissonBracket,
      hA.isModLambdaDiffOp.tensor hB.isModLambdaDiffOp,
      IsModLambdaDiffBracket.tensor hA.isModLambdaDiffOp hB.isModLambdaDiffOp
        hA.isModLambdaDiffBracket hB.isModLambdaDiffBracket⟩

/-- Left tensor-factor inclusion `Algebra.TensorProduct.includeLeft` is a `λ`-DP algebra
homomorphism into `(A ⊗[R] B, LinearMap.tensorPoisson BA BB, tensorLambdaDiffMap lam dA dB)`,
proved under standard Lean axioms. -/
theorem isLambdaDPHom_includeLeft {lam : R} (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hBB : BB.IsPoissonBracket) (hdB : IsLambdaDiffOp lam dB) :
    IsLambdaDPHom BA dA (LinearMap.tensorPoisson BA BB) (tensorLambdaDiffMap lam dA dB)
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) := by
  rw [isLambdaDPHom_iff]
  refine ⟨LinearMap.isPoissonAlgHom_includeLeft BA hBB, (isLambdaDiffAlgHom_iff _ _ _).mpr ?_⟩
  intro a
  simp [hdB.map_one]

/-- Right tensor-factor inclusion `Algebra.TensorProduct.includeRight` is a `λ`-DP algebra
homomorphism into `(A ⊗[R] B, LinearMap.tensorPoisson BA BB, tensorLambdaDiffMap lam dA dB)`,
proved under standard Lean axioms. -/
theorem isLambdaDPHom_includeRight {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    (hBA : BA.IsPoissonBracket) (hdA : IsLambdaDiffOp lam dA)
    (BB : B →ₗ[R] B →ₗ[R] B) (dB : B →ₗ[R] B) :
    IsLambdaDPHom BB dB (LinearMap.tensorPoisson BA BB) (tensorLambdaDiffMap lam dA dB)
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) := by
  rw [isLambdaDPHom_iff]
  refine ⟨LinearMap.isPoissonAlgHom_includeRight hBA BB, (isLambdaDiffAlgHom_iff _ _ _).mpr ?_⟩
  intro b
  simp [hdA.map_one]

/-- Left tensor-factor inclusion `Algebra.TensorProduct.includeLeft` is a `λ`-mDP algebra
homomorphism into `(A ⊗[R] B, LinearMap.tensorPoisson BA BB, tensorModLambdaDiffMap lam dA dB)`
(since `dB 1 = -(lam • 1)` cancels `+ lam • (a ⊗ₜ 1)`), proved under standard Lean axioms. -/
theorem isModLambdaDPHom_includeLeft {lam : R} (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hBB : BB.IsPoissonBracket) (hdB : IsModLambdaDiffOp lam dB) :
    IsLambdaDPHom BA dA (LinearMap.tensorPoisson BA BB) (tensorModLambdaDiffMap lam dA dB)
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) := by
  rw [isLambdaDPHom_iff]
  refine ⟨LinearMap.isPoissonAlgHom_includeLeft BA hBB, (isLambdaDiffAlgHom_iff _ _ _).mpr ?_⟩
  intro a
  simp only [Algebra.TensorProduct.includeLeft_apply, tensorModLambdaDiffMap_tmul, hdB.map_one,
    TensorProduct.tmul_neg, TensorProduct.tmul_smul]
  abel

/-- Right tensor-factor inclusion `Algebra.TensorProduct.includeRight` is a `λ`-mDP algebra
homomorphism into `(A ⊗[R] B, LinearMap.tensorPoisson BA BB, tensorModLambdaDiffMap lam dA dB)`
(since `dA 1 = -(lam • 1)` cancels `+ lam • (1 ⊗ₜ b)`), proved under standard Lean axioms. -/
theorem isModLambdaDPHom_includeRight {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    (hBA : BA.IsPoissonBracket) (hdA : IsModLambdaDiffOp lam dA)
    (BB : B →ₗ[R] B →ₗ[R] B) (dB : B →ₗ[R] B) :
    IsLambdaDPHom BB dB (LinearMap.tensorPoisson BA BB) (tensorModLambdaDiffMap lam dA dB)
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) := by
  rw [isLambdaDPHom_iff]
  refine ⟨LinearMap.isPoissonAlgHom_includeRight hBA BB, (isLambdaDiffAlgHom_iff _ _ _).mpr ?_⟩
  intro b
  simp only [Algebra.TensorProduct.includeRight_apply, tensorModLambdaDiffMap_tmul, hdA.map_one,
    TensorProduct.neg_tmul, TensorProduct.smul_tmul']
  abel

end TensorAlgebras

/-! ### 4. Quotient `λ`-DP and `λ`-mDP algebras -/

section QuotientAlgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Induced `λ`-differential operator on `A ⧸ I` modulo an invariant ideal, proved under standard
Lean axioms. -/
theorem IsLambdaDiffOp.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hd : IsLambdaDiffOp lam d) (hI : IsLambdaDPIdeal B d I) :
    IsLambdaDiffOp lam hI.quotientDiff := by
  rw [isLambdaDiffOp_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · change hI.quotientDiff (Ideal.Quotient.mk I 1) = 0
    rw [hI.quotientDiff_mk, hd.map_one, map_zero]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change hI.quotientDiff (Ideal.Quotient.mk I (a * b)) = _
    rw [hI.quotientDiff_mk, hI.quotientDiff_mk, hI.quotientDiff_mk, hd.map_mul,
      ← Ideal.Quotient.mkₐ_eq_mk R I, map_add, map_add, map_smul]
    simp only [_root_.map_mul]

/-- Induced modified `λ`-differential operator on `A ⧸ I` modulo an invariant ideal, proved under
standard Lean axioms. -/
theorem IsModLambdaDiffOp.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hd : IsModLambdaDiffOp lam d) (hI : IsLambdaDPIdeal B d I) :
    IsModLambdaDiffOp lam hI.quotientDiff := by
  rw [isModLambdaDiffOp_iff]
  intro x y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  change hI.quotientDiff (Ideal.Quotient.mk I (a * b)) = _
  rw [hI.quotientDiff_mk, hI.quotientDiff_mk, hI.quotientDiff_mk, hd.map_mul,
    ← Ideal.Quotient.mkₐ_eq_mk R I, map_add, map_add, map_smul]
  simp only [_root_.map_mul]

/-- Induced `λ`-differential bracket compatibility on `A ⧸ I`, proved under standard Lean
axioms. -/
theorem IsLambdaDiffBracket.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hB : B.IsPoissonBracket) (hdB : IsLambdaDiffBracket lam B d)
    (hI : IsLambdaDPIdeal B d I) :
    IsLambdaDiffBracket lam (hB.quotient I hI.isPoissonIdeal) hI.quotientDiff := by
  rw [isLambdaDiffBracket_iff]
  intro x y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hab := (isLambdaDiffBracket_iff lam B d).mp hdB a b
  simp only [hI.quotientDiff_mk, LinearMap.IsPoissonBracket.quotient_mk_mk, hab]
  rw [← Ideal.Quotient.mkₐ_eq_mk R I, map_add, map_add, map_smul, Ideal.Quotient.mkₐ_eq_mk]

/-- Induced modified `λ`-differential bracket compatibility on `A ⧸ I`, proved under standard Lean
axioms. -/
theorem IsModLambdaDiffBracket.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hB : B.IsPoissonBracket) (hdB : IsModLambdaDiffBracket lam B d)
    (hI : IsLambdaDPIdeal B d I) :
    IsModLambdaDiffBracket lam (hB.quotient I hI.isPoissonIdeal) hI.quotientDiff := by
  rw [isModLambdaDiffBracket_iff]
  intro x y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hab := (isModLambdaDiffBracket_iff lam B d).mp hdB a b
  simp only [hI.quotientDiff_mk, LinearMap.IsPoissonBracket.quotient_mk_mk, hab]
  rw [← Ideal.Quotient.mkₐ_eq_mk R I, map_add, map_add, map_smul, Ideal.Quotient.mkₐ_eq_mk]

/-- For any `λ`-DP algebra `(A, B, d)` and `λ`-DP ideal `I`, the quotient `A ⧸ I` equipped with
`hDP.isPoissonBracket.quotient I hI.isPoissonIdeal` and `hI.quotientDiff` is a `λ`-DP algebra,
proved under standard Lean axioms. -/
theorem IsLambdaDP.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A} {I : Ideal A}
    (hDP : IsLambdaDP lam B d) (hI : IsLambdaDPIdeal B d I) :
    IsLambdaDP lam (hDP.isPoissonBracket.quotient I hI.isPoissonIdeal) hI.quotientDiff :=
  (isLambdaDP_iff _ _ _).mpr
    ⟨hDP.isPoissonBracket.isPoissonBracket_quotient I hI.isPoissonIdeal,
      hDP.isLambdaDiffOp.quotient hI,
      hDP.isLambdaDiffBracket.quotient hDP.isPoissonBracket hI⟩

/-- For any `λ`-mDP algebra `(A, B, d)` and `λ`-mDP ideal `I`, the quotient `A ⧸ I` equipped with
`hmDP.isPoissonBracket.quotient I hI.isPoissonIdeal` and `hI.quotientDiff` is a `λ`-mDP algebra,
proved under standard Lean axioms. -/
theorem IsModLambdaDP.quotient {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A} {I : Ideal A}
    (hmDP : IsModLambdaDP lam B d) (hI : IsLambdaDPIdeal B d I) :
    IsModLambdaDP lam (hmDP.isPoissonBracket.quotient I hI.isPoissonIdeal) hI.quotientDiff :=
  (isModLambdaDP_iff _ _ _).mpr
    ⟨hmDP.isPoissonBracket.isPoissonBracket_quotient I hI.isPoissonIdeal,
      hmDP.isModLambdaDiffOp.quotient hI,
      hmDP.isModLambdaDiffBracket.quotient hmDP.isPoissonBracket hI⟩

/-- The canonical quotient `R`-algebra map `Ideal.Quotient.mkₐ R I` intertwines `d` with
`hI.quotientDiff`, proved under standard Lean axioms. -/
theorem IsLambdaDPIdeal.isLambdaDiffAlgHom_mkₐ {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hI : IsLambdaDPIdeal B d I) :
    IsLambdaDiffAlgHom d hI.quotientDiff (Ideal.Quotient.mkₐ R I) :=
  (isLambdaDiffAlgHom_iff _ _ _).mpr fun a ↦ by simp

/-- The canonical quotient `R`-algebra map `Ideal.Quotient.mkₐ R I` is a `λ`-DP (or `λ`-mDP)
algebra homomorphism onto `A ⧸ I`, proved under standard Lean axioms. -/
theorem IsLambdaDPIdeal.isLambdaDPHom_mkₐ {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hB : B.IsPoissonBracket) (hI : IsLambdaDPIdeal B d I) :
    IsLambdaDPHom B d (hB.quotient I hI.isPoissonIdeal) hI.quotientDiff
      (Ideal.Quotient.mkₐ R I) :=
  (isLambdaDPHom_iff _ _ _ _ _).mpr
    ⟨hB.isPoissonAlgHom_mkₐ I hI.isPoissonIdeal, hI.isLambdaDiffAlgHom_mkₐ⟩

/-- The canonical quotient `R`-algebra map `Ideal.Quotient.mkₐ R I` is a `λ`-DP (or `λ`-mDP)
algebra epimorphism onto `A ⧸ I`, proved under standard Lean axioms. -/
theorem IsLambdaDPIdeal.isLambdaDPEpi_mkₐ {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    {I : Ideal A} (hB : B.IsPoissonBracket) (hI : IsLambdaDPIdeal B d I) :
    IsLambdaDPEpi B d (hB.quotient I hI.isPoissonIdeal) hI.quotientDiff
      (Ideal.Quotient.mkₐ R I) :=
  (isLambdaDPEpi_iff_surjective _ _ _ _ _).mpr
    ⟨hI.isLambdaDPHom_mkₐ hB, Ideal.Quotient.mk_surjective⟩

end QuotientAlgebras

/-! ### 5. Kernel ideal, image subalgebra, and the first isomorphism theorem -/

section HomomorphismTheorems

variable {R A B' : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']

private theorem IsLambdaDPHom.isPoissonAlgHom {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hf : IsLambdaDPHom BA dA BB dB f) : LinearMap.IsPoissonAlgHom BA BB f :=
  ((isLambdaDPHom_iff BA dA BB dB f).mp hf).1

private theorem IsLambdaDPHom.isLambdaDiffAlgHom {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hf : IsLambdaDPHom BA dA BB dB f) : IsLambdaDiffAlgHom dA dB f :=
  ((isLambdaDPHom_iff BA dA BB dB f).mp hf).2

/-- Preimage of a `λ`-DP (or `λ`-mDP) ideal along a `λ`-DP (or `λ`-mDP) homomorphism is a `λ`-DP
(or `λ`-mDP) ideal, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.isLambdaDPIdeal_comap {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hf : IsLambdaDPHom BA dA BB dB f) {J : Ideal B'} (hJ : IsLambdaDPIdeal BB dB J) :
    IsLambdaDPIdeal BA dA (J.comap f.toRingHom) := by
  rw [isLambdaDPIdeal_iff]
  refine ⟨hf.isPoissonAlgHom.isPoissonIdeal_comap hJ.isPoissonIdeal, fun x hx ↦ ?_⟩
  rw [Ideal.mem_comap] at hx ⊢
  change f (dA x) ∈ J
  rw [(isLambdaDiffAlgHom_iff dA dB f).mp hf.isLambdaDiffAlgHom x]
  exact hJ.map_mem hx

/-- The kernel `RingHom.ker f.toRingHom` of any `λ`-DP (or `λ`-mDP) algebra homomorphism `f` is a
`λ`-DP (or `λ`-mDP) ideal, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.isLambdaDPIdeal_ker {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hf : IsLambdaDPHom BA dA BB dB f) :
    IsLambdaDPIdeal BA dA (RingHom.ker f.toRingHom) :=
  hf.isLambdaDPIdeal_comap (isLambdaDPIdeal_bot BB dB)

/-- Image `S.map f` of a `λ`-DP (or `λ`-mDP) subalgebra along a `λ`-DP (or `λ`-mDP) homomorphism
is a `λ`-DP (or `λ`-mDP) subalgebra, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.isLambdaDPSubalgebra_map {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hf : IsLambdaDPHom BA dA BB dB f) {S : Subalgebra R A}
    (hS : IsLambdaDPSubalgebra BA dA S) :
    IsLambdaDPSubalgebra BB dB (S.map f) := by
  rw [isLambdaDPSubalgebra_iff]
  refine ⟨hf.isPoissonAlgHom.isPoissonSubalgebra_map hS.isPoissonSubalgebra, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  change dB (f a) ∈ S.map f
  rw [← (isLambdaDiffAlgHom_iff dA dB f).mp hf.isLambdaDiffAlgHom a]
  exact ⟨dA a, hS.map_mem ha, rfl⟩

/-- Preimage `T.comap f` of a `λ`-DP (or `λ`-mDP) subalgebra along a `λ`-DP (or `λ`-mDP)
homomorphism is a `λ`-DP (or `λ`-mDP) subalgebra, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.isLambdaDPSubalgebra_comap {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hf : IsLambdaDPHom BA dA BB dB f) {T : Subalgebra R B'}
    (hT : IsLambdaDPSubalgebra BB dB T) :
    IsLambdaDPSubalgebra BA dA (T.comap f) := by
  rw [isLambdaDPSubalgebra_iff]
  refine ⟨hf.isPoissonAlgHom.isPoissonSubalgebra_comap hT.isPoissonSubalgebra, fun a ha ↦ ?_⟩
  rw [Subalgebra.mem_comap] at ha ⊢
  rw [(isLambdaDiffAlgHom_iff dA dB f).mp hf.isLambdaDiffAlgHom a]
  exact hT.map_mem ha

/-- The range `f.range` of any `λ`-DP (or `λ`-mDP) algebra homomorphism `f : A →ₐ[R] B'` is a
`λ`-DP (or `λ`-mDP) subalgebra of `B'`, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.isLambdaDPSubalgebra_range {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hf : IsLambdaDPHom BA dA BB dB f) :
    IsLambdaDPSubalgebra BB dB f.range := by
  rw [isLambdaDPSubalgebra_iff, LinearMap.isPoissonSubalgebra_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨BA a b, ?_⟩
    change f (BA a b) = BB (f a) (f b)
    exact (LinearMap.isPoissonAlgHom_iff BA BB f).mp hf.isPoissonAlgHom a b
  · rintro _ ⟨a, rfl⟩
    exact ⟨dA a, (isLambdaDiffAlgHom_iff dA dB f).mp hf.isLambdaDiffAlgHom a⟩

private def quotientKerToRange (f : A →ₐ[R] B') :
    (A ⧸ RingHom.ker f.toRingHom) →ₐ[R] f.range :=
  Ideal.Quotient.liftₐ (RingHom.ker f.toRingHom) f.rangeRestrict fun _ ha ↦
    Subtype.ext (RingHom.mem_ker.mp ha)

private theorem bijective_quotientKerToRange (f : A →ₐ[R] B') :
    Function.Bijective (quotientKerToRange f) := by
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hab : f a = f b := congrArg Subtype.val hxy
    rw [Ideal.Quotient.eq]
    exact RingHom.mem_ker.mpr (by simp [map_sub, hab])
  · rintro ⟨_, a, rfl⟩
    exact ⟨Ideal.Quotient.mk (RingHom.ker f.toRingHom) a, rfl⟩

/-- Canonical `R`-algebra equivalence `(A ⧸ RingHom.ker f.toRingHom) ≃ₐ[R] f.range` from the first
isomorphism theorem for `R`-algebras. -/
noncomputable def quotientKerAlgEquivRange (f : A →ₐ[R] B') :
    (A ⧸ RingHom.ker f.toRingHom) ≃ₐ[R] f.range :=
  AlgEquiv.ofBijective (quotientKerToRange f) (bijective_quotientKerToRange f)

/-- Definitional characterization of `quotientKerAlgEquivRange` on quotient cosets. -/
theorem quotientKerAlgEquivRange_def (f : A →ₐ[R] B') (a : A) :
    quotientKerAlgEquivRange f (Ideal.Quotient.mk (RingHom.ker f.toRingHom) a) =
      f.rangeRestrict a := by rfl

/-- Evaluation of `quotientKerAlgEquivRange` on quotient cosets coerced to `B'`. -/
theorem coe_quotientKerAlgEquivRange_mk (f : A →ₐ[R] B') (a : A) :
    (quotientKerAlgEquivRange f (Ideal.Quotient.mk (RingHom.ker f.toRingHom) a) : B') = f a := by
  rfl

/-- First isomorphism theorem for `λ`-DP and `λ`-mDP algebras: for any `λ`-DP (or `λ`-mDP)
homomorphism `f : A →ₐ[R] B'` out of a Poisson algebra `(A, BA)`, the canonical `R`-algebra
equivalence `quotientKerAlgEquivRange f : (A ⧸ RingHom.ker f.toRingHom) ≃ₐ[R] f.range` is an
`IsLambdaDPIso`, proved under standard Lean axioms. -/
theorem IsLambdaDPHom.isLambdaDPIso_quotientKerAlgEquivRange {BA : A →ₗ[R] A →ₗ[R] A}
    {dA : A →ₗ[R] A} {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hBA : BA.IsPoissonBracket) (hf : IsLambdaDPHom BA dA BB dB f) :
    IsLambdaDPIso
      (hBA.quotient (RingHom.ker f.toRingHom) hf.isLambdaDPIdeal_ker.isPoissonIdeal)
      hf.isLambdaDPIdeal_ker.quotientDiff
      (BB.restrictSubalgebra f.range hf.isLambdaDPSubalgebra_range.isPoissonSubalgebra)
      hf.isLambdaDPSubalgebra_range.restrictDiff
      (quotientKerAlgEquivRange f).toAlgHom := by
  rw [isLambdaDPIso_iff, isLambdaDPHom_iff]
  refine ⟨⟨(LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun x y ↦ ?_,
    (isLambdaDiffAlgHom_iff _ _ _).mpr fun x ↦ ?_⟩, (quotientKerAlgEquivRange f).bijective⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Subtype.ext
    rw [AlgEquiv.coe_toAlgHom, LinearMap.IsPoissonBracket.quotient_mk_mk,
      LinearMap.coe_restrictSubalgebra_apply, coe_quotientKerAlgEquivRange_mk,
      coe_quotientKerAlgEquivRange_mk, coe_quotientKerAlgEquivRange_mk]
    exact (LinearMap.isPoissonAlgHom_iff BA BB f).mp hf.isPoissonAlgHom a b
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Subtype.ext
    rw [AlgEquiv.coe_toAlgHom, IsLambdaDPIdeal.quotientDiff_mk,
      IsLambdaDPSubalgebra.coe_restrictDiff_apply, coe_quotientKerAlgEquivRange_mk,
      coe_quotientKerAlgEquivRange_mk]
    exact (isLambdaDiffAlgHom_iff dA dB f).mp hf.isLambdaDiffAlgHom a

/-- First isomorphism theorem specialized to `λ`-DP algebras, proved under standard Lean
axioms. -/
theorem IsLambdaDP.isLambdaDPIso_quotientKerAlgEquivRange {lam : R} {BA : A →ₗ[R] A →ₗ[R] A}
    {dA : A →ₗ[R] A} {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hA : IsLambdaDP lam BA dA) (hf : IsLambdaDPHom BA dA BB dB f) :
    IsLambdaDPIso
      (hA.isPoissonBracket.quotient (RingHom.ker f.toRingHom)
        hf.isLambdaDPIdeal_ker.isPoissonIdeal)
      hf.isLambdaDPIdeal_ker.quotientDiff
      (BB.restrictSubalgebra f.range hf.isLambdaDPSubalgebra_range.isPoissonSubalgebra)
      hf.isLambdaDPSubalgebra_range.restrictDiff
      (quotientKerAlgEquivRange f).toAlgHom :=
  hf.isLambdaDPIso_quotientKerAlgEquivRange hA.isPoissonBracket

/-- First isomorphism theorem specialized to `λ`-mDP algebras, proved under standard Lean
axioms. -/
theorem IsModLambdaDP.isLambdaDPIso_quotientKerAlgEquivRange {lam : R} {BA : A →ₗ[R] A →ₗ[R] A}
    {dA : A →ₗ[R] A} {BB : B' →ₗ[R] B' →ₗ[R] B'} {dB : B' →ₗ[R] B'} {f : A →ₐ[R] B'}
    (hA : IsModLambdaDP lam BA dA) (hf : IsLambdaDPHom BA dA BB dB f) :
    IsLambdaDPIso
      (hA.isPoissonBracket.quotient (RingHom.ker f.toRingHom)
        hf.isLambdaDPIdeal_ker.isPoissonIdeal)
      hf.isLambdaDPIdeal_ker.quotientDiff
      (BB.restrictSubalgebra f.range hf.isLambdaDPSubalgebra_range.isPoissonSubalgebra)
      hf.isLambdaDPSubalgebra_range.restrictDiff
      (quotientKerAlgEquivRange f).toAlgHom :=
  hf.isLambdaDPIso_quotientKerAlgEquivRange hA.isPoissonBracket

end HomomorphismTheorems

end Papers.arxiv_2411_03046
