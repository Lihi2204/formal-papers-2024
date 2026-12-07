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
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2411_03046.EnvelopingDefs

/-!
# Opposite and Tensor-Product Enveloping Algebras of Weighted Differential Poisson Algebras

Building on `Papers.arxiv_2411_03046.EnvelopingDefs` and
`PaperLib.RingTheory.Poisson.Basic.Product`, this module formalizes the remaining results of
Section 3 of `arXiv:2411.03046v1`, proved under standard Lean axioms:

- Tensor-product `P`-triples (`tensorPTripleF`, `tensorPTripleG`, `IsLambdaPTriple.tensor`,
  `IsModLambdaPTriple.tensor`) for pairs of `λ`-DP and `λ`-mDP algebras.
- Opposite associative differential operators `opAssocDiff` on `Eᵐᵒᵖ` and the three canonical
  (modified) `λ`-differential `R`-algebra isomorphisms for universal enveloping algebras:
  - `(-BA).PoissonEnveloping ≃ₐ[R] (BA.PoissonEnveloping)ᵐᵒᵖ` (`envelopingNegEquivOp`),
  - `(BA.tensorPoisson BB).PoissonEnveloping ≃ₐ[R] (BA.PoissonEnveloping ⊗[R] BB.PoissonEnveloping)`
    (`envelopingTensorEquiv`),
  - `(BA.tensorPoisson (-BA)).PoissonEnveloping ≃ₐ[R] (BA.PoissonEnveloping ⊗[R]
    (BA.PoissonEnveloping)ᵐᵒᵖ)` (`envelopingTensorNegEquiv`).
- Joint intended-domain non-vacuity witnesses on the infinite-dimensional symplectic polynomial
  algebra `MvPolynomial (Fin 1 ⊕ Fin 1) K` over any field `K` with nonzero weight `lam ≠ 0`,
  nonzero Darboux bracket, and non-scalar differential.

## Main declarations

- `tensorPTripleF`, `tensorPTripleG`, `IsLambdaPTriple.tensor`, `IsModLambdaPTriple.tensor`.
- `opAssocDiff`, `IsLambdaDiffOp.opAssocDiff`, `IsModLambdaDiffOp.opAssocDiff`.
- `envelopingNegEquivOp`, `envelopingNegEquivOp_isLambdaDiffAlgHom`,
  `envelopingNegEquivOp_isModLambdaDiffAlgHom`.
- `envelopingTensorEquiv`, `envelopingTensorEquiv_isLambdaDiffAlgHom`,
  `envelopingTensorEquiv_isModLambdaDiffAlgHom`.
- `envelopingTensorNegEquiv`, `envelopingTensorNegEquiv_isLambdaDiffAlgHom`,
  `envelopingTensorNegEquiv_isModLambdaDiffAlgHom`.
- `darbouxFourierDiff`, `nonvacuity_darboux_isLambdaDP`,
  `darbouxModHamiltonianDiff`, `nonvacuity_darboux_isModLambdaDP`.

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Lemma 3.6 (`main.tex:1506-1562`): `tensorPTripleF`, `tensorPTripleG`,
  `IsLambdaPTriple.tensor`, `IsModLambdaPTriple.tensor`.
- Theorem 3.7 (`main.tex:1564-1637`):
  - Part (i): `envelopingNegEquivOp`, `envelopingNegEquivOp_isLambdaDiffAlgHom`,
    `envelopingNegEquivOp_isModLambdaDiffAlgHom`.
  - Part (ii): `envelopingTensorEquiv`, `envelopingTensorEquiv_isLambdaDiffAlgHom`,
    `envelopingTensorEquiv_isModLambdaDiffAlgHom`.
  - Part (iii): `envelopingTensorNegEquiv`, `envelopingTensorNegEquiv_isLambdaDiffAlgHom`,
    `envelopingTensorNegEquiv_isModLambdaDiffAlgHom`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Tensor products of `P`-triples -/

section TensorPTriple

variable {R A B C D : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B] [Ring C] [Algebra R C] [Ring D] [Algebra R D]

/-- Multiplicative `R`-algebra homomorphism `f ⊗ j : A ⊗[R] B →ₐ[R] C ⊗[R] D` of a tensor-product
`P`-triple. -/
def tensorPTripleF (f : A →ₐ[R] C) (j : B →ₐ[R] D) : (A ⊗[R] B) →ₐ[R] (C ⊗[R] D) :=
  Algebra.TensorProduct.map f j

/-- Definitional unfolding of `tensorPTripleF`. -/
theorem tensorPTripleF_def (f : A →ₐ[R] C) (j : B →ₐ[R] D) :
    tensorPTripleF f j = Algebra.TensorProduct.map f j := by rfl

@[simp, grind =]
theorem tensorPTripleF_tmul (f : A →ₐ[R] C) (j : B →ₐ[R] D) (a : A) (b : B) :
    tensorPTripleF f j (a ⊗ₜ[R] b) = f a ⊗ₜ[R] j b := by rfl

/-- Derivation-like `R`-linear map `f ⊗ k + g ⊗ j : A ⊗[R] B →ₗ[R] C ⊗[R] D` of a tensor-product
`P`-triple. -/
def tensorPTripleG (f : A →ₐ[R] C) (g : A →ₗ[R] C) (j : B →ₐ[R] D) (k : B →ₗ[R] D) :
    (A ⊗[R] B) →ₗ[R] (C ⊗[R] D) :=
  TensorProduct.map f.toLinearMap k + TensorProduct.map g j.toLinearMap

/-- Definitional unfolding of `tensorPTripleG`. -/
theorem tensorPTripleG_def (f : A →ₐ[R] C) (g : A →ₗ[R] C) (j : B →ₐ[R] D) (k : B →ₗ[R] D) :
    tensorPTripleG f g j k =
      TensorProduct.map f.toLinearMap k + TensorProduct.map g j.toLinearMap := by rfl

@[simp, grind =]
theorem tensorPTripleG_tmul (f : A →ₐ[R] C) (g : A →ₗ[R] C) (j : B →ₐ[R] D) (k : B →ₗ[R] D)
    (a : A) (b : B) :
    tensorPTripleG f g j k (a ⊗ₜ[R] b) = f a ⊗ₜ[R] k b + g a ⊗ₜ[R] j b := by rfl

/-- Given `λ`-differential `P`-triples `(C, dC, f, g)` of a `λ`-DP algebra `(A, BA, dA)` and
`(D, dD, j, k)` of a `λ`-DP algebra `(B, BB, dB)`, `(C ⊗[R] D, tensorLambdaDiffMap lam dC dD,
tensorPTripleF f j, tensorPTripleG f g j k)` is a `λ`-differential `P`-triple of
`(A ⊗[R] B, BA.tensorPoisson BB, tensorLambdaDiffMap lam dA dB)`, proved under standard Lean
axioms. -/
theorem IsLambdaPTriple.tensor {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    {dD : D →ₗ[R] D} {j : B →ₐ[R] D} {k : B →ₗ[R] D}
    (hA : IsLambdaDP lam BA dA) (hB : IsLambdaDP lam BB dB)
    (hPC : IsLambdaPTriple lam BA dA dC f g) (hPD : IsLambdaPTriple lam BB dB dD j k) :
    IsLambdaPTriple lam (BA.tensorPoisson BB) (tensorLambdaDiffMap lam dA dB)
      (tensorLambdaDiffMap lam dC dD) (tensorPTripleF f j) (tensorPTripleG f g j k) := by
  have hBA := ((isLambdaDP_iff lam BA dA).mp hA).1
  have hBB := ((isLambdaDP_iff lam BB dB).mp hB).1
  obtain ⟨hdC, hf, hg, hfg⟩ := (isLambdaPTriple_iff lam BA dA dC f g).mp hPC
  obtain ⟨hdD, hj, hk, hjk⟩ := (isLambdaPTriple_iff lam BB dB dD j k).mp hPD
  have hf' := (isLambdaDiffAlgHom_iff dA dC f).mp hf
  have hj' := (isLambdaDiffAlgHom_iff dB dD j).mp hj
  obtain ⟨hfg₁, hfg₂, hfg₃⟩ := (LinearMap.isPoissonEnvelopingPair_iff BA f g).mp hfg
  obtain ⟨hjk₁, hjk₂, hjk₃⟩ := (LinearMap.isPoissonEnvelopingPair_iff BB j k).mp hjk
  rw [isLambdaPTriple_iff]
  refine ⟨hdC.tensor hdD, (isLambdaDiffAlgHom_iff _ _ _).mpr fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [tensorLambdaDiffMap_tmul, map_add, AlgHom.map_smul_of_tower, tensorPTripleF_tmul,
        hf' a, hj' b]
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  · induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [tensorLambdaDiffMap_tmul, map_add, map_smul, tensorPTripleG_tmul, hf' a, hg a,
        hj' b, hk b, smul_add]
      abel
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  · rw [LinearMap.isPoissonEnvelopingPair_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · induction x using TensorProduct.inductionOn with
      | add x₁ x₂ ih₁ ih₂ =>
        simp only [map_add, LinearMap.add_apply, add_mul, mul_add, ih₁, ih₂]; abel
      | tmul a₁ b₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ ihy₁ ihy₂ => simp only [map_add, add_mul, mul_add, ihy₁, ihy₂]; abel
        | tmul a₂ b₂ =>
          have hff : f a₂ * f a₁ = f a₁ * f a₂ := by rw [← map_mul, mul_comm a₂ a₁, map_mul]
          have hjj : j b₂ * j b₁ = j b₁ * j b₂ := by rw [← map_mul, mul_comm b₂ b₁, map_mul]
          have hga₁ : g a₁ * f a₂ = f a₂ * g a₁ + f (BA a₁ a₂) := by rw [hfg₂ a₁ a₂]; abel
          have hga₂ : g a₂ * f a₁ = f a₁ * g a₂ - f (BA a₁ a₂) := by
            have h := hfg₂ a₂ a₁
            rw [hBA.skew a₂ a₁, map_neg] at h
            calc g a₂ * f a₁ = (g a₂ * f a₁ - f a₁ * g a₂) + f a₁ * g a₂ := by abel
              _ = f a₁ * g a₂ - f (BA a₁ a₂) := by rw [← h]; abel
          have hkb₁ : k b₁ * j b₂ = j b₂ * k b₁ + j (BB b₁ b₂) := by rw [hjk₂ b₁ b₂]; abel
          have hkb₂ : k b₂ * j b₁ = j b₁ * k b₂ - j (BB b₁ b₂) := by
            have h := hjk₂ b₂ b₁
            rw [hBB.skew b₂ b₁, map_neg] at h
            calc k b₂ * j b₁ = (k b₂ * j b₁ - j b₁ * k b₂) + j b₁ * k b₂ := by abel
              _ = j b₁ * k b₂ - j (BB b₁ b₂) := by rw [← h]; abel
          simp only [LinearMap.tensorPoisson_tmul, map_add, tensorPTripleG_tmul, map_mul,
            hfg₁ a₁ a₂, hfg₃ a₁ a₂, hjk₁ b₁ b₂, hjk₃ b₁ b₂, add_mul, mul_add,
            Algebra.TensorProduct.tmul_mul_tmul, hff, hjj, hga₁, hga₂, hkb₁, hkb₂,
            TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
            TensorProduct.tmul_sub]
          abel
    · induction x using TensorProduct.inductionOn with
      | add x₁ x₂ ih₁ ih₂ =>
        simp only [map_add, LinearMap.add_apply, add_mul, mul_add, ih₁, ih₂]; abel
      | tmul a₁ b₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ ihy₁ ihy₂ => simp only [map_add, add_mul, mul_add, ihy₁, ihy₂]; abel
        | tmul a₂ b₂ =>
          have hff : f a₂ * f a₁ = f a₁ * f a₂ := by rw [← map_mul, mul_comm a₂ a₁, map_mul]
          have hjj : j b₂ * j b₁ = j b₁ * j b₂ := by rw [← map_mul, mul_comm b₂ b₁, map_mul]
          simp only [LinearMap.tensorPoisson_tmul, map_add, tensorPTripleF_tmul,
            tensorPTripleG_tmul, map_mul, hfg₂ a₁ a₂, hjk₂ b₁ b₂, add_mul, mul_add,
            Algebra.TensorProduct.tmul_mul_tmul, hff, hjj, TensorProduct.sub_tmul,
            TensorProduct.tmul_sub]
          abel
    · induction x using TensorProduct.inductionOn with
      | add x₁ x₂ ih₁ ih₂ =>
        simp only [add_mul, mul_add, map_add, ih₁, ih₂]; abel
      | tmul a₁ b₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ ihy₁ ihy₂ => simp only [mul_add, map_add, add_mul, ihy₁, ihy₂]; abel
        | tmul a₂ b₂ =>
          have hff : f a₂ * f a₁ = f a₁ * f a₂ := by rw [← map_mul, mul_comm a₂ a₁, map_mul]
          have hjj : j b₂ * j b₁ = j b₁ * j b₂ := by rw [← map_mul, mul_comm b₂ b₁, map_mul]
          simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorPTripleF_tmul,
            tensorPTripleG_tmul, map_mul, hfg₃ a₁ a₂, hjk₃ b₁ b₂, mul_add,
            hff, hjj, TensorProduct.add_tmul, TensorProduct.tmul_add]
          abel

/-- Modified `λ`-differential tensor-product `P`-triple theorem, proved under standard Lean
axioms. -/
theorem IsModLambdaPTriple.tensor {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    {dD : D →ₗ[R] D} {j : B →ₐ[R] D} {k : B →ₗ[R] D}
    (hA : IsModLambdaDP lam BA dA) (hB : IsModLambdaDP lam BB dB)
    (hPC : IsModLambdaPTriple lam BA dA dC f g) (hPD : IsModLambdaPTriple lam BB dB dD j k) :
    IsModLambdaPTriple lam (BA.tensorPoisson BB) (tensorModLambdaDiffMap lam dA dB)
      (tensorModLambdaDiffMap lam dC dD) (tensorPTripleF f j) (tensorPTripleG f g j k) := by
  rw [isModLambdaPTriple_iff_add_smul_id, tensorModLambdaDiffMap_add_smul_id,
    tensorModLambdaDiffMap_add_smul_id]
  exact IsLambdaPTriple.tensor
    ((isModLambdaDP_iff_add_smul_id lam BA dA).mp hA)
    ((isModLambdaDP_iff_add_smul_id lam BB dB).mp hB)
    ((isModLambdaPTriple_iff_add_smul_id lam BA dA dC f g).mp hPC)
    ((isModLambdaPTriple_iff_add_smul_id lam BB dB dD j k).mp hPD)

end TensorPTriple

/-! ### 2. Opposite differential operators and bracket compatibility helpers -/

section OppositeAndBracketHelpers

variable {R E : Type*} [CommRing R]

/-- Induced `R`-linear differential operator on the opposite `R`-algebra `Eᵐᵒᵖ`, sending
`op u ↦ op (D u)`. -/
def opAssocDiff [Ring E] [Algebra R E] (D : E →ₗ[R] E) : Eᵐᵒᵖ →ₗ[R] Eᵐᵒᵖ where
  toFun x := MulOpposite.op (D x.unop)
  map_add' x y := by simp [← MulOpposite.op_add]
  map_smul' r x := by simp [← MulOpposite.op_smul]

/-- Pointwise unfolding of `opAssocDiff`. -/
theorem opAssocDiff_def [Ring E] [Algebra R E] (D : E →ₗ[R] E) (x : Eᵐᵒᵖ) :
    opAssocDiff D x = MulOpposite.op (D x.unop) := by rfl

@[simp, grind =]
theorem opAssocDiff_op [Ring E] [Algebra R E] (D : E →ₗ[R] E) (u : E) :
    opAssocDiff D (MulOpposite.op u) = MulOpposite.op (D u) := by rfl

@[simp, grind =]
theorem unop_opAssocDiff [Ring E] [Algebra R E] (D : E →ₗ[R] E) (x : Eᵐᵒᵖ) :
    (opAssocDiff D x).unop = D x.unop := by rfl

/-- If `D` is a `λ`-differential operator on `E`, then `opAssocDiff D` is a `λ`-differential
operator on `Eᵐᵒᵖ`, proved under standard Lean axioms. -/
theorem IsLambdaDiffOp.opAssocDiff [Ring E] [Algebra R E] {lam : R} {D : E →ₗ[R] E}
    (hD : IsLambdaDiffOp lam D) :
    IsLambdaDiffOp lam (Papers.arxiv_2411_03046.opAssocDiff D) := by
  rw [isLambdaDiffOp_iff]
  refine ⟨by rw [← MulOpposite.op_one, opAssocDiff_op, hD.map_one, MulOpposite.op_zero],
    fun x y ↦ ?_⟩
  rw [← MulOpposite.op_unop x, ← MulOpposite.op_unop y, ← MulOpposite.op_mul, opAssocDiff_op,
    hD.map_mul, MulOpposite.op_add, MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_mul,
    MulOpposite.op_smul, MulOpposite.op_mul, opAssocDiff_op, opAssocDiff_op]
  abel

/-- If `D` is a modified `λ`-differential operator on `E`, then `opAssocDiff D` is a modified
`λ`-differential operator on `Eᵐᵒᵖ`, proved under standard Lean axioms. -/
theorem IsModLambdaDiffOp.opAssocDiff [Ring E] [Algebra R E] {lam : R} {D : E →ₗ[R] E}
    (hD : IsModLambdaDiffOp lam D) :
    IsModLambdaDiffOp lam (Papers.arxiv_2411_03046.opAssocDiff D) := by
  rw [isModLambdaDiffOp_iff]
  intro x y
  rw [← MulOpposite.op_unop x, ← MulOpposite.op_unop y, ← MulOpposite.op_mul, opAssocDiff_op,
    hD.map_mul, MulOpposite.op_add, MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_mul,
    MulOpposite.op_smul, MulOpposite.op_mul, opAssocDiff_op, opAssocDiff_op]
  abel

/-- Negating the bracket preserves `IsLambdaDiffBracket`. -/
theorem IsLambdaDiffBracket.negEnveloping {A : Type*} [AddCommGroup A] [Module R A]
    {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    (h : IsLambdaDiffBracket lam BA dA) : IsLambdaDiffBracket lam (-BA) dA := by
  rw [isLambdaDiffBracket_iff] at h ⊢
  intro x y
  simp only [LinearMap.neg_apply, map_neg, h x y, neg_add, smul_neg]

/-- Negating the bracket preserves `IsModLambdaDiffBracket`. -/
theorem IsModLambdaDiffBracket.negEnveloping {A : Type*} [AddCommGroup A] [Module R A]
    {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    (h : IsModLambdaDiffBracket lam BA dA) : IsModLambdaDiffBracket lam (-BA) dA := by
  rw [isModLambdaDiffBracket_iff] at h ⊢
  intro x y
  simp only [LinearMap.neg_apply, map_neg, h x y, neg_add, smul_neg]

/-- Tensor-product bracket compatibility `IsLambdaDiffBracket` for `BA.tensorPoisson BB` and
`tensorLambdaDiffMap lam dA dB`, proved under standard Lean axioms. -/
theorem IsLambdaDiffBracket.tensorEnveloping {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hdA : IsLambdaDiffOp lam dA) (hdB : IsLambdaDiffOp lam dB)
    (hBA : IsLambdaDiffBracket lam BA dA) (hBB : IsLambdaDiffBracket lam BB dB) :
    IsLambdaDiffBracket lam (BA.tensorPoisson BB) (tensorLambdaDiffMap lam dA dB) := by
  have hBA' := (isLambdaDiffBracket_iff lam BA dA).mp hBA
  have hBB' := (isLambdaDiffBracket_iff lam BB dB).mp hBB
  rw [isLambdaDiffBracket_iff]
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, smul_add]; abel
  | tmul a₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ihy₁ ihy₂ => simp only [map_add, ihy₁, ihy₂, smul_add]; abel
    | tmul a₂ b₂ =>
      rw [LinearMap.tensorPoisson_tmul, map_add, tensorLambdaDiffMap_tmul,
        tensorLambdaDiffMap_tmul, tensorLambdaDiffMap_tmul, tensorLambdaDiffMap_tmul]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        LinearMap.tensorPoisson_tmul]
      simp only [hBA' a₁ a₂, hBB' b₁ b₂, hdA.map_mul a₁ a₂, hdB.map_mul b₁ b₂,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add, smul_smul]
      have h3 : lam * (lam * lam) = lam * lam * lam := by ring
      simp only [h3]
      abel

/-- Tensor-product modified bracket compatibility `IsModLambdaDiffBracket` for
`BA.tensorPoisson BB` and `tensorModLambdaDiffMap lam dA dB`, proved under standard Lean axioms. -/
theorem IsModLambdaDiffBracket.tensorEnveloping {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hdA : IsModLambdaDiffOp lam dA) (hdB : IsModLambdaDiffOp lam dB)
    (hBA : IsModLambdaDiffBracket lam BA dA) (hBB : IsModLambdaDiffBracket lam BB dB) :
    IsModLambdaDiffBracket lam (BA.tensorPoisson BB) (tensorModLambdaDiffMap lam dA dB) := by
  rw [isModLambdaDiffBracket_iff_add_smul_id, tensorModLambdaDiffMap_add_smul_id]
  exact IsLambdaDiffBracket.tensorEnveloping
    ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA)
    ((isModLambdaDiffOp_iff_add_smul_id lam dB).mp hdB)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BA dA).mp hBA)
    ((isModLambdaDiffBracket_iff_add_smul_id lam BB dB).mp hBB)

end OppositeAndBracketHelpers

/-! ### 3. Universal enveloping algebra of the opposite Poisson algebra -/

section OppositeEnveloping

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private def opEnvelopingM (B : A →ₗ[R] A →ₗ[R] A) : A →ₐ[R] (B.PoissonEnveloping)ᵐᵒᵖ where
  toFun a := MulOpposite.op (B.poissonEnvelopingM a)
  map_one' := by rw [map_one, MulOpposite.op_one]
  map_mul' a b := by rw [mul_comm a b, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [map_zero, MulOpposite.op_zero]
  map_add' a b := by rw [map_add, MulOpposite.op_add]
  commutes' r := by rw [AlgHom.commutes]; rfl

@[simp] private lemma opEnvelopingM_apply (B : A →ₗ[R] A →ₗ[R] A) (a : A) :
    opEnvelopingM B a = MulOpposite.op (B.poissonEnvelopingM a) := rfl

private def opEnvelopingH (B : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] (B.PoissonEnveloping)ᵐᵒᵖ where
  toFun a := MulOpposite.op (B.poissonEnvelopingH a)
  map_add' a b := by rw [map_add, MulOpposite.op_add]
  map_smul' r a := by rw [map_smul, MulOpposite.op_smul]; rfl

@[simp] private lemma opEnvelopingH_apply (B : A →ₗ[R] A →ₗ[R] A) (a : A) :
    opEnvelopingH B a = MulOpposite.op (B.poissonEnvelopingH a) := rfl

private theorem isPoissonEnvelopingPair_op {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket) :
    (-BA).IsPoissonEnvelopingPair (opEnvelopingM BA) (opEnvelopingH BA) := by
  rw [LinearMap.isPoissonEnvelopingPair_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [opEnvelopingH_apply, LinearMap.neg_apply, map_neg, BA.poissonEnvelopingH_bracket,
      ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_neg, neg_sub]
  · simp only [opEnvelopingM_apply, opEnvelopingH_apply, LinearMap.neg_apply, map_neg,
      BA.poissonEnvelopingM_bracket, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
      ← MulOpposite.op_neg, neg_sub]
  · simp only [opEnvelopingM_apply, opEnvelopingH_apply, BA.poissonEnvelopingH_mul,
      ← MulOpposite.op_mul, ← MulOpposite.op_add]
    apply congrArg MulOpposite.op
    have h1 := BA.poissonEnvelopingM_bracket a b
    have h2 := BA.poissonEnvelopingM_bracket b a
    rw [hBA.skew b a, map_neg] at h2
    calc BA.poissonEnvelopingM a * BA.poissonEnvelopingH b +
          BA.poissonEnvelopingM b * BA.poissonEnvelopingH a
        = (BA.poissonEnvelopingH b * BA.poissonEnvelopingM a +
            BA.poissonEnvelopingH a * BA.poissonEnvelopingM b) -
          (BA.poissonEnvelopingH a * BA.poissonEnvelopingM b -
            BA.poissonEnvelopingM b * BA.poissonEnvelopingH a) -
          (BA.poissonEnvelopingH b * BA.poissonEnvelopingM a -
            BA.poissonEnvelopingM a * BA.poissonEnvelopingH b) := by abel
      _ = BA.poissonEnvelopingH b * BA.poissonEnvelopingM a +
            BA.poissonEnvelopingH a * BA.poissonEnvelopingM b := by rw [← h1, ← h2]; abel

private def algHomFromOp {E F : Type*} [Ring E] [Algebra R E] [Ring F] [Algebra R F]
    (α : E →ₐ[R] Fᵐᵒᵖ) : Eᵐᵒᵖ →ₐ[R] F where
  toFun x := (α x.unop).unop
  map_one' := by simp
  map_mul' x y := by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
  map_zero' := by simp
  map_add' x y := by rw [MulOpposite.unop_add, map_add, MulOpposite.unop_add]
  commutes' r := by change (α (algebraMap R E r)).unop = algebraMap R F r; rw [AlgHom.commutes]; rfl

@[simp] private lemma algHomFromOp_apply {E F : Type*} [Ring E] [Algebra R E] [Ring F] [Algebra R F]
    (α : E →ₐ[R] Fᵐᵒᵖ) (x : Eᵐᵒᵖ) : algHomFromOp α x = (α x.unop).unop := rfl

/-- Canonical `R`-algebra isomorphism `(-BA).PoissonEnveloping ≃ₐ[R] (BA.PoissonEnveloping)ᵐᵒᵖ`
sending `M'_a ↦ op (M_a)` and `H'_a ↦ op (H_a)`, proved under standard Lean axioms. -/
def envelopingNegEquivOp {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket) :
    (-BA).PoissonEnveloping ≃ₐ[R] (BA.PoissonEnveloping)ᵐᵒᵖ := by
  let fwd : (-BA).PoissonEnveloping →ₐ[R] (BA.PoissonEnveloping)ᵐᵒᵖ :=
    (-BA).poissonEnvelopingLift (opEnvelopingM BA) (opEnvelopingH BA)
      (isPoissonEnvelopingPair_op hBA)
  have hpairB : BA.IsPoissonEnvelopingPair (opEnvelopingM (-BA)) (opEnvelopingH (-BA)) := by
    simpa [neg_neg] using isPoissonEnvelopingPair_op hBA.neg
  let bwd : (BA.PoissonEnveloping)ᵐᵒᵖ →ₐ[R] (-BA).PoissonEnveloping :=
    algHomFromOp (BA.poissonEnvelopingLift (opEnvelopingM (-BA)) (opEnvelopingH (-BA)) hpairB)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine AlgHom.ext fun x ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, ← MulOpposite.op_unop x]
    exact BA.poissonEnveloping_induction (C := fun w ↦ fwd (bwd (MulOpposite.op w)) = .op w)
      (fun r ↦ by
        change fwd (bwd (algebraMap R (BA.PoissonEnveloping)ᵐᵒᵖ r)) =
          algebraMap R (BA.PoissonEnveloping)ᵐᵒᵖ r
        rw [AlgHom.commutes, AlgHom.commutes])
      (fun a ↦ by simp [fwd, bwd])
      (fun a ↦ by simp [fwd, bwd])
      (fun u v hu hv ↦ by rw [MulOpposite.op_mul, map_mul, map_mul, hu, hv])
      (fun u v hu hv ↦ by rw [MulOpposite.op_add, map_add, map_add, hu, hv]) x.unop
  · exact LinearMap.poissonEnveloping_algHom_ext
      (fun a ↦ by simp [fwd, bwd])
      (fun a ↦ by simp [fwd, bwd])

@[simp, grind =]
theorem envelopingNegEquivOp_m {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket) (a : A) :
    envelopingNegEquivOp hBA ((-BA).poissonEnvelopingM a) =
      MulOpposite.op (BA.poissonEnvelopingM a) :=
  (-BA).poissonEnvelopingLift_m _ _ _ a

@[simp, grind =]
theorem envelopingNegEquivOp_h {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket) (a : A) :
    envelopingNegEquivOp hBA ((-BA).poissonEnvelopingH a) =
      MulOpposite.op (BA.poissonEnvelopingH a) :=
  (-BA).poissonEnvelopingLift_h _ _ _ a

@[simp, grind =]
theorem envelopingNegEquivOp_symm_op_m {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket)
    (a : A) :
    (envelopingNegEquivOp hBA).symm (MulOpposite.op (BA.poissonEnvelopingM a)) =
      (-BA).poissonEnvelopingM a :=
  (envelopingNegEquivOp hBA).injective (by simp)

@[simp, grind =]
theorem envelopingNegEquivOp_symm_op_h {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket)
    (a : A) :
    (envelopingNegEquivOp hBA).symm (MulOpposite.op (BA.poissonEnvelopingH a)) =
      (-BA).poissonEnvelopingH a :=
  (envelopingNegEquivOp hBA).injective (by simp)

/-- `envelopingNegEquivOp` is a `λ`-differential `R`-algebra isomorphism `(A^{op})^{ue} ≅
(A^{ue})^{op}` for any `λ`-DP algebra `(A, BA, dA)`, proved under standard Lean axioms. -/
theorem envelopingNegEquivOp_isLambdaDiffAlgHom {lam : R} {BA : A →ₗ[R] A →ₗ[R] A}
    {dA : A →ₗ[R] A} (hA : IsLambdaDP lam BA dA) :
    let h := (isLambdaDP_iff lam BA dA).mp hA
    IsLambdaDiffAlgHom
      (envelopingLambdaDiff lam (-BA) dA h.2.1 h.2.2.negEnveloping)
      (opAssocDiff (envelopingLambdaDiff lam BA dA h.2.1 h.2.2))
      (envelopingNegEquivOp h.1).toAlgHom := by
  intro h
  exact isLambdaDiffAlgHom_of_enveloping
    (envelopingLambdaDiff_isLambdaDiffOp lam (-BA) dA h.2.1 h.2.2.negEnveloping)
    (envelopingLambdaDiff_isLambdaDiffOp lam BA dA h.2.1 h.2.2).opAssocDiff
    (fun a ↦ by simp) (fun a ↦ by simp)

/-- `envelopingNegEquivOp` is a modified `λ`-differential `R`-algebra isomorphism `(A^{op})^{ue} ≅
(A^{ue})^{op}` for any `λ`-mDP algebra `(A, BA, dA)`, proved under standard Lean axioms. -/
theorem envelopingNegEquivOp_isModLambdaDiffAlgHom {lam : R} {BA : A →ₗ[R] A →ₗ[R] A}
    {dA : A →ₗ[R] A} (hA : IsModLambdaDP lam BA dA) :
    let h := (isModLambdaDP_iff lam BA dA).mp hA
    IsLambdaDiffAlgHom
      (envelopingModLambdaDiff lam (-BA) dA h.2.1 h.2.2.negEnveloping)
      (opAssocDiff (envelopingModLambdaDiff lam BA dA h.2.1 h.2.2))
      (envelopingNegEquivOp h.1).toAlgHom := by
  intro h
  exact isModLambdaDiffAlgHom_of_enveloping
    (envelopingModLambdaDiff_isModLambdaDiffOp lam (-BA) dA h.2.1 h.2.2.negEnveloping)
    (envelopingModLambdaDiff_isModLambdaDiffOp lam BA dA h.2.1 h.2.2).opAssocDiff
    (fun a ↦ by simp) (fun a ↦ by simp)

end OppositeEnveloping

/-! ### 4. Universal enveloping algebra of tensor products and `A ⊗ A^{op}` -/

section TensorEnveloping

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

private theorem commute_envelopingIncludeLeft_includeRight {BA : A →ₗ[R] A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket)
    (u : BA.PoissonEnveloping) (v : BB.PoissonEnveloping) :
    Commute ((LinearMap.isPoissonAlgHom_includeLeft BA hBB).poissonEnvelopingMap u)
      ((LinearMap.isPoissonAlgHom_includeRight hBA BB).poissonEnvelopingMap v) := by
  let BT := BA.tensorPoisson BB
  let ΦA := (LinearMap.isPoissonAlgHom_includeLeft BA hBB).poissonEnvelopingMap
  let ΦB := (LinearMap.isPoissonAlgHom_includeRight hBA BB).poissonEnvelopingMap
  have hM : ∀ (a : A) (w : BB.PoissonEnveloping), Commute (ΦA (BA.poissonEnvelopingM a)) (ΦB w) :=
    fun a ↦ BB.poissonEnveloping_induction
      (C := fun w ↦ Commute (ΦA (BA.poissonEnvelopingM a)) (ΦB w))
      (fun r ↦ by rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm)
      (fun b ↦ by
        rw [Commute, SemiconjBy]
        simp only [ΦA, ΦB, LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_m,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          ← map_mul, mul_comm])
      (fun b ↦ by
        rw [Commute, SemiconjBy]
        simp only [ΦA, ΦB, LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_m,
          LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_h,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
        have hbr := BT.poissonEnvelopingM_bracket ((1 : A) ⊗ₜ[R] b) (a ⊗ₜ[R] (1 : B))
        have h0 : BT ((1 : A) ⊗ₜ[R] b) (a ⊗ₜ[R] (1 : B)) = 0 := by
          rw [(hBA.tensorPoisson hBB).skew]
          simpa using neg_eq_zero.mpr (BA.tensorPoisson_includeLeft_includeRight hBA hBB a b)
        rw [h0, map_zero] at hbr
        exact (sub_eq_zero.mp hbr.symm).symm)
      (fun x y hx hy ↦ by rw [map_mul]; exact hx.mul_right hy)
      (fun x y hx hy ↦ by rw [map_add]; exact hx.add_right hy)
  have hH : ∀ (a : A) (w : BB.PoissonEnveloping), Commute (ΦA (BA.poissonEnvelopingH a)) (ΦB w) :=
    fun a ↦ BB.poissonEnveloping_induction
      (C := fun w ↦ Commute (ΦA (BA.poissonEnvelopingH a)) (ΦB w))
      (fun r ↦ by rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm)
      (fun b ↦ by
        rw [Commute, SemiconjBy]
        simp only [ΦA, ΦB, LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_m,
          LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_h,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
        have hbr := BT.poissonEnvelopingM_bracket (a ⊗ₜ[R] (1 : B)) ((1 : A) ⊗ₜ[R] b)
        have h0 : BT (a ⊗ₜ[R] (1 : B)) ((1 : A) ⊗ₜ[R] b) = 0 :=
          BA.tensorPoisson_includeLeft_includeRight hBA hBB a b
        rw [h0, map_zero] at hbr
        exact sub_eq_zero.mp hbr.symm)
      (fun b ↦ by
        rw [Commute, SemiconjBy]
        simp only [ΦA, ΦB, LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_h,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
        have hbr := BT.poissonEnvelopingH_bracket (a ⊗ₜ[R] (1 : B)) ((1 : A) ⊗ₜ[R] b)
        have h0 : BT (a ⊗ₜ[R] (1 : B)) ((1 : A) ⊗ₜ[R] b) = 0 :=
          BA.tensorPoisson_includeLeft_includeRight hBA hBB a b
        rw [h0, map_zero] at hbr
        exact sub_eq_zero.mp hbr.symm)
      (fun x y hx hy ↦ by rw [map_mul]; exact hx.mul_right hy)
      (fun x y hx hy ↦ by rw [map_add]; exact hx.add_right hy)
  exact BA.poissonEnveloping_induction (C := fun w ↦ Commute (ΦA w) (ΦB v))
    (fun r ↦ by rw [AlgHom.commutes]; exact Algebra.commutes r _)
    (fun a ↦ hM a v) (fun a ↦ hH a v)
    (fun x y hx hy ↦ by rw [map_mul]; exact hx.mul_left hy)
    (fun x y hx hy ↦ by rw [map_add]; exact hx.add_left hy) u

private theorem isPoissonEnvelopingPair_tensorCanonical {BA : A →ₗ[R] A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket) :
    (BA.tensorPoisson BB).IsPoissonEnvelopingPair
      (tensorPTripleF BA.poissonEnvelopingM BB.poissonEnvelopingM)
      (tensorPTripleG BA.poissonEnvelopingM BA.poissonEnvelopingH
        BB.poissonEnvelopingM BB.poissonEnvelopingH) := by
  have h0A : IsLambdaDP (0 : R) BA 0 :=
    (isLambdaDP_iff 0 BA 0).mpr ⟨hBA, isLambdaDiffOp_zero 0,
      (isLambdaDiffBracket_iff 0 BA 0).mpr fun _ _ ↦ by simp⟩
  have h0B : IsLambdaDP (0 : R) BB 0 :=
    (isLambdaDP_iff 0 BB 0).mpr ⟨hBB, isLambdaDiffOp_zero 0,
      (isLambdaDiffBracket_iff 0 BB 0).mpr fun _ _ ↦ by simp⟩
  have hPA := isLambdaPTriple_enveloping (0 : R) BA 0
    ((isLambdaDP_iff 0 BA 0).mp h0A).2.1 ((isLambdaDP_iff 0 BA 0).mp h0A).2.2
  have hPB := isLambdaPTriple_enveloping (0 : R) BB 0
    ((isLambdaDP_iff 0 BB 0).mp h0B).2.1 ((isLambdaDP_iff 0 BB 0).mp h0B).2.2
  exact ((isLambdaPTriple_iff _ _ _ _ _ _).mp (IsLambdaPTriple.tensor h0A h0B hPA hPB)).2.2.2

/-- Canonical `R`-algebra isomorphism `(BA.tensorPoisson BB).PoissonEnveloping ≃ₐ[R]
(BA.PoissonEnveloping ⊗[R] BB.PoissonEnveloping)`, proved under standard Lean axioms. -/
def envelopingTensorEquiv {BA : A →ₗ[R] A →ₗ[R] A} {BB : B →ₗ[R] B →ₗ[R] B}
    (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket) :
    (BA.tensorPoisson BB).PoissonEnveloping ≃ₐ[R]
      (BA.PoissonEnveloping ⊗[R] BB.PoissonEnveloping) := by
  let BT := BA.tensorPoisson BB
  let Ψ : BT.PoissonEnveloping →ₐ[R] (BA.PoissonEnveloping ⊗[R] BB.PoissonEnveloping) :=
    BT.poissonEnvelopingLift
      (tensorPTripleF BA.poissonEnvelopingM BB.poissonEnvelopingM)
      (tensorPTripleG BA.poissonEnvelopingM BA.poissonEnvelopingH
        BB.poissonEnvelopingM BB.poissonEnvelopingH)
      (isPoissonEnvelopingPair_tensorCanonical hBA hBB)
  let ΦA := (LinearMap.isPoissonAlgHom_includeLeft BA hBB).poissonEnvelopingMap
  let ΦB := (LinearMap.isPoissonAlgHom_includeRight hBA BB).poissonEnvelopingMap
  let Φ : (BA.PoissonEnveloping ⊗[R] BB.PoissonEnveloping) →ₐ[R] BT.PoissonEnveloping :=
    Algebra.TensorProduct.lift ΦA ΦB (commute_envelopingIncludeLeft_includeRight hBA hBB)
  refine AlgEquiv.ofAlgHom Ψ Φ ?_ ?_
  · refine Algebra.TensorProduct.ext ?_ ?_
    · exact LinearMap.poissonEnveloping_algHom_ext
        (fun a ↦ by simp [BT, Ψ, Φ, ΦA]) (fun a ↦ by simp [BT, Ψ, Φ, ΦA])
    · exact LinearMap.poissonEnveloping_algHom_ext
        (fun b ↦ by simp [BT, Ψ, Φ, ΦB]) (fun b ↦ by simp [BT, Ψ, Φ, ΦB])
  · refine LinearMap.poissonEnveloping_algHom_ext (fun x ↦ ?_) (fun x ↦ ?_)
    · induction x using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, BT, Ψ, Φ, ΦA, ΦB,
          LinearMap.poissonEnvelopingLift_m, tensorPTripleF_tmul, Algebra.TensorProduct.lift_tmul,
          LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_m,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x₁ x₂ ih₁ ih₂ =>
        simp only [map_add, AlgHom.comp_apply, AlgHom.id_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    · induction x using TensorProduct.inductionOn with
      | tmul a b =>
        have hcomm : ΦA (BA.poissonEnvelopingH a) * ΦB (BB.poissonEnvelopingM b) =
            ΦB (BB.poissonEnvelopingM b) * ΦA (BA.poissonEnvelopingH a) :=
          commute_envelopingIncludeLeft_includeRight hBA hBB
            (BA.poissonEnvelopingH a) (BB.poissonEnvelopingM b)
        have hprod : (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) = a ⊗ₜ[R] b := by simp
        simp only [AlgHom.comp_apply, AlgHom.id_apply, BT, Ψ, Φ,
          LinearMap.poissonEnvelopingLift_h, tensorPTripleG_tmul, map_add,
          Algebra.TensorProduct.lift_tmul, hcomm]
        simp only [ΦA, ΦB, LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_m,
          LinearMap.IsPoissonAlgHom.poissonEnvelopingMap_h,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          ← LinearMap.poissonEnvelopingH_mul, hprod]
      | add x₁ x₂ ih₁ ih₂ =>
        simp only [map_add, AlgHom.comp_apply, AlgHom.id_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]

@[simp, grind =]
theorem envelopingTensorEquiv_m_tmul {BA : A →ₗ[R] A →ₗ[R] A} {BB : B →ₗ[R] B →ₗ[R] B}
    (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket) (a : A) (b : B) :
    envelopingTensorEquiv hBA hBB ((BA.tensorPoisson BB).poissonEnvelopingM (a ⊗ₜ[R] b)) =
      BA.poissonEnvelopingM a ⊗ₜ[R] BB.poissonEnvelopingM b :=
  (BA.tensorPoisson BB).poissonEnvelopingLift_m _ _ _ (a ⊗ₜ[R] b)

@[simp, grind =]
theorem envelopingTensorEquiv_h_tmul {BA : A →ₗ[R] A →ₗ[R] A} {BB : B →ₗ[R] B →ₗ[R] B}
    (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket) (a : A) (b : B) :
    envelopingTensorEquiv hBA hBB ((BA.tensorPoisson BB).poissonEnvelopingH (a ⊗ₜ[R] b)) =
      BA.poissonEnvelopingM a ⊗ₜ[R] BB.poissonEnvelopingH b +
        BA.poissonEnvelopingH a ⊗ₜ[R] BB.poissonEnvelopingM b :=
  (BA.tensorPoisson BB).poissonEnvelopingLift_h _ _ _ (a ⊗ₜ[R] b)

@[simp, grind =]
theorem envelopingTensorEquiv_symm_tmul {BA : A →ₗ[R] A →ₗ[R] A} {BB : B →ₗ[R] B →ₗ[R] B}
    (hBA : BA.IsPoissonBracket) (hBB : BB.IsPoissonBracket)
    (u : BA.PoissonEnveloping) (v : BB.PoissonEnveloping) :
    (envelopingTensorEquiv hBA hBB).symm (u ⊗ₜ[R] v) =
      (LinearMap.isPoissonAlgHom_includeLeft BA hBB).poissonEnvelopingMap u *
        (LinearMap.isPoissonAlgHom_includeRight hBA BB).poissonEnvelopingMap v := by rfl

/-- `envelopingTensorEquiv` is a `λ`-differential `R`-algebra isomorphism `(A ⊗ B)^{ue} ≅
A^{ue} ⊗ B^{ue}` for any two `λ`-DP algebras `(A, BA, dA)` and `(B, BB, dB)`, proved under
standard Lean axioms. -/
theorem envelopingTensorEquiv_isLambdaDiffAlgHom {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hA : IsLambdaDP lam BA dA) (hB : IsLambdaDP lam BB dB) :
    let ha := (isLambdaDP_iff lam BA dA).mp hA
    let hb := (isLambdaDP_iff lam BB dB).mp hB
    IsLambdaDiffAlgHom
      (envelopingLambdaDiff lam (BA.tensorPoisson BB) (tensorLambdaDiffMap lam dA dB)
        (ha.2.1.tensor hb.2.1) (ha.2.2.tensorEnveloping ha.2.1 hb.2.1 hb.2.2))
      (tensorLambdaDiffMap lam (envelopingLambdaDiff lam BA dA ha.2.1 ha.2.2)
        (envelopingLambdaDiff lam BB dB hb.2.1 hb.2.2))
      (envelopingTensorEquiv ha.1 hb.1).toAlgHom := by
  intro ha hb
  have hPT := IsLambdaPTriple.tensor hA hB
    (isLambdaPTriple_enveloping lam BA dA ha.2.1 ha.2.2)
    (isLambdaPTriple_enveloping lam BB dB hb.2.1 hb.2.2)
  have heq : (envelopingTensorEquiv ha.1 hb.1).toAlgHom = lambdaPTripleLift hPT :=
    LinearMap.poissonEnveloping_algHom_ext
      (fun x ↦ x.inductionOn (fun a b ↦ by simp)
        fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add] at hx₁ hx₂ ⊢; rw [hx₁, hx₂])
      (fun x ↦ x.inductionOn (fun a b ↦ by simp)
        fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add] at hx₁ hx₂ ⊢; rw [hx₁, hx₂])
  rw [heq]
  exact lambdaPTripleLift_isLambdaDiffAlgHom _ _ hPT

/-- `envelopingTensorEquiv` is a modified `λ`-differential `R`-algebra isomorphism
`(A ⊗ B)^{ue} ≅ A^{ue} ⊗ B^{ue}` for any two `λ`-mDP algebras `(A, BA, dA)` and `(B, BB, dB)`,
proved under standard Lean axioms. -/
theorem envelopingTensorEquiv_isModLambdaDiffAlgHom {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {BB : B →ₗ[R] B →ₗ[R] B} {dB : B →ₗ[R] B}
    (hA : IsModLambdaDP lam BA dA) (hB : IsModLambdaDP lam BB dB) :
    let ha := (isModLambdaDP_iff lam BA dA).mp hA
    let hb := (isModLambdaDP_iff lam BB dB).mp hB
    IsLambdaDiffAlgHom
      (envelopingModLambdaDiff lam (BA.tensorPoisson BB) (tensorModLambdaDiffMap lam dA dB)
        (ha.2.1.tensor hb.2.1) (ha.2.2.tensorEnveloping ha.2.1 hb.2.1 hb.2.2))
      (tensorModLambdaDiffMap lam (envelopingModLambdaDiff lam BA dA ha.2.1 ha.2.2)
        (envelopingModLambdaDiff lam BB dB hb.2.1 hb.2.2))
      (envelopingTensorEquiv ha.1 hb.1).toAlgHom := by
  intro ha hb
  have hPT := IsModLambdaPTriple.tensor hA hB
    (isModLambdaPTriple_enveloping lam BA dA ha.2.1 ha.2.2)
    (isModLambdaPTriple_enveloping lam BB dB hb.2.1 hb.2.2)
  have heq : (envelopingTensorEquiv ha.1 hb.1).toAlgHom = modLambdaPTripleLift hPT :=
    LinearMap.poissonEnveloping_algHom_ext
      (fun x ↦ x.inductionOn (fun a b ↦ by simp)
        fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add] at hx₁ hx₂ ⊢; rw [hx₁, hx₂])
      (fun x ↦ x.inductionOn (fun a b ↦ by simp)
        fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add] at hx₁ hx₂ ⊢; rw [hx₁, hx₂])
  rw [heq]
  exact modLambdaPTripleLift_isLambdaDiffAlgHom _ _ hPT

/-- Canonical `R`-algebra isomorphism `(A ⊗ A^{op})^{ue} ≅ A^{ue} ⊗ (A^{ue})^{op}` on
`(BA.tensorPoisson (-BA)).PoissonEnveloping`, proved under standard Lean axioms. -/
def envelopingTensorNegEquiv {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket) :
    (BA.tensorPoisson (-BA)).PoissonEnveloping ≃ₐ[R]
      (BA.PoissonEnveloping ⊗[R] (BA.PoissonEnveloping)ᵐᵒᵖ) :=
  (envelopingTensorEquiv hBA hBA.neg).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (envelopingNegEquivOp hBA))

@[simp, grind =]
theorem envelopingTensorNegEquiv_m_tmul {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket)
    (a₁ a₂ : A) :
    envelopingTensorNegEquiv hBA ((BA.tensorPoisson (-BA)).poissonEnvelopingM (a₁ ⊗ₜ[R] a₂)) =
      BA.poissonEnvelopingM a₁ ⊗ₜ[R] MulOpposite.op (BA.poissonEnvelopingM a₂) := by
  simp [envelopingTensorNegEquiv]

@[simp, grind =]
theorem envelopingTensorNegEquiv_h_tmul {BA : A →ₗ[R] A →ₗ[R] A} (hBA : BA.IsPoissonBracket)
    (a₁ a₂ : A) :
    envelopingTensorNegEquiv hBA ((BA.tensorPoisson (-BA)).poissonEnvelopingH (a₁ ⊗ₜ[R] a₂)) =
      BA.poissonEnvelopingM a₁ ⊗ₜ[R] MulOpposite.op (BA.poissonEnvelopingH a₂) +
        BA.poissonEnvelopingH a₁ ⊗ₜ[R] MulOpposite.op (BA.poissonEnvelopingM a₂) := by
  simp [envelopingTensorNegEquiv]

/-- `envelopingTensorNegEquiv` is a `λ`-differential `R`-algebra isomorphism
`(A ⊗ A^{op})^{ue} ≅ A^{ue} ⊗ (A^{ue})^{op}` for any `λ`-DP algebra `(A, BA, dA)`, proved under
standard Lean axioms. -/
theorem envelopingTensorNegEquiv_isLambdaDiffAlgHom {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A} (hA : IsLambdaDP lam BA dA) :
    let h := (isLambdaDP_iff lam BA dA).mp hA
    IsLambdaDiffAlgHom
      (envelopingLambdaDiff lam (BA.tensorPoisson (-BA)) (tensorLambdaDiffMap lam dA dA)
        (h.2.1.tensor h.2.1) (h.2.2.tensorEnveloping h.2.1 h.2.1 h.2.2.negEnveloping))
      (tensorLambdaDiffMap lam (envelopingLambdaDiff lam BA dA h.2.1 h.2.2)
        (opAssocDiff (envelopingLambdaDiff lam BA dA h.2.1 h.2.2)))
      (envelopingTensorNegEquiv h.1).toAlgHom := by
  intro h
  have hneg : IsLambdaDP lam (-BA) dA :=
    (isLambdaDP_iff lam (-BA) dA).mpr ⟨h.1.neg, h.2.1, h.2.2.negEnveloping⟩
  have h1 := envelopingTensorEquiv_isLambdaDiffAlgHom hA hneg
  have hop := (isLambdaDiffAlgHom_iff _ _ _).mp (envelopingNegEquivOp_isLambdaDiffAlgHom hA)
  have hcongr : ∀ (u : BA.PoissonEnveloping) (v : (-BA).PoissonEnveloping),
      Algebra.TensorProduct.congr (AlgEquiv.refl : BA.PoissonEnveloping ≃ₐ[R] BA.PoissonEnveloping)
        (envelopingNegEquivOp h.1) (u ⊗ₜ[R] v) =
        u ⊗ₜ[R] envelopingNegEquivOp h.1 v := fun _ _ ↦ rfl
  have h2 : IsLambdaDiffAlgHom
      (tensorLambdaDiffMap lam (envelopingLambdaDiff lam BA dA h.2.1 h.2.2)
        (envelopingLambdaDiff lam (-BA) dA h.2.1 h.2.2.negEnveloping))
      (tensorLambdaDiffMap lam (envelopingLambdaDiff lam BA dA h.2.1 h.2.2)
        (opAssocDiff (envelopingLambdaDiff lam BA dA h.2.1 h.2.2)))
      (Algebra.TensorProduct.congr AlgEquiv.refl (envelopingNegEquivOp h.1)).toAlgHom := by
    rw [isLambdaDiffAlgHom_iff]
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      change (Algebra.TensorProduct.congr AlgEquiv.refl (envelopingNegEquivOp h.1))
          (tensorLambdaDiffMap lam _ _ (u ⊗ₜ[R] v)) =
        tensorLambdaDiffMap lam _ _
          (Algebra.TensorProduct.congr AlgEquiv.refl (envelopingNegEquivOp h.1) (u ⊗ₜ[R] v))
      have hopv : envelopingNegEquivOp h.1
          (envelopingLambdaDiff lam (-BA) dA h.2.1 h.2.2.negEnveloping v) =
          opAssocDiff (envelopingLambdaDiff lam BA dA h.2.1 h.2.2) (envelopingNegEquivOp h.1 v) :=
        hop v
      simp only [tensorLambdaDiffMap_tmul, map_add, map_smul, hcongr]
      rw [hopv]
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  exact h2.comp h1

/-- `envelopingTensorNegEquiv` is a modified `λ`-differential `R`-algebra isomorphism
`(A ⊗ A^{op})^{ue} ≅ A^{ue} ⊗ (A^{ue})^{op}` for any `λ`-mDP algebra `(A, BA, dA)`, proved under
standard Lean axioms. -/
theorem envelopingTensorNegEquiv_isModLambdaDiffAlgHom {lam : R}
    {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A} (hA : IsModLambdaDP lam BA dA) :
    let h := (isModLambdaDP_iff lam BA dA).mp hA
    IsLambdaDiffAlgHom
      (envelopingModLambdaDiff lam (BA.tensorPoisson (-BA)) (tensorModLambdaDiffMap lam dA dA)
        (h.2.1.tensor h.2.1) (h.2.2.tensorEnveloping h.2.1 h.2.1 h.2.2.negEnveloping))
      (tensorModLambdaDiffMap lam (envelopingModLambdaDiff lam BA dA h.2.1 h.2.2)
        (opAssocDiff (envelopingModLambdaDiff lam BA dA h.2.1 h.2.2)))
      (envelopingTensorNegEquiv h.1).toAlgHom := by
  intro h
  have hneg : IsModLambdaDP lam (-BA) dA :=
    (isModLambdaDP_iff lam (-BA) dA).mpr ⟨h.1.neg, h.2.1, h.2.2.negEnveloping⟩
  have h1 := envelopingTensorEquiv_isModLambdaDiffAlgHom hA hneg
  have hop := (isLambdaDiffAlgHom_iff _ _ _).mp (envelopingNegEquivOp_isModLambdaDiffAlgHom hA)
  have hcongr : ∀ (u : BA.PoissonEnveloping) (v : (-BA).PoissonEnveloping),
      Algebra.TensorProduct.congr (AlgEquiv.refl : BA.PoissonEnveloping ≃ₐ[R] BA.PoissonEnveloping)
        (envelopingNegEquivOp h.1) (u ⊗ₜ[R] v) =
        u ⊗ₜ[R] envelopingNegEquivOp h.1 v := fun _ _ ↦ rfl
  have h2 : IsLambdaDiffAlgHom
      (tensorModLambdaDiffMap lam (envelopingModLambdaDiff lam BA dA h.2.1 h.2.2)
        (envelopingModLambdaDiff lam (-BA) dA h.2.1 h.2.2.negEnveloping))
      (tensorModLambdaDiffMap lam (envelopingModLambdaDiff lam BA dA h.2.1 h.2.2)
        (opAssocDiff (envelopingModLambdaDiff lam BA dA h.2.1 h.2.2)))
      (Algebra.TensorProduct.congr AlgEquiv.refl (envelopingNegEquivOp h.1)).toAlgHom := by
    rw [isLambdaDiffAlgHom_iff]
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      change (Algebra.TensorProduct.congr AlgEquiv.refl (envelopingNegEquivOp h.1))
          (tensorModLambdaDiffMap lam _ _ (u ⊗ₜ[R] v)) =
        tensorModLambdaDiffMap lam _ _
          (Algebra.TensorProduct.congr AlgEquiv.refl (envelopingNegEquivOp h.1) (u ⊗ₜ[R] v))
      have hopv : envelopingNegEquivOp h.1
          (envelopingModLambdaDiff lam (-BA) dA h.2.1 h.2.2.negEnveloping v) =
          opAssocDiff (envelopingModLambdaDiff lam BA dA h.2.1 h.2.2)
            (envelopingNegEquivOp h.1 v) := hop v
      simp only [tensorModLambdaDiffMap_tmul, map_add, map_smul, hcongr]
      rw [hopv]
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  exact h2.comp h1

end TensorEnveloping

/-! ### 5. Joint intended-domain non-vacuity witnesses -/

section NonVacuity

private lemma darbouxBracket_fin1_ne_zero (K : Type*) [Field K] :
    MvPolynomial.darbouxBracket K (Fin 1) ≠ 0 := fun hB0 ↦ by
  have h1 := LinearMap.congr_fun
    (LinearMap.congr_fun hB0 (MvPolynomial.X (Sum.inl 0))) (MvPolynomial.X (Sum.inr 0))
  simp only [MvPolynomial.darbouxBracket_X_inl_X_inr_self, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- Symplectic Fourier finite-difference operator `lam⁻¹ • (F - id)` on the Darboux polynomial
algebra `MvPolynomial (Fin 1 ⊕ Fin 1) K`. -/
noncomputable def darbouxFourierDiff (K : Type*) [Field K] (lam : K) :
    MvPolynomial (Fin 1 ⊕ Fin 1) K →ₗ[K] MvPolynomial (Fin 1 ⊕ Fin 1) K :=
  lam⁻¹ • ((MvPolynomial.darbouxFourierEquiv K (Fin 1)).toLinearMap - LinearMap.id)

/-- Definitional unfolding of `darbouxFourierDiff`. -/
theorem darbouxFourierDiff_def (K : Type*) [Field K] (lam : K) :
    darbouxFourierDiff K lam =
      lam⁻¹ • ((MvPolynomial.darbouxFourierEquiv K (Fin 1)).toLinearMap - LinearMap.id) := by rfl

/-- Joint non-vacuity witness for `λ`-DP algebras and their universal enveloping algebras over any
field `K` and nonzero weight `lam ≠ 0`: `(K[q, p], darbouxBracket, darbouxFourierDiff)` is a
genuine `λ`-DP algebra with `lam ≠ 0`, nonzero bracket, and nonzero differential, proved under
standard Lean axioms. -/
theorem nonvacuity_darboux_isLambdaDP (K : Type*) [Field K] {lam : K}
    (hlam : lam ≠ 0) :
    let B := MvPolynomial.darbouxBracket K (Fin 1)
    let d := darbouxFourierDiff K lam
    IsLambdaDP lam B d ∧ lam ≠ 0 ∧ B ≠ 0 ∧ d ≠ 0 := by
  dsimp only
  let B := MvPolynomial.darbouxBracket K (Fin 1)
  let d := darbouxFourierDiff K lam
  let F := MvPolynomial.darbouxFourierEquiv K (Fin 1)
  have hF : ∀ x : MvPolynomial (Fin 1 ⊕ Fin 1) K, x + lam • d x = F x := fun x ↦ by
    simp only [d, darbouxFourierDiff_def, LinearMap.smul_apply, LinearMap.sub_apply,
      AlgEquiv.toLinearMap_apply, LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      add_sub_cancel]; rfl
  refine ⟨?_, hlam, darbouxBracket_fin1_ne_zero K, fun hd0 ↦ ?_⟩
  · rw [isLambdaDP_iff]
    refine ⟨MvPolynomial.isPoissonBracket_darbouxBracket K (Fin 1), ?_, ?_⟩
    · rw [isLambdaDiffOp_iff]
      refine ⟨by simp [darbouxFourierDiff_def], fun x y ↦ ?_⟩
      have hm : (x + lam • d x) * (y + lam • d y) = x * y + lam • d (x * y) := by
        rw [hF x, hF y, hF (x * y), map_mul]
      have hsub : lam • (d x * y + x * d y + lam • (d x * d y)) = lam • d (x * y) := by
        calc lam • (d x * y + x * d y + lam • (d x * d y))
            = (x + lam • d x) * (y + lam • d y) - x * y := by
              simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]; abel
          _ = lam • d (x * y) := by rw [hm, add_sub_cancel_left]
      simpa only [inv_smul_smul₀ hlam] using congrArg (lam⁻¹ • ·) hsub.symm
    · rw [isLambdaDiffBracket_iff]
      intro x y
      have hFB := (LinearMap.isPoissonAlgHom_iff B B F.toAlgHom).mp
        (MvPolynomial.isPoissonAlgHom_darbouxFourierEquiv K (Fin 1)) x y
      have hb : B (x + lam • d x) (y + lam • d y) = B x y + lam • d (B x y) := by
        rw [hF x, hF y, hF (B x y)]; exact hFB.symm
      have hsub : lam • (B (d x) y + B x (d y) + lam • B (d x) (d y)) = lam • d (B x y) := by
        calc lam • (B (d x) y + B x (d y) + lam • B (d x) (d y))
            = B (x + lam • d x) (y + lam • d y) - B x y := by
              simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                smul_add, smul_smul]; abel
          _ = lam • d (B x y) := by rw [hb, add_sub_cancel_left]
      simpa only [inv_smul_smul₀ hlam] using congrArg (lam⁻¹ • ·) hsub.symm
  · have hq := LinearMap.congr_fun hd0 (MvPolynomial.X (Sum.inl 0))
    have hev := congrArg (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 ↦ (0 : K)) fun _ ↦ 1)) hq
    simp only [darbouxFourierDiff_def, LinearMap.smul_apply, LinearMap.sub_apply,
      AlgEquiv.toLinearMap_apply, MvPolynomial.darbouxFourierEquiv_X_inl, LinearMap.id_apply,
      LinearMap.zero_apply, AlgHom.map_smul_of_tower, map_sub, map_zero,
      MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, sub_zero, smul_eq_mul, mul_one] at hev
    exact inv_ne_zero hlam hev

/-- Shifted Hamiltonian derivation `{q, ·} - lam • id` on `MvPolynomial (Fin 1 ⊕ Fin 1) K`. -/
noncomputable def darbouxModHamiltonianDiff (K : Type*) [CommRing K] (lam : K) :
    MvPolynomial (Fin 1 ⊕ Fin 1) K →ₗ[K] MvPolynomial (Fin 1 ⊕ Fin 1) K :=
  ((MvPolynomial.isPoissonBracket_darbouxBracket K (Fin 1)).hamiltonianDerivation
      (MvPolynomial.X (Sum.inl 0))).toLinearMap -
    lam • LinearMap.id

/-- Definitional unfolding of `darbouxModHamiltonianDiff`. -/
theorem darbouxModHamiltonianDiff_def (K : Type*) [CommRing K] (lam : K) :
    darbouxModHamiltonianDiff K lam =
      ((MvPolynomial.isPoissonBracket_darbouxBracket K (Fin 1)).hamiltonianDerivation
          (MvPolynomial.X (Sum.inl 0))).toLinearMap -
        lam • LinearMap.id := by rfl

/-- Joint non-vacuity witness for `λ`-mDP algebras and their universal enveloping algebras over
any field `K` and nonzero weight `lam ≠ 0`: `(K[q, p], darbouxBracket, darbouxModHamiltonianDiff)`
is a genuine `λ`-mDP algebra with `lam ≠ 0`, nonzero bracket, and non-scalar differential
`d ≠ -(lam • id)`, proved under standard Lean axioms. -/
theorem nonvacuity_darboux_isModLambdaDP (K : Type*) [Field K] {lam : K}
    (hlam : lam ≠ 0) :
    let B := MvPolynomial.darbouxBracket K (Fin 1)
    let d := darbouxModHamiltonianDiff K lam
    IsModLambdaDP lam B d ∧ lam ≠ 0 ∧ B ≠ 0 ∧ d ≠ -(lam • LinearMap.id) := by
  dsimp only
  let hB := MvPolynomial.isPoissonBracket_darbouxBracket K (Fin 1)
  let q : MvPolynomial (Fin 1 ⊕ Fin 1) K := MvPolynomial.X (Sum.inl 0)
  refine ⟨?_, hlam, darbouxBracket_fin1_ne_zero K, fun hd_scal ↦ ?_⟩
  · rw [isModLambdaDP_iff_add_smul_id, darbouxModHamiltonianDiff_def, sub_add_cancel,
      isLambdaDP_iff]
    refine ⟨hB, ?_, ?_⟩
    · rw [← isDiffOp_def, isDiffOp_iff]
      intro x y
      simpa only [LinearMap.IsPoissonBracket.hamiltonianDerivation_def] using
        hB.leibniz_right q x y
    · rw [isLambdaDiffBracket_iff]
      intro x y
      simp only [zero_smul, add_zero, LinearMap.IsPoissonBracket.hamiltonianDerivation_def]
      exact hB.leibniz_bracket q x y
  · have hp := LinearMap.congr_fun (congrArg (· + lam • LinearMap.id) hd_scal)
      (MvPolynomial.X (Sum.inr 0))
    simp only [darbouxModHamiltonianDiff_def, sub_add_cancel, neg_add_cancel,
      LinearMap.IsPoissonBracket.hamiltonianDerivation_def, LinearMap.zero_apply] at hp
    change MvPolynomial.darbouxBracket K (Fin 1) q (MvPolynomial.X (Sum.inr 0)) = 0 at hp
    rw [MvPolynomial.darbouxBracket_X_inl_X_inr_self] at hp
    exact one_ne_zero hp

end NonVacuity

end Papers.arxiv_2411_03046
