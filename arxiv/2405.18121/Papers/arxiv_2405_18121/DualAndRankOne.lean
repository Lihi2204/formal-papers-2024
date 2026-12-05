module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ashish Gupta and Sugata Mandal, "Linear Algebra and Galois Theory", arXiv:2405.18121,
   https://arxiv.org/abs/2405.18121. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.TensorProduct.Decomposable
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Dual Spaces of Galois Extensions, Rank-One Endomorphisms, and Dual Bases

This module formalizes the introductory linear-algebraic and Galois-theoretic foundations from
Section 1, Subsection 1.1, and Subsection 1.2 of
*Linear Algebra and Galois Theory* by Ashish Gupta and Sugata Mandal (`arXiv:2405.18121`).

## Main declarations

* `DualLMod`, `LinearMap.dualMulRight`, `Algebra.traceDualEquiv`,
  `Algebra.finrank_dualLMod_eq_one`, `Algebra.traceDualEquiv_eq_dualMulRight`,
  `Algebra.existsUnique_eq_dualMulRight_trace`, `Algebra.traceDualBasis`:
  the $L$-vector-space action $(f \cdot b)(x) = f(bx)$ on $L^\ast = \mathrm{Hom}_K(L, K)$, the
  trace isomorphism $\theta : L \xrightarrow{\sim} L^\ast$ ($b \mapsto \mathrm{Tr} \cdot b$),
  $\dim_L(L^\ast) = 1$, and basis transport $\{b_i\} \mapsto \{\mathrm{Tr} \cdot b_i\}$.
* `TensorProduct.tensorType`, `TensorProduct.contractOneOne`,
  `TensorProduct.tensorDualEquivEnd`,
  `TensorProduct.isDecomposable_and_ne_zero_iff_finrank_range_eq_one`,
  `Algebra.finrank_range_end_eq_one_iff`, `LinearMap.trace_tensorDualEquivEnd_eq_contractOneOne`,
  `Algebra.trace_tensorDualEquivEnd_trace`, `Algebra.existsUnique_end_eq_sum_trace`,
  `Algebra.trace_eq_sum_trace_of_decomp`:
  $(p,q)$-tensor spaces, $(1,1)$-contraction, $L \otimes_K L^\ast \cong \mathrm{End}_K(L)$,
  identification of nonzero decomposable tensors with rank-one endomorphisms, operator trace via
  contraction, and unique basis decomposition of $\mathrm{End}_K(L)$.
* `Algebra.dualCoords_mul_traceMatrix_eq_one`, `Algebra.dualCoords_eq_traceMatrix_inv`:
  the dual-basis inverse relation $U = A^{-1}$ for $A = (\mathrm{Tr}(e_j e_k))$.
* `CyclotomicField.cyclotomicPowBasis`, `CyclotomicField.trace_cyclotomicPowBasis_mul`,
  `CyclotomicField.cyclotomicDualX`, `CyclotomicField.cyclotomicDualY`,
  `CyclotomicField.cyclotomicDualZ`, `CyclotomicField.cyclotomicDualMatrix`,
  `CyclotomicField.cyclotomicDualMatrix_eq_fromBlocks`,
  `CyclotomicField.traceMatrix_cyclotomicPowBasis_mul_cyclotomicDualMatrix`,
  `CyclotomicField.cyclotomicDualMatrix_eq_traceMatrix_inv`:
  the cyclotomic example $\mathbb{Q}(\eta_p)/\mathbb{Q}$ ($p \ge 5$ prime) with explicit inverse
  matrix $U = A^{-1}$.

## Source correspondence

* Introduction (Section 1): `LinearMap.dualMulRight`, `DualLMod`, `Algebra.finrank_dualLMod_eq_one`,
  `Algebra.traceDualEquiv`, `Algebra.existsUnique_eq_dualMulRight_trace`, `Algebra.traceDualBasis`,
  `TensorProduct.tensorType`, `TensorProduct.contractOneOne`.
* Subsection 1.1: `TensorProduct.tensorDualEquivEnd`,
  `TensorProduct.isDecomposable_and_ne_zero_iff_finrank_range_eq_one`,
  `Algebra.finrank_range_end_eq_one_iff`, `LinearMap.trace_tensorDualEquivEnd_eq_contractOneOne`,
  `Algebra.trace_tensorDualEquivEnd_trace`, `Algebra.existsUnique_end_eq_sum_trace`,
  `Algebra.trace_eq_sum_trace_of_decomp`.
* Subsection 1.2 (Dual bases and cyclotomic example): `Algebra.dualCoords_mul_traceMatrix_eq_one`,
  `Algebra.dualCoords_eq_traceMatrix_inv`, `CyclotomicField.cyclotomicPowBasis`,
  `CyclotomicField.trace_cyclotomicPowBasis_mul`, `CyclotomicField.cyclotomicDualMatrix`,
  `CyclotomicField.cyclotomicDualMatrix_eq_fromBlocks`,
  `CyclotomicField.traceMatrix_cyclotomicPowBasis_mul_cyclotomicDualMatrix`,
  `CyclotomicField.cyclotomicDualMatrix_eq_traceMatrix_inv`
  (all scoped under `namespace Papers.arxiv_2405_18121`).
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2405_18121

section DualModuleAndTrace

namespace LinearMap

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L]

/-- Right $L$-action $(f \cdot b)(x) = f(bx)$ on a $K$-linear functional
$f \in \mathrm{Hom}_K(L, K)$. -/
def dualMulRight (f : Module.Dual K L) (b : L) : Module.Dual K L :=
  f.comp (LinearMap.mul K L b)

/-- Definitional unfolding of `LinearMap.dualMulRight`. -/
theorem dualMulRight_def (f : Module.Dual K L) (b : L) :
    dualMulRight f b = f.comp (LinearMap.mul K L b) :=
  rfl

/-- Pointwise evaluation of `LinearMap.dualMulRight f b` at $x \in L$ gives $f(bx)$. -/
@[simp, grind =]
theorem dualMulRight_apply (f : Module.Dual K L) (b x : L) :
    dualMulRight f b x = f (b * x) :=
  rfl

/-- Right multiplication by $1$ acts as the identity on `Module.Dual K L`. -/
@[simp, grind =]
theorem dualMulRight_one (f : Module.Dual K L) : dualMulRight f (1 : L) = f := by
  ext x
  simp

/-- Associativity of the right $L$-action on `Module.Dual K L`. -/
@[simp, grind =]
theorem dualMulRight_mul (f : Module.Dual K L) (b c : L) :
    dualMulRight (dualMulRight f b) c = dualMulRight f (b * c) := by
  ext x
  simp [mul_assoc]

/-- Additivity in the functional slot for `LinearMap.dualMulRight`. -/
@[simp, grind =]
theorem dualMulRight_add_left (f₁ f₂ : Module.Dual K L) (b : L) :
    dualMulRight (f₁ + f₂) b = dualMulRight f₁ b + dualMulRight f₂ b := by
  ext x
  simp

/-- Additivity in the scalar slot for `LinearMap.dualMulRight`. -/
@[simp, grind =]
theorem dualMulRight_add_right (f : Module.Dual K L) (b₁ b₂ : L) :
    dualMulRight f (b₁ + b₂) = dualMulRight f b₁ + dualMulRight f b₂ := by
  ext x
  simp [add_mul]

/-- Scalar compatibility of `LinearMap.dualMulRight` with the base algebra map. -/
@[simp, grind =]
theorem dualMulRight_algebraMap (f : Module.Dual K L) (c : K) (b : L) :
    dualMulRight f (algebraMap K L c * b) = c • dualMulRight f b := by
  ext x
  rw [dualMulRight_apply, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

end LinearMap

/-- Type wrapper for $L^\ast = \mathrm{Hom}_K(L, K)$ equipped with the $L$-vector-space action
$(b \bullet f)(x) = f(bx)$. -/
@[ext]
structure DualLMod (K L : Type*) [CommSemiring K] [Semiring L] [Algebra K L] : Type _ where
  /-- Underlying $K$-linear functional $L \to_K K$. -/
  toDual : Module.Dual K L

namespace DualLMod

section Instances

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- Canonical equivalence between `Module.Dual K L` and `DualLMod K L`. -/
def ofDualEquiv : Module.Dual K L ≃ DualLMod K L where
  toFun f := ⟨f⟩
  invFun f := f.toDual
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (DualLMod K L) :=
  ofDualEquiv.symm.addCommGroup

/-- Canonical additive equivalence between `Module.Dual K L` and `DualLMod K L`. -/
def ofDual : Module.Dual K L ≃+ DualLMod K L where
  toEquiv := ofDualEquiv
  map_add' _ _ := rfl

instance : FunLike (DualLMod K L) L K where
  coe f x := f.toDual x
  coe_injective _ _ h := by
    ext x
    exact congrFun h x

/-- Extensionality for functionals in `DualLMod K L`. -/
theorem ext_apply {f g : DualLMod K L} (h : ∀ x : L, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluating `DualLMod.ofDual f` at $x \in L$ gives $f(x)$. -/
@[simp, grind =]
theorem ofDual_apply (f : Module.Dual K L) (x : L) :
    ofDual f x = f x :=
  rfl

/-- Evaluating `DualLMod.ofDual.symm f` at $x \in L$ gives $f(x)$. -/
@[simp, grind =]
theorem ofDual_symm_apply (f : DualLMod K L) (x : L) :
    ofDual.symm f x = f x :=
  rfl

/-- Evaluating `0 : DualLMod K L` at $x \in L$ gives $0$. -/
@[simp, grind =]
theorem zero_apply (x : L) : (0 : DualLMod K L) x = 0 := by
  change (0 : Module.Dual K L) x = 0
  rfl

/-- Evaluating `(f + g : DualLMod K L)` at $x \in L$ gives $f(x) + g(x)$. -/
@[simp, grind =]
theorem add_apply (f g : DualLMod K L) (x : L) :
    (f + g : DualLMod K L) x = f x + g x := by
  change (f.toDual + g.toDual) x = f.toDual x + g.toDual x
  rfl

instance : SMul L (DualLMod K L) where
  smul b f := ofDual (LinearMap.dualMulRight (ofDual.symm f) b)

/-- Evaluating the $L$-scalar action `b • f` in `DualLMod K L` at $x \in L$. -/
@[simp, grind =]
theorem smul_apply (b : L) (f : DualLMod K L) (x : L) :
    (b • f : DualLMod K L) x = f (b * x) :=
  rfl

instance : Module L (DualLMod K L) where
  one_smul f := ext_apply fun x ↦ by
    rw [smul_apply, one_mul]
  mul_smul b c f := ext_apply fun x ↦ by
    rw [smul_apply, smul_apply, smul_apply, mul_comm b c, mul_assoc]
  smul_zero b := ext_apply fun x ↦ by
    rw [smul_apply, zero_apply, zero_apply]
  smul_add b f₁ f₂ := ext_apply fun x ↦ by
    rw [smul_apply, add_apply, add_apply, smul_apply, smul_apply]
  add_smul b₁ b₂ f := ext_apply fun x ↦ by
    rw [smul_apply, add_apply, smul_apply, smul_apply, add_mul]
    exact f.toDual.map_add _ _
  zero_smul f := ext_apply fun x ↦ by
    rw [smul_apply, zero_apply, zero_mul]
    exact f.toDual.map_zero

end Instances

end DualLMod

namespace Algebra

section TraceDual

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

/-- The $K$-linear trace isomorphism $\theta : L \xrightarrow{\sim} L^\ast$ sending $b \in L$ to
the functional $x \mapsto \mathrm{Tr}_{L/K}(bx)$. -/
noncomputable def traceDualEquiv : L ≃ₗ[K] Module.Dual K L :=
  (Algebra.traceForm K L).toDual (_root_.traceForm_nondegenerate K L)

/-- Definitional unfolding of `Algebra.traceDualEquiv`. -/
theorem traceDualEquiv_def :
    traceDualEquiv K L = (Algebra.traceForm K L).toDual (_root_.traceForm_nondegenerate K L) :=
  rfl

/-- Evaluating `Algebra.traceDualEquiv K L b` at $x \in L$ gives $\mathrm{Tr}_{L/K}(bx)$. -/
@[simp, grind =]
theorem traceDualEquiv_apply (b x : L) :
    traceDualEquiv K L b x = Algebra.trace K L (b * x) :=
  rfl

/-- `Algebra.traceDualEquiv K L b` equals `LinearMap.dualMulRight (Algebra.trace K L) b`. -/
theorem traceDualEquiv_eq_dualMulRight (b : L) :
    traceDualEquiv K L b = LinearMap.dualMulRight (Algebra.trace K L) b := by
  ext x
  simp

/-- The $L$-linear isomorphism $L \xrightarrow{\sim}_L L^\ast$ sending
$b \mapsto \mathrm{Tr} \cdot b$. -/
noncomputable def traceDualLEquiv : L ≃ₗ[L] DualLMod K L where
  toFun b := DualLMod.ofDual (traceDualEquiv K L b)
  map_add' b₁ b₂ := DualLMod.ext_apply fun x ↦ by
    rw [DualLMod.ofDual_apply, DualLMod.add_apply, DualLMod.ofDual_apply, DualLMod.ofDual_apply,
      traceDualEquiv_apply, traceDualEquiv_apply, traceDualEquiv_apply, add_mul, map_add]
  map_smul' c b := DualLMod.ext_apply fun x ↦ by
    rw [DualLMod.ofDual_apply, RingHom.id_apply, DualLMod.smul_apply, DualLMod.ofDual_apply,
      smul_eq_mul, traceDualEquiv_apply, traceDualEquiv_apply, mul_assoc, mul_left_comm]
  invFun f := (traceDualEquiv K L).symm (DualLMod.ofDual.symm f)
  left_inv b := (traceDualEquiv K L).left_inv b
  right_inv f := DualLMod.ext_apply fun x ↦ by
    rw [DualLMod.ofDual_apply]
    exact LinearMap.congr_fun ((traceDualEquiv K L).apply_symm_apply (DualLMod.ofDual.symm f)) x

/-- Every $K$-linear functional $f \in L^\ast$ is uniquely of the form $\mathrm{Tr}_{L/K} \cdot b$
for $b \in L$. -/
theorem existsUnique_eq_dualMulRight_trace (f : Module.Dual K L) :
    ∃! b : L, f = LinearMap.dualMulRight (Algebra.trace K L) b := by
  refine ⟨(traceDualEquiv K L).symm f, ?_, ?_⟩
  · dsimp only
    rw [← traceDualEquiv_eq_dualMulRight, LinearEquiv.apply_symm_apply]
  · intro b hb
    apply (traceDualEquiv K L).injective
    rw [traceDualEquiv_eq_dualMulRight, hb, LinearEquiv.apply_symm_apply]

/-- As an $L$-vector space under $(f \cdot b)(x) = f(bx)$, the dual space $L^\ast$ has
dimension $1$ over $L$. -/
theorem finrank_dualLMod_eq_one : Module.finrank L (DualLMod K L) = 1 := by
  rw [← LinearEquiv.finrank_eq (traceDualLEquiv K L), Module.finrank_self]

/-- The image of any $K$-basis `b` of $L$ under `Algebra.traceDualEquiv K L`, giving a $K$-basis
`fun i ↦ Tr · b i` of $L^\ast$. -/
noncomputable def traceDualBasis {ι : Type*} (b : Module.Basis ι K L) :
    Module.Basis ι K (Module.Dual K L) :=
  b.map (traceDualEquiv K L)

/-- Evaluating `Algebra.traceDualBasis` at index `i` gives `Tr · b i`. -/
@[simp, grind =]
theorem traceDualBasis_apply {ι : Type*} (b : Module.Basis ι K L) (i : ι) :
    traceDualBasis K L b i = LinearMap.dualMulRight (Algebra.trace K L) (b i) := by
  simp [traceDualBasis, traceDualEquiv_eq_dualMulRight]

end TraceDual

end Algebra

end DualModuleAndTrace

section TensorAndRankOne

namespace TensorProduct

/-- The space $\mathcal{T}_p^q(V) = (\bigotimes^p V) \otimes_K (\bigotimes^q V^\ast)$ of tensors
of type $(p, q)$ on a $K$-vector space $V$. -/
abbrev tensorType (K V : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V]
    (p q : ℕ) : Type _ :=
  (⨂[K]^p V) ⊗[K] (⨂[K]^q (Module.Dual K V))

/-- Contraction $V \otimes_K V^\ast \to_K K$ of a $(1,1)$-tensor, sending
$a \otimes f \mapsto f(a)$. -/
noncomputable def contractOneOne (K V : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V] :
    V ⊗[K] Module.Dual K V →ₗ[K] K :=
  _root_.contractRight K V

/-- Definitional unfolding of `TensorProduct.contractOneOne`. -/
theorem contractOneOne_def (K V : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V] :
    contractOneOne K V = _root_.contractRight K V :=
  rfl

/-- Evaluating `TensorProduct.contractOneOne` on a pure tensor $a \otimes f$ gives $f(a)$. -/
@[simp, grind =]
theorem contractOneOne_tmul {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (a : V) (f : Module.Dual K V) :
    contractOneOne K V (a ⊗ₜ[K] f) = f a :=
  rfl

/-- The canonical $K$-linear isomorphism $V \otimes_K V^\ast \xrightarrow{\sim} \mathrm{End}_K(V)$
sending $a \otimes f \mapsto (x \mapsto f(x) \cdot a)$. -/
noncomputable def tensorDualEquivEnd (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V] :
    V ⊗[K] Module.Dual K V ≃ₗ[K] Module.End K V :=
  (TensorProduct.comm K V (Module.Dual K V)).trans (dualTensorHomEquiv K V V)

/-- Definitional unfolding of `TensorProduct.tensorDualEquivEnd`. -/
theorem tensorDualEquivEnd_def (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V] :
    tensorDualEquivEnd K V =
      (TensorProduct.comm K V (Module.Dual K V)).trans (dualTensorHomEquiv K V V) :=
  rfl

/-- Evaluating `TensorProduct.tensorDualEquivEnd K V (a ⊗ₜ f)` at $x \in V$ yields $f(x) \cdot a$.
-/
@[simp, grind =]
theorem tensorDualEquivEnd_tmul {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V] (a : V) (f : Module.Dual K V) (x : V) :
    tensorDualEquivEnd K V (a ⊗ₜ[K] f) x = f x • a :=
  rfl

/-- `TensorProduct.tensorDualEquivEnd K V (a ⊗ₜ f)` equals `f.smulRight a`. -/
theorem tensorDualEquivEnd_tmul_eq_smulRight {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [Module.Free K V] [Module.Finite K V] (a : V) (f : Module.Dual K V) :
    tensorDualEquivEnd K V (a ⊗ₜ[K] f) = f.smulRight a := by
  ext x
  rfl

/-- Under $V \otimes_K V^\ast \cong \mathrm{End}_K(V)$, a tensor $z \in V \otimes_K V^\ast$ is
nonzero and decomposable if and only if its corresponding endomorphism has rank one. -/
theorem isDecomposable_and_ne_zero_iff_finrank_range_eq_one {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (z : V ⊗[K] Module.Dual K V) :
    (TensorProduct.IsDecomposable K z ∧ z ≠ 0) ↔
      Module.finrank K (LinearMap.range (tensorDualEquivEnd K V z)) = 1 := by
  constructor
  · rintro ⟨hdec, hne⟩
    obtain ⟨a, f, rfl⟩ := TensorProduct.isDecomposable_iff.mp hdec
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    have hf : f ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    obtain ⟨x, hx⟩ : ∃ x : V, f x ≠ 0 := by
      by_contra! hall
      exact hf (LinearMap.ext hall)
    have hrange : LinearMap.range (tensorDualEquivEnd K V (a ⊗ₜ[K] f)) = K ∙ a := by
      rw [tensorDualEquivEnd_tmul_eq_smulRight]
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨f y, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨(f x)⁻¹ • x, by simp [smul_smul, inv_mul_cancel₀ hx]⟩
    rw [hrange, finrank_span_singleton ha]
  · intro hrank
    have hrange_ne : LinearMap.range (tensorDualEquivEnd K V z) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hrank
      omega
    obtain ⟨a, ha_range, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
    have hspan : LinearMap.range (tensorDualEquivEnd K V z) = K ∙ a := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rwa [Submodule.span_singleton_le_iff_mem]
      · rw [hrank, finrank_span_singleton ha_ne]
    let φ : LinearMap.range (tensorDualEquivEnd K V z) →ₗ[K] K :=
      (LinearEquiv.toSpanNonzeroSingleton K V a ha_ne).symm.toLinearMap.comp
        (LinearEquiv.ofEq _ _ hspan).toLinearMap
    have hφ_eq (y : LinearMap.range (tensorDualEquivEnd K V z)) : φ y • a = (y : V) := by
      have hy := (LinearEquiv.toSpanNonzeroSingleton K V a ha_ne).apply_symm_apply
        (LinearEquiv.ofEq _ _ hspan y)
      exact congrArg Subtype.val hy
    let f : Module.Dual K V := φ.comp (tensorDualEquivEnd K V z).rangeRestrict
    have hz_eq : tensorDualEquivEnd K V z = tensorDualEquivEnd K V (a ⊗ₜ[K] f) := by
      ext x
      rw [tensorDualEquivEnd_tmul]
      exact (hφ_eq ((tensorDualEquivEnd K V z).rangeRestrict x)).symm
    have hzd : z = a ⊗ₜ[K] f := (tensorDualEquivEnd K V).injective hz_eq
    refine ⟨TensorProduct.isDecomposable_iff.mpr ⟨a, f, hzd.symm⟩, fun hz0 ↦ ?_⟩
    rw [hz0, map_zero, LinearMap.range_zero, finrank_bot] at hrank
    omega

end TensorProduct

namespace LinearMap

/-- The operator trace of a $(1,1)$-tensor endomorphism equals its contraction. -/
theorem trace_tensorDualEquivEnd_eq_contractOneOne {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [Module.Free K V] [Module.Finite K V] (z : V ⊗[K] Module.Dual K V) :
    LinearMap.trace K V (TensorProduct.tensorDualEquivEnd K V z) =
      TensorProduct.contractOneOne K V z := by
  induction z using TensorProduct.inductionOn with
  | tmul a f =>
    rw [TensorProduct.tensorDualEquivEnd_def, LinearEquiv.trans_apply, TensorProduct.comm_tmul]
    change LinearMap.trace K V (dualTensorHom K V V (f ⊗ₜ[K] a)) = f a
    rw [LinearMap.trace_eq_contract_apply K V, contractLeft_apply]
  | add x y hx hy => simp [map_add, hx, hy]

end LinearMap

namespace Algebra

section RankOneTrace

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The operator trace of the rank-one endomorphism $a \otimes (\mathrm{Tr} \cdot b)$ equals
$\mathrm{Tr}_{L/K}(ab)$. -/
@[simp, grind =]
theorem trace_tensorDualEquivEnd_trace (a b : L) :
    LinearMap.trace K L
        (TensorProduct.tensorDualEquivEnd K L
          (a ⊗ₜ[K] LinearMap.dualMulRight (Algebra.trace K L) b)) =
      Algebra.trace K L (a * b) := by
  rw [LinearMap.trace_tensorDualEquivEnd_eq_contractOneOne, TensorProduct.contractOneOne_tmul,
    LinearMap.dualMulRight_apply, mul_comm]

/-- If $\tau = \sum_i a_i \otimes (\mathrm{Tr} \cdot b_i)$, then
$\mathrm{tr}(\tau) = \sum_i \mathrm{Tr}_{L/K}(a_i b_i)$. -/
theorem trace_eq_sum_trace_of_decomp {ι : Type*} [Fintype ι] {b a : ι → L} {τ : Module.End K L}
    (hτ : τ = ∑ i : ι, TensorProduct.tensorDualEquivEnd K L
      (a i ⊗ₜ[K] LinearMap.dualMulRight (Algebra.trace K L) (b i))) :
    LinearMap.trace K L τ = ∑ i : ι, Algebra.trace K L (a i * b i) := by
  rw [hτ, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ trace_tensorDualEquivEnd_trace (a i) (b i)

variable [Algebra.IsSeparable K L]

/-- Every rank-one endomorphism of $L/K$ has the form $a \otimes (\mathrm{Tr} \cdot b)$ for
nonzero $a, b \in L$, acting by $x \mapsto \mathrm{Tr}_{L/K}(bx) a$. -/
theorem finrank_range_end_eq_one_iff (τ : Module.End K L) :
    Module.finrank K (LinearMap.range τ) = 1 ↔
      ∃ a b : L, a ≠ 0 ∧ b ≠ 0 ∧
        τ = TensorProduct.tensorDualEquivEnd K L
          (a ⊗ₜ[K] LinearMap.dualMulRight (Algebra.trace K L) b) := by
  constructor
  · intro hrank
    let z := (TensorProduct.tensorDualEquivEnd K L).symm τ
    have hrz : Module.finrank K (LinearMap.range (TensorProduct.tensorDualEquivEnd K L z)) = 1 := by
      dsimp only [z]
      rw [LinearEquiv.apply_symm_apply]
      exact hrank
    have hz : TensorProduct.IsDecomposable K z ∧ z ≠ 0 :=
      (TensorProduct.isDecomposable_and_ne_zero_iff_finrank_range_eq_one z).mpr hrz
    obtain ⟨a, f, haf⟩ := TensorProduct.isDecomposable_iff.mp hz.1
    have hzne : z ≠ 0 := hz.2
    obtain ⟨b, rfl, -⟩ := existsUnique_eq_dualMulRight_trace K L f
    have ha : a ≠ 0 := by
      rintro rfl
      exact hzne (by simpa using haf.symm)
    have hb : b ≠ 0 := by
      rintro rfl
      have hf0 : LinearMap.dualMulRight (Algebra.trace K L) (0 : L) = 0 := by
        ext x
        simp
      rw [hf0, TensorProduct.tmul_zero] at haf
      exact hzne haf.symm
    refine ⟨a, b, ha, hb, ?_⟩
    rw [haf]
    exact ((TensorProduct.tensorDualEquivEnd K L).apply_symm_apply τ).symm
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine (TensorProduct.isDecomposable_and_ne_zero_iff_finrank_range_eq_one _).mp
      ⟨TensorProduct.IsDecomposable.tmul a _, fun h0 ↦ ?_⟩
    have htr := congrArg (TensorProduct.tensorDualEquivEnd K L) h0
    simp only [map_zero] at htr
    obtain ⟨x, hx⟩ : ∃ x : L, Algebra.trace K L (b * x) ≠ 0 := by
      have hne : LinearMap.dualMulRight (Algebra.trace K L) b ≠ 0 := by
        intro hzero
        have hb0 : b = 0 := (traceDualEquiv K L).injective (by
          rw [traceDualEquiv_eq_dualMulRight, hzero, map_zero])
        exact hb hb0
      by_contra! hall
      exact hne (LinearMap.ext hall)
    have heval := DFunLike.congr_fun htr x
    simp only [TensorProduct.tensorDualEquivEnd_tmul, LinearMap.dualMulRight_apply,
      LinearMap.zero_apply, smul_eq_zero] at heval
    rcases heval with htr0 | ha0
    · exact hx htr0
    · exact ha ha0

/-- Given a $K$-basis `b` of $L$, every endomorphism $\tau \in \mathrm{End}_K(L)$ has a unique
expansion $\tau = \sum_i a_i \otimes (\mathrm{Tr} \cdot b_i)$ with $a_i \in L$. -/
theorem existsUnique_end_eq_sum_trace {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L) (τ : Module.End K L) :
    ∃! a : ι → L,
      τ = ∑ i : ι, TensorProduct.tensorDualEquivEnd K L
        (a i ⊗ₜ[K] LinearMap.dualMulRight (Algebra.trace K L) (b i)) := by
  classical
  refine ⟨fun i ↦ τ (b.traceDual i), ?_, ?_⟩
  · ext x
    simp only [LinearMap.coe_sum, Finset.sum_apply, TensorProduct.tensorDualEquivEnd_tmul,
      LinearMap.dualMulRight_apply]
    have hx : x = ∑ i : ι, Algebra.trace K L (b i * x) • b.traceDual i := by
      conv_lhs => rw [← b.traceDual.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [b.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  · intro a ha
    ext i
    have heval := DFunLike.congr_fun ha (b.traceDual i)
    simp only [LinearMap.coe_sum, Finset.sum_apply, TensorProduct.tensorDualEquivEnd_tmul,
      LinearMap.dualMulRight_apply, b.trace_mul_traceDual, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
    exact heval.symm

end RankOneTrace

end Algebra

end TensorAndRankOne

section DualBasisMatrixAndCyclotomic

namespace Algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Let `e` be a $K$-basis of $L$ with dual functionals $\epsilon_i = \mathrm{Tr} \cdot c_i$ and
coordinate matrix $U_{ij} = \mathrm{coord}_j(c_i)$ so that $c_i = \sum_j U_{ij} e_j$. Then
$U A = I$, where $A = (\mathrm{Tr}(e_j e_k))$ is `Algebra.traceMatrix K e`. -/
theorem dualCoords_mul_traceMatrix_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι K L) {c : ι → L}
    (hc : ∀ i : ι, e.dualBasis i = LinearMap.dualMulRight (Algebra.trace K L) (c i)) :
    (Matrix.of fun i j : ι ↦ e.repr (c i) j) * Algebra.traceMatrix K e = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdual : e.dualBasis i (e k) = if i = k then 1 else 0 := by
    rw [e.dualBasis_apply_self]
    simp [eq_comm]
  rw [← hdual, hc i, LinearMap.dualMulRight_apply, ← e.sum_repr (c i), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.smul_def,
    mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The dual-basis coordinate matrix $U = (u_{ij})$ with $c_i = \sum_j u_{ij} e_j$ equals the
inverse $(A)^{-1}$ of the trace matrix $A = (\mathrm{Tr}(e_j e_k))$. -/
theorem dualCoords_eq_traceMatrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι K L) {c : ι → L}
    (hc : ∀ i : ι, e.dualBasis i = LinearMap.dualMulRight (Algebra.trace K L) (c i)) :
    Matrix.of (fun i j : ι ↦ e.repr (c i) j) = (Algebra.traceMatrix K e)⁻¹ :=
  (Matrix.inv_eq_left_inv (dualCoords_mul_traceMatrix_eq_one e hc)).symm

end Algebra

namespace CyclotomicField

open IsCyclotomicExtension Polynomial

/-- Power basis $\{1, \eta_p, \dots, \eta_p^{p-2}\}$ of a prime cyclotomic extension
`L / ℚ` of order $p$, indexed by `Fin (p - 1)`. -/
noncomputable def cyclotomicPowBasis (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] :
    Module.Basis (Fin (p - 1)) ℚ L :=
  ((IsCyclotomicExtension.zeta_spec p ℚ L).powerBasis ℚ).basis.reindex
    (finCongr (by
      have hp : p.Prime := Fact.out
      rw [IsPrimitiveRoot.powerBasis_dim,
        ← (IsCyclotomicExtension.zeta_spec p ℚ L).minpoly_eq_cyclotomic_of_irreducible
          (Polynomial.cyclotomic.irreducible_rat hp.pos),
        Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]))

/-- Evaluating `CyclotomicField.cyclotomicPowBasis p L` at `i : Fin (p - 1)` yields $\eta_p^i$. -/
@[simp, grind =]
theorem cyclotomicPowBasis_apply (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] (i : Fin (p - 1)) :
    cyclotomicPowBasis p L i = (IsCyclotomicExtension.zeta p ℚ L) ^ (i : ℕ) := by
  simp [cyclotomicPowBasis, IsPrimitiveRoot.powerBasis_gen]

/-- Trace of any power $\eta_p^m$ in a prime cyclotomic extension $L / \mathbb{Q}$ ($p$ prime):
`p - 1` when $p \mid m$, and `-1` otherwise. -/
theorem trace_zeta_pow (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] (m : ℕ) :
    Algebra.trace ℚ L ((IsCyclotomicExtension.zeta p ℚ L) ^ m) =
      if p ∣ m then (p : ℚ) - 1 else -1 := by
  have hp : p.Prime := Fact.out
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  let η : L := IsCyclotomicExtension.zeta p ℚ L
  have hη : IsPrimitiveRoot η p := IsCyclotomicExtension.zeta_spec p ℚ L
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hfin : Module.finrank ℚ L = p - 1 := by
    rw [IsCyclotomicExtension.finrank L hirr, Nat.totient_prime hp]
  by_cases hdvd : p ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have h1 : η ^ (p * k) = 1 := by rw [pow_mul, hη.pow_eq_one, one_pow]
    rw [show (IsCyclotomicExtension.zeta p ℚ L) ^ (p * k) = (1 : L) from h1,
      ← (algebraMap ℚ L).map_one, Algebra.trace_algebraMap, hfin, nsmul_eq_mul, mul_one,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  · simp only [hdvd, ↓reduceIte]
    apply (algebraMap ℚ L).injective
    rw [_root_.trace_eq_sum_automorphisms, map_neg, map_one]
    let e := IsCyclotomicExtension.autEquivPow L hirr
    have hsum : ∑ σ : Gal(L/ℚ), σ (η ^ m) = ∑ u : (ZMod p)ˣ, (η ^ m) ^ (u : ZMod p).val := by
      refine Fintype.sum_equiv e.toEquiv (fun σ ↦ σ (η ^ m))
        (fun u ↦ (η ^ m) ^ (u : ZMod p).val) fun σ ↦ ?_
      rw [map_pow]
      have hspec : σ η = η ^ (e σ : ZMod p).val :=
        IsCyclotomicExtension.autEquivPow_spec L hirr σ
      change σ η ^ m = (η ^ m) ^ (e σ : ZMod p).val
      rw [hspec, ← pow_mul, ← pow_mul, mul_comm]
    rw [hsum]
    have hnot1 : η ^ m ≠ 1 := fun h1 ↦ hdvd (hη.dvd_of_pow_eq_one m h1)
    have hgeom : ∑ a ∈ Finset.range p, (η ^ m) ^ a = 0 := by
      have hmul : (∑ a ∈ Finset.range p, (η ^ m) ^ a) * (η ^ m - 1) = 0 := by
        rw [geom_sum_mul, ← pow_mul, mul_comm m p, pow_mul, hη.pow_eq_one, one_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hnot1)
    have hsplit : ∑ u : (ZMod p)ˣ, (η ^ m) ^ (u : ZMod p).val =
        (∑ a ∈ Finset.range p, (η ^ m) ^ a) - 1 := by
      have hinj : Function.Injective (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) := fun u v h ↦
        Units.ext (ZMod.val_injective p h)
      have hsub : Finset.univ.image (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) =
          Finset.Ico 1 p := by
        ext a
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨u, rfl⟩
          refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, (u : ZMod p).val_lt⟩
          have hu0 : (u : ZMod p) = 0 := by
            rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero]
          exact u.ne_zero hu0
        · rintro ⟨ha1, hap⟩
          have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt ha1 hap)).symm
          refine ⟨ZMod.unitOfCoprime a hcop, ?_⟩
          simp [ZMod.val_natCast_of_lt hap]
      rw [← Finset.sum_image (f := fun a ↦ (η ^ m) ^ a) (fun u _ v _ h ↦ hinj h), hsub]
      have hsplit2 : ∑ a ∈ Finset.range p, (η ^ m) ^ a =
          (η ^ m) ^ 0 + ∑ a ∈ Finset.Ico 1 p, (η ^ m) ^ a := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
      rw [hsplit2, pow_zero]
      ring
    rw [hsplit, hgeom, zero_sub]

/-- Entrywise trace formula for the power basis $\{1, \eta_p, \dots, \eta_p^{p-2}\}$ of
$\mathbb{Q}(\eta_p)/\mathbb{Q}$ ($p$ prime):
$\mathrm{Tr}(e_i e_k) = p - 1$ if $p \mid i + k$ (in $0$-indexed `Fin (p - 1)`), and $-1$ otherwise.
-/
theorem trace_cyclotomicPowBasis_mul (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] (i k : Fin (p - 1)) :
    Algebra.trace ℚ L (cyclotomicPowBasis p L i * cyclotomicPowBasis p L k) =
      if p ∣ (i : ℕ) + (k : ℕ) then (p : ℚ) - 1 else -1 := by
  rw [cyclotomicPowBasis_apply, cyclotomicPowBasis_apply, ← pow_add, trace_zeta_pow]

/-- Top-left $2 \times 2$ block $X$ of the inverse trace matrix $U = A^{-1}$ for
$\mathbb{Q}(\eta_p)$ ($p \ge 5$). -/
def cyclotomicDualX (p : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (p : ℚ)⁻¹
    | 0, 1 => -(p : ℚ)⁻¹
    | 1, 0 => -(p : ℚ)⁻¹
    | 1, 1 => -2 * (p : ℚ)⁻¹

/-- Top-right $2 \times (p - 3)$ block $Y$ of the inverse trace matrix $U = A^{-1}$ for
$\mathbb{Q}(\eta_p)$ ($p \ge 5$). -/
def cyclotomicDualY (p : ℕ) : Matrix (Fin 2) (Fin (p - 3)) ℚ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else -(p : ℚ)⁻¹

/-- Bottom-right $(p - 3) \times (p - 3)$ anti-diagonal block $Z$ of the inverse trace matrix
$U = A^{-1}$ for $\mathbb{Q}(\eta_p)$ ($p \ge 5$). -/
def cyclotomicDualZ (p : ℕ) : Matrix (Fin (p - 3)) (Fin (p - 3)) ℚ :=
  Matrix.of fun i j ↦ if (i : ℕ) + (j : ℕ) + 4 = p then (p : ℚ)⁻¹ else 0

/-- Explicit inverse trace matrix $U = \begin{pmatrix} X & Y \\ Y^t & Z \end{pmatrix}$ of size
$(p - 1) \times (p - 1)$ for the power basis $\{1, \eta_p, \dots, \eta_p^{p-2}\}$ of
$\mathbb{Q}(\eta_p)/\mathbb{Q}$ when $p \ge 5$. -/
def cyclotomicDualMatrix (p : ℕ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then (p : ℚ)⁻¹ else if (j : ℕ) = 1 then -(p : ℚ)⁻¹ else 0
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 0 then -(p : ℚ)⁻¹
      else if (j : ℕ) = 1 then -2 * (p : ℚ)⁻¹
      else -(p : ℚ)⁻¹
    else
      if (j : ℕ) = 0 then 0
      else if (j : ℕ) = 1 then -(p : ℚ)⁻¹
      else if (i : ℕ) + (j : ℕ) = p then (p : ℚ)⁻¹
      else 0

/-- Block-matrix equivalence identifying `cyclotomicDualMatrix p` with
`Matrix.fromBlocks (cyclotomicDualX p) (cyclotomicDualY p)` and the transpose/bottom blocks
under the index split `Fin 2 ⊕ Fin (p - 3) ≃ Fin (p - 1)` for $p \ge 5$. -/
theorem cyclotomicDualMatrix_eq_fromBlocks (p : ℕ) (hp5 : 5 ≤ p) :
    (cyclotomicDualMatrix p).submatrix
        (finSumFinEquiv.trans (finCongr (by omega)))
        (finSumFinEquiv.trans (finCongr (by omega))) =
      Matrix.fromBlocks (cyclotomicDualX p) (cyclotomicDualY p)
        (cyclotomicDualY p).transpose (cyclotomicDualZ p) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [cyclotomicDualMatrix, cyclotomicDualX]
  · have hj : (j : ℕ) < p - 3 := j.isLt
    fin_cases i
    · have h1 : 2 + (j : ℕ) ≠ 1 := by omega
      simp [cyclotomicDualMatrix, cyclotomicDualY, h1]
    · have h1 : 2 + (j : ℕ) ≠ 1 := by omega
      simp [cyclotomicDualMatrix, cyclotomicDualY, h1]
  · have hi : (i : ℕ) < p - 3 := i.isLt
    fin_cases j
    · have h1 : 2 + (i : ℕ) ≠ 1 := by omega
      simp [cyclotomicDualMatrix, cyclotomicDualY, h1]
    · have h1 : 2 + (i : ℕ) ≠ 1 := by omega
      simp [cyclotomicDualMatrix, cyclotomicDualY, h1]
  · have hvi : ∀ h : 2 + (p - 3) = p - 1,
        ((finSumFinEquiv.trans (finCongr h)) (Sum.inr i) : ℕ) = 2 + (i : ℕ) := fun _ ↦ by
      simp [finSumFinEquiv]
    have hvj : ∀ h : 2 + (p - 3) = p - 1,
        ((finSumFinEquiv.trans (finCongr h)) (Sum.inr j) : ℕ) = 2 + (j : ℕ) := fun _ ↦ by
      simp [finSumFinEquiv]
    rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, cyclotomicDualMatrix, Matrix.of_apply,
      cyclotomicDualZ, Matrix.of_apply, hvi _, hvj _]
    have hi0 : 2 + (i : ℕ) ≠ 0 := by omega
    have hi1 : 2 + (i : ℕ) ≠ 1 := by omega
    have hj0 : 2 + (j : ℕ) ≠ 0 := by omega
    have hj1 : 2 + (j : ℕ) ≠ 1 := by omega
    simp only [hi0, ↓reduceIte, hi1, hj0, hj1]
    have hsum : (2 + (i : ℕ) + (2 + (j : ℕ)) = p) ↔ ((i : ℕ) + (j : ℕ) + 4 = p) := by omega
    simp only [hsum]

/-- Direct matrix-multiplication verification that $A \cdot U = I$ for the power basis trace
matrix $A$ of a prime cyclotomic extension $L/\mathbb{Q}$ ($p \ge 5$ prime) and the block matrix
$U = \mathrm{cyclotomicDualMatrix}\ p$. -/
theorem traceMatrix_cyclotomicPowBasis_mul_cyclotomicDualMatrix (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {p} ℚ L] :
    Algebra.traceMatrix ℚ (cyclotomicPowBasis p L) * cyclotomicDualMatrix p = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  let e := cyclotomicPowBasis p L
  have hA (a b : Fin (p - 1)) :
      Algebra.traceMatrix ℚ e a b = if p ∣ (a : ℕ) + (b : ℕ) then (p : ℚ) - 1 else -1 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, trace_cyclotomicPowBasis_mul]
  have hdvd_eq (a b : Fin (p - 1)) :
      p ∣ (a : ℕ) + (b : ℕ) ↔
        ((a : ℕ) = 0 ∧ (b : ℕ) = 0) ∨ (2 ≤ (a : ℕ) ∧ (b : ℕ) = p - (a : ℕ)) := by
    have ha := a.isLt
    have hb := b.isLt
    constructor
    · rintro ⟨q, hq⟩
      have hq_le : q ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hgt2 : 2 ≤ q := hgt
        have h2q : 2 * p ≤ p * q := by nlinarith
        omega
      interval_cases q
      · left; omega
      · right; omega
    · rintro (⟨ha0, hb0⟩ | ⟨ha2, hb_eq⟩)
      · rw [ha0, hb0]
        exact dvd_zero p
      · use 1; omega
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_A_one : ∀ b : Fin (p - 1),
      Algebra.traceMatrix ℚ e i b =
        (if (i : ℕ) = 0 then (if (b : ℕ) = 0 then (p : ℚ) else 0)
         else if (i : ℕ) = 1 then 0
         else if (b : ℕ) = p - (i : ℕ) then (p : ℚ) else 0) - 1 := by
    intro b
    rw [hA i b]
    simp only [hdvd_eq]
    have hi := i.isLt
    have hb := b.isLt
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · simp only [hi0, ↓reduceIte, Nat.not_le_of_lt (by omega : 0 < 2), false_and, or_false,
        true_and]
      split_ifs <;> ring
    · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
      · simp only [hi1, one_ne_zero, ↓reduceIte, zero_sub]
        split_ifs with h
        · exfalso
          rcases h with ⟨h0, _⟩ | ⟨h2, _⟩
          · exact h0
          · exact absurd h2 (by decide)
        · rfl
      · have hi2 : 2 ≤ (i : ℕ) := by omega
        simp only [hi0, ↓reduceIte, hi1, hi2, true_and, false_and, false_or]
        split_ifs <;> ring
  have hcol_sum : ∑ b : Fin (p - 1), cyclotomicDualMatrix p b k =
      if (k : ℕ) = 1 then -1 else 0 := by
    have hk_lt := k.isLt
    have h0lt : 0 < p - 1 := by omega
    have h1lt : 1 < p - 1 := by omega
    let b0 : Fin (p - 1) := ⟨0, h0lt⟩
    let b1 : Fin (p - 1) := ⟨1, h1lt⟩
    have hb01 : b0 ≠ b1 := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [b0, b1] at hv
      omega
    have hsplit : ∑ b : Fin (p - 1), cyclotomicDualMatrix p b k =
        cyclotomicDualMatrix p b0 k + cyclotomicDualMatrix p b1 k +
          ∑ b ∈ (Finset.univ.erase b0).erase b1, cyclotomicDualMatrix p b k := by
      have h1 : ∑ b : Fin (p - 1), cyclotomicDualMatrix p b k =
          cyclotomicDualMatrix p b0 k + ∑ b ∈ Finset.univ.erase b0, cyclotomicDualMatrix p b k :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)).symm
      rw [h1, ← Finset.add_sum_erase (Finset.univ.erase b0) _
        (Finset.mem_erase.mpr ⟨hb01.symm, Finset.mem_univ b1⟩), add_assoc]
    rw [hsplit]
    rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
    · have hrest : ∑ b ∈ (Finset.univ.erase b0).erase b1, cyclotomicDualMatrix p b k = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have hb0' : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
            (Fin.ext h)
          have hb1' : (b : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
          simp [cyclotomicDualMatrix, hb0', hb1', hk0]
      rw [hrest, add_zero]
      simp [cyclotomicDualMatrix, b0, b1, hk0]
    · rcases eq_or_ne (k : ℕ) 1 with hk1 | hk1
      · have hcard : ((Finset.univ.erase b0).erase b1).card = p - 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb01.symm, Finset.mem_univ b1⟩),
            Finset.card_erase_of_mem (Finset.mem_univ b0), Finset.card_univ, Fintype.card_fin]
          omega
        have hrest : ∑ b ∈ (Finset.univ.erase b0).erase b1, cyclotomicDualMatrix p b k =
            ((p - 3 : ℕ) : ℚ) * -(p : ℚ)⁻¹ := by
          have hconst : ∀ b ∈ (Finset.univ.erase b0).erase b1,
              cyclotomicDualMatrix p b k = -(p : ℚ)⁻¹ := fun b hb ↦ by
            have hb0' : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
              (Fin.ext h)
            have hb1' : (b : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
            simp [cyclotomicDualMatrix, hb0', hb1', hk1]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
        rw [hrest]
        dsimp [cyclotomicDualMatrix, b0, b1]
        simp only [hk1, ↓reduceIte, one_ne_zero]
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        field_simp [hp0]
        ring
      · have hk2 : 2 ≤ (k : ℕ) := by omega
        have hpk_lt : p - (k : ℕ) < p - 1 := by omega
        let bk : Fin (p - 1) := ⟨p - (k : ℕ), hpk_lt⟩
        have hbk0 : bk ≠ b0 := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [bk, b0] at hv
          omega
        have hbk1 : bk ≠ b1 := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [bk, b1] at hv
          omega
        have hbk_mem : bk ∈ (Finset.univ.erase b0).erase b1 :=
          Finset.mem_erase.mpr ⟨hbk1, Finset.mem_erase.mpr ⟨hbk0, Finset.mem_univ bk⟩⟩
        have hbk_val0 : (bk : ℕ) ≠ 0 := by dsimp [bk]; omega
        have hbk_val1 : (bk : ℕ) ≠ 1 := by dsimp [bk]; omega
        have hbk_sum : (bk : ℕ) + (k : ℕ) = p := by dsimp [bk]; omega
        have hrest :
            ∑ b ∈ (Finset.univ.erase b0).erase b1, cyclotomicDualMatrix p b k = (p : ℚ)⁻¹ := by
          rw [Finset.sum_eq_single bk]
          · simp [cyclotomicDualMatrix, hbk_val0, hbk_val1, hk0, hk1, hbk_sum]
          · intro b hb hne
            have hb0' : (b : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
              (Fin.ext h)
            have hb1' : (b : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
            have hne' : (b : ℕ) + (k : ℕ) ≠ p := fun h ↦ hne (Fin.ext (by dsimp [bk]; omega))
            simp [cyclotomicDualMatrix, hb0', hb1', hk0, hk1, hne']
          · intro hnot
            exact absurd hbk_mem hnot
        rw [hrest]
        dsimp [cyclotomicDualMatrix, b0, b1]
        simp [hk0, hk1]
  have hsum_eq : ∑ b : Fin (p - 1), Algebra.traceMatrix ℚ e i b * cyclotomicDualMatrix p b k =
      (∑ b : Fin (p - 1),
        (if (i : ℕ) = 0 then (if (b : ℕ) = 0 then (p : ℚ) else 0)
         else if (i : ℕ) = 1 then 0
         else if (b : ℕ) = p - (i : ℕ) then (p : ℚ) else 0) *
          cyclotomicDualMatrix p b k) -
      ∑ b : Fin (p - 1), cyclotomicDualMatrix p b k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hsum_A_one b, sub_mul, one_mul]
  rw [hsum_eq, hcol_sum]
  have hi_lt := i.isLt
  have hk_lt := k.isLt
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · let b0 : Fin (p - 1) := ⟨0, by omega⟩
    have hfirst : (∑ b : Fin (p - 1),
        (if (i : ℕ) = 0 then (if (b : ℕ) = 0 then (p : ℚ) else 0)
         else if (i : ℕ) = 1 then 0
         else if (b : ℕ) = p - (i : ℕ) then (p : ℚ) else 0) *
          cyclotomicDualMatrix p b k) = (p : ℚ) * cyclotomicDualMatrix p b0 k := by
      rw [Finset.sum_eq_single b0]
      · simp [hi0, b0]
      · intro b _ hne
        have hb0' : (b : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [hi0, hb0']
      · intro hnot
        exact absurd (Finset.mem_univ b0) hnot
    rw [hfirst]
    rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
    · have hik : i = k := Fin.ext (hi0.trans hk0.symm)
      simp [hik, cyclotomicDualMatrix, b0, hk0, mul_inv_cancel₀ hp0]
    · have hik : i ≠ k := fun h ↦ hk0 ((congrArg Fin.val h).symm.trans hi0)
      rcases eq_or_ne (k : ℕ) 1 with hk1 | hk1
      · simp [hik, cyclotomicDualMatrix, b0, hk1, mul_inv_cancel₀ hp0]
      · simp [hik, cyclotomicDualMatrix, b0, hk0, hk1]
  · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
    · have hfirst : (∑ b : Fin (p - 1),
          (if (i : ℕ) = 0 then (if (b : ℕ) = 0 then (p : ℚ) else 0)
           else if (i : ℕ) = 1 then 0
           else if (b : ℕ) = p - (i : ℕ) then (p : ℚ) else 0) *
            cyclotomicDualMatrix p b k) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [hi1]
      rw [hfirst, zero_sub]
      rcases eq_or_ne (k : ℕ) 1 with hk1 | hk1
      · have hik : i = k := Fin.ext (hi1.trans hk1.symm)
        simp [hik, hk1]
      · have hik : i ≠ k := fun h ↦ hk1 ((congrArg Fin.val h).symm.trans hi1)
        simp [hik, hk1]
    · have hi2 : 2 ≤ (i : ℕ) := by omega
      let bi : Fin (p - 1) := ⟨p - (i : ℕ), by omega⟩
      have hfirst : (∑ b : Fin (p - 1),
          (if (i : ℕ) = 0 then (if (b : ℕ) = 0 then (p : ℚ) else 0)
           else if (i : ℕ) = 1 then 0
           else if (b : ℕ) = p - (i : ℕ) then (p : ℚ) else 0) *
            cyclotomicDualMatrix p b k) = (p : ℚ) * cyclotomicDualMatrix p bi k := by
        rw [Finset.sum_eq_single bi]
        · simp [hi0, hi1, bi]
        · intro b _ hne
          have hbne : (b : ℕ) ≠ p - (i : ℕ) := fun h ↦ hne (Fin.ext h)
          simp [hi0, hi1, hbne]
        · intro hnot
          exact absurd (Finset.mem_univ bi) hnot
      rw [hfirst]
      have hbi0 : (bi : ℕ) ≠ 0 := by dsimp [bi]; omega
      have hbi1 : (bi : ℕ) ≠ 1 := by dsimp [bi]; omega
      rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
      · have hik : i ≠ k := fun h ↦ hi0 ((congrArg Fin.val h).trans hk0)
        simp [hik, cyclotomicDualMatrix, hbi0, hbi1, hk0]
      · rcases eq_or_ne (k : ℕ) 1 with hk1 | hk1
        · have hik : i ≠ k := fun h ↦ hi1 ((congrArg Fin.val h).trans hk1)
          simp [hik, cyclotomicDualMatrix, hbi0, hbi1, hk1, mul_inv_cancel₀ hp0]
        · have hk2 : 2 ≤ (k : ℕ) := by omega
          by_cases hik : i = k
          · subst hik
            have hsum_p : (bi : ℕ) + (i : ℕ) = p := by dsimp [bi]; omega
            simp [cyclotomicDualMatrix, hbi0, hbi1, hk0, hk1, hsum_p, mul_inv_cancel₀ hp0]
          · have hne_p : (bi : ℕ) + (k : ℕ) ≠ p := fun h ↦
              hik (Fin.ext (by dsimp [bi] at h; omega))
            simp [hik, cyclotomicDualMatrix, hbi0, hbi1, hk0, hk1, hne_p]

/-- The explicit block matrix `cyclotomicDualMatrix p` equals the inverse
`(Algebra.traceMatrix ℚ (cyclotomicPowBasis p L))⁻¹` for every prime $p \ge 5$. -/
theorem cyclotomicDualMatrix_eq_traceMatrix_inv (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {p} ℚ L] :
    cyclotomicDualMatrix p = (Algebra.traceMatrix ℚ (cyclotomicPowBasis p L))⁻¹ :=
  (Matrix.inv_eq_right_inv
    (traceMatrix_cyclotomicPowBasis_mul_cyclotomicDualMatrix p hp5 L)).symm

/-- Concrete example on `CyclotomicField 5 ℚ`: instantiates `cyclotomicPowBasis` and confirms
the inverse trace matrix formula $U = A^{-1}$ on the cyclotomic field
$\mathbb{Q}(\eta_5)/\mathbb{Q}$. -/
theorem cyclotomicField5_dualMatrix_witness :
    ∃ (h : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ)),
      let _ := h
      cyclotomicDualMatrix 5 =
        (Algebra.traceMatrix ℚ
          (@cyclotomicPowBasis 5 ⟨by decide⟩ (CyclotomicField 5 ℚ) _ _ h))⁻¹ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have halg : (inferInstance : Algebra ℚ (CyclotomicField 5 ℚ)) = CyclotomicField.algebra 5 ℚ :=
    Subsingleton.elim _ _
  have hcyc : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) := by
    have h0 := CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 5 ℚ
    convert h0
  exact ⟨hcyc, cyclotomicDualMatrix_eq_traceMatrix_inv 5 (by decide) (CyclotomicField 5 ℚ)⟩

end CyclotomicField

end DualBasisMatrixAndCyclotomic

end Papers.arxiv_2405_18121
