module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuka Hashimoto, Masahiro Ikeda, Hachem
   Kadri, "$C^*$-Algebraic Machine Learning: Moving in a New Direction", arXiv:2402.02637 (v2),
   https://arxiv.org/abs/2402.02637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarModelTheory.FullGroupAlgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import PaperLib.Analysis.CStarAlgebra.Irreducible
import PaperLib.Analysis.CStarAlgebra.PureState

/-!
# Foundations of $C^*$-Algebras for $C^*$-Algebraic Machine Learning

This module formalizes the $C^*$-algebraic preliminaries of Hashimoto, Ikeda, and Kadri
(`arXiv:2402.02637v2`) on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms:

- **Axiomatic characterization of $C^*$-algebras**: equivalence between Mathlib's `CStarAlgebra`
  and complex Banach algebras equipped with a conjugate-linear (`cstar_star_antilinear`),
  antimultiplicative (`cstar_star_mul`), bijective involutive (`cstar_star_involutive`,
  `cstar_star_bijective`) star operation satisfying submultiplicativity (`cstar_norm_mul_le`) and
  the $C^*$-identity $\|c^* c\| = \|c\|^2$ (`cstar_norm_star_mul_self`), realized constructively
  by `cstarAlgebraOfPaperAxioms` and `cstarAlgebra_iff_paperAxioms`.
- **Positivity, spectral order, and $C^*$-valued absolute value**: equivalence between
  `IsPositiveElem` ($c = d^* d$), membership in the positive cone `positiveCone`, and
  nonnegativity in the spectral order `CStarAlgebra.spectralOrder`
  (`isPositiveElem_iff_spectralNonneg`, `spectralLe_iff_isPositiveElem`), together with existence,
  uniqueness, positivity, and norm-preservation of the $\mathcal{A}$-valued absolute value
  `cstarAbs` (`cstarAbs_isPositiveElem`, `cstarAbs_sq`, `cstarAbs_unique`, `norm_cstarAbs`).
- **Canonical $C^*$-algebra instances and matrix operator-norm bound**: continuous functions
  $C(\mathcal{Z}, \mathbb{C})$ on compact spaces (`continuousMap_isPositiveElem_iff`), bounded
  linear operators $\mathcal{B}(\mathcal{W})$ on Hilbert spaces
  (`continuousLinearMap_isPositiveElem_iff`, `exists_noncomm_continuousLinearMap`), square
  matrices $\mathbb{C}^{d \times d}$ with the Frobenius upper bound on the operator norm
  (`l2_opNorm_le_frobenius`) and closed block-diagonal $C^*$-subalgebras
  (`blockDiagStarSubalgebra`), and finite group $C^*$-algebras $C^*(G)$ via both
  `CStarAlgebra.GroupCStarAlgebra` and the concrete finite-group convolution $*$-algebra
  `FinGroupConvolutionAlg`.
-/

public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_02637

/-! ### $C^*$-Algebra Axioms -/

section CStarAxioms

/-- Every `CStarAlgebra` satisfies conjugate-linear involution on linear combinations:
$(\alpha c + \beta d)^* = \overline{\alpha} c^* + \overline{\beta} d^*$. -/
theorem cstar_star_antilinear {A : Type*} [CStarAlgebra A]
    (α β : ℂ) (c d : A) :
    star (α • c + β • d) = star α • star c + star β • star d := by
  simp [star_add, star_smul]

/-- Every `CStarAlgebra` satisfies antimultiplicativity of the involution:
$(c d)^* = d^* c^*$. -/
theorem cstar_star_mul {A : Type*} [CStarAlgebra A] (c d : A) :
    star (c * d) = star d * star c :=
  star_mul c d

/-- Every `CStarAlgebra` satisfies involutivity of $(\cdot)^*$: $(c^*)^* = c$. -/
theorem cstar_star_involutive {A : Type*} [CStarAlgebra A] (c : A) :
    star (star c) = c :=
  star_star c

/-- The involution $(\cdot)^* : \mathcal{A} \to \mathcal{A}$ on a `CStarAlgebra` is a bijection. -/
theorem cstar_star_bijective {A : Type*} [CStarAlgebra A] :
    Function.Bijective (star : A → A) :=
  Function.Involutive.bijective star_star

/-- Every `CStarAlgebra` satisfies Banach submultiplicativity: $\|c d\| \le \|c\| \|d\|$. -/
theorem cstar_norm_mul_le {A : Type*} [CStarAlgebra A] (c d : A) :
    ‖c * d‖ ≤ ‖c‖ * ‖d‖ :=
  norm_mul_le c d

/-- Every `CStarAlgebra` satisfies the $C^*$-identity: $\|c^* c\| = \|c\|^2$. -/
theorem cstar_norm_star_mul_self {A : Type*} [CStarAlgebra A] (c : A) :
    ‖star c * c‖ = ‖c‖ ^ 2 := by
  rw [CStarRing.norm_star_mul_self, sq]

/-- Constructs a Mathlib `CStarAlgebra` structure on a complex Banach algebra equipped with a
conjugate-linear, antimultiplicative involution satisfying $\|c^* c\| = \|c\|^2$. -/
@[instance_reducible]
def cstarAlgebraOfPaperAxioms {A : Type*} [NormedRing A] [Star A] [CompleteSpace A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (h_antilin : ∀ (α β : ℂ) (c d : A),
      star (α • c + β • d) = star α • star c + star β • star d)
    (h_mul : ∀ c d : A, star (c * d) = star d * star c)
    (h_invol : ∀ c : A, star (star c) = c)
    (h_submul : ∀ c d : A, ‖c * d‖ ≤ ‖c‖ * ‖d‖)
    (h_cstar : ∀ c : A, ‖star c * c‖ = ‖c‖ ^ 2) :
    CStarAlgebra A :=
  let alg : Algebra ℂ A := Algebra.ofModule smul_mul_assoc mul_smul_comm
  { dist_eq := NormedRing.dist_eq
    norm_mul_le := h_submul
    star_involutive := h_invol
    star_mul := h_mul
    star_add := fun c d ↦ by
      simpa using h_antilin 1 1 c d
    norm_mul_self_le := fun c ↦ by
      rw [h_cstar c, sq]
    algebraMap := alg.algebraMap
    commutes' := alg.commutes'
    smul_def' := alg.smul_def'
    norm_smul_le := norm_smul_le
    star_smul := fun α c ↦ by
      have hzero : star (0 : A) = 0 := by
        simpa using h_antilin 0 0 0 0
      simpa [hzero] using h_antilin α 0 c 0 }

/-- A complex Banach algebra with involution admits a `CStarAlgebra` structure extending its
operations if and only if it satisfies the conjugate-linear involution, submultiplicativity, and
$C^*$-identity axioms. -/
theorem cstarAlgebra_iff_paperAxioms (A : Type*) [NormedRing A] [Star A]
    [CompleteSpace A] [instN : NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    (∃ inst : CStarAlgebra A,
        (∀ x y : A, @Mul.mul A inst.toMul x y = x * y) ∧
        (∀ x y : A, @Add.add A inst.toAdd x y = x + y) ∧
        (∀ x : A, @Star.star A inst.toStar x = star x) ∧
        (∀ (r : ℂ) (x : A), @SMul.smul ℂ A inst.toSMul r x = @SMul.smul ℂ A instN.toSMul r x) ∧
        (∀ x : A, @Norm.norm A inst.toNorm x = ‖x‖)) ↔
      (∀ (α β : ℂ) (c d : A),
        star (α • c + β • d) = star α • star c + star β • star d) ∧
      (∀ c d : A, star (c * d) = star d * star c) ∧
      (∀ c : A, star (star c) = c) ∧
      (∀ c d : A, ‖c * d‖ ≤ ‖c‖ * ‖d‖) ∧
      (∀ c : A, ‖star c * c‖ = ‖c‖ ^ 2) := by
  refine ⟨?_, fun ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨cstarAlgebraOfPaperAxioms h1 h2 h3 h4 h5,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rintro ⟨inst, hmul, hadd, hstar, hsmul, hnorm⟩
  refine ⟨fun α β c d ↦ ?_, fun c d ↦ ?_, fun c ↦ ?_, fun c d ↦ ?_, fun c ↦ ?_⟩
  · refine Eq.trans ?_ (Eq.trans (@cstar_star_antilinear A inst α β c d) ?_)
    · rw [← hstar]
      refine congrArg (@Star.star A inst.toStar) ?_
      exact (hadd _ _).symm.trans
        (congrArg₂ (@Add.add A inst.toAdd) (hsmul α c).symm (hsmul β d).symm)
    · exact (congrArg₂ (@Add.add A inst.toAdd)
        ((congrArg (@SMul.smul ℂ A inst.toSMul (star α)) (hstar c)).trans
          (hsmul (star α) (star c)))
        ((congrArg (@SMul.smul ℂ A inst.toSMul (star β)) (hstar d)).trans
          (hsmul (star β) (star d)))).trans (hadd _ _)
  · calc star (c * d)
        = @Star.star A inst.toStar (@Mul.mul A inst.toMul c d) := by rw [← hmul, ← hstar]
      _ = @Mul.mul A inst.toMul (@Star.star A inst.toStar d) (@Star.star A inst.toStar c) :=
          @cstar_star_mul A inst c d
      _ = star d * star c := by rw [hstar, hstar, hmul]
  · calc star (star c)
        = @Star.star A inst.toStar (@Star.star A inst.toStar c) := by rw [← hstar, ← hstar]
      _ = c := @cstar_star_involutive A inst c
  · calc ‖c * d‖
        = @Norm.norm A inst.toNorm (@Mul.mul A inst.toMul c d) := by rw [← hmul, ← hnorm]
      _ ≤ @Norm.norm A inst.toNorm c * @Norm.norm A inst.toNorm d :=
          @cstar_norm_mul_le A inst c d
      _ = ‖c‖ * ‖d‖ := by rw [hnorm, hnorm]
  · calc ‖star c * c‖
        = @Norm.norm A inst.toNorm (@Mul.mul A inst.toMul (@Star.star A inst.toStar c) c) := by
          rw [← hstar, ← hmul, ← hnorm]
      _ = (@Norm.norm A inst.toNorm c) ^ 2 := @cstar_norm_star_mul_self A inst c
      _ = ‖c‖ ^ 2 := by rw [hnorm]

/-- Constructs a Mathlib `NonUnitalCStarAlgebra` structure (without requiring a unit, matching
Definition 2.1) on a non-unital complex Banach algebra equipped with a conjugate-linear,
antimultiplicative involution satisfying $\|c^* c\| = \|c\|^2$. -/
@[instance_reducible]
def nonUnitalCStarAlgebraOfPaperAxioms {A : Type*} [NonUnitalNormedRing A] [Star A]
    [CompleteSpace A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (h_antilin : ∀ (α β : ℂ) (c d : A),
      star (α • c + β • d) = star α • star c + star β • star d)
    (h_mul : ∀ c d : A, star (c * d) = star d * star c)
    (h_invol : ∀ c : A, star (star c) = c)
    (h_cstar : ∀ c : A, ‖star c * c‖ = ‖c‖ ^ 2) :
    NonUnitalCStarAlgebra A where
  toNonUnitalNormedRing := inferInstance
  toNormedSpace := inferInstance
  complete := CompleteSpace.complete
  smul_assoc := smul_assoc
  smul_comm := smul_comm
  star_involutive := h_invol
  star_mul := h_mul
  star_add c d := by simpa using h_antilin 1 1 c d
  norm_mul_self_le c := by rw [h_cstar c, sq]
  star_smul α c := by
    have hzero : star (0 : A) = 0 := by simpa using h_antilin 0 0 0 0
    simpa [hzero] using h_antilin α 0 c 0

/-- Equivalence between `NonUnitalCStarAlgebra` and the paper's Definition 2.1 axioms (without
assuming a multiplicative identity). -/
theorem nonUnitalCStarAlgebra_iff_paperAxioms (A : Type*) [NonUnitalNormedRing A] [Star A]
    [CompleteSpace A] [instN : NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    (∃ inst : NonUnitalCStarAlgebra A,
        (∀ x y : A, @Mul.mul A inst.toMul x y = x * y) ∧
        (∀ x y : A, @Add.add A inst.toAdd x y = x + y) ∧
        (∀ x : A, @Star.star A inst.toStar x = star x) ∧
        (∀ (r : ℂ) (x : A), @SMul.smul ℂ A inst.toSMul r x = @SMul.smul ℂ A instN.toSMul r x) ∧
        (∀ x : A, @Norm.norm A inst.toNorm x = ‖x‖)) ↔
      (∀ (α β : ℂ) (c d : A),
        star (α • c + β • d) = star α • star c + star β • star d) ∧
      (∀ c d : A, star (c * d) = star d * star c) ∧
      (∀ c : A, star (star c) = c) ∧
      (∀ c d : A, ‖c * d‖ ≤ ‖c‖ * ‖d‖) ∧
      (∀ c : A, ‖star c * c‖ = ‖c‖ ^ 2) := by
  refine ⟨?_, fun ⟨h1, h2, h3, _, h5⟩ ↦
    ⟨nonUnitalCStarAlgebraOfPaperAxioms h1 h2 h3 h5,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rintro ⟨inst, hmul, hadd, hstar, hsmul, hnorm⟩
  refine ⟨fun α β c d ↦ ?_, fun c d ↦ ?_, fun c ↦ ?_, fun c d ↦ ?_, fun c ↦ ?_⟩
  · have h_lin :=
      calc @Star.star A inst.toStar (@Add.add A inst.toAdd
            (@SMul.smul ℂ A inst.toSMul α c) (@SMul.smul ℂ A inst.toSMul β d))
          = @Add.add A inst.toAdd
              (@Star.star A inst.toStar (@SMul.smul ℂ A inst.toSMul α c))
              (@Star.star A inst.toStar (@SMul.smul ℂ A inst.toSMul β d)) :=
              inst.star_add _ _
        _ = @Add.add A inst.toAdd
              (@SMul.smul ℂ A inst.toSMul (star α) (@Star.star A inst.toStar c))
              (@SMul.smul ℂ A inst.toSMul (star β) (@Star.star A inst.toStar d)) :=
              congrArg₂ (@Add.add A inst.toAdd) (inst.star_smul α c) (inst.star_smul β d)
    refine Eq.trans ?_ (Eq.trans h_lin ?_)
    · rw [← hstar]
      refine congrArg (@Star.star A inst.toStar) ?_
      exact (hadd _ _).symm.trans
        (congrArg₂ (@Add.add A inst.toAdd) (hsmul α c).symm (hsmul β d).symm)
    · exact (congrArg₂ (@Add.add A inst.toAdd)
        ((congrArg (@SMul.smul ℂ A inst.toSMul (star α)) (hstar c)).trans
          (hsmul (star α) (star c)))
        ((congrArg (@SMul.smul ℂ A inst.toSMul (star β)) (hstar d)).trans
          (hsmul (star β) (star d)))).trans (hadd _ _)
  · calc star (c * d)
        = @Star.star A inst.toStar (@Mul.mul A inst.toMul c d) := by rw [← hmul, ← hstar]
      _ = @Mul.mul A inst.toMul (@Star.star A inst.toStar d) (@Star.star A inst.toStar c) :=
          inst.star_mul c d
      _ = star d * star c := by rw [hstar, hstar, hmul]
  · calc star (star c)
        = @Star.star A inst.toStar (@Star.star A inst.toStar c) := by rw [← hstar, ← hstar]
      _ = c := inst.star_involutive c
  · calc ‖c * d‖
        = @Norm.norm A inst.toNorm (@Mul.mul A inst.toMul c d) := by rw [← hmul, ← hnorm]
      _ ≤ @Norm.norm A inst.toNorm c * @Norm.norm A inst.toNorm d := inst.norm_mul_le c d
      _ = ‖c‖ * ‖d‖ := by rw [hnorm, hnorm]
  · have hcstar := @CStarRing.norm_star_mul_self A inst.toNonUnitalNormedRing inst.toStarRing
      inst.toCStarRing c
    calc ‖star c * c‖
        = @Norm.norm A inst.toNorm (@Mul.mul A inst.toMul (@Star.star A inst.toStar c) c) := by
          rw [← hstar, ← hmul, ← hnorm]
      _ = @Norm.norm A inst.toNorm c * @Norm.norm A inst.toNorm c := hcstar
      _ = (@Norm.norm A inst.toNorm c) ^ 2 := (sq _).symm
      _ = ‖c‖ ^ 2 := by rw [hnorm]

end CStarAxioms

/-! ### Positivity, Spectral Order, and $C^*$-Valued Absolute Value -/

section PositivityAndAbs

/-- An element $c$ of a $*$-ring $\mathcal{A}$ is **positive** if $c = d^* d$ for some
$d \in \mathcal{A}$. -/
def IsPositiveElem {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A] (c : A) : Prop :=
  ∃ d : A, c = star d * d

/-- Unfolding characterization of `IsPositiveElem`. -/
@[simp]
theorem isPositiveElem_iff {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A] {c : A} :
    IsPositiveElem c ↔ ∃ d : A, c = star d * d :=
  Iff.rfl

/-- The positive cone $\mathcal{A}_+ = \{c \in \mathcal{A} \mid \exists d \in \mathcal{A},\,
c = d^* d\}$ of a $*$-ring. -/
def positiveCone (A : Type*) [NonUnitalNonAssocSemiring A] [StarRing A] : Set A :=
  {c | IsPositiveElem c}

/-- Membership characterization for `positiveCone`. -/
@[simp]
theorem mem_positiveCone_iff {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A] {c : A} :
    c ∈ positiveCone A ↔ IsPositiveElem c :=
  Iff.rfl

/-- Every element of the form $d^* d$ is positive. -/
theorem isPositiveElem_star_mul_self {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A]
    (d : A) :
    IsPositiveElem (star d * d) :=
  ⟨d, rfl⟩

/-- Every positive element in a $*$-ring is self-adjoint. -/
theorem IsPositiveElem.isSelfAdjoint {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A] {c : A}
    (hc : IsPositiveElem c) : IsSelfAdjoint c := by
  obtain ⟨d, rfl⟩ := hc
  exact IsSelfAdjoint.star_mul_self d

/-- In a $C^*$-algebra $\mathcal{A}$, an element $c$ is positive ($c = d^* d$) if and only if
$0 \le_{\mathcal{A}} c$ in the canonical spectral order `CStarAlgebra.spectralOrder`. -/
theorem isPositiveElem_iff_spectralNonneg {A : Type*} [CStarAlgebra A] (c : A) :
    IsPositiveElem c ↔ @LE.le A (CStarAlgebra.spectralOrder A).toLE 0 c := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.symm

/-- In a $C^*$-algebra $\mathcal{A}$, $c \le_{\mathcal{A}} d$ in the spectral order if and only if
$d - c$ is positive. -/
theorem spectralLe_iff_isPositiveElem {A : Type*} [CStarAlgebra A] (c d : A) :
    @LE.le A (CStarAlgebra.spectralOrder A).toLE c d ↔ IsPositiveElem (d - c) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  rw [isPositiveElem_iff_spectralNonneg, sub_nonneg]

/-- The $\mathcal{A}$-valued absolute value $|c|_{\mathcal{A}} = (c^* c)^{1/2}$ defined via the
continuous functional calculus on the positive element $c^* c$. -/
noncomputable def cstarAbs {A : Type*} [CStarAlgebra A] (c : A) : A :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  CFC.sqrt (star c * c)

/-- The $\mathcal{A}$-valued absolute value $|c|_{\mathcal{A}}$ lies in $\mathcal{A}_+$. -/
theorem cstarAbs_isPositiveElem {A : Type*} [CStarAlgebra A] (c : A) :
    IsPositiveElem (cstarAbs c) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  exact (isPositiveElem_iff_spectralNonneg _).mpr (CFC.sqrt_nonneg (star c * c))

/-- The square of the $\mathcal{A}$-valued absolute value satisfies
$|c|_{\mathcal{A}}^2 = c^* c$. -/
theorem cstarAbs_sq {A : Type*} [CStarAlgebra A] (c : A) :
    cstarAbs c * cstarAbs c = star c * c := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hnonneg : (0 : A) ≤ star c * c := (isPositiveElem_iff_spectralNonneg _).mp ⟨c, rfl⟩
  exact CFC.sqrt_mul_sqrt_self (star c * c) hnonneg

/-- Uniqueness of the $\mathcal{A}$-valued absolute value: $|c|_{\mathcal{A}}$ is the unique
positive element $d \in \mathcal{A}_+$ satisfying $d^2 = c^* c$. -/
theorem cstarAbs_unique {A : Type*} [CStarAlgebra A] {c d : A}
    (hd : IsPositiveElem d) (hsq : d * d = star c * c) :
    d = cstarAbs c := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hd0 : (0 : A) ≤ d := (isPositiveElem_iff_spectralNonneg d).mp hd
  exact (CFC.sqrt_unique hsq hd0).symm

/-- The norm of the $\mathcal{A}$-valued absolute value equals the norm of $c$:
$\|\,|c|_{\mathcal{A}}\,\| = \|c\|$. -/
theorem norm_cstarAbs {A : Type*} [CStarAlgebra A] (c : A) :
    ‖cstarAbs c‖ = ‖c‖ := by
  have hsa : IsSelfAdjoint (cstarAbs c) := (cstarAbs_isPositiveElem c).isSelfAdjoint
  have hsq : ‖cstarAbs c‖ * ‖cstarAbs c‖ = ‖c‖ * ‖c‖ := by
    rw [← CStarRing.norm_star_mul_self, hsa.star_eq, cstarAbs_sq, CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg (cstarAbs c), norm_nonneg c]

end PositivityAndAbs

/-! ### Canonical Examples of $C^*$-Algebras -/

section ContinuousFunctionsExample

noncomputable example (Z : Type*) [TopologicalSpace Z] [CompactSpace Z] :
    CommCStarAlgebra C(Z, ℂ) :=
  inferInstance

/-- A continuous function $c \in C(\mathcal{Z}, \mathbb{C})$ on a topological space $\mathcal{Z}$
is positive if and only if $c(z)$ is real and nonnegative for every $z \in \mathcal{Z}$. -/
theorem continuousMap_isPositiveElem_iff {Z : Type*} [TopologicalSpace Z]
    (c : C(Z, ℂ)) :
    IsPositiveElem c ↔ ∀ z : Z, (c z).im = 0 ∧ 0 ≤ (c z).re := by
  constructor
  · rintro ⟨d, rfl⟩ z
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, RCLike.star_def]
    have hmul : starRingEnd ℂ (d z) * d z = ((Complex.normSq (d z) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hmul]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_re _ ▸ Complex.normSq_nonneg _⟩
  · intro hc
    refine ⟨⟨fun z ↦ ((Real.sqrt (c z).re : ℝ) : ℂ), by fun_prop⟩, ?_⟩
    ext z : 1
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.coe_mk,
      RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc z).2]
    exact Complex.ext rfl (hc z).1

/-- A continuous function $c \in C(\mathcal{Z}, \mathbb{C})$ on a topological space $\mathcal{Z}$
is positive if and only if $0 \le c(z)$ for every $z \in \mathcal{Z}$ in the complex order. -/
theorem continuousMap_isPositiveElem_iff_nonneg {Z : Type*} [TopologicalSpace Z]
    (c : C(Z, ℂ)) :
    IsPositiveElem c ↔ ∀ z : Z, (0 : ℂ) ≤ c z := by
  rw [continuousMap_isPositiveElem_iff]
  exact forall_congr' fun z ↦ by simp [Complex.le_def, eq_comm, and_comm]

end ContinuousFunctionsExample

section BoundedOperatorsExample

noncomputable example (W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] :
    CStarAlgebra (W →L[ℂ] W) :=
  inferInstance

/-- A bounded linear operator $T \in \mathcal{B}(\mathcal{W})$ on a complex Hilbert space
$\mathcal{W}$ is positive in the $C^*$-algebra sense ($T = S^* S$) if and only if it is
Hermitian positive semi-definite (`ContinuousLinearMap.IsPositive`). -/
theorem continuousLinearMap_isPositiveElem_iff {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (T : W →L[ℂ] W) :
    IsPositiveElem T ↔ T.IsPositive := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ContinuousLinearMap.isPositive_adjoint_comp_self S
  · intro hT
    rw [isPositiveElem_iff_spectralNonneg]
    refine ⟨by rw [sub_zero]; exact hT.isSelfAdjoint, ?_⟩
    rw [sub_zero, quasispectrumRestricts_iff_spectrumRestricts, SpectrumRestricts.nnreal_iff]
    intro r hr
    by_contra hlt
    push Not at hlt
    have hmemC : (r : ℂ) ∈ spectrum ℂ T :=
      hT.isSelfAdjoint.coe_mem_spectrum_complex.mpr hr
    let c : NNReal := ⟨-r, by linarith⟩
    have hc : 0 < c := Subtype.mk_lt_mk.mpr (by linarith)
    let f : W →L[ℂ] W := T - algebraMap ℂ (W →L[ℂ] W) (r : ℂ)
    have hunit : IsUnit f := by
      refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map f hc fun x ↦ ?_
      have hrx : (algebraMap ℂ (W →L[ℂ] W) (r : ℂ)) x = (r : ℂ) • x := rfl
      have hinner : @inner ℂ W _ (f x) x =
          @inner ℂ W _ (T x) x - (r : ℂ) * @inner ℂ W _ x x := by
        rw [sub_apply, hrx, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
      have hre : Complex.re (@inner ℂ W _ (f x) x) =
          Complex.re (@inner ℂ W _ (T x) x) - r * ‖x‖ ^ 2 := by
        rw [hinner, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hbound : ‖x‖ ^ 2 * (c : ℝ) ≤ Complex.re (@inner ℂ W _ (f x) x) := by
        have hpos : 0 ≤ Complex.re (@inner ℂ W _ (T x) x) := hT.re_inner_nonneg_left x
        have hcval : (c : ℝ) = -r := rfl
        rw [hcval, hre]
        linarith
      exact hbound.trans (Complex.re_le_norm _)
    have hunit_neg : IsUnit (algebraMap ℂ (W →L[ℂ] W) (r : ℂ) - T) := by
      have heq : algebraMap ℂ (W →L[ℂ] W) (r : ℂ) - T = -f := by
        simp [f]
      rw [heq]
      exact hunit.neg
    exact hmemC hunit_neg

/-- Whenever a complex Hilbert space $\mathcal{W}$ admits two orthogonal unit vectors,
$\mathcal{B}(\mathcal{W})$ is noncommutative, witnessed by the rank-one operators
$u \otimes v^*$ and $v \otimes u^*$. -/
theorem exists_noncomm_continuousLinearMap {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (horth : ∃ u v : W, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ @inner ℂ W _ u v = 0) :
    ∃ A B : W →L[ℂ] W, A * B ≠ B * A := by
  obtain ⟨u, v, hu, hv, huv⟩ := horth
  let A : W →L[ℂ] W := InnerProductSpace.rankOne ℂ u v
  let B : W →L[ℂ] W := InnerProductSpace.rankOne ℂ v u
  refine ⟨A, B, fun hcomm ↦ ?_⟩
  have h1 : (A * B) u = u := by
    simp [A, B, mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, hu, hv]
  have h2 : (B * A) u = 0 := by
    have hvu : @inner ℂ W _ v u = 0 := by
      rw [← inner_conj_symm, huv, map_zero]
    simp [A, B, mul_apply_eq_comp, InnerProductSpace.rankOne_apply, hvu]
  have hu0 : u = 0 := by
    rw [← h1, hcomm, h2]
  simp [hu0] at hu

end BoundedOperatorsExample

section MatricesExample

noncomputable example (d : ℕ) :
    CStarAlgebra (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstance

/-- **Matrix operator norm vs. Hilbert–Schmidt (Frobenius) norm bound**: for any matrix
$a \in \mathbb{C}^{d \times d}$, the operator norm is bounded above by the Frobenius norm
$\left(\sum_{i=1}^d \sum_{j=1}^d |a_{i,j}|^2\right)^{1/2}$. -/
theorem l2_opNorm_le_frobenius {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) :
    ‖a‖ ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖a i j‖ ^ 2) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have htri : ‖∑ j : Fin d, a i j * v.ofLp j‖ ≤ ∑ j : Fin d, ‖a i j‖ * ‖v.ofLp j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
  calc ‖∑ j : Fin d, a i j * v.ofLp j‖ ^ 2
      ≤ (∑ j : Fin d, ‖a i j‖ * ‖v.ofLp j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ j : Fin d, ‖a i j‖ ^ 2) * ∑ j : Fin d, ‖v.ofLp j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖a i j‖) (fun j ↦ ‖v.ofLp j‖)

/-- The block-diagonal $*$-subalgebra of $\mathbb{C}^{d \times d}$ associated with a block
assignment `block : Fin d → ι`, consisting of all matrices whose $(i, j)$-entry vanishes whenever
`block i ≠ block j`. -/
def blockDiagStarSubalgebra {d : ℕ} {ι : Type*} (block : Fin d → ι) :
    StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {M | ∀ i j : Fin d, block i ≠ block j → M i j = 0}
  mul_mem' {M N} hM hN i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : block i = block k
    · have hkj : block k ≠ block j := hik ▸ hij
      rw [hN k j hkj, mul_zero]
    · rw [hM i k hik, zero_mul]
  one_mem' i j hij :=
    Matrix.one_apply_ne fun h ↦ hij (congrArg block h)
  add_mem' {M N} hM hN i j hij := by
    simp [hM i j hij, hN i j hij]
  zero_mem' i j _ := rfl
  algebraMap_mem' c i j hij := by
    have hne : i ≠ j := fun h ↦ hij (congrArg block h)
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hne]
  star_mem' {M} hM i j hij := by
    simp [hM j i (Ne.symm hij)]

/-- Membership characterization for `blockDiagStarSubalgebra`. -/
@[simp]
theorem mem_blockDiagStarSubalgebra {d : ℕ} {ι : Type*} (block : Fin d → ι)
    {M : Matrix (Fin d) (Fin d) ℂ} :
    M ∈ blockDiagStarSubalgebra block ↔ ∀ i j : Fin d, block i ≠ block j → M i j = 0 :=
  Iff.rfl

/-- The block-diagonal $*$-subalgebra is closed in $\mathbb{C}^{d \times d}$. -/
theorem isClosed_blockDiagStarSubalgebra {d : ℕ} {ι : Type*} (block : Fin d → ι) :
    IsClosed (blockDiagStarSubalgebra block : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have heq : (blockDiagStarSubalgebra block : Set (Matrix (Fin d) (Fin d) ℂ)) =
      ⋂ p : {p : Fin d × Fin d // block p.1 ≠ block p.2},
        {M : Matrix (Fin d) (Fin d) ℂ | M p.1.1 p.1.2 = 0} := by
    ext M
    simp
  rw [heq]
  refine isClosed_iInter fun p ↦ ?_
  exact isClosed_eq ((continuous_apply p.1.2).comp (continuous_apply p.1.1)) continuous_const

/-- Because `blockDiagStarSubalgebra block` is a closed $*$-subalgebra of $\mathbb{C}^{d \times d}$,
it inherits a canonical `CStarAlgebra` structure. -/
@[instance_reducible]
noncomputable def blockDiagStarSubalgebraCStarAlgebra {d : ℕ} {ι : Type*} (block : Fin d → ι) :
    CStarAlgebra (blockDiagStarSubalgebra block) :=
  have _ : IsClosed (blockDiagStarSubalgebra block : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    isClosed_blockDiagStarSubalgebra block
  inferInstance

end MatricesExample

section GroupCStarAlgebraExample

noncomputable example (G : Type*) [Group G] :
    CStarAlgebra (CStarAlgebra.GroupCStarAlgebra G) :=
  inferInstance

/-- The concrete finite-group convolution $*$-algebra on functions $G \to \mathbb{C}$, equipped with
convolution product $(a \cdot b)(g) = \sum_{h \in G} a(h) b(h^{-1} g)$ and involution
$a^*(g) = \overline{a(g^{-1})}$. -/
@[expose]
def FinGroupConvolutionAlg (G : Type*) : Type _ :=
  G → ℂ

namespace FinGroupConvolutionAlg

instance instCoeFun (G : Type*) : CoeFun (FinGroupConvolutionAlg G) (fun _ ↦ G → ℂ) where
  coe a := a

/-- Extensionality for elements of `FinGroupConvolutionAlg G`. -/
@[ext]
theorem ext {G : Type*} {a b : FinGroupConvolutionAlg G} (h : ∀ g : G, a g = b g) :
    a = b :=
  funext h

instance instAddCommGroup (G : Type*) : AddCommGroup (FinGroupConvolutionAlg G) :=
  inferInstanceAs (AddCommGroup (G → ℂ))

instance instModule (G : Type*) : Module ℂ (FinGroupConvolutionAlg G) :=
  inferInstanceAs (Module ℂ (G → ℂ))

@[simp]
theorem zero_apply {G : Type*} (g : G) : (0 : FinGroupConvolutionAlg G) g = 0 :=
  rfl

@[simp]
theorem add_apply {G : Type*} (a b : FinGroupConvolutionAlg G) (g : G) :
    (a + b) g = a g + b g :=
  rfl

@[simp]
theorem sub_apply {G : Type*} (a b : FinGroupConvolutionAlg G) (g : G) :
    (a - b) g = a g - b g :=
  rfl

@[simp]
theorem neg_apply {G : Type*} (a : FinGroupConvolutionAlg G) (g : G) :
    (-a) g = -a g :=
  rfl

@[simp]
theorem smul_apply {G : Type*} (c : ℂ) (a : FinGroupConvolutionAlg G) (g : G) :
    (c • a) g = c * a g :=
  rfl

section StarOp

variable {G : Type*} [Group G]

instance instStar : Star (FinGroupConvolutionAlg G) where
  star a g := star (a g⁻¹)

/-- Evaluation of the involution in `FinGroupConvolutionAlg G`. -/
@[simp]
theorem star_apply (a : FinGroupConvolutionAlg G) (g : G) :
    (star a) g = star (a g⁻¹) :=
  rfl

instance instStarModule : StarModule ℂ (FinGroupConvolutionAlg G) where
  star_smul c a := by
    ext g
    simp

end StarOp

noncomputable section ConvolutionRing

variable {G : Type*} [Group G] [Fintype G]

instance instOne : One (FinGroupConvolutionAlg G) where
  one := by
    classical
    exact fun g ↦ if g = 1 then 1 else 0

instance instMul : Mul (FinGroupConvolutionAlg G) where
  mul a b g := ∑ h : G, a h * b (h⁻¹ * g)

/-- Evaluation of the convolution product in `FinGroupConvolutionAlg G`. -/
@[simp]
theorem mul_apply (a b : FinGroupConvolutionAlg G) (g : G) :
    (a * b) g = ∑ h : G, a h * b (h⁻¹ * g) :=
  rfl

instance instRing : Ring (FinGroupConvolutionAlg G) where
  mul_assoc a b c := by
    ext g
    simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine (Fintype.sum_equiv (Equiv.mulLeft k)
      (fun u ↦ a k * (b u * c (u⁻¹ * (k⁻¹ * g))))
      (fun h ↦ a k * b (k⁻¹ * h) * c (h⁻¹ * g)) fun u ↦ ?_).symm
    simp [mul_assoc]
  one_mul a := by
    classical
    ext g
    change ∑ h : G, (if h = 1 then (1 : ℂ) else 0) * a (h⁻¹ * g) = a g
    simp
  mul_one a := by
    classical
    ext g
    change ∑ h : G, a h * (if h⁻¹ * g = 1 then (1 : ℂ) else 0) = a g
    have hiff : ∀ h : G, h⁻¹ * g = 1 ↔ h = g := fun h ↦ by
      rw [inv_mul_eq_one, eq_comm]
    simp only [hiff, mul_ite, mul_one, mul_zero]
    simpa using Finset.sum_ite_eq' Finset.univ g a
  left_distrib a b c := by
    ext g
    simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext g
    simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    ext g
    simp [mul_apply]
  mul_zero a := by
    ext g
    simp [mul_apply]

instance instStarRing : StarRing (FinGroupConvolutionAlg G) where
  star_involutive a := by
    ext g
    simp
  star_add a b := by
    ext g
    simp
  star_mul a b := by
    ext g
    simp only [star_apply, mul_apply, star_sum, star_mul]
    refine (Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
      (fun u ↦ star (b u⁻¹) * star (a (u⁻¹ * g)⁻¹))
      (fun h ↦ star (b (h⁻¹ * g⁻¹)) * star (a h)) fun u ↦ ?_).symm
    simp [mul_assoc]

instance instAlgebra : Algebra ℂ (FinGroupConvolutionAlg G) :=
  Algebra.ofModule
    (fun c a b ↦ by
      ext g
      simp [mul_apply, Finset.mul_sum, mul_assoc])
    (fun c a b ↦ by
      ext g
      simp [mul_apply, Finset.mul_sum, mul_left_comm])

private def delta [DecidableEq G] (x : G) : FinGroupConvolutionAlg G :=
  fun y ↦ if y = x then 1 else 0

private lemma delta_mul_delta [DecidableEq G] (g h : G) :
    delta g * delta h = delta (g * h) := by
  ext k
  simp only [mul_apply, delta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, inv_mul_eq_iff_eq_mul]

/-- The finite-group convolution algebra `FinGroupConvolutionAlg G` is commutative if and only if
the underlying group `G` is commutative. -/
theorem isMulCommutative_iff :
    (∀ a b : FinGroupConvolutionAlg G, a * b = b * a) ↔ ∀ g h : G, g * h = h * g := by
  classical
  constructor
  · intro hcomm g h
    have hdelta : delta (g * h) = delta (h * g) := by
      rw [← delta_mul_delta, hcomm, delta_mul_delta]
    have heval := congrFun hdelta (g * h)
    simp only [delta, ↓reduceIte] at heval
    split_ifs at heval with hgh
    · exact hgh
    · norm_num at heval
  · intro hcomm a b
    ext g
    simp only [mul_apply]
    let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight g)
    refine (Fintype.sum_equiv e
      (fun u ↦ b u * a (u⁻¹ * g))
      (fun h ↦ a h * b (h⁻¹ * g)) fun u ↦ ?_).symm
    have heu : e u = u⁻¹ * g := rfl
    have hinv : (u⁻¹ * g)⁻¹ * g = u := by
      calc (u⁻¹ * g)⁻¹ * g = (g⁻¹ * u) * g := by simp
        _ = (u * g⁻¹) * g := by rw [hcomm g⁻¹ u]
        _ = u := inv_mul_cancel_right u g
    simp only [heu, hinv, mul_comm]

end ConvolutionRing

universe u

section GroupCStarBridge

open scoped CStarAlgebra

private lemma groupAlgebra_coeff_sum {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
    (f : ι → CStarAlgebra.GroupAlgebra G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      CStarAlgebra.GroupAlgebra.coeff_add, ih]

/-- Canonical $*$-algebra isomorphism identifying the concrete finite-group convolution algebra
`FinGroupConvolutionAlg G` with `CStarAlgebra.GroupAlgebra G` ($\mathbb{C}[G]$). -/
@[expose]
noncomputable def toGroupAlgebra (G : Type*) [Group G] [Fintype G] :
    FinGroupConvolutionAlg G ≃⋆ₐ[ℂ] CStarAlgebra.GroupAlgebra G where
  toFun a := ∑ g : G, a g • CStarAlgebra.GroupAlgebra.single g 1
  invFun f g := f.coeff g
  left_inv a := by
    classical
    ext g
    change (∑ h : G, a h • CStarAlgebra.GroupAlgebra.single h 1).coeff g = a g
    rw [groupAlgebra_coeff_sum]
    simp only [CStarAlgebra.GroupAlgebra.coeff_smul]
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hhg
      rw [CStarAlgebra.GroupAlgebra.coeff_single_ne hhg, mul_zero]
    · intro hg
      exact absurd (Finset.mem_univ g) hg
  right_inv f := by
    classical
    have hsub : f.support ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ g ∈ (Finset.univ : Finset G), g ∉ f.support →
        f.coeff g • CStarAlgebra.GroupAlgebra.single g 1 = 0 := by
      intro g _ hg
      have hc : f.coeff g = 0 := Finsupp.notMem_support_iff.mp hg
      simp [hc]
    change ∑ g : G, f.coeff g • CStarAlgebra.GroupAlgebra.single g 1 = f
    rw [← Finset.sum_subset hsub hzero]
    exact (CStarAlgebra.GroupAlgebra.eq_sum_support_smul_single_one f).symm
  map_mul' a b := by
    classical
    change ∑ g : G, (a * b) g • CStarAlgebra.GroupAlgebra.single g 1 =
      (∑ g : G, a g • CStarAlgebra.GroupAlgebra.single g 1) *
        (∑ h : G, b h • CStarAlgebra.GroupAlgebra.single h 1)
    ext k
    rw [groupAlgebra_coeff_sum, Finset.sum_mul, groupAlgebra_coeff_sum]
    have hmul_lhs :
        ∑ x : G, ((a * b) x • CStarAlgebra.GroupAlgebra.single x 1).coeff k = (a * b) k := by
      simp_rw [CStarAlgebra.GroupAlgebra.coeff_smul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk
        rw [CStarAlgebra.GroupAlgebra.coeff_single_ne hxk, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hmul_lhs, mul_apply]
    simp_rw [Finset.mul_sum, CStarAlgebra.GroupAlgebra.smul_single, mul_one,
      CStarAlgebra.GroupAlgebra.single_mul_single, groupAlgebra_coeff_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_eq_single (h⁻¹ * k)]
    · simp [CStarAlgebra.GroupAlgebra.coeff_single_self]
    · intro y _ hy
      have hne : h * y ≠ k := fun heq ↦ hy (by rw [← heq, inv_mul_cancel_left])
      rw [CStarAlgebra.GroupAlgebra.coeff_single_ne hne]
    · intro hy
      exact absurd (Finset.mem_univ (h⁻¹ * k)) hy
  map_add' a b := by
    simp only [add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [smul_apply, Finset.smul_sum, smul_smul]
  map_star' a := by
    rw [star_sum]
    simp_rw [star_apply, star_smul, CStarAlgebra.GroupAlgebra.star_single, star_one]
    exact Fintype.sum_equiv (Equiv.inv G)
      (fun g ↦ star (a g⁻¹) • CStarAlgebra.GroupAlgebra.single g 1)
      (fun h ↦ star (a h) • CStarAlgebra.GroupAlgebra.single h⁻¹ 1)
      fun g ↦ by simp

@[simp]
theorem toGroupAlgebra_apply {G : Type*} [Group G] [Fintype G]
    (a : FinGroupConvolutionAlg G) :
    toGroupAlgebra G a = ∑ g : G, a g • CStarAlgebra.GroupAlgebra.single g 1 :=
  rfl

@[simp]
theorem toGroupAlgebra_symm_apply {G : Type*} [Group G] [Fintype G]
    (f : CStarAlgebra.GroupAlgebra G) (g : G) :
    (toGroupAlgebra G).symm f g = f.coeff g :=
  rfl

/-- Left regular translation operator on $\ell^2(G)$ (`EuclideanSpace ℂ G`) associated with
$g \in G$. -/
@[expose]
noncomputable def leftRegularCLM {G : Type*} [Group G] [Fintype G] (g : G) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  LinearMap.mkContinuous
    { toFun v := WithLp.toLp 2 (fun h ↦ v.ofLp (g⁻¹ * h))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun v ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun h ↦ v.ofLp (g⁻¹ * h))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
          (fun h ↦ ‖v.ofLp (g⁻¹ * h)‖ ^ 2) (fun k ↦ ‖v.ofLp k‖ ^ 2) fun _ ↦ rfl
      have hnorm : ‖WithLp.toLp 2 (fun h ↦ v.ofLp (g⁻¹ * h))‖ = ‖v‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun h ↦ v.ofLp (g⁻¹ * h))), norm_nonneg v]
      exact hnorm.le

@[simp]
lemma leftRegularCLM_apply {G : Type*} [Group G] [Fintype G]
    (g : G) (v : EuclideanSpace ℂ G) (h : G) :
    (leftRegularCLM g v).ofLp h = v.ofLp (g⁻¹ * h) :=
  rfl

lemma leftRegularCLM_one {G : Type*} [Group G] [Fintype G] :
    leftRegularCLM (1 : G) = 1 := by
  ext v h
  simp

lemma leftRegularCLM_mul {G : Type*} [Group G] [Fintype G] (g₁ g₂ : G) :
    leftRegularCLM (g₁ * g₂) = leftRegularCLM g₁ * leftRegularCLM g₂ := by
  ext v h
  simp [mul_assoc]

lemma leftRegularCLM_adjoint {G : Type*} [Group G] [Fintype G] (g : G) :
    (leftRegularCLM g).adjoint = leftRegularCLM g⁻¹ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (leftRegularCLM g⁻¹) (leftRegularCLM g)).mpr
    fun u v ↦ ?_).symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, leftRegularCLM_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft g)
    (fun k ↦ v.ofLp k * star (u.ofLp ((g⁻¹)⁻¹ * k)))
    (fun h ↦ v.ofLp (g⁻¹ * h) * star (u.ofLp h)) fun k ↦ ?_
  simp

/-- Left regular unitary representation $G \to \mathcal{U}(\mathcal{B}(\ell^2(G)))$. -/
noncomputable def leftRegularRep (G : Type*) [Group G] [Fintype G] :
    G →* unitary (EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) where
  toFun g := ⟨leftRegularCLM g, by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, leftRegularCLM_adjoint,
      ← leftRegularCLM_mul, ← leftRegularCLM_mul, inv_mul_cancel, mul_inv_cancel,
      leftRegularCLM_one]
    exact ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext leftRegularCLM_one
  map_mul' g₁ g₂ := Subtype.ext (leftRegularCLM_mul g₁ g₂)

/-- For a finite group $G$, the canonical map `ofGroupAlgebra G : GroupAlgebra G →⋆ₐ[ℂ]
GroupCStarAlgebra G` is injective (faithful on $\mathbb{C}[G]$). -/
theorem injective_ofGroupAlgebra_of_fintype (G : Type*) [Group G] [Finite G] :
    Function.Injective (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hker : ∀ f : CStarAlgebra.GroupAlgebra G,
      CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G f = 0 → f = 0 := by
    intro f hf
    have hsemi : CStarAlgebra.fullGroupCStarSeminorm f = 0 := by
      rw [← CStarAlgebra.GroupCStarAlgebra.norm_ofGroupAlgebra, hf, norm_zero]
    let π := CStarAlgebra.GroupAlgebra.lift (leftRegularRep G)
    have hle : ‖π f‖ ≤ CStarAlgebra.fullGroupCStarSeminorm f :=
      (CStarAlgebra.IsCStarSeminorm.comp_norm π).le_fullGroupCStarSeminorm f
    have hπ0 : π f = 0 := norm_eq_zero.mp (le_antisymm (hle.trans_eq hsemi) (norm_nonneg _))
    let e₁ : EuclideanSpace ℂ G := WithLp.toLp 2 (fun h ↦ if h = 1 then (1 : ℂ) else 0)
    have h_ofLp_sum : ∀ (s : Finset G) (F : G → EuclideanSpace ℂ G) (x : G),
        (∑ h ∈ s, F h).ofLp x = ∑ h ∈ s, (F h).ofLp x := by
      intro s F x
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((F a).ofLp x + ·) ih
    have heval : (π f e₁).ofLp = fun g ↦ f.coeff g := by
      funext g
      have hf_eq : f = ∑ h : G, f.coeff h • CStarAlgebra.GroupAlgebra.single h 1 :=
        ((toGroupAlgebra G).apply_symm_apply f).symm
      calc (π f e₁).ofLp g
          = (π (∑ h : G, f.coeff h • CStarAlgebra.GroupAlgebra.single h 1) e₁).ofLp g := by
            rw [← hf_eq]
        _ = (∑ h : G, f.coeff h •
              ((leftRegularRep G h : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) e₁)).ofLp g := by
            simp only [π, map_sum, map_smul, CStarAlgebra.GroupAlgebra.lift_single, one_smul,
              sum_apply, _root_.smul_apply]
        _ = ∑ h : G, f.coeff h * (if h⁻¹ * g = 1 then (1 : ℂ) else 0) := by
            rw [h_ofLp_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rfl
        _ = f.coeff g := by
            rw [Finset.sum_eq_single g]
            · simp
            · intro h _ hh
              have hne : h⁻¹ * g ≠ 1 := fun heq ↦ hh (inv_mul_eq_one.mp heq)
              simp [hne]
            · intro hg
              exact absurd (Finset.mem_univ g) hg
    have hzero_fun : (π f e₁).ofLp = 0 := by simp [hπ0]
    ext g
    exact congrFun (hzero_fun.symm.trans heval).symm g
  intro f₁ f₂ h
  rw [← sub_eq_zero]
  exact hker (f₁ - f₂) (by rw [map_sub, h, sub_self])

/-- For a finite group $G$, `ofGroupAlgebra G` is surjective onto `GroupCStarAlgebra G` because
$\mathbb{C}[G]$ is finite-dimensional and dense in $C^*(G)$. -/
theorem surjective_ofGroupAlgebra_of_fintype (G : Type*) [Group G] [Finite G] :
    Function.Surjective (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G) := by
  have : Fintype G := Fintype.ofFinite G
  let toFunEquiv : FinGroupConvolutionAlg G ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := fun a ↦ a
      invFun := fun a ↦ a
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ (FinGroupConvolutionAlg G) :=
    Module.Finite.equiv toFunEquiv.symm
  have hfin : FiniteDimensional ℂ (CStarAlgebra.GroupAlgebra G) :=
    Module.Finite.equiv (toGroupAlgebra G).toAlgEquiv.toLinearEquiv
  let φ : CStarAlgebra.GroupAlgebra G →ₗ[ℂ] CStarAlgebra.GroupCStarAlgebra G :=
    (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G).toLinearMap
  have hclosed : IsClosed (LinearMap.range φ : Set (CStarAlgebra.GroupCStarAlgebra G)) :=
    Submodule.isClosed_of_finiteDimensional (LinearMap.range φ)
  have hdense : Dense (LinearMap.range φ : Set (CStarAlgebra.GroupCStarAlgebra G)) := by
    have hr : (LinearMap.range φ : Set (CStarAlgebra.GroupCStarAlgebra G)) =
        Set.range (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G) := by
      ext x
      simp [φ]
    rw [hr]
    exact CStarAlgebra.GroupCStarAlgebra.denseRange_ofGroupAlgebra (Γ := G)
  have hclosure : (LinearMap.range φ).topologicalClosure = ⊤ := by
    ext x
    change x ∈ closure (LinearMap.range φ : Set (CStarAlgebra.GroupCStarAlgebra G)) ↔
      x ∈ (⊤ : Submodule ℂ (CStarAlgebra.GroupCStarAlgebra G))
    rw [hdense.closure_eq]
    simp
  have heq_top : LinearMap.range φ = ⊤ := by
    rwa [hclosed.submodule_topologicalClosure_eq] at hclosure
  intro y
  exact LinearMap.mem_range.mp (heq_top.symm ▸ Submodule.mem_top)

/-- Canonical $*$-algebra isomorphism between the concrete finite-group convolution algebra
`FinGroupConvolutionAlg G` and the full group $C^*$-algebra `CStarAlgebra.GroupCStarAlgebra G`. -/
@[expose]
noncomputable def equivGroupCStarAlgebra (G : Type*) [Group G] [Fintype G] :
    FinGroupConvolutionAlg G ≃⋆ₐ[ℂ] CStarAlgebra.GroupCStarAlgebra G :=
  (toGroupAlgebra G).trans
    (StarAlgEquiv.ofBijective (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G)
      ⟨injective_ofGroupAlgebra_of_fintype G, surjective_ofGroupAlgebra_of_fintype G⟩)

@[simp]
theorem equivGroupCStarAlgebra_apply {G : Type*} [Group G] [Fintype G]
    (a : FinGroupConvolutionAlg G) :
    equivGroupCStarAlgebra G a =
      CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (toGroupAlgebra G a) :=
  rfl

/-- Unitary representation of a group $G$ on a complex Hilbert space `H : Type u` (bundled without
`Prop` fields). -/
structure UnitaryGroupRep (G : Type u) [Group G] : Type (u + 1) where
  /-- Underlying complex Hilbert space. -/
  H : Type u
  /-- Normed additive commutative group structure on `H`. -/
  [normedAddCommGroup : NormedAddCommGroup H]
  /-- Complex inner product space structure on `H`. -/
  [innerProductSpace : InnerProductSpace ℂ H]
  /-- Completeness of `H`. -/
  [completeSpace : CompleteSpace H]
  /-- Unitary group homomorphism $G \to \mathcal{U}(\mathcal{B}(H))$. -/
  rep : G →* unitary (H →L[ℂ] H)

attribute [local instance] UnitaryGroupRep.normedAddCommGroup UnitaryGroupRep.innerProductSpace
  UnitaryGroupRep.completeSpace

namespace UnitaryGroupRep

variable {G : Type*} [Group G]

/-- Integrated $*$-representation of `FinGroupConvolutionAlg G` associated with a unitary
representation `r : UnitaryGroupRep G`: $\pi(a) = \sum_{g \in G} a(g) \pi(g)$. -/
noncomputable def integratedAlgHom [Fintype G] (r : UnitaryGroupRep G) :
    FinGroupConvolutionAlg G →⋆ₐ[ℂ] (r.H →L[ℂ] r.H) :=
  (CStarAlgebra.GroupAlgebra.lift r.rep).comp (toGroupAlgebra G).toStarAlgHom

/-- Explicit sum formula for `r.integratedAlgHom a`. -/
theorem integratedAlgHom_apply [Fintype G] (r : UnitaryGroupRep G)
    (a : FinGroupConvolutionAlg G) :
    r.integratedAlgHom a = ∑ g : G, a g • (r.rep g : r.H →L[ℂ] r.H) := by
  change CStarAlgebra.GroupAlgebra.lift r.rep (toGroupAlgebra G a) =
    ∑ g : G, a g • (r.rep g : r.H →L[ℂ] r.H)
  rw [toGroupAlgebra_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, CStarAlgebra.GroupAlgebra.lift_single, one_smul]

/-- Compatibility of `r.integratedAlgHom` with `CStarAlgebra.GroupCStarAlgebra.lift r.rep` across
`equivGroupCStarAlgebra G`. -/
theorem integratedAlgHom_eq_lift_equiv [Fintype G] (r : UnitaryGroupRep G)
    (a : FinGroupConvolutionAlg G) :
    r.integratedAlgHom a =
      CStarAlgebra.GroupCStarAlgebra.lift r.rep (equivGroupCStarAlgebra G a) := by
  change CStarAlgebra.GroupAlgebra.lift r.rep (toGroupAlgebra G a) =
    CStarAlgebra.GroupCStarAlgebra.lift r.rep
      (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (toGroupAlgebra G a))
  exact (CStarAlgebra.GroupCStarAlgebra.lift_ofGroupAlgebra r.rep (toGroupAlgebra G a)).symm

/-- Topological irreducibility of a unitary representation `r : UnitaryGroupRep G`: the integrated
representation on $C^*(G)$ is irreducible. -/
def IsIrreducible (r : UnitaryGroupRep G) : Prop :=
  (CStarAlgebra.GroupCStarAlgebra.lift r.rep).IsIrreducible

/-- Characterization of `UnitaryGroupRep.IsIrreducible` for a finite group $G$: `r.H` is
nontrivial and admits no nontrivial proper closed $G$-invariant subspaces. -/
theorem isIrreducible_iff_closed_invariant [Finite G] (r : UnitaryGroupRep G) :
    r.IsIrreducible ↔
      Nontrivial r.H ∧
        ∀ K : Submodule ℂ r.H, IsClosed (K : Set r.H) →
          (∀ (g : G) (v : r.H), v ∈ K → (r.rep g : r.H →L[ℂ] r.H) v ∈ K) →
          K = ⊥ ∨ K = ⊤ := by
  have : Fintype G := Fintype.ofFinite G
  have hpi_ne : (CStarAlgebra.GroupCStarAlgebra.lift r.rep).toNonUnitalStarAlgHom ≠ 0 ↔
      Nontrivial r.H := by
    constructor
    · intro hne
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hne
      ext x v
      exact Subsingleton.elim _ _
    · intro hnontriv h0
      obtain ⟨v, hv⟩ := exists_ne (0 : r.H)
      have h1 := congrArg (fun f : CStarAlgebra.GroupCStarAlgebra G →⋆ₙₐ[ℂ] (r.H →L[ℂ] r.H) ↦
        f 1 v) h0
      change (CStarAlgebra.GroupCStarAlgebra.lift r.rep 1) v = (0 : r.H →L[ℂ] r.H) v at h1
      simp only [map_one, one_apply_eq_self, _root_.zero_apply] at h1
      exact hv h1
  have hinv_iff : ∀ K : Submodule ℂ r.H,
      (CStarAlgebra.GroupCStarAlgebra.lift r.rep).toNonUnitalStarAlgHom.IsInvariantSubspace K ↔
        ∀ (g : G) (v : r.H), v ∈ K → (r.rep g : r.H →L[ℂ] r.H) v ∈ K := by
    intro K
    constructor
    · intro hK g v hv
      have hg := hK (CStarAlgebra.GroupCStarAlgebra.ofGroup G g) v hv
      simpa [CStarAlgebra.GroupCStarAlgebra.lift_ofGroup] using hg
    · intro hK x v hv
      obtain ⟨a, ha⟩ := (equivGroupCStarAlgebra G).surjective x
      rw [← ha]
      change (CStarAlgebra.GroupCStarAlgebra.lift r.rep (equivGroupCStarAlgebra G a)) v ∈ K
      rw [← integratedAlgHom_eq_lift_equiv, integratedAlgHom_apply]
      simp only [sum_apply, _root_.smul_apply]
      exact Submodule.sum_mem K fun g _ ↦ Submodule.smul_mem K (a g) (hK g v hv)
  rw [IsIrreducible, StarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isIrreducible_iff,
    hpi_ne]
  exact and_congr_right fun _ ↦
    forall_congr' fun K ↦ forall_congr' fun _ ↦ by rw [hinv_iff K]

/-- Unitary equivalence between two unitary representations of $G$. -/
def Equiv (r₁ r₂ : UnitaryGroupRep G) : Prop :=
  ∃ U : r₁.H ≃ₗᵢ[ℂ] r₂.H,
    ∀ (g : G) (v : r₁.H),
      U ((r₁.rep g : r₁.H →L[ℂ] r₁.H) v) = (r₂.rep g : r₂.H →L[ℂ] r₂.H) (U v)

theorem Equiv.refl (r : UnitaryGroupRep G) : Equiv r r :=
  ⟨LinearIsometryEquiv.refl ℂ r.H, fun _ _ ↦ rfl⟩

theorem Equiv.symm {r₁ r₂ : UnitaryGroupRep G} (h : Equiv r₁ r₂) : Equiv r₂ r₁ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun g w ↦ ?_⟩
  apply U.injective
  rw [U.apply_symm_apply, hU, U.apply_symm_apply]

theorem Equiv.trans {r₁ r₂ r₃ : UnitaryGroupRep G} (h₁₂ : Equiv r₁ r₂) (h₂₃ : Equiv r₂ r₃) :
    Equiv r₁ r₃ := by
  obtain ⟨U, hU⟩ := h₁₂
  obtain ⟨V, hV⟩ := h₂₃
  refine ⟨U.trans V, fun g v ↦ ?_⟩
  simp [hU, hV]

theorem Equiv.opNorm_integratedAlgHom_eq [Fintype G] {r₁ r₂ : UnitaryGroupRep G}
    (h : Equiv r₁ r₂) (a : FinGroupConvolutionAlg G) :
    ‖r₁.integratedAlgHom a‖ = ‖r₂.integratedAlgHom a‖ := by
  obtain ⟨U, hU⟩ := h
  have hinter : ∀ v : r₁.H, U (r₁.integratedAlgHom a v) = r₂.integratedAlgHom a (U v) := by
    intro v
    simp only [integratedAlgHom_apply, sum_apply, _root_.smul_apply, map_sum, map_smul, hU]
  have hle₁ : ‖r₁.integratedAlgHom a‖ ≤ ‖r₂.integratedAlgHom a‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [← U.norm_map (r₁.integratedAlgHom a v), hinter v, ← U.norm_map v]
    exact (r₂.integratedAlgHom a).le_opNorm (U v)
  have hle₂ : ‖r₂.integratedAlgHom a‖ ≤ ‖r₁.integratedAlgHom a‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have hw : r₂.integratedAlgHom a w = U (r₁.integratedAlgHom a (U.symm w)) := by
      rw [hinter (U.symm w), U.apply_symm_apply]
    rw [hw, U.norm_map, ← U.symm.norm_map w]
    exact (r₁.integratedAlgHom a).le_opNorm (U.symm w)
  exact le_antisymm hle₁ hle₂

end UnitaryGroupRep

/-- Setoid of unitary equivalence on irreducible unitary representations of $G$. -/
def unitaryDualSetoid (G : Type u) [Group G] :
    Setoid {r : UnitaryGroupRep G // r.IsIrreducible} where
  r r₁ r₂ := UnitaryGroupRep.Equiv r₁.1 r₂.1
  iseqv :=
    ⟨fun r ↦ UnitaryGroupRep.Equiv.refl r.1,
     fun h ↦ UnitaryGroupRep.Equiv.symm h,
     fun h₁ h₂ ↦ UnitaryGroupRep.Equiv.trans h₁ h₂⟩

/-- The unitary dual $\widehat{G}$ of equivalence classes of irreducible unitary representations
of $G$. -/
@[expose]
def UnitaryDual (G : Type u) [Group G] : Type (u + 1) :=
  Quotient (unitaryDualSetoid G)

/-- Operator norm $\|\pi(a)\|$ of $a \in \text{FinGroupConvolutionAlg } G$ at an equivalence class
$[\pi] \in \widehat{G}$. -/
noncomputable def UnitaryDual.opNorm {G : Type*} [Group G] [Fintype G]
    (πHat : UnitaryDual G) (a : FinGroupConvolutionAlg G) : ℝ :=
  Quotient.liftOn πHat (fun r ↦ ‖r.1.integratedAlgHom a‖)
    fun _ _ h ↦ UnitaryGroupRep.Equiv.opNorm_integratedAlgHom_eq h a

@[simp]
theorem UnitaryDual.opNorm_mk {G : Type*} [Group G] [Fintype G]
    (r : {r : UnitaryGroupRep G // r.IsIrreducible}) (a : FinGroupConvolutionAlg G) :
    UnitaryDual.opNorm (Quotient.mk (unitaryDualSetoid G) r) a = ‖r.1.integratedAlgHom a‖ := by
  unfold UnitaryDual.opNorm
  rfl

/-- The universal $C^*$-norm on `FinGroupConvolutionAlg G`:
$\|a\| = \sup_{[\pi] \in \widehat{G}} \|\pi(a)\|$. -/
@[expose]
noncomputable def cstarNorm {G : Type*} [Group G] [Fintype G]
    (a : FinGroupConvolutionAlg G) : ℝ :=
  ⨆ πHat : UnitaryDual G, πHat.opNorm a

/-- Every irreducible unitary representation satisfies $\|\pi(a)\| \le \|a\|_{C^*(G)}$, and there
exists an irreducible unitary representation $[\pi] \in \widehat{G}$ attaining
$\|\pi(a)\| = \|a\|_{C^*(G)}$. -/
theorem exists_unitaryDual_opNorm_eq {G : Type u} [Group G] [Fintype G]
    (a : FinGroupConvolutionAlg G) :
    ∃ πHat : UnitaryDual G, πHat.opNorm a = ‖equivGroupCStarAlgebra G a‖ := by
  let A := CStarAlgebra.GroupCStarAlgebra G
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let x : A := equivGroupCStarAlgebra G a
  have hxpos : (0 : A) ≤ star x * x := CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨x, rfl⟩
  obtain ⟨φ, hφ_ext, hφ_eq⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm hxpos
  have hφ_mem : φ ∈ TauCeti.stateSpace A := (extremePoints_subset : _ ⊆ TauCeti.stateSpace A) hφ_ext
  let ω : A →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap φ hφ_mem
  have hω1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hφ_mem
  have hirred : ω.gnsStarAlgHom.IsIrreducible :=
    (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ_mem).mp hφ_ext
  let ρ : G →* unitary (ω.GNS →L[ℂ] ω.GNS) :=
    CStarAlgebra.GroupCStarAlgebra.lift.symm ω.gnsStarAlgHom
  let r : UnitaryGroupRep G := ⟨ω.GNS, ρ⟩
  have hr_irred : r.IsIrreducible := by
    change (CStarAlgebra.GroupCStarAlgebra.lift ρ).IsIrreducible
    simpa [ρ] using hirred
  let πHat : UnitaryDual G := Quotient.mk (unitaryDualSetoid G) ⟨r, hr_irred⟩
  refine ⟨πHat, ?_⟩
  have hlift : CStarAlgebra.GroupCStarAlgebra.lift ρ = ω.gnsStarAlgHom := by
    simp [ρ]
  have hle : πHat.opNorm a ≤ ‖x‖ := by
    change ‖r.integratedAlgHom a‖ ≤ ‖x‖
    rw [r.integratedAlgHom_eq_lift_equiv, hlift]
    exact NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom x
  have hge : ‖x‖ ≤ πHat.opNorm a := by
    have hvec_sq : (‖ω.gnsStarAlgHom x ω.gnsVector‖ ^ 2 : ℂ) = ω (star x * x) := by
      have h1 : inner ℂ (ω.gnsStarAlgHom x ω.gnsVector) (ω.gnsStarAlgHom x ω.gnsVector) =
          ω (star x * x) := PositiveLinearMap.inner_gnsStarAlgHom_gnsVector ω x x
      rw [inner_self_eq_norm_sq_to_K] at h1
      exact_mod_cast h1
    have hω_val : ω (star x * x) = ((‖star x * x‖ : ℝ) : ℂ) := by
      simpa [ω] using hφ_eq
    have hnorm_vec_sq : ‖ω.gnsStarAlgHom x ω.gnsVector‖ ^ 2 = ‖x‖ ^ 2 := by
      have hre := congrArg Complex.re (hvec_sq.trans hω_val)
      norm_cast at hre
      rw [hre, CStarRing.norm_star_mul_self, sq]
    have hnorm_vec : ‖ω.gnsStarAlgHom x ω.gnsVector‖ = ‖x‖ := by
      nlinarith [norm_nonneg (ω.gnsStarAlgHom x ω.gnsVector), norm_nonneg x]
    have h1 : ‖ω.gnsVector‖ = 1 := ω.norm_gnsVector hω1
    have hbound : ‖ω.gnsStarAlgHom x ω.gnsVector‖ ≤ πHat.opNorm a * ‖ω.gnsVector‖ := by
      change ‖ω.gnsStarAlgHom x ω.gnsVector‖ ≤ ‖r.integratedAlgHom a‖ * ‖ω.gnsVector‖
      rw [r.integratedAlgHom_eq_lift_equiv, hlift]
      exact (ω.gnsStarAlgHom x).le_opNorm ω.gnsVector
    rw [hnorm_vec, h1, mul_one] at hbound
    exact hbound
  exact le_antisymm hle hge

/-- Equivalence of the universal $C^*$-norm $\sup_{[\pi] \in \widehat{G}} \|\pi(a)\|$ on
`FinGroupConvolutionAlg G` with the norm on `CStarAlgebra.GroupCStarAlgebra G` (and with
`fullGroupCStarSeminorm`). -/
theorem cstarNorm_eq_norm_equivGroupCStarAlgebra {G : Type u} [Group G] [Fintype G]
    (a : FinGroupConvolutionAlg G) :
    cstarNorm a = ‖equivGroupCStarAlgebra G a‖ := by
  obtain ⟨πHat0, hπHat0⟩ := exists_unitaryDual_opNorm_eq a
  have hle : ∀ πHat : UnitaryDual G, πHat.opNorm a ≤ ‖equivGroupCStarAlgebra G a‖ := by
    intro πHat
    induction πHat using Quotient.inductionOn with
    | h r =>
      change ‖r.1.integratedAlgHom a‖ ≤ ‖equivGroupCStarAlgebra G a‖
      rw [r.1.integratedAlgHom_eq_lift_equiv]
      exact NonUnitalStarAlgHom.norm_apply_le (CStarAlgebra.GroupCStarAlgebra.lift r.1.rep) _
  have : Nonempty (UnitaryDual G) := ⟨πHat0⟩
  have hbdd : BddAbove (Set.range fun πHat : UnitaryDual G ↦ πHat.opNorm a) :=
    ⟨‖equivGroupCStarAlgebra G a‖, Set.forall_mem_range.mpr hle⟩
  refine le_antisymm (ciSup_le hle) ?_
  calc ‖equivGroupCStarAlgebra G a‖ = πHat0.opNorm a := hπHat0.symm
    _ ≤ ⨆ πHat : UnitaryDual G, πHat.opNorm a := le_ciSup hbdd πHat0

noncomputable instance instNorm {G : Type*} [Group G] [Fintype G] :
    Norm (FinGroupConvolutionAlg G) where
  norm a := cstarNorm a

private lemma norm_eq_equiv {G : Type*} [Group G] [Fintype G]
    (a : FinGroupConvolutionAlg G) :
    ‖a‖ = ‖equivGroupCStarAlgebra G a‖ :=
  cstarNorm_eq_norm_equivGroupCStarAlgebra a

/-- The universal $C^*$-norm on `FinGroupConvolutionAlg G` equals
$\sup_{[\pi] \in \widehat{G}} \|\pi(a)\|$. -/
theorem norm_eq_iSup_unitaryDual {G : Type*} [Group G] [Fintype G]
    (a : FinGroupConvolutionAlg G) :
    ‖a‖ = ⨆ πHat : UnitaryDual G, πHat.opNorm a :=
  rfl

noncomputable instance instNormedAddCommGroup {G : Type*} [Group G] [Fintype G] :
    NormedAddCommGroup (FinGroupConvolutionAlg G) where
  toAddCommGroup := instAddCommGroup G
  toNorm := instNorm
  toMetricSpace := MetricSpace.induced (equivGroupCStarAlgebra G)
    (equivGroupCStarAlgebra G).injective inferInstance
  dist_eq x y := by
    change dist (equivGroupCStarAlgebra G x) (equivGroupCStarAlgebra G y) = ‖-x + y‖
    rw [dist_eq_norm, norm_eq_equiv, map_add, map_neg, neg_add_eq_sub, norm_sub_rev]

noncomputable instance instNormedRing {G : Type*} [Group G] [Fintype G] :
    NormedRing (FinGroupConvolutionAlg G) where
  toRing := instRing
  toNorm := instNorm
  toMetricSpace := instNormedAddCommGroup.toMetricSpace
  dist_eq := instNormedAddCommGroup.dist_eq
  norm_mul_le a b := by
    rw [norm_eq_equiv, norm_eq_equiv, norm_eq_equiv, map_mul]
    exact norm_mul_le _ _

noncomputable instance instNormedSpace {G : Type*} [Group G] [Fintype G] :
    NormedSpace ℂ (FinGroupConvolutionAlg G) where
  toModule := instModule G
  norm_smul_le c a := by
    rw [norm_eq_equiv, norm_eq_equiv, map_smul]
    exact norm_smul_le c _

noncomputable instance instNormedAlgebra {G : Type*} [Group G] [Fintype G] :
    NormedAlgebra ℂ (FinGroupConvolutionAlg G) where
  toAlgebra := instAlgebra
  norm_smul_le := norm_smul_le

/-- The isomorphism `equivGroupCStarAlgebra G : FinGroupConvolutionAlg G ≃⋆ₐ[ℂ]
CStarAlgebra.GroupCStarAlgebra G` is an isometry for the universal $C^*$-norm. -/
theorem isometry_equivGroupCStarAlgebra (G : Type*) [Group G] [Fintype G] :
    Isometry (equivGroupCStarAlgebra G) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

noncomputable instance instCompleteSpace {G : Type*} [Group G] [Fintype G] :
    CompleteSpace (FinGroupConvolutionAlg G) := by
  refine ⟨fun {f} hf ↦ ?_⟩
  have hf' : Cauchy (Filter.map (equivGroupCStarAlgebra G) f) :=
    hf.map (isometry_equivGroupCStarAlgebra G).uniformContinuous
  obtain ⟨y, hy⟩ := CompleteSpace.complete hf'
  obtain ⟨x, rfl⟩ := (equivGroupCStarAlgebra G).surjective y
  refine ⟨x, ?_⟩
  rw [show nhds x = Filter.comap (equivGroupCStarAlgebra G) (nhds (equivGroupCStarAlgebra G x))
    from nhds_induced _ _]
  exact Filter.tendsto_comap_iff.mpr hy

noncomputable instance instCStarRing {G : Type*} [Group G] [Fintype G] :
    CStarRing (FinGroupConvolutionAlg G) where
  norm_mul_self_le a := by
    rw [norm_eq_equiv a, norm_eq_equiv (star a * a),
      map_mul (equivGroupCStarAlgebra G) (star a) a,
      map_star (equivGroupCStarAlgebra G) a, CStarRing.norm_star_mul_self]

/-- The finite-group convolution algebra `FinGroupConvolutionAlg G` equipped with the universal
$C^*$-norm $\|a\| = \sup_{[\pi] \in \widehat{G}} \|\pi(a)\|$ is a unital $C^*$-algebra. -/
noncomputable instance instCStarAlgebra {G : Type*} [Group G] [Fintype G] :
    CStarAlgebra (FinGroupConvolutionAlg G) where

end GroupCStarBridge

end FinGroupConvolutionAlg

end GroupCStarAlgebraExample

end Papers.arxiv_2402_02637
