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
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.LinearMap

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

@[expose] public section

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

end FinGroupConvolutionAlg

end GroupCStarAlgebraExample

end Papers.arxiv_2402_02637
