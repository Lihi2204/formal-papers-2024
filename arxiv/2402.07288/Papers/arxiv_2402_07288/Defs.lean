module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "On large submodules in
   Hilbert C⁎-modules", arXiv:2402.07288, https://arxiv.org/abs/2402.07288, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128781. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HilbertCStarModule.Surjectivity
public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.Analysis.CStarAlgebra.Module.Self

/-!
# Core Definitions for Large Ideals and Large Submodules in Hilbert $C^*$-Modules

This file formalizes the core notions of largeness for closed right ideals in a (possibly
non-unital) $C^*$-algebra `A` and for closed right submodules in a right Hilbert $C^*$-module `N`
over `A`, together with the dual module `N'` of bounded anti-$A$-linear functionals, Proposition 2.1
(`(i2) → (i3)`), and Proposition 5.1 (transitivity of `(m1)` and `(m5)`).

Right Hilbert $C^*$-modules over `A` are represented on the canonical Mathlib/TauCeti carrier
`CStarModule Aᵐᵒᵖ N` with right action `MulOpposite.op a • x` and $A$-valued inner product
`cstarInner A x y = MulOpposite.unop ⟪x, y⟫_{Aᵐᵒᵖ}`.
-/

public section

open MulOpposite Filter Topology
open scoped ComplexOrder

namespace Papers.arxiv_2402_07288

/-! ### Section 1: Right Ideals in a $C^*$-Algebra and Largeness Properties `(i1)`–`(i4)` -/

/-- A right ideal of a (possibly non-unital) $C^*$-algebra `A` is a complex linear subspace
closed under right multiplication by elements of `A`. -/
structure RightIdeal (A : Type*) [NonUnitalCStarAlgebra A] where
  /-- The underlying complex subspace of the right ideal. -/
  toSubmodule : Submodule ℂ A
  /-- Closure under right multiplication by elements of `A`. -/
  mul_mem_right' : ∀ {x : A}, x ∈ toSubmodule → ∀ a : A, x * a ∈ toSubmodule

section RightIdeals

variable {A : Type*} [NonUnitalCStarAlgebra A]

instance : SetLike (RightIdeal A) A where
  coe J := (J.toSubmodule : Set A)
  coe_injective J₁ J₂ h := by
    cases J₁; cases J₂
    congr
    exact SetLike.coe_injective h

@[ext]
lemma RightIdeal.ext {J₁ J₂ : RightIdeal A} (h : ∀ x, x ∈ J₁ ↔ x ∈ J₂) : J₁ = J₂ :=
  SetLike.ext h

@[simp]
lemma RightIdeal.mem_toSubmodule {J : RightIdeal A} {x : A} :
    x ∈ J.toSubmodule ↔ x ∈ J := by rfl

@[simp]
lemma RightIdeal.zero_mem (J : RightIdeal A) : (0 : A) ∈ J :=
  J.toSubmodule.zero_mem

lemma RightIdeal.add_mem {J : RightIdeal A} {x y : A} (hx : x ∈ J) (hy : y ∈ J) :
    x + y ∈ J :=
  J.toSubmodule.add_mem hx hy

lemma RightIdeal.neg_mem {J : RightIdeal A} {x : A} (hx : x ∈ J) : -x ∈ J :=
  J.toSubmodule.neg_mem hx

lemma RightIdeal.sub_mem {J : RightIdeal A} {x y : A} (hx : x ∈ J) (hy : y ∈ J) :
    x - y ∈ J :=
  J.toSubmodule.sub_mem hx hy

lemma RightIdeal.smul_mem {J : RightIdeal A} (c : ℂ) {x : A} (hx : x ∈ J) :
    c • x ∈ J :=
  J.toSubmodule.smul_mem c hx

lemma RightIdeal.mul_mem_right {J : RightIdeal A} {x : A} (hx : x ∈ J) (a : A) :
    x * a ∈ J :=
  J.mul_mem_right' hx a

/-- The intersection (infimum) of two right ideals. -/
def RightIdeal.inf (I J : RightIdeal A) : RightIdeal A where
  toSubmodule := I.toSubmodule ⊓ J.toSubmodule
  mul_mem_right' hx a := ⟨I.mul_mem_right hx.1 a, J.mul_mem_right hx.2 a⟩

@[simp]
lemma RightIdeal.mem_inf {I J : RightIdeal A} {x : A} :
    x ∈ I.inf J ↔ x ∈ I ∧ x ∈ J := by rfl

lemma RightIdeal.isClosed_inf {I J : RightIdeal A}
    (hI : IsClosed (I : Set A)) (hJ : IsClosed (J : Set A)) :
    IsClosed ((I.inf J : RightIdeal A) : Set A) :=
  hI.inter hJ

/-- The topological closure of a right ideal is again a right ideal. -/
def RightIdeal.closure (I : RightIdeal A) : RightIdeal A where
  toSubmodule := I.toSubmodule.topologicalClosure
  mul_mem_right' {x} hx a := by
    have hcont : Continuous (fun y : A ↦ y * a) := continuous_id.mul continuous_const
    have hmem : x * a ∈ _root_.closure ((fun y : A ↦ y * a) '' (I : Set A)) :=
      image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨y, hy, rfl⟩
    exact I.mul_mem_right hy a

lemma RightIdeal.coe_closure (I : RightIdeal A) :
    ((I.closure : RightIdeal A) : Set A) = _root_.closure (I : Set A) := by rfl

lemma RightIdeal.isClosed_closure (I : RightIdeal A) :
    IsClosed ((I.closure : RightIdeal A) : Set A) :=
  _root_.isClosed_closure

lemma RightIdeal.subset_closure (I : RightIdeal A) {x : A} (hx : x ∈ I) :
    x ∈ I.closure :=
  _root_.subset_closure hx

/-- The principal right ideal `aA = {a * b | b : A}` generated by `a : A`. -/
def RightIdeal.principalRight (a : A) : RightIdeal A where
  toSubmodule :=
    { carrier := {x : A | ∃ b : A, x = a * b}
      add_mem' := by
        rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
        exact ⟨b₁ + b₂, by rw [mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨b, rfl⟩
        exact ⟨c • b, by simp [mul_smul_comm]⟩ }
  mul_mem_right' := by
    rintro _ ⟨b, rfl⟩ d
    exact ⟨b * d, by rw [mul_assoc]⟩

@[simp]
lemma RightIdeal.mem_principalRight {a x : A} :
    x ∈ RightIdeal.principalRight a ↔ ∃ b : A, x = a * b := by rfl

/-- Property `(i1)`: a right ideal `J` is *essential* if `J ∩ I ≠ {0}` for every non-zero
right ideal `I ⊆ A`. -/
def IsEssentialRightIdeal (J : RightIdeal A) : Prop :=
  ∀ I : RightIdeal A, (∃ x ∈ I, x ≠ 0) → ∃ x ∈ J, x ∈ I ∧ x ≠ 0

lemma isEssentialRightIdeal_def (J : RightIdeal A) :
    IsEssentialRightIdeal J =
      ∀ I : RightIdeal A, (∃ x ∈ I, x ≠ 0) → ∃ x ∈ J, x ∈ I ∧ x ≠ 0 := by rfl

/-- Property `(i1')`: for every non-zero `a ∈ A`, there exists `b ∈ A` with `a * b ∈ J` and
`a * b ≠ 0`. -/
def IsEssentialRightIdeal' (J : RightIdeal A) : Prop :=
  ∀ a : A, a ≠ 0 → ∃ b : A, a * b ∈ J ∧ a * b ≠ 0

lemma isEssentialRightIdeal'_def (J : RightIdeal A) :
    IsEssentialRightIdeal' J =
      ∀ a : A, a ≠ 0 → ∃ b : A, a * b ∈ J ∧ a * b ≠ 0 := by rfl

/-- Equivalence of `(i1)` and `(i1')` for any right ideal in a (possibly non-unital) $C^*$-algebra.
-/
theorem isEssentialRightIdeal_iff_prime (J : RightIdeal A) :
    IsEssentialRightIdeal J ↔ IsEssentialRightIdeal' J := by
  constructor
  · intro hJ a ha
    have hne : a * star a ≠ 0 := by
      intro h0
      have hnorm : ‖star a‖ * ‖star a‖ = 0 := by
        have := CStarRing.norm_star_mul_self (x := star a)
        rw [star_star, h0, norm_zero] at this
        exact this.symm
      exact ha (by simpa using norm_eq_zero.mp (mul_self_eq_zero.mp hnorm))
    obtain ⟨x, hxJ, hxI, hx0⟩ := hJ (RightIdeal.principalRight a) ⟨a * star a, ⟨star a, rfl⟩, hne⟩
    obtain ⟨b, rfl⟩ := hxI
    exact ⟨b, hxJ, hx0⟩
  · intro hJ I ⟨a, haI, ha0⟩
    obtain ⟨b, habJ, hab0⟩ := hJ a ha0
    exact ⟨a * b, habJ, I.mul_mem_right haI b, hab0⟩

/-- Property `(i2)`: a right ideal `J` is *topologically essential* if `J ∩ I ≠ {0}` for every
non-zero closed right ideal `I ⊆ A`. -/
def IsTopEssentialRightIdeal (J : RightIdeal A) : Prop :=
  ∀ I : RightIdeal A, IsClosed (I : Set A) → (∃ x ∈ I, x ≠ 0) → ∃ x ∈ J, x ∈ I ∧ x ≠ 0

lemma isTopEssentialRightIdeal_def (J : RightIdeal A) :
    IsTopEssentialRightIdeal J =
      ∀ I : RightIdeal A, IsClosed (I : Set A) → (∃ x ∈ I, x ≠ 0) →
        ∃ x ∈ J, x ∈ I ∧ x ≠ 0 := by rfl

/-- Clearly `(i1) ⇒ (i2)`. -/
theorem isTopEssential_of_isEssential {J : RightIdeal A} (hJ : IsEssentialRightIdeal J) :
    IsTopEssentialRightIdeal J :=
  fun I _ hI ↦ hJ I hI

/-- Property `(i3)`: a right ideal `J` is *thick* if `a * J = 0` implies `a = 0` for all `a ∈ A`. -/
def IsThickRightIdeal (J : RightIdeal A) : Prop :=
  ∀ a : A, (∀ x ∈ J, a * x = 0) → a = 0

lemma isThickRightIdeal_def (J : RightIdeal A) :
    IsThickRightIdeal J = ∀ a : A, (∀ x ∈ J, a * x = 0) → a = 0 := by rfl

/-- Property `(i4)`: left-annihilation thickness (`J * a = 0 → a = 0` for all `a ∈ A`). -/
def IsLeftThickRightIdeal (J : RightIdeal A) : Prop :=
  ∀ a : A, (∀ x ∈ J, x * a = 0) → a = 0

lemma isLeftThickRightIdeal_def (J : RightIdeal A) :
    IsLeftThickRightIdeal J = ∀ a : A, (∀ x ∈ J, x * a = 0) → a = 0 := by rfl

/-- **Proposition 2.1**: If a right ideal `J` in a $C^*$-algebra `A` is
topologically essential, then it is thick, i.e., `(i2) ⇒ (i3)`. -/
theorem isThick_of_isTopEssential {J : RightIdeal A} (hJ : IsTopEssentialRightIdeal J) :
    IsThickRightIdeal J := by
  intro a ha
  by_contra ha0
  have hne : star a * a ≠ 0 := by
    intro h0
    have hnorm : ‖a‖ * ‖a‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact ha0 (norm_eq_zero.mp (mul_self_eq_zero.mp hnorm))
  let I0 : RightIdeal A := RightIdeal.principalRight (star a)
  let I : RightIdeal A := I0.closure
  have hIne : ∃ y ∈ I, y ≠ 0 := ⟨star a * a, I0.subset_closure ⟨a, rfl⟩, hne⟩
  obtain ⟨x, hxJ, hxI, hx0⟩ := hJ I I0.isClosed_closure hIne
  have hxa : star x * star a = 0 := by
    have h1 : star (a * x) = 0 := by rw [ha x hxJ, star_zero]
    simpa [star_mul] using h1
  have hcl : star x * x = 0 := by
    have hcont : Continuous (fun y : A ↦ star x * y) := continuous_const.mul continuous_id
    have hzero : ∀ y ∈ (I0 : Set A), star x * y = 0 := by
      rintro _ ⟨b, rfl⟩
      rw [← mul_assoc, hxa, zero_mul]
    exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hzero hxI
  have hnorm : ‖x‖ * ‖x‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, hcl, norm_zero]
  exact hx0 (norm_eq_zero.mp (mul_self_eq_zero.mp hnorm))

/-- Corollary: `(i1) ⇒ (i3)`. -/
theorem isThick_of_isEssential {J : RightIdeal A} (hJ : IsEssentialRightIdeal J) :
    IsThickRightIdeal J :=
  isThick_of_isTopEssential (isTopEssential_of_isEssential hJ)

/-- The intersection of two essential right ideals is essential (Section 3 remark). -/
theorem isEssential_inf {I J : RightIdeal A}
    (hI : IsEssentialRightIdeal I) (hJ : IsEssentialRightIdeal J) :
    IsEssentialRightIdeal (I.inf J) := by
  intro K hK
  obtain ⟨x, hxJ, hxK, hx0⟩ := hJ K hK
  obtain ⟨y, hyI, hyJK, hy0⟩ := hI (J.inf K) ⟨x, ⟨hxJ, hxK⟩, hx0⟩
  exact ⟨y, ⟨hyI, hyJK.1⟩, hyJK.2, hy0⟩

/-- The intersection of two topologically essential closed right ideals is topologically essential
(Section 3 remark). -/
theorem isTopEssential_inf {I J : RightIdeal A}
    (hJcl : IsClosed (J : Set A))
    (hI : IsTopEssentialRightIdeal I) (hJ : IsTopEssentialRightIdeal J) :
    IsTopEssentialRightIdeal (I.inf J) := by
  intro K hKcl hK
  obtain ⟨x, hxJ, hxK, hx0⟩ := hJ K hKcl hK
  obtain ⟨y, hyI, hyJK, hy0⟩ := hI (J.inf K) (RightIdeal.isClosed_inf hJcl hKcl)
    ⟨x, ⟨hxJ, hxK⟩, hx0⟩
  exact ⟨y, ⟨hyI, hyJK.1⟩, hyJK.2, hy0⟩

end RightIdeals

/-! ### Section 2: Right Hilbert $C^*$-Modules, Submodules, and Dual Module `M'` -/

section InnerBasic

variable {A N : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N]

/-- The $A$-valued inner product `⟨x, y⟩_A = unop ⟪x, y⟫_{Aᵐᵒᵖ}` on a right Hilbert $C^*$-module
over `A`. -/
def cstarInner (A : Type*) {N : Type*} [Inner Aᵐᵒᵖ N] (x y : N) : A :=
  unop (inner Aᵐᵒᵖ x y)

lemma cstarInner_def (x y : N) : cstarInner A x y = unop (inner Aᵐᵒᵖ x y) := by rfl

@[simp]
lemma cstarInner_add_right (x y z : N) :
    cstarInner A x (y + z) = cstarInner A x y + cstarInner A x z := by
  simp [cstarInner]

@[simp]
lemma cstarInner_add_left (x y z : N) :
    cstarInner A (x + y) z = cstarInner A x z + cstarInner A y z := by
  simp [cstarInner]

@[simp]
lemma cstarInner_zero_right (x : N) : cstarInner A x 0 = 0 := by
  simp [cstarInner]

@[simp]
lemma cstarInner_zero_left (x : N) : cstarInner A 0 x = 0 := by
  simp [cstarInner]

@[simp]
lemma cstarInner_neg_right (x y : N) : cstarInner A x (-y) = -cstarInner A x y := by
  simp [cstarInner]

@[simp]
lemma cstarInner_neg_left (x y : N) : cstarInner A (-x) y = -cstarInner A x y := by
  simp [cstarInner]

@[simp]
lemma cstarInner_sub_right (x y z : N) :
    cstarInner A x (y - z) = cstarInner A x y - cstarInner A x z := by
  simp [cstarInner]

@[simp]
lemma cstarInner_sub_left (x y z : N) :
    cstarInner A (x - y) z = cstarInner A x z - cstarInner A y z := by
  simp [cstarInner]

@[simp]
lemma cstarInner_smul_right_complex (c : ℂ) (x y : N) :
    cstarInner A x (c • y) = c • cstarInner A x y := by
  simp [cstarInner]

@[simp]
lemma cstarInner_smul_left_complex (c : ℂ) (x y : N) :
    cstarInner A (c • x) y = star c • cstarInner A x y := by
  simp [cstarInner]

@[simp]
lemma cstarInner_op_smul_right (a : A) (x y : N) :
    cstarInner A x (op a • y) = cstarInner A x y * a := by
  simp [cstarInner]

@[simp]
lemma cstarInner_op_smul_left (a : A) (x y : N) :
    cstarInner A (op a • x) y = star a * cstarInner A x y := by
  simp [cstarInner]

@[simp]
lemma star_cstarInner (x y : N) : star (cstarInner A x y) = cstarInner A y x := by
  simp [cstarInner, ← unop_star]

lemma cstarInner_self_nonneg (x : N) : 0 ≤ cstarInner A x x := by
  exact MulOpposite.op_nonneg.mp
    (by simpa [cstarInner] using CStarModule.inner_self_nonneg (A := Aᵐᵒᵖ) (x := x))

@[simp]
lemma cstarInner_self_eq_zero (x : N) : cstarInner A x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : inner Aᵐᵒᵖ x x = 0 := by
      simpa [cstarInner] using congrArg op h
    exact CStarModule.inner_self.mp h'
  · rintro rfl; simp

lemma norm_sq_eq_norm_cstarInner (x : N) : ‖x‖ ^ 2 = ‖cstarInner A x x‖ := by
  simpa [cstarInner, MulOpposite.norm_unop] using CStarModule.norm_sq_eq (A := Aᵐᵒᵖ) (x := x)

/-- For any nonzero `n ∈ N`, `n · ⟨n, n⟩_A ≠ 0` (used to show `nA ≠ 0` even when `A` is
non-unital). -/
lemma op_cstarInner_self_smul_ne_zero {n : N} (hn : n ≠ 0) :
    op (cstarInner A n n) • n ≠ 0 := by
  intro h0
  set c : A := cstarInner A n n
  have hc_sa : IsSelfAdjoint c := by
    rw [IsSelfAdjoint, star_cstarInner]
  have hc_ne : c ≠ 0 := fun h ↦ hn ((cstarInner_self_eq_zero n).mp h)
  have hc3 : c * c * c = 0 := by
    have h1 := (cstarInner_self_eq_zero (A := A) (op c • n)).mpr h0
    simpa [cstarInner_op_smul_left, cstarInner_op_smul_right, hc_sa.star_eq, mul_assoc] using h1
  have hc4 : (c * c) * (c * c) = 0 := by
    calc (c * c) * (c * c) = (c * c * c) * c := by simp [mul_assoc]
      _ = 0 := by rw [hc3, zero_mul]
  have hc2_sa : IsSelfAdjoint (c * c) := by
    rw [IsSelfAdjoint, star_mul, hc_sa.star_eq]
  have hc2 : c * c = 0 := by
    have hnorm : ‖c * c‖ * ‖c * c‖ = 0 := by
      have := CStarRing.norm_star_mul_self (x := c * c)
      rw [hc2_sa.star_eq, hc4, norm_zero] at this
      exact this.symm
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  have hnorm : ‖c‖ * ‖c‖ = 0 := by
    have := CStarRing.norm_star_mul_self (x := c)
    rw [hc_sa.star_eq, hc2, norm_zero] at this
    exact this.symm
  exact hc_ne (norm_eq_zero.mp (mul_self_eq_zero.mp hnorm))

end InnerBasic

/-- A right $A$-submodule of a right Hilbert $C^*$-module `N` over `A`. -/
structure CStarSubmodule (A N : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N] where
  /-- The underlying complex linear subspace. -/
  toSubmodule : Submodule ℂ N
  /-- Closure under the right action of `A`. -/
  op_smul_mem' : ∀ {x : N}, x ∈ toSubmodule → ∀ a : A, op a • x ∈ toSubmodule

section CStarSubmoduleSection

variable {A N : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N]

instance : SetLike (CStarSubmodule A N) N where
  coe M := (M.toSubmodule : Set N)
  coe_injective M₁ M₂ h := by
    cases M₁; cases M₂
    congr
    exact SetLike.coe_injective h

@[ext]
lemma CStarSubmodule.ext {M₁ M₂ : CStarSubmodule A N} (h : ∀ x, x ∈ M₁ ↔ x ∈ M₂) :
    M₁ = M₂ :=
  SetLike.ext h

@[simp]
lemma CStarSubmodule.mem_toSubmodule {M : CStarSubmodule A N} {x : N} :
    x ∈ M.toSubmodule ↔ x ∈ M := by rfl

@[simp]
lemma CStarSubmodule.zero_mem (M : CStarSubmodule A N) : (0 : N) ∈ M :=
  M.toSubmodule.zero_mem

lemma CStarSubmodule.add_mem {M : CStarSubmodule A N} {x y : N} (hx : x ∈ M) (hy : y ∈ M) :
    x + y ∈ M :=
  M.toSubmodule.add_mem hx hy

lemma CStarSubmodule.sub_mem {M : CStarSubmodule A N} {x y : N} (hx : x ∈ M) (hy : y ∈ M) :
    x - y ∈ M :=
  M.toSubmodule.sub_mem hx hy

lemma CStarSubmodule.smul_mem {M : CStarSubmodule A N} (c : ℂ) {x : N} (hx : x ∈ M) :
    c • x ∈ M :=
  M.toSubmodule.smul_mem c hx

lemma CStarSubmodule.op_smul_mem {M : CStarSubmodule A N} {x : N} (hx : x ∈ M) (a : A) :
    op a • x ∈ M :=
  M.op_smul_mem' hx a

/-- The intersection of two right $A$-submodules. -/
def CStarSubmodule.inf (M₁ M₂ : CStarSubmodule A N) : CStarSubmodule A N where
  toSubmodule := M₁.toSubmodule ⊓ M₂.toSubmodule
  op_smul_mem' hx a := ⟨M₁.op_smul_mem hx.1 a, M₂.op_smul_mem hx.2 a⟩

@[simp]
lemma CStarSubmodule.mem_inf {M₁ M₂ : CStarSubmodule A N} {x : N} :
    x ∈ M₁.inf M₂ ↔ x ∈ M₁ ∧ x ∈ M₂ := by rfl

/-- The cyclic right $A$-submodule `nA = {n · a | a : A}` generated by `n ∈ N`. -/
def CStarSubmodule.cyclic (n : N) : CStarSubmodule A N where
  toSubmodule :=
    { carrier := {x : N | ∃ a : A, x = op a • n}
      add_mem' := by
        rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
        exact ⟨a₁ + a₂, by rw [op_add, CStarModule.add_op_smul]⟩
      zero_mem' := ⟨0, by rw [op_zero, CStarModule.zero_op_smul]⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨c • a, by rw [op_smul, CStarModule.complex_smul_op_smul]⟩ }
  op_smul_mem' := by
    rintro _ ⟨a, rfl⟩ b
    exact ⟨a * b, by rw [op_mul, CStarModule.mul_op_smul]⟩

@[simp]
lemma CStarSubmodule.mem_cyclic {n x : N} :
    x ∈ CStarSubmodule.cyclic (A := A) n ↔ ∃ a : A, x = op a • n := by rfl

instance CStarSubmodule.instAddCommGroup (M : CStarSubmodule A N) : AddCommGroup M :=
  M.toSubmodule.addCommGroup

instance CStarSubmodule.instModuleComplex (M : CStarSubmodule A N) : Module ℂ M :=
  M.toSubmodule.module

noncomputable instance CStarSubmodule.instNormedAddCommGroup (M : CStarSubmodule A N) :
    NormedAddCommGroup M :=
  Submodule.normedAddCommGroup M.toSubmodule

noncomputable instance CStarSubmodule.instNormedSpaceComplex (M : CStarSubmodule A N) :
    NormedSpace ℂ M :=
  Submodule.normedSpace M.toSubmodule

/-- A right $A$-submodule `M ⊆ N` inherits a right $A$-action. -/
instance CStarSubmodule.instSMulOp (M : CStarSubmodule A N) : SMul Aᵐᵒᵖ M where
  smul a x := ⟨a • (x : N), M.op_smul_mem x.2 (unop a)⟩

@[simp]
lemma CStarSubmodule.coe_op_smul (M : CStarSubmodule A N) (a : A) (x : M) :
    ((op a • x : M) : N) = op a • (x : N) := by rfl

instance CStarSubmodule.instInner (M : CStarSubmodule A N) : Inner Aᵐᵒᵖ M where
  inner x y := inner Aᵐᵒᵖ (x : N) (y : N)

@[simp]
lemma CStarSubmodule.inner_coe (M : CStarSubmodule A N) (x y : M) :
    inner Aᵐᵒᵖ x y = inner Aᵐᵒᵖ (x : N) (y : N) := by rfl

instance CStarSubmodule.instCStarModule (M : CStarSubmodule A N) :
    CStarModule Aᵐᵒᵖ M where
  inner_add_right := fun {x y z} ↦ CStarModule.inner_add_right (A := Aᵐᵒᵖ)
    (x := (x : N)) (y := (y : N)) (z := (z : N))
  inner_self_nonneg := fun {x} ↦ CStarModule.inner_self_nonneg (A := Aᵐᵒᵖ) (x := (x : N))
  inner_self := fun {x} ↦ by
    simpa [Subtype.ext_iff] using CStarModule.inner_self (A := Aᵐᵒᵖ) (x := (x : N))
  inner_op_smul_right := fun {a x y} ↦
    CStarModule.inner_op_smul_right (A := Aᵐᵒᵖ) (a := a) (x := (x : N)) (y := (y : N))
  inner_smul_right_complex := fun {z x y} ↦
    CStarModule.inner_smul_right_complex (A := Aᵐᵒᵖ) (z := z) (x := (x : N)) (y := (y : N))
  star_inner x y := CStarModule.star_inner (A := Aᵐᵒᵖ) (x : N) (y : N)
  norm_eq_sqrt_norm_inner_self x := CStarModule.norm_eq_sqrt_norm_inner_self (A := Aᵐᵒᵖ) (x : N)

/-- Property `(m1)`: a right $A$-submodule `M ⊆ N` is *essential* in `N` if `M ∩ K ≠ {0}` for
every (not necessarily closed) non-zero right $A$-submodule `K ⊆ N`. -/
def IsEssentialSubmodule (M : CStarSubmodule A N) : Prop :=
  ∀ K : CStarSubmodule A N, (∃ x ∈ K, x ≠ 0) → ∃ x ∈ M, x ∈ K ∧ x ≠ 0

lemma isEssentialSubmodule_def (M : CStarSubmodule A N) :
    IsEssentialSubmodule M =
      ∀ K : CStarSubmodule A N, (∃ x ∈ K, x ≠ 0) → ∃ x ∈ M, x ∈ K ∧ x ≠ 0 := by rfl

/-- Property `(m1')`: for every non-zero `n ∈ N`, there exists `a ∈ A` with `n · a ∈ M` and
`n · a ≠ 0`. -/
def IsEssentialSubmodule' (M : CStarSubmodule A N) : Prop :=
  ∀ n : N, n ≠ 0 → ∃ a : A, op a • n ∈ M ∧ op a • n ≠ 0

lemma isEssentialSubmodule'_def (M : CStarSubmodule A N) :
    IsEssentialSubmodule' M =
      ∀ n : N, n ≠ 0 → ∃ a : A, op a • n ∈ M ∧ op a • n ≠ 0 := by rfl

/-- Equivalence of `(m1)` and `(m1')` for any submodule in a Hilbert $C^*$-module over a
(possibly non-unital) $C^*$-algebra. -/
theorem isEssentialSubmodule_iff_prime (M : CStarSubmodule A N) :
    IsEssentialSubmodule M ↔ IsEssentialSubmodule' M := by
  constructor
  · intro hM n hn
    obtain ⟨x, hxM, hxK, hx0⟩ := hM (CStarSubmodule.cyclic n)
      ⟨op (cstarInner A n n) • n, ⟨cstarInner A n n, rfl⟩, op_cstarInner_self_smul_ne_zero hn⟩
    obtain ⟨a, rfl⟩ := hxK
    exact ⟨a, hxM, hx0⟩
  · intro hM K ⟨n, hnK, hn0⟩
    obtain ⟨a, hnaM, hna0⟩ := hM n hn0
    exact ⟨op a • n, hnaM, K.op_smul_mem hnK a, hna0⟩

/-- Property `(m3)`: a right $A$-submodule `M ⊆ N` is *thick* in `N` if `M⊥ = {0}`. -/
def IsThickSubmodule (M : CStarSubmodule A N) : Prop :=
  CStarModule.orthoCompl Aᵐᵒᵖ (M : Set N) = ⊥

lemma isThickSubmodule_def (M : CStarSubmodule A N) :
    IsThickSubmodule M = (CStarModule.orthoCompl Aᵐᵒᵖ (M : Set N) = ⊥) := by rfl

theorem isThickSubmodule_iff (M : CStarSubmodule A N) :
    IsThickSubmodule M ↔ ∀ n : N, (∀ m ∈ M, cstarInner A n m = 0) → n = 0 := by
  rw [IsThickSubmodule, Submodule.eq_bot_iff]
  constructor
  · intro h n hn
    refine h n ?_
    rw [CStarModule.mem_orthoCompl_iff]
    intro m hm
    have h1 : cstarInner A m n = 0 := by
      rw [← star_cstarInner, hn m hm, star_zero]
    simpa [cstarInner] using congrArg op h1
  · intro h n hn
    rw [CStarModule.mem_orthoCompl_iff] at hn
    refine h n fun m hm ↦ ?_
    have h1 : cstarInner A m n = 0 := by
      simpa [cstarInner] using congrArg unop (hn m hm)
    rw [← star_cstarInner, h1, star_zero]

/-- Given submodules `K, M` of `N`, view `K ∩ M` as a submodule of `M`. -/
noncomputable def CStarSubmodule.comapSubtype (K M : CStarSubmodule A N) :
    CStarSubmodule A M where
  toSubmodule := K.toSubmodule.comap M.toSubmodule.subtype
  op_smul_mem' hx a := K.op_smul_mem hx a

@[simp]
lemma CStarSubmodule.mem_comapSubtype {K M : CStarSubmodule A N} {x : M} :
    x ∈ CStarSubmodule.comapSubtype K M ↔ (x : N) ∈ K := by rfl

/-- **Proposition 5.1 (part 1)**: Essentiality `(m1)` is transitive for submodules `K ⊆ M ⊆ N`. -/
theorem isEssentialSubmodule_trans {K M : CStarSubmodule A N}
    (hKM : IsEssentialSubmodule (CStarSubmodule.comapSubtype K M))
    (hMN : IsEssentialSubmodule M) :
    IsEssentialSubmodule K := by
  intro L hL
  obtain ⟨x, hxM, hxL, hx0⟩ := hMN L hL
  let P : CStarSubmodule A M := CStarSubmodule.comapSubtype L M
  have hPne : ∃ y ∈ P, y ≠ 0 := ⟨⟨x, hxM⟩, hxL, fun h ↦ hx0 (congrArg Subtype.val h)⟩
  obtain ⟨y, hyK, hyP, hy0⟩ := hKM P hPne
  exact ⟨y.1, hyK, hyP, fun h ↦ hy0 (Subtype.ext h)⟩

end CStarSubmoduleSection

/-- The dual module `N'` of bounded anti-`ℂ`-linear, anti-`A`-linear functionals `f : N → A`,
satisfying `f(x · a) = a* * f(x)`. -/
structure DualModule (A N : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N] where
  /-- The underlying bounded conjugate-linear map `N →L⋆[ℂ] A`. -/
  toContinuousLinearMap : N →L⋆[ℂ] A
  /-- Anti-$A$-linearity: `f(x · a) = a* * f(x)`. -/
  map_op_smul' : ∀ (a : A) (x : N),
    toContinuousLinearMap (op a • x) = star a * toContinuousLinearMap x

section DualModuleSection

variable {A N : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N]

lemma norm_cstarInner_le (x y : N) : ‖cstarInner A x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa [cstarInner, MulOpposite.norm_unop] using
    CStarModule.norm_inner_le (A := Aᵐᵒᵖ) (x := x) (y := y)

instance : FunLike (DualModule A N) N A where
  coe f := f.toContinuousLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

@[ext]
lemma DualModule.ext {f g : DualModule A N} (h : ∀ x : N, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma DualModule.toContinuousLinearMap_apply (f : DualModule A N) (x : N) :
    f.toContinuousLinearMap x = f x := by rfl

@[simp]
lemma DualModule.map_add (f : DualModule A N) (x y : N) : f (x + y) = f x + f y :=
  f.toContinuousLinearMap.map_add x y

@[simp]
lemma DualModule.map_zero (f : DualModule A N) : f 0 = 0 :=
  f.toContinuousLinearMap.map_zero

@[simp]
lemma DualModule.map_neg (f : DualModule A N) (x : N) : f (-x) = -f x :=
  f.toContinuousLinearMap.map_neg x

@[simp]
lemma DualModule.map_sub (f : DualModule A N) (x y : N) : f (x - y) = f x - f y :=
  f.toContinuousLinearMap.map_sub x y

@[simp]
lemma DualModule.map_smul_complex (f : DualModule A N) (c : ℂ) (x : N) :
    f (c • x) = star c • f x :=
  f.toContinuousLinearMap.map_smulₛₗ c x

@[simp]
lemma DualModule.map_op_smul (f : DualModule A N) (a : A) (x : N) :
    f (op a • x) = star a * f x :=
  f.map_op_smul' a x

lemma DualModule.continuous (f : DualModule A N) : Continuous f :=
  f.toContinuousLinearMap.continuous

instance DualModule.instZero : Zero (DualModule A N) where
  zero := ⟨0, fun _ _ ↦ by simp⟩

instance DualModule.instAdd : Add (DualModule A N) where
  add f g := ⟨f.toContinuousLinearMap + g.toContinuousLinearMap,
    fun a x ↦ by simp [mul_add]⟩

instance DualModule.instNeg : Neg (DualModule A N) where
  neg f := ⟨-f.toContinuousLinearMap, fun a x ↦ by simp⟩

instance DualModule.instSub : Sub (DualModule A N) where
  sub f g := ⟨f.toContinuousLinearMap - g.toContinuousLinearMap,
    fun a x ↦ by simp [mul_sub]⟩

instance DualModule.instSMulNat : SMul ℕ (DualModule A N) where
  smul n f := ⟨n • f.toContinuousLinearMap, fun a x ↦ by
    change n • f (op a • x) = star a * (n • f x)
    rw [f.map_op_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm]⟩

instance DualModule.instSMulInt : SMul ℤ (DualModule A N) where
  smul n f := ⟨n • f.toContinuousLinearMap, fun a x ↦ by
    change n • f (op a • x) = star a * (n • f x)
    rw [f.map_op_smul, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, mul_smul_comm]⟩

instance DualModule.instSMulComplex : SMul ℂ (DualModule A N) where
  smul c f := ⟨c • f.toContinuousLinearMap, fun a x ↦ by simp [mul_smul_comm]⟩

@[simp]
lemma DualModule.zero_apply (x : N) : (0 : DualModule A N) x = 0 := by rfl

@[simp]
lemma DualModule.add_apply (f g : DualModule A N) (x : N) : (f + g) x = f x + g x := by rfl

@[simp]
lemma DualModule.neg_apply (f : DualModule A N) (x : N) : (-f) x = -f x := by rfl

@[simp]
lemma DualModule.sub_apply (f g : DualModule A N) (x : N) : (f - g) x = f x - g x := by rfl

@[simp]
lemma DualModule.smul_complex_apply (c : ℂ) (f : DualModule A N) (x : N) :
    (c • f) x = c • f x := by rfl

lemma DualModule.toContinuousLinearMap_injective :
    Function.Injective (DualModule.toContinuousLinearMap (A := A) (N := N)) := by
  intro f g h
  exact DualModule.ext (fun x ↦ congrArg (fun T : N →L⋆[ℂ] A ↦ T x) h)

instance DualModule.instAddCommGroup : AddCommGroup (DualModule A N) :=
  DualModule.toContinuousLinearMap_injective.addCommGroup
    DualModule.toContinuousLinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group homomorphism sending a functional to its underlying conjugate-linear map. -/
@[expose] def DualModule.toContinuousLinearMapAddHom : DualModule A N →+ (N →L⋆[ℂ] A) where
  toFun := DualModule.toContinuousLinearMap
  map_zero' := rfl
  map_add' _ _ := rfl

instance DualModule.instModuleComplex : Module ℂ (DualModule A N) :=
  DualModule.toContinuousLinearMap_injective.module ℂ
    DualModule.toContinuousLinearMapAddHom (fun _ _ ↦ rfl)

noncomputable instance DualModule.instNormedAddCommGroup :
    NormedAddCommGroup (DualModule A N) :=
  NormedAddCommGroup.induced (DualModule A N) (N →L⋆[ℂ] A)
    DualModule.toContinuousLinearMapAddHom
    DualModule.toContinuousLinearMap_injective

lemma DualModule.norm_def (f : DualModule A N) : ‖f‖ = ‖f.toContinuousLinearMap‖ := by rfl

noncomputable instance DualModule.instNormedSpaceComplex :
    NormedSpace ℂ (DualModule A N) where
  norm_smul_le c f := norm_smul_le c f.toContinuousLinearMap

lemma DualModule.isometry_toContinuousLinearMap :
    Isometry (DualModule.toContinuousLinearMap (A := A) (N := N)) := by
  refine Isometry.of_dist_eq fun f g ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  rfl

lemma DualModule.norm_apply_le (f : DualModule A N) (x : N) : ‖f x‖ ≤ ‖f‖ * ‖x‖ :=
  f.toContinuousLinearMap.le_opNorm x

lemma DualModule.norm_le_iff {f : DualModule A N} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x : N, ‖f x‖ ≤ C * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hC

instance DualModule.instCompleteSpace : CompleteSpace (DualModule A N) := by
  have hclosed : IsClosed (Set.range (DualModule.toContinuousLinearMap (A := A) (N := N))) := by
    have hEq : Set.range (DualModule.toContinuousLinearMap (A := A) (N := N)) =
        ⋂ (a : A) (x : N), {T : N →L⋆[ℂ] A | T (op a • x) = star a * T x} := by
      ext T
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f, rfl⟩ a x
        exact f.map_op_smul a x
      · intro h
        exact ⟨⟨T, h⟩, rfl⟩
    rw [hEq]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) (by fun_prop)
  exact (completeSpace_iff_isComplete_range
    DualModule.isometry_toContinuousLinearMap.isUniformInducing).mpr hclosed.isComplete

/-- Right $A$-action on `DualModule A N`: `(f · a)(x) = f(x) * a`, represented as `op a • f`. -/
noncomputable instance DualModule.instSMulOp : SMul Aᵐᵒᵖ (DualModule A N) where
  smul a f :=
    { toContinuousLinearMap :=
        ((ContinuousLinearMap.mul ℂ A).flip (unop a)).comp f.toContinuousLinearMap
      map_op_smul' := fun b x ↦ by
        simp [ContinuousLinearMap.mul_apply', mul_assoc] }

@[simp]
lemma DualModule.op_smul_apply (a : A) (f : DualModule A N) (x : N) :
    (op a • f) x = f x * a := by rfl

lemma DualModule.op_smul_mul (a b : A) (f : DualModule A N) :
    op (a * b) • f = op b • (op a • f) := by
  ext x
  simp only [DualModule.op_smul_apply, mul_assoc]

lemma DualModule.op_smul_add (a : A) (f g : DualModule A N) :
    op a • (f + g) = op a • f + op a • g := by
  ext x
  simp only [DualModule.op_smul_apply, DualModule.add_apply, add_mul]

lemma DualModule.add_op_smul (a b : A) (f : DualModule A N) :
    op (a + b) • f = op a • f + op b • f := by
  ext x
  simp only [DualModule.op_smul_apply, DualModule.add_apply, mul_add]

lemma DualModule.op_smul_zero (a : A) : op a • (0 : DualModule A N) = 0 := by
  ext x
  simp only [DualModule.op_smul_apply, DualModule.zero_apply, zero_mul]

lemma DualModule.zero_op_smul (f : DualModule A N) : op (0 : A) • f = 0 := by
  ext x
  simp only [DualModule.op_smul_apply, DualModule.zero_apply, mul_zero]

lemma DualModule.op_smul_smul_complex (a : A) (c : ℂ) (f : DualModule A N) :
    op a • (c • f) = c • (op a • f) := by
  ext x
  simp only [DualModule.op_smul_apply, DualModule.smul_complex_apply, smul_mul_assoc]

lemma DualModule.norm_op_smul_le (a : A) (f : DualModule A N) :
    ‖op a • f‖ ≤ ‖f‖ * ‖a‖ := by
  rw [DualModule.norm_le_iff (mul_nonneg (norm_nonneg f) (norm_nonneg a))]
  intro x
  calc ‖f x * a‖ ≤ ‖f x‖ * ‖a‖ := norm_mul_le (f x) a
    _ ≤ (‖f‖ * ‖x‖) * ‖a‖ := mul_le_mul_of_nonneg_right (f.norm_apply_le x) (norm_nonneg a)
    _ = ‖f‖ * ‖a‖ * ‖x‖ := by ring

lemma DualModule.continuous_op_smul (a : A) :
    Continuous (fun f : DualModule A N ↦ op a • f) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (‖a‖ + 1), div_pos hε (by positivity), fun g hg ↦ ?_⟩
  rw [dist_eq_norm] at hg ⊢
  have hsub : op a • g - op a • f = op a • (g - f) := by
    ext x
    simp only [DualModule.sub_apply, DualModule.op_smul_apply, sub_mul]
  rw [hsub]
  calc ‖op a • (g - f)‖ ≤ ‖g - f‖ * ‖a‖ := DualModule.norm_op_smul_le a (g - f)
    _ ≤ ‖g - f‖ * (‖a‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖a‖ + 1)) * (‖a‖ + 1) := mul_lt_mul_of_pos_right hg (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Canonical isometric embedding `j : N → N'` given by `j(m)(x) = ⟨x, m⟩_A`. -/
def DualModule.embed (m : N) : DualModule A N where
  toContinuousLinearMap :=
    { toFun := fun x ↦ cstarInner A x m
      map_add' := fun x y ↦ cstarInner_add_left x y m
      map_smul' := fun c x ↦ cstarInner_smul_left_complex c x m
      cont := continuous_unop.comp
        (CStarModule.continuous_inner.comp (continuous_id.prodMk continuous_const)) }
  map_op_smul' a x := cstarInner_op_smul_left a x m

@[simp]
lemma DualModule.embed_apply (m x : N) : DualModule.embed (A := A) m x = cstarInner A x m := by
  rfl

@[simp]
lemma DualModule.embed_zero : DualModule.embed (A := A) (0 : N) = 0 := by
  ext x; simp

@[simp]
lemma DualModule.embed_add (m₁ m₂ : N) :
    DualModule.embed (A := A) (m₁ + m₂) = DualModule.embed m₁ + DualModule.embed m₂ := by
  ext x; simp

@[simp]
lemma DualModule.embed_neg (m : N) :
    DualModule.embed (A := A) (-m) = -DualModule.embed m := by
  ext x; simp

@[simp]
lemma DualModule.embed_sub (m₁ m₂ : N) :
    DualModule.embed (A := A) (m₁ - m₂) = DualModule.embed m₁ - DualModule.embed m₂ := by
  ext x; simp

@[simp]
lemma DualModule.embed_smul_complex (c : ℂ) (m : N) :
    DualModule.embed (A := A) (c • m) = c • DualModule.embed m := by
  ext x; simp

@[simp]
lemma DualModule.embed_op_smul (a : A) (m : N) :
    DualModule.embed (A := A) (op a • m) = op a • DualModule.embed m := by
  ext x; simp

/-- The canonical embedding `j : N → N'` is isometric. -/
theorem DualModule.norm_embed (m : N) : ‖DualModule.embed (A := A) m‖ = ‖m‖ := by
  apply le_antisymm
  · rw [DualModule.norm_le_iff (norm_nonneg m)]
    intro x
    simpa [mul_comm] using norm_cstarInner_le (A := A) x m
  · by_cases hm : m = 0
    · simp [hm]
    · have hmpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
      have h1 : ‖m‖ ^ 2 ≤ ‖DualModule.embed (A := A) m‖ * ‖m‖ := by
        calc ‖m‖ ^ 2 = ‖cstarInner A m m‖ := norm_sq_eq_norm_cstarInner m
          _ = ‖DualModule.embed (A := A) m m‖ := rfl
          _ ≤ ‖DualModule.embed (A := A) m‖ * ‖m‖ := (DualModule.embed m).norm_apply_le m
      nlinarith

theorem DualModule.isometry_embed : Isometry (DualModule.embed (A := A) (N := N)) := by
  refine Isometry.of_dist_eq fun m₁ m₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← DualModule.embed_sub, DualModule.norm_embed]

theorem DualModule.embed_injective : Function.Injective (DualModule.embed (A := A) (N := N)) :=
  DualModule.isometry_embed.injective

/-- Restriction of a functional `f ∈ N'` to a submodule `M ⊆ N`. -/
noncomputable def DualModule.restrict (M : CStarSubmodule A N) (f : DualModule A N) :
    DualModule A M where
  toContinuousLinearMap :=
    f.toContinuousLinearMap.comp M.toSubmodule.subtypeL
  map_op_smul' a x := f.map_op_smul a x.1

@[simp]
lemma DualModule.restrict_apply (M : CStarSubmodule A N) (f : DualModule A N) (x : M) :
    f.restrict M x = f x.1 := by rfl

/-- Property `(m5)`: a right $A$-submodule `M ⊆ N` is *functionally thick* in `N` if every
functional `f ∈ N'` vanishing on `M` is zero. -/
def IsFunctionallyThickSubmodule (M : CStarSubmodule A N) : Prop :=
  ∀ f : DualModule A N, (∀ m ∈ M, f m = 0) → f = 0

lemma isFunctionallyThickSubmodule_def (M : CStarSubmodule A N) :
    IsFunctionallyThickSubmodule M = ∀ f : DualModule A N, (∀ m ∈ M, f m = 0) → f = 0 := by rfl

/-- **Proposition 5.1 (part 2)**: Functional thickness `(m5)` is transitive for submodules
`K ⊆ M ⊆ N`. -/
theorem isFunctionallyThickSubmodule_trans {K M : CStarSubmodule A N}
    (hKM : IsFunctionallyThickSubmodule (CStarSubmodule.comapSubtype K M))
    (hMN : IsFunctionallyThickSubmodule M) :
    IsFunctionallyThickSubmodule K := by
  intro f hfK
  have hfM : f.restrict M = 0 := hKM (f.restrict M) fun x hx ↦ hfK x.1 hx
  exact hMN f fun m hm ↦ by
    have := congrArg (fun g : DualModule A M ↦ g ⟨m, hm⟩) hfM
    simpa using this

end DualModuleSection

end Papers.arxiv_2402_07288
