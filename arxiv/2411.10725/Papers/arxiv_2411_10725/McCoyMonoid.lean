module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Papers.arxiv_2411_10725.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order

/-!
# Monoid Semimodules, Levi's Orderability Lemma, and McCoy's Theorem

This file develops the monoid semimodule machinery supporting Section 6 of Peyman Nasehpour's paper
*"Covering conditions for ideals in semirings"* (`arXiv:2411.10725`), all proved under standard
Lean axioms.

## Main declarations

* `MonoidSemimodule`: the monoid semimodule `M[G]` of finitely supported functions `G →₀ M`,
  equipped with its `AddCommMonoid`, pointwise `SMulZeroClass S`, and convolution
  `Module (MonoidAlgebra S G)` structures.
* `content`, `content_fg`, `content_le_iff`, `content_smul_eq_zero_iff`: the content ideal `c(f)`
  of an element `f : MonoidAlgebra S G`.
* `idealExtension`, `mem_idealExtension_iff`, `mem_idealExtension_iff_content_le`: the extended
  ideal `P[G]` of an ideal `P` of `S` in `MonoidAlgebra S G`.
* `exists_strict_linearOrder_mul`: Levi's orderability lemma showing that every cancellative
  torsion-free commutative monoid admits a strictly compatible linear order.
* `mccoy_monoidSemimodule`, `mccoy_monoidSemimodule_content`,
  `mem_zeroDivisors_monoidSemimodule_iff`: McCoy's theorem for monoid semimodules over cancellative
  torsion-free commutative monoids.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`):
  * Section 6 (`\label{sec:zerodivisors}`, lines 806–828): content ideal `c(f)`, extended ideal
    `P[G]`, monoid semimodule `M[G]`, and McCoy's theorem for monoid semimodules (cited there as
    Theorem 2.1 of Nasehpour 2021).

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2411_10725

/-! ### Monoid semimodules `M[G]` -/

/-- The monoid semimodule `M[G]` of formal finite sums `∑ g, m_g X^g` with coefficients in an
additive commutative monoid `M` and exponents in `G`, represented as a wrapper around `G →₀ M`. -/
@[ext]
structure MonoidSemimodule (M G : Type*) [AddCommMonoid M] where
  /-- The underlying finitely supported function `G →₀ M`. -/
  toFinsupp : G →₀ M

namespace MonoidSemimodule

section AddCommMonoid

variable {M G : Type*} [AddCommMonoid M]

/-- The coefficient of `m : MonoidSemimodule M G` at exponent `g : G`. -/
def coeff (m : MonoidSemimodule M G) (g : G) : M :=
  m.toFinsupp g

/-- Unfolding lemma for `MonoidSemimodule.coeff`. -/
theorem coeff_def (m : MonoidSemimodule M G) (g : G) : m.coeff g = m.toFinsupp g :=
  (rfl)

/-- Extensionality for `MonoidSemimodule` in terms of coefficients. -/
theorem ext_coeff {m₁ m₂ : MonoidSemimodule M G} (h : ∀ g : G, m₁.coeff g = m₂.coeff g) :
    m₁ = m₂ :=
  MonoidSemimodule.ext (Finsupp.ext h)

/-- The finite support of an element of `MonoidSemimodule M G`. -/
def support (m : MonoidSemimodule M G) : Finset G :=
  m.toFinsupp.support

/-- Unfolding lemma for `MonoidSemimodule.support`. -/
theorem support_def (m : MonoidSemimodule M G) : m.support = m.toFinsupp.support :=
  (rfl)

/-- An exponent belongs to `m.support` if and only if the corresponding coefficient is nonzero. -/
@[simp, grind =]
theorem mem_support_iff {m : MonoidSemimodule M G} {g : G} : g ∈ m.support ↔ m.coeff g ≠ 0 :=
  Finsupp.mem_support_iff

/-- Additive commutative monoid structure on `MonoidSemimodule M G`, induced pointwise from
`G →₀ M`. -/
instance instAddCommMonoid : AddCommMonoid (MonoidSemimodule M G) where
  zero := ⟨0⟩
  add m₁ m₂ := ⟨m₁.toFinsupp + m₂.toFinsupp⟩
  nsmul n m := ⟨n • m.toFinsupp⟩
  add_assoc m₁ m₂ m₃ := by ext g; exact add_assoc _ _ _
  zero_add m := by ext g; exact zero_add _
  add_zero m := by ext g; exact add_zero _
  add_comm m₁ m₂ := by ext g; exact add_comm _ _
  nsmul_zero m := by ext g; exact zero_nsmul _
  nsmul_succ n m := by ext g; exact succ_nsmul _ _

/-- The underlying `Finsupp` of `0` is `0`. -/
@[simp]
theorem toFinsupp_zero : (0 : MonoidSemimodule M G).toFinsupp = 0 :=
  (rfl)

/-- The underlying `Finsupp` of `m₁ + m₂` is `m₁.toFinsupp + m₂.toFinsupp`. -/
@[simp]
theorem toFinsupp_add (m₁ m₂ : MonoidSemimodule M G) :
    (m₁ + m₂).toFinsupp = m₁.toFinsupp + m₂.toFinsupp :=
  (rfl)

/-- The underlying `Finsupp` of `n • m` is `n • m.toFinsupp`. -/
theorem toFinsupp_nsmul (n : ℕ) (m : MonoidSemimodule M G) :
    (n • m).toFinsupp = n • m.toFinsupp :=
  (rfl)

/-- `m.toFinsupp = 0` if and only if `m = 0`. -/
@[simp]
theorem toFinsupp_eq_zero {m : MonoidSemimodule M G} : m.toFinsupp = 0 ↔ m = 0 :=
  ⟨fun h ↦ MonoidSemimodule.ext h, fun h ↦ by subst h; rfl⟩

/-- Every coefficient of `0` is `0`. -/
@[simp]
theorem coeff_zero (g : G) : (0 : MonoidSemimodule M G).coeff g = 0 :=
  (rfl)

/-- Coefficients are additive. -/
@[simp]
theorem coeff_add (m₁ m₂ : MonoidSemimodule M G) (g : G) :
    (m₁ + m₂).coeff g = m₁.coeff g + m₂.coeff g :=
  (rfl)

/-- The support of `m` is empty if and only if `m = 0`. -/
@[simp]
theorem support_eq_empty {m : MonoidSemimodule M G} : m.support = ∅ ↔ m = 0 := by
  rw [support_def, Finsupp.support_eq_empty, toFinsupp_eq_zero]

/-- The monomial `x X^g` in `MonoidSemimodule M G`. -/
def single (g : G) (x : M) : MonoidSemimodule M G :=
  ⟨Finsupp.single g x⟩

/-- Unfolding lemma for `MonoidSemimodule.single`. -/
theorem single_def (g : G) (x : M) : single g x = ⟨Finsupp.single g x⟩ :=
  (rfl)

/-- The underlying `Finsupp` of `single g x` is `Finsupp.single g x`. -/
@[simp]
theorem toFinsupp_single (g : G) (x : M) : (single g x).toFinsupp = Finsupp.single g x :=
  (rfl)

/-- `single g 0 = 0`. -/
@[simp]
theorem single_zero (g : G) : single g (0 : M) = 0 := by
  ext; simp

/-- `single g (x + y) = single g x + single g y`. -/
@[simp]
theorem single_add (g : G) (x y : M) : single g (x + y) = single g x + single g y := by
  ext; simp [Finsupp.single_add]

/-- Coefficient of `single g x` at `h`. -/
@[simp]
theorem coeff_single [DecidableEq G] (g h : G) (x : M) :
    (single g x).coeff h = if g = h then x else 0 := by
  simpa [coeff_def] using Finsupp.single_apply

/-- Coefficient of `single g x` at `g` is `x`. -/
@[simp]
theorem coeff_single_same (g : G) (x : M) : (single g x).coeff g = x := by
  simp [coeff_def]

/-- `single g x = 0` if and only if `x = 0`. -/
@[simp]
theorem single_eq_zero_iff {g : G} {x : M} : single g x = 0 ↔ x = 0 := by
  rw [← toFinsupp_eq_zero, toFinsupp_single, Finsupp.single_eq_zero]

/-- `single g b ≠ 0` if and only if `b ≠ 0`. -/
theorem single_ne_zero_iff {g : G} {b : M} : single g b ≠ 0 ↔ b ≠ 0 :=
  single_eq_zero_iff.not

/-- Linear induction principle for `MonoidSemimodule M G`. -/
theorem induction_linear {motive : MonoidSemimodule M G → Prop} (m : MonoidSemimodule M G)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (single_case : ∀ g x, motive (single g x)) : motive m :=
  Finsupp.induction_linear (motive := fun f ↦ motive ⟨f⟩) m.toFinsupp zero
    (fun _ _ ↦ add _ _) single_case

end AddCommMonoid

section ScalarSMul

variable {S M G : Type*} [AddCommMonoid M] [SMulZeroClass S M]

/-- Pointwise scalar multiplication of `S` on `MonoidSemimodule M G`. -/
instance (priority := 100) instSMulZeroClass : SMulZeroClass S (MonoidSemimodule M G) where
  smul s m := ⟨s • m.toFinsupp⟩
  smul_zero s := MonoidSemimodule.ext (smul_zero s)

/-- The underlying `Finsupp` of a pointwise scalar multiple `s • m`. -/
@[simp]
theorem toFinsupp_scalarSMul (s : S) (m : MonoidSemimodule M G) :
    (s • m).toFinsupp = s • m.toFinsupp :=
  (rfl)

/-- Pointwise scalar multiplication acts coefficientwise on `MonoidSemimodule M G`. -/
@[simp]
theorem coeff_scalarSMul (s : S) (m : MonoidSemimodule M G) (h : G) :
    (s • m).coeff h = s • m.coeff h :=
  (rfl)

/-- Pointwise scalar multiplication of `single g x`. -/
@[simp]
theorem scalarSMul_single (s : S) (g : G) (x : M) :
    s • single g x = single g (s • x) := by
  ext h; simp

end ScalarSMul

section Module

variable {S M G : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [Monoid G]

/-- Convolution `Module (MonoidAlgebra S G)` structure on `MonoidSemimodule M G`. -/
instance instModule : Module (MonoidAlgebra S G) (MonoidSemimodule M G) where
  smul f m :=
    ⟨f.coeff.sum fun g s ↦ m.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x)⟩
  zero_smul m := by
    apply MonoidSemimodule.ext
    change (0 : MonoidAlgebra S G).coeff.sum
      (fun g s ↦ m.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x)) = 0
    simp
  smul_zero f := by
    apply MonoidSemimodule.ext
    change f.coeff.sum
      (fun g s ↦ (0 : G →₀ M).sum fun h x ↦ Finsupp.single (g * h) (s • x)) = 0
    simp
  add_smul f₁ f₂ m := by
    apply MonoidSemimodule.ext
    change (f₁.coeff + f₂.coeff).sum
      (fun g s ↦ m.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x)) = _
    rw [Finsupp.sum_add_index' (by simp) (by intro _ _ _; simp [add_smul, Finsupp.single_add,
      Finsupp.sum_add])]
    rfl
  smul_add f m₁ m₂ := by
    apply MonoidSemimodule.ext
    change f.coeff.sum (fun g s ↦ (m₁.toFinsupp + m₂.toFinsupp).sum
      fun h x ↦ Finsupp.single (g * h) (s • x)) =
      (f.coeff.sum fun g s ↦ m₁.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x)) +
        (f.coeff.sum fun g s ↦ m₂.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x))
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun g _ ↦
      Finsupp.sum_add_index' (by simp) (by intro _ _ _; simp [smul_add, Finsupp.single_add])
  one_smul m := by
    apply MonoidSemimodule.ext
    change (Finsupp.single (1 : G) (1 : S)).sum
      (fun g s ↦ m.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x)) = m.toFinsupp
    rw [Finsupp.sum_single_index (by simp)]
    simp [one_mul, one_smul]
  mul_smul f₁ f₂ m := by
    apply MonoidSemimodule.ext
    change (f₁ * f₂).coeff.sum
        (fun g s ↦ m.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x)) =
      f₁.coeff.sum (fun g₁ s₁ ↦
        (f₂.coeff.sum fun g₂ s₂ ↦ m.toFinsupp.sum fun h x ↦ Finsupp.single (g₂ * h) (s₂ • x)).sum
          fun h' y ↦ Finsupp.single (g₁ * h') (s₁ • y))
    rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum]
    simp_rw [MonoidAlgebra.coeff_finsuppSum, MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_sum_index (by simp) (by intro _ _ _; simp [add_smul, Finsupp.single_add,
      Finsupp.sum_add])]
    refine Finsupp.sum_congr fun g₁ _ ↦ ?_
    rw [Finsupp.sum_sum_index (by simp) (by intro _ _ _; simp [add_smul, Finsupp.single_add,
      Finsupp.sum_add])]
    rw [Finsupp.sum_sum_index (by simp) (by intro _ _ _; simp [smul_add, Finsupp.single_add])]
    refine Finsupp.sum_congr fun g₂ _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]
    rw [Finsupp.sum_sum_index (by simp) (by intro _ _ _; simp [smul_add, Finsupp.single_add])]
    refine Finsupp.sum_congr fun h _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp), mul_assoc, mul_smul]

/-- Unfolding lemma for convolution scalar multiplication on `MonoidSemimodule M G`. -/
theorem smul_def (f : MonoidAlgebra S G) (m : MonoidSemimodule M G) :
    f • m = ⟨f.coeff.sum fun g s ↦ m.toFinsupp.sum fun h x ↦ Finsupp.single (g * h) (s • x)⟩ :=
  (rfl)

/-- Convolution of two single terms. -/
@[simp]
theorem smul_single_single (g h : G) (s : S) (x : M) :
    (MonoidAlgebra.single g s) • (single h x) = single (g * h) (s • x) := by
  apply MonoidSemimodule.ext
  rw [smul_def]
  simp only [MonoidAlgebra.coeff_single, toFinsupp_single]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Compatibility of convolution by a constant term with pointwise scalar multiplication. -/
@[simp]
theorem single_one_smul (s : S) (m : MonoidSemimodule M G) :
    (MonoidAlgebra.single (1 : G) s) • m = s • m := by
  refine induction_linear (motive := fun m ↦ (MonoidAlgebra.single (1 : G) s) • m = s • m)
    m ?_ ?_ ?_
  · rw [smul_zero, smul_zero]
  · intro m₁ m₂ hm₁ hm₂
    rw [smul_add, hm₁, hm₂]
    ext g
    simp [smul_add]
  · intro h x
    rw [smul_single_single, one_mul, scalarSMul_single]

/-- Coefficient formula for the convolution action of `MonoidAlgebra S G` on
`MonoidSemimodule M G`. -/
theorem coeff_smul [DecidableEq G] (f : MonoidAlgebra S G) (m : MonoidSemimodule M G) (k : G) :
    (f • m).coeff k =
      ∑ g ∈ f.coeff.support, ∑ h ∈ m.toFinsupp.support,
        if g * h = k then f.coeff g • m.coeff h else 0 := by
  rw [smul_def, coeff_def]
  simp [Finsupp.sum, Finsupp.single_apply, coeff_def]

/-- Coefficients of `f • single 1 b`. -/
@[simp]
theorem coeff_smul_single_one (f : MonoidAlgebra S G) (b : M) (g : G) :
    (f • single (1 : G) b).coeff g = f.coeff g • b := by
  classical
  rw [coeff_smul]
  by_cases hb : b = 0
  · subst hb; simp
  · have hsupp : (single (1 : G) b).toFinsupp.support = {1} := by
      simp [Finsupp.support_single, hb]
    rw [hsupp]
    simp only [Finset.sum_singleton, mul_one, coeff_single_same]
    by_cases hg : g ∈ f.coeff.support
    · rw [Finset.sum_eq_single g (fun u _ hug ↦ by simp [hug]) (fun h ↦ absurd hg h)]
      simp
    · rw [Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ g from fun h ↦ hg (h ▸ hu)]]
      simp [Finsupp.notMem_support_iff.mp hg]

/-- `f • single 1 b = 0` if and only if every coefficient of `f` annihilates `b`. -/
@[simp]
theorem smul_single_one_eq_zero_iff (f : MonoidAlgebra S G) (b : M) :
    f • single (1 : G) b = 0 ↔ ∀ g : G, f.coeff g • b = 0 := by
  constructor
  · intro h g
    simpa [coeff_smul_single_one] using congrArg (fun m ↦ m.coeff g) h
  · intro h
    apply ext_coeff
    intro g
    simp [h g]

end Module

section CommModule

variable {S M G : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M] [CommMonoid G]

/-- Pointwise scalar multiplication by `s : S` commutes with the convolution action of
`f : MonoidAlgebra S G` on `MonoidSemimodule M G`. -/
theorem scalarSMul_smul (s : S) (f : MonoidAlgebra S G) (m : MonoidSemimodule M G) :
    s • (f • m) = f • (s • m) := by
  rw [← single_one_smul s (f • m), ← single_one_smul s m, ← mul_smul, ← mul_smul, mul_comm]

end CommModule

end MonoidSemimodule

/-! ### Content ideals and extended ideals -/

section ContentAndExtension

variable {S M G : Type*} [CommSemiring S]

/-- The content ideal `c(f)` of `f : MonoidAlgebra S G`, generated by all coefficients of `f`. -/
def content (f : MonoidAlgebra S G) : Ideal S :=
  Ideal.span (Set.range f.coeff)

/-- Unfolding lemma for `content`. -/
theorem content_def (f : MonoidAlgebra S G) : content f = Ideal.span (Set.range f.coeff) :=
  (rfl)

/-- Every coefficient of `f` belongs to its content ideal `content f`. -/
theorem coeff_mem_content (f : MonoidAlgebra S G) (g : G) : f.coeff g ∈ content f :=
  Ideal.subset_span ⟨g, rfl⟩

/-- `content f ≤ P` if and only if every coefficient of `f` lies in `P`. -/
@[simp]
theorem content_le_iff {f : MonoidAlgebra S G} {P : Ideal S} :
    content f ≤ P ↔ ∀ g : G, f.coeff g ∈ P := by
  rw [content_def, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- The content ideal of any element of `MonoidAlgebra S G` is finitely generated. -/
theorem content_fg (f : MonoidAlgebra S G) : (content f).FG := by
  classical
  refine ⟨f.coeff.support.image f.coeff, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro s hs
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨g, _, rfl⟩
    exact coeff_mem_content f g
  · rw [content_le_iff]
    intro g
    by_cases hg : g ∈ f.coeff.support
    · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
    · rw [Finsupp.notMem_support_iff.mp hg]
      exact Submodule.zero_mem _

/-- The content ideal of `0` is `⊥`. -/
@[simp]
theorem content_zero : content (0 : MonoidAlgebra S G) = ⊥ :=
  le_bot_iff.mp (content_le_iff.mpr fun _ ↦ Submodule.zero_mem _)

/-- An element `b : M` is annihilated by `content f` if and only if it is annihilated by every
coefficient of `f`. -/
theorem content_smul_eq_zero_iff [AddCommMonoid M] [Module S M]
    {f : MonoidAlgebra S G} {b : M} :
    (∀ s ∈ content f, s • b = 0) ↔ ∀ g : G, f.coeff g • b = 0 := by
  have hle : (∀ s ∈ content f, s • b = 0) ↔
      content f ≤ Submodule.colon (⊥ : Submodule S M) {b} := by
    simp [IsConcreteLE.le_iff, Submodule.mem_colon_singleton]
  rw [hle, content_le_iff]
  simp [Submodule.mem_colon_singleton]

/-- The extended ideal `P[G]` of an ideal `P` of `S` in `MonoidAlgebra S G`, consisting of elements
whose coefficients all lie in `P`. -/
def idealExtension (P : Ideal S) (G : Type*) [CommMonoid G] : Ideal (MonoidAlgebra S G) where
  carrier := {f : MonoidAlgebra S G | ∀ g : G, f.coeff g ∈ P}
  zero_mem' _ := P.zero_mem
  add_mem' ha hb g := P.add_mem (ha g) (hb g)
  smul_mem' c f hf k := by
    classical
    change (c * f).coeff k ∈ P
    rw [MonoidAlgebra.coeff_mul]
    refine Submodule.sum_mem P fun g _ ↦ Submodule.sum_mem P fun h _ ↦ ?_
    dsimp only
    split_ifs
    · exact P.mul_mem_left (c.coeff g) (hf h)
    · exact P.zero_mem

/-- Membership characterization for `idealExtension`. -/
@[simp, grind =]
theorem mem_idealExtension_iff {P : Ideal S} [CommMonoid G] {f : MonoidAlgebra S G} :
    f ∈ idealExtension P G ↔ ∀ g : G, f.coeff g ∈ P :=
  Iff.rfl

/-- An element `f` lies in `P[G]` if and only if its content ideal is contained in `P`. -/
theorem mem_idealExtension_iff_content_le {P : Ideal S} [CommMonoid G] {f : MonoidAlgebra S G} :
    f ∈ idealExtension P G ↔ content f ≤ P := by
  simp

end ContentAndExtension

/-! ### Levi's orderability lemma -/

section LeviOrderability

/-- Equivalence relation on `G × G` presenting the Grothendieck group of a cancellative commutative
monoid `G`. -/
private def grothSetoid (G : Type*) [CancelCommMonoid G] : Setoid (G × G) where
  r p q := p.1 * q.2 = q.1 * p.2
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {p q r} hpq hqr ↦ mul_right_cancel (b := q.2) <| by
        calc p.1 * r.2 * q.2 = p.1 * q.2 * r.2 := mul_right_comm ..
          _ = q.1 * p.2 * r.2 := by rw [hpq]
          _ = q.1 * r.2 * p.2 := mul_right_comm ..
          _ = r.1 * q.2 * p.2 := by rw [hqr]
          _ = r.1 * p.2 * q.2 := mul_right_comm .. }

/-- The Grothendieck additive group of a cancellative commutative monoid `G`. -/
private def Groth (G : Type*) [CancelCommMonoid G] : Type _ :=
  Quotient (grothSetoid G)

private def grothMk {G : Type*} [CancelCommMonoid G] (a b : G) : Groth G :=
  Quotient.mk (grothSetoid G) (a, b)

private theorem grothMk_eq {G : Type*} [CancelCommMonoid G] {a b c d : G} :
    grothMk a b = grothMk c d ↔ a * d = c * b :=
  Quotient.eq

private def grothAdd {G : Type*} [CancelCommMonoid G] : Groth G → Groth G → Groth G :=
  Quotient.lift₂ (fun p q ↦ grothMk (p.1 * q.1) (p.2 * q.2)) fun p₁ q₁ p₂ q₂ hp hq ↦
    Quotient.sound <| by
      change (p₁.1 * q₁.1) * (p₂.2 * q₂.2) = (p₂.1 * q₂.1) * (p₁.2 * q₁.2)
      rw [mul_mul_mul_comm, hp, hq, mul_mul_mul_comm]

private def grothNeg {G : Type*} [CancelCommMonoid G] : Groth G → Groth G :=
  Quotient.lift (fun p ↦ grothMk p.2 p.1) fun p q hp ↦ Quotient.sound <| by
    change p.2 * q.1 = q.2 * p.1
    rw [mul_comm p.2 q.1, mul_comm q.2 p.1, hp]

private local instance instAddCommGroupGroth {G : Type*} [CancelCommMonoid G] :
    AddCommGroup (Groth G) :=
  let _ : Zero (Groth G) := ⟨grothMk 1 1⟩
  let _ : Add (Groth G) := ⟨grothAdd⟩
  let _ : Neg (Groth G) := ⟨grothNeg⟩
  { add_assoc := fun x y z ↦ Quotient.inductionOn₃ x y z fun p q r ↦ Quotient.sound <| by
      change (p.1 * q.1 * r.1) * (p.2 * (q.2 * r.2)) = (p.1 * (q.1 * r.1)) * (p.2 * q.2 * r.2)
      simp [mul_assoc]
    zero_add := fun x ↦ Quotient.inductionOn x fun p ↦ Quotient.sound <| by
      change (1 * p.1) * p.2 = p.1 * (1 * p.2); simp
    add_zero := fun x ↦ Quotient.inductionOn x fun p ↦ Quotient.sound <| by
      change (p.1 * 1) * p.2 = p.1 * (p.2 * 1); simp
    add_comm := fun x y ↦ Quotient.inductionOn₂ x y fun p q ↦ Quotient.sound <| by
      change (p.1 * q.1) * (q.2 * p.2) = (q.1 * p.1) * (p.2 * q.2)
      rw [mul_comm p.1 q.1, mul_comm q.2 p.2]
    neg_add_cancel := fun x ↦ Quotient.inductionOn x fun p ↦ Quotient.sound <| by
      change (p.2 * p.1) * 1 = 1 * (p.1 * p.2); simp [mul_comm]
    nsmul := nsmulRec
    zsmul := zsmulRec }

private theorem groth_nsmul_mk {G : Type*} [CancelCommMonoid G] (n : ℕ) (a b : G) :
    n • grothMk a b = grothMk (a ^ n) (b ^ n) := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, pow_zero]; rfl
  | succ n ih => rw [succ_nsmul, ih, pow_succ, pow_succ]; rfl

private theorem groth_nsmul_eq_zero {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G]
    {n : ℕ} {x : Groth G} (hn : n ≠ 0) (hx : n • x = 0) : x = 0 := by
  refine Quotient.inductionOn x (fun p hp ↦ ?_) hx
  change n • grothMk p.1 p.2 = grothMk 1 1 at hp
  rw [groth_nsmul_mk, grothMk_eq, mul_one, one_mul] at hp
  change grothMk p.1 p.2 = grothMk 1 1
  rw [grothMk_eq, mul_one, one_mul]
  exact (Commute.all p.1 p.2).eq_of_pow_eq_pow hn hp

private def grothOf {G : Type*} [CancelCommMonoid G] (g : G) : Groth G :=
  grothMk g 1

private theorem grothOf_mul {G : Type*} [CancelCommMonoid G] (a b : G) :
    grothOf (a * b) = grothOf a + grothOf b := by
  change grothMk (a * b) 1 = grothMk (a * b) (1 * 1); rw [one_mul]

private theorem grothOf_injective {G : Type*} [CancelCommMonoid G] :
    Function.Injective (grothOf (G := G)) := fun _ _ h ↦ by
  simpa using grothMk_eq.mp h

/-- Equivalence relation on `K × {d : ℕ // 0 < d}` constructing the rational vector space
`ℚ ⊗_ℤ K` for a torsion-free abelian group `K`. -/
private def ratSetoid (K : Type*) [AddCommGroup K]
    (htf : ∀ ⦃n : ℕ⦄ ⦃x : K⦄, n ≠ 0 → n • x = 0 → x = 0) : Setoid (K × {d : ℕ // 0 < d}) where
  r p q := q.2.1 • p.1 = p.2.1 • q.1
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {p q r} hpq hqr ↦ by
        have hdiff : q.2.1 • (r.2.1 • p.1 - p.2.1 • r.1) = 0 := by
          rw [smul_sub, sub_eq_zero]
          calc q.2.1 • (r.2.1 • p.1) = r.2.1 • (q.2.1 • p.1) := by
                rw [← mul_smul, Nat.mul_comm, mul_smul]
            _ = r.2.1 • (p.2.1 • q.1) := by rw [hpq]
            _ = p.2.1 • (r.2.1 • q.1) := by rw [← mul_smul, Nat.mul_comm, mul_smul]
            _ = p.2.1 • (q.2.1 • r.1) := by rw [hqr]
            _ = q.2.1 • (p.2.1 • r.1) := by rw [← mul_smul, Nat.mul_comm, mul_smul]
        exact sub_eq_zero.mp (htf q.2.2.ne' hdiff) }

/-- The rational vector space associated to the Grothendieck group `Groth G`. -/
private def RatSpace (G : Type*) [CancelCommMonoid G] [IsMulTorsionFree G] : Type _ :=
  Quotient (ratSetoid (Groth G) (fun _ _ hn hx ↦ groth_nsmul_eq_zero hn hx))

private def ratMk {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G]
    (x : Groth G) (d : {d : ℕ // 0 < d}) : RatSpace G :=
  Quotient.mk (ratSetoid (Groth G) (fun _ _ hn hx ↦ groth_nsmul_eq_zero hn hx)) (x, d)

private theorem ratMk_eq {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G]
    {x y : Groth G} {m n : {d : ℕ // 0 < d}} :
    ratMk x m = ratMk y n ↔ n.1 • x = m.1 • y :=
  Quotient.eq

private def pnatMul (m n : {d : ℕ // 0 < d}) : {d : ℕ // 0 < d} :=
  ⟨m.1 * n.1, Nat.mul_pos m.2 n.2⟩

private def ratAdd {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G] :
    RatSpace G → RatSpace G → RatSpace G :=
  Quotient.lift₂ (fun p q ↦ ratMk (q.2.1 • p.1 + p.2.1 • q.1) (pnatMul p.2 q.2))
    fun p₁ q₁ p₂ q₂ hp hq ↦ Quotient.sound <| by
      change (p₂.2.1 * q₂.2.1) • (q₁.2.1 • p₁.1 + p₁.2.1 • q₁.1) =
        (p₁.2.1 * q₁.2.1) • (q₂.2.1 • p₂.1 + p₂.2.1 • q₂.1)
      rw [smul_add, smul_add]
      congr 1
      · calc (p₂.2.1 * q₂.2.1) • (q₁.2.1 • p₁.1) = (q₁.2.1 * q₂.2.1) • (p₂.2.1 • p₁.1) := by
              rw [← mul_smul, ← mul_smul]; congr 1; ring
          _ = (q₁.2.1 * q₂.2.1) • (p₁.2.1 • p₂.1) := by rw [hp]
          _ = (p₁.2.1 * q₁.2.1) • (q₂.2.1 • p₂.1) := by
              rw [← mul_smul, ← mul_smul]; congr 1; ring
      · calc (p₂.2.1 * q₂.2.1) • (p₁.2.1 • q₁.1) = (p₁.2.1 * p₂.2.1) • (q₂.2.1 • q₁.1) := by
              rw [← mul_smul, ← mul_smul]; congr 1; ring
          _ = (p₁.2.1 * p₂.2.1) • (q₁.2.1 • q₂.1) := by rw [hq]
          _ = (p₁.2.1 * q₁.2.1) • (p₂.2.1 • q₂.1) := by
              rw [← mul_smul, ← mul_smul]; congr 1; ring

private def ratNeg {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G] :
    RatSpace G → RatSpace G :=
  Quotient.lift (fun p ↦ ratMk (-p.1) p.2) fun p q hp ↦ Quotient.sound <| by
    change q.2.1 • (-p.1) = p.2.1 • (-q.1); rw [smul_neg, smul_neg, hp]

private local instance instAddCommGroupRatSpace {G : Type*} [CancelCommMonoid G]
    [IsMulTorsionFree G] : AddCommGroup (RatSpace G) :=
  let _ : Zero (RatSpace G) := ⟨ratMk 0 ⟨1, Nat.one_pos⟩⟩
  let _ : Add (RatSpace G) := ⟨ratAdd⟩
  let _ : Neg (RatSpace G) := ⟨ratNeg⟩
  { add_assoc := fun x y z ↦ Quotient.inductionOn₃ x y z fun p q r ↦ Quotient.sound <| by
      change (p.2.1 * (q.2.1 * r.2.1)) •
          (r.2.1 • (q.2.1 • p.1 + p.2.1 • q.1) + (p.2.1 * q.2.1) • r.1) =
        (p.2.1 * q.2.1 * r.2.1) •
          ((q.2.1 * r.2.1) • p.1 + p.2.1 • (r.2.1 • q.1 + q.2.1 • r.1))
      simp only [smul_add, ← mul_smul, add_assoc]
      congr 1; · congr 1; ring
      · congr 1 <;> (congr 1; ring)
    zero_add := fun x ↦ Quotient.inductionOn x fun p ↦ Quotient.sound <| by
      change p.2.1 • (p.2.1 • (0 : Groth G) + 1 • p.1) = (1 * p.2.1) • p.1; simp
    add_zero := fun x ↦ Quotient.inductionOn x fun p ↦ Quotient.sound <| by
      change p.2.1 • (1 • p.1 + p.2.1 • (0 : Groth G)) = (p.2.1 * 1) • p.1; simp
    add_comm := fun x y ↦ Quotient.inductionOn₂ x y fun p q ↦ Quotient.sound <| by
      change (q.2.1 * p.2.1) • (q.2.1 • p.1 + p.2.1 • q.1) =
        (p.2.1 * q.2.1) • (p.2.1 • q.1 + q.2.1 • p.1)
      rw [Nat.mul_comm q.2.1 p.2.1, add_comm (q.2.1 • p.1)]
    neg_add_cancel := fun x ↦ Quotient.inductionOn x fun p ↦ Quotient.sound <| by
      change 1 • (p.2.1 • (-p.1) + p.2.1 • p.1) = (p.2.1 * p.2.1) • (0 : Groth G)
      simp [smul_neg]
    nsmul := nsmulRec
    zsmul := zsmulRec }

private def ratSMul {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G]
    (q : ℚ) : RatSpace G → RatSpace G :=
  Quotient.lift (fun p ↦ ratMk (q.num • p.1) (pnatMul ⟨q.den, q.den_pos⟩ p.2))
    fun p₁ p₂ hp ↦ Quotient.sound <| by
      change (q.den * p₂.2.1) • (q.num • p₁.1) = (q.den * p₁.2.1) • (q.num • p₂.1)
      have h1 : ∀ (k : ℕ) (z : ℤ) (x : Groth G), k • (z • x) = z • (k • x) := fun k z x ↦ by
        rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm]
      rw [h1, h1, mul_smul, mul_smul, hp]

private theorem ratSMul_eq_of_cross {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G]
    {q : ℚ} {z : ℤ} {d : ℕ} (hd : 0 < d) (hcross : q.num * (d : ℤ) = z * (q.den : ℤ))
    (x : Groth G) (m : {k : ℕ // 0 < k}) :
    ratSMul q (ratMk x m) = ratMk (z • x) (pnatMul ⟨d, hd⟩ m) := Quotient.sound <| by
  change (d * m.1) • (q.num • x) = (q.den * m.1) • (z • x)
  rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul]
  congr 1; push_cast
  calc (d : ℤ) * (m.1 : ℤ) * q.num = (q.num * (d : ℤ)) * (m.1 : ℤ) := by ring
    _ = (z * (q.den : ℤ)) * (m.1 : ℤ) := by rw [hcross]
    _ = (q.den : ℤ) * (m.1 : ℤ) * z := by ring

private theorem rat_mul_cross (q₁ q₂ : ℚ) :
    (q₁ * q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ) =
      (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := by
  have h : ((q₁ * q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
      ((q₁.num : ℚ) * (q₂.num : ℚ)) * ((q₁ * q₂).den : ℚ) := by
    rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num q₁, ← Rat.mul_den_eq_num q₂]; ring
  exact_mod_cast h

private theorem rat_add_cross (q₁ q₂ : ℚ) :
    (q₁ + q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ) =
      (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) * ((q₁ + q₂).den : ℤ) := by
  have h : ((q₁ + q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
      ((q₁.num : ℚ) * (q₂.den : ℚ) + (q₂.num : ℚ) * (q₁.den : ℚ)) * ((q₁ + q₂).den : ℚ) := by
    rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num q₁, ← Rat.mul_den_eq_num q₂]; ring
  exact_mod_cast h

private local instance instModuleRatRatSpace {G : Type*} [CancelCommMonoid G]
    [IsMulTorsionFree G] : Module ℚ (RatSpace G) where
  smul := ratSMul
  one_smul x := Quotient.inductionOn x fun p ↦ Quotient.sound <| by
    change p.2.1 • ((1 : ℚ).num • p.1) = ((1 : ℚ).den * p.2.1) • p.1; simp
  mul_smul q₁ q₂ x := Quotient.inductionOn x fun p ↦ by
    change ratSMul (q₁ * q₂) (ratMk p.1 p.2) = ratSMul q₁ (ratSMul q₂ (ratMk p.1 p.2))
    rw [ratSMul_eq_of_cross (Nat.mul_pos q₁.den_pos q₂.den_pos) (rat_mul_cross q₁ q₂)]
    apply Quotient.sound
    change (q₁.den * (q₂.den * p.2.1)) • ((q₁.num * q₂.num) • p.1) =
      (q₁.den * q₂.den * p.2.1) • (q₁.num • (q₂.num • p.1))
    rw [mul_assoc, mul_zsmul]
  smul_zero q := Quotient.sound <| by
    change 1 • (q.num • (0 : Groth G)) = (q.den * 1) • (0 : Groth G); simp
  smul_add q x y := Quotient.inductionOn₂ x y fun p r ↦ Quotient.sound <| by
    change ((q.den * p.2.1) * (q.den * r.2.1)) • (q.num • (r.2.1 • p.1 + p.2.1 • r.1)) =
      (q.den * (p.2.1 * r.2.1)) •
        ((q.den * r.2.1) • (q.num • p.1) + (q.den * p.2.1) • (q.num • r.1))
    simp only [smul_add, ← natCast_zsmul, ← mul_zsmul]
    congr 1 <;> (congr 1; push_cast; ring)
  add_smul q₁ q₂ x := Quotient.inductionOn x fun p ↦ by
    change ratSMul (q₁ + q₂) (ratMk p.1 p.2) =
      ratAdd (ratSMul q₁ (ratMk p.1 p.2)) (ratSMul q₂ (ratMk p.1 p.2))
    rw [ratSMul_eq_of_cross (Nat.mul_pos q₁.den_pos q₂.den_pos) (rat_add_cross q₁ q₂)]
    apply Quotient.sound
    change ((q₁.den * p.2.1) * (q₂.den * p.2.1)) •
        ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) • p.1) =
      (q₁.den * q₂.den * p.2.1) •
        ((q₂.den * p.2.1) • (q₁.num • p.1) + (q₁.den * p.2.1) • (q₂.num • p.1))
    simp only [smul_add, add_zsmul, ← natCast_zsmul, ← mul_zsmul]
    congr 1 <;> (congr 1; push_cast; ring)
  zero_smul x := Quotient.inductionOn x fun p ↦ Quotient.sound <| by
    change 1 • ((0 : ℚ).num • p.1) = ((0 : ℚ).den * p.2.1) • (0 : Groth G); simp

private def ratOf {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G]
    (x : Groth G) : RatSpace G :=
  ratMk x ⟨1, Nat.one_pos⟩

private theorem ratOf_add {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G]
    (x y : Groth G) : ratOf (x + y) = ratOf x + ratOf y := Quotient.sound <| by
  change (1 * 1) • (x + y) = 1 • (1 • x + 1 • y); simp

private theorem ratOf_injective {G : Type*} [CancelCommMonoid G] [IsMulTorsionFree G] :
    Function.Injective (ratOf (G := G)) := fun _ _ h ↦ by
  simpa using ratMk_eq.mp h

/-- Levi's orderability lemma: every cancellative torsion-free commutative monoid admits a
strictly compatible linear order. -/
theorem exists_strict_linearOrder_mul (G : Type*) [CancelCommMonoid G] [IsMulTorsionFree G] :
    ∃ _ : LinearOrder G, ∀ a b c : G, a < b → a * c < b * c := by
  let b := Module.Basis.ofVectorSpace ℚ (RatSpace G)
  let ι := Module.Basis.ofVectorSpaceIndex ℚ (RatSpace G)
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let φ : G → Lex (ι →₀ ℚ) := fun g ↦ toLex (b.repr (ratOf (grothOf g)))
  have hφ_inj : Function.Injective φ :=
    toLex.injective.comp (b.repr.injective.comp (ratOf_injective.comp grothOf_injective))
  have hφ_mul : ∀ a c : G, φ (a * c) = φ a + φ c := by
    intro a c
    apply ofLex.injective
    simp only [φ, ofLex_toLex, ofLex_add, grothOf_mul, ratOf_add, map_add]
  refine ⟨LinearOrder.lift' φ hφ_inj, ?_⟩
  intro a b c hab
  change φ (a * c) < φ (b * c)
  rw [hφ_mul, hφ_mul]
  exact add_lt_add_left (show φ a < φ b from hab) (φ c)

end LeviOrderability

/-! ### McCoy's theorem for monoid semimodules -/

section McCoy

variable {S M G : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]

/-- If a nonzero element `b : M` is annihilated by every coefficient of `f : MonoidAlgebra S G`,
then `f` is a zero-divisor on `MonoidSemimodule M G`. -/
theorem mem_zeroDivisors_of_forall_coeff_smul_eq_zero [CommMonoid G] {f : MonoidAlgebra S G}
    {b : M} (hb : b ≠ 0) (hfb : ∀ g : G, f.coeff g • b = 0) :
    f ∈ zeroDivisors (MonoidAlgebra S G) (MonoidSemimodule M G) := by
  refine mem_zeroDivisors_iff.mpr
    ⟨MonoidSemimodule.single 1 b, MonoidSemimodule.single_ne_zero_iff.mpr hb, ?_⟩
  exact (MonoidSemimodule.smul_single_one_eq_zero_iff f b).mpr hfb

/-- McCoy's theorem for monoid semimodules (Theorem 2.1 in Nasehpour 2021): if `G` is a
cancellative torsion-free commutative monoid and `f : MonoidAlgebra S G` is a zero-divisor on
`MonoidSemimodule M G`, then there exists a nonzero element `b : M` annihilated by every
coefficient of `f`. -/
theorem mccoy_monoidSemimodule [CancelCommMonoid G] [IsMulTorsionFree G]
    {f : MonoidAlgebra S G}
    (hf : f ∈ zeroDivisors (MonoidAlgebra S G) (MonoidSemimodule M G)) :
    ∃ b : M, b ≠ 0 ∧ ∀ g : G, f.coeff g • b = 0 := by
  classical
  obtain ⟨m₀, hm₀_ne, hm₀_ann⟩ := mem_zeroDivisors_iff.mp hf
  obtain ⟨instLO, hmul_lt⟩ := exists_strict_linearOrder_mul G
  let _ := instLO
  have hmul_le_left : ∀ a b c : G, a ≤ b → c * a ≤ c * b := by
    intro a b c hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · rw [mul_comm c a, mul_comm c b]
      exact (hmul_lt a b c hlt).le
  let P : ℕ → Prop := fun n ↦
    ∃ g : MonoidSemimodule M G, g ≠ 0 ∧ f • g = 0 ∧ g.toFinsupp.support.card = n
  have hP : ∃ n, P n := ⟨m₀.toFinsupp.support.card, m₀, hm₀_ne, hm₀_ann, rfl⟩
  obtain ⟨g, hg_ne, hfg, hg_card⟩ := Nat.find_spec hP
  have hmin : ∀ m : MonoidSemimodule M G, m ≠ 0 → f • m = 0 →
      g.toFinsupp.support.card ≤ m.toFinsupp.support.card := by
    intro m hm_ne hfm
    rw [hg_card]
    exact Nat.find_min' hP ⟨m, hm_ne, hfm, rfl⟩
  have hgsupp : g.toFinsupp.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h ↦ hg_ne (MonoidSemimodule.toFinsupp_eq_zero.mp h)
  let d : G := g.toFinsupp.support.max' hgsupp
  have hd_mem : d ∈ g.toFinsupp.support := Finset.max'_mem _ hgsupp
  have hd_ne : g.coeff d ≠ 0 := Finsupp.mem_support_iff.mp hd_mem
  have hd_max : ∀ v ∈ g.toFinsupp.support, v ≤ d := fun v hv ↦ Finset.le_max' _ v hv
  have hkill_aux : ∀ n : ℕ, ∀ r ∈ f.coeff.support,
      (f.coeff.support.filter fun u ↦ r < u).card = n → (f.coeff r) • g = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro r hr hcard
      have hgt : ∀ u ∈ f.coeff.support, r < u → (f.coeff u) • g = 0 := by
        intro u hu hru
        have hssub : (f.coeff.support.filter fun w ↦ u < w) ⊂
            (f.coeff.support.filter fun w ↦ r < w) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u, Finset.mem_filter.mpr ⟨hu, hru⟩, by simp⟩
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hw_mem, huw⟩
            exact Finset.mem_filter.mpr ⟨hw_mem, lt_trans hru huw⟩
        have hlt_card : (f.coeff.support.filter fun w ↦ u < w).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hssub
        exact ih _ hlt_card u hu rfl
      have hcoeff_zero : (f • g).coeff (r * d) = 0 := by
        rw [hfg]
        rfl
      rw [MonoidSemimodule.coeff_smul] at hcoeff_zero
      have houter : (∑ u ∈ f.coeff.support, ∑ v ∈ g.toFinsupp.support,
          if u * v = r * d then f.coeff u • g.coeff v else 0) =
          ∑ v ∈ g.toFinsupp.support,
            if r * v = r * d then f.coeff r • g.coeff v else 0 := by
        refine Finset.sum_eq_single r ?_ (fun h ↦ absurd hr h)
        intro u hu hur
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rcases lt_or_gt_of_ne hur with hlt | hgt'
        · have huv_lt : u * v < r * d :=
            lt_of_le_of_lt (hmul_le_left v d u (hd_max v hv)) (hmul_lt u r d hlt)
          simp [huv_lt.ne]
        · have hkill_u : (f.coeff u) • g = 0 := hgt u hu hgt'
          have hterm : f.coeff u • g.coeff v = 0 := by
            simpa [MonoidSemimodule.coeff_scalarSMul] using
              congrArg (fun m ↦ m.coeff v) hkill_u
          simp [hterm]
      have hinner : (∑ v ∈ g.toFinsupp.support,
          if r * v = r * d then f.coeff r • g.coeff v else 0) =
          f.coeff r • g.coeff d := by
        rw [Finset.sum_eq_single d]
        · simp
        · intro v _ hvd
          have hne : r * v ≠ r * d := fun h ↦ hvd (mul_left_cancel h)
          simp [hne]
        · intro h
          exact absurd hd_mem h
      have hfd : f.coeff r • g.coeff d = 0 := by
        rw [← hinner, ← houter]
        exact hcoeff_zero
      let g' : MonoidSemimodule M G := (f.coeff r) • g
      have hfg' : f • g' = 0 := by
        change f • ((f.coeff r) • g) = 0
        rw [← MonoidSemimodule.scalarSMul_smul, hfg, smul_zero]
      have hssub_g : g'.toFinsupp.support ⊂ g.toFinsupp.support := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨d, hd_mem, ?_⟩
          rw [Finsupp.notMem_support_iff]
          exact hfd
        · intro v hv
          rw [Finsupp.mem_support_iff] at hv ⊢
          intro hgv
          apply hv
          change f.coeff r • g.coeff v = 0
          rw [MonoidSemimodule.coeff_def, hgv, smul_zero]
      by_contra hg'_ne
      have hlt_g := Finset.card_lt_card hssub_g
      exact not_lt_of_ge (hmin g' hg'_ne hfg') hlt_g
  refine ⟨g.coeff d, hd_ne, fun r ↦ ?_⟩
  by_cases hr : r ∈ f.coeff.support
  · have hkill_r : (f.coeff r) • g = 0 := hkill_aux _ r hr rfl
    simpa [MonoidSemimodule.coeff_scalarSMul] using congrArg (fun m ↦ m.coeff d) hkill_r
  · rw [Finsupp.notMem_support_iff.mp hr, zero_smul]

/-- Content-ideal formulation of McCoy's theorem for monoid semimodules: every zero-divisor `f` on
`MonoidSemimodule M G` has its content ideal `content f` annihilated by some nonzero `b : M`. -/
theorem mccoy_monoidSemimodule_content [CancelCommMonoid G] [IsMulTorsionFree G]
    {f : MonoidAlgebra S G}
    (hf : f ∈ zeroDivisors (MonoidAlgebra S G) (MonoidSemimodule M G)) :
    ∃ b : M, b ≠ 0 ∧ ∀ s ∈ content f, s • b = 0 := by
  obtain ⟨b, hb, hfb⟩ := mccoy_monoidSemimodule hf
  exact ⟨b, hb, content_smul_eq_zero_iff.mpr hfb⟩

/-- Full characterization of zero-divisors on `MonoidSemimodule M G` over a cancellative
torsion-free commutative monoid `G` in terms of coefficients. -/
theorem mem_zeroDivisors_monoidSemimodule_iff [CancelCommMonoid G] [IsMulTorsionFree G]
    {f : MonoidAlgebra S G} :
    f ∈ zeroDivisors (MonoidAlgebra S G) (MonoidSemimodule M G) ↔
      ∃ b : M, b ≠ 0 ∧ ∀ g : G, f.coeff g • b = 0 :=
  ⟨mccoy_monoidSemimodule, fun ⟨_, hb, hfb⟩ ↦
    mem_zeroDivisors_of_forall_coeff_smul_eq_zero hb hfb⟩

/-- Full characterization of zero-divisors on `MonoidSemimodule M G` over a cancellative
torsion-free commutative monoid `G` in terms of the content ideal `content f`. -/
theorem mem_zeroDivisors_monoidSemimodule_iff_content [CancelCommMonoid G] [IsMulTorsionFree G]
    {f : MonoidAlgebra S G} :
    f ∈ zeroDivisors (MonoidAlgebra S G) (MonoidSemimodule M G) ↔
      ∃ b : M, b ≠ 0 ∧ ∀ s ∈ content f, s • b = 0 := by
  rw [mem_zeroDivisors_monoidSemimodule_iff]
  constructor <;> rintro ⟨b, hb, h⟩
  · exact ⟨b, hb, content_smul_eq_zero_iff.mpr h⟩
  · exact ⟨b, hb, content_smul_eq_zero_iff.mp h⟩

end McCoy

end Papers.arxiv_2411_10725
