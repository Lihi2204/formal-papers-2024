module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Equidecomposable magmas",
   arXiv:2407.17698, https://arxiv.org/abs/2407.17698, DOI:
   https://doi.org/10.1007/s00012-020-00685-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2407_17698.EquidecDefs

/-!
# Examples, Polynomial Equations, and Semiringoid Structures on Equidecomposable Magmas

Formalization under standard Lean axioms of the algebraic results of Section 3
(*Equidecomposable magmas*: Examples 3.2, 3.3, 3.6, and 3.8, together with Proposition 3.5) of
Carles Cardó, *Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`
(`equi.tex`).

## Main declarations

- **Finite equidecomposable magmas and degeneracy of equational laws**:
  `IsMedialAddMagma`, `isMedialAddMagma_def`, `instIsMedialAddMagmaOfSubsingleton`,
  `PUnit.instIsMedialAddMagma`, `instIsMedialAddMagmaOfAddCommSemigroup`,
  `Prod.instIsMedialAddMagma`, `AddSubsemigroup.instIsMedialAddMagma`, `AddEquiv.isMedialAddMagma`,
  `AddEquiv.isMedialAddMagma_iff`, `AddEquiv.punitOfSubsingleton`,
  `IsEquidecAddMagma.subsingleton_of_finite`, `IsEquidecAddMagma.nonempty_addEquiv_punit`,
  `IsEquidecAddMagma.subsingleton_of_addCommMagma`,
  `IsEquidecAddMagma.subsingleton_of_addSemigroup`,
  `IsEquidecAddMagma.subsingleton_of_exists_left_id`,
  `IsEquidecAddMagma.subsingleton_of_exists_right_id`,
  `IsEquidecAddMagma.subsingleton_of_addZeroClass`,
  `IsEquidecAddMagma.subsingleton_of_isMedial`, `CyclicFreeAddMagma.not_isMedialAddMagma`.
- **Non-equidecomposability of `ℕ+` and failure of homomorphic image closure**:
  `PNat.not_isEquidecAddMagma`, `FreeAddMagma.not_isEquidecAddMagma_srange_pnatLength`,
  `IsEquidecAddMagma.not_forall_surjective_addHom`.
- **Uniqueness of solutions to polynomial equations over equidecomposable magmas**:
  `FreeAddMagma.eval_eq_on_varSet_of_eval_eq`, `FreeAddMagma.eval_eq_iff_eq_on_varSet`,
  `FreeAddMagma.IsFullVarTerm.eval_injective`, `FreeAddMagma.eval_injective_iff_isFullVarTerm`,
  `FreeAddMagma.IsFullVarTerm.subsingleton_solutions`,
  `FreeAddMagma.IsFullVarTerm.subsingleton_fin_solutions`.
- **Polynomial-derived equidecomposable magmas**:
  `AddMagma.PolyDerived`, `AddMagma.PolyDerived.equiv`, `AddMagma.PolyDerived.add_def`,
  `AddMagma.PolyDerived.isEquidecAddMagma`, `AddMagma.PolyDerived.instIsEquidecAddMagmaOfFact`,
  `FreeAddMagma.isFullVarTerm_of_false_add_of_true`,
  `FreeAddMagma.isFullVarTerm_of_true_add_of_false`,
  `AddMagma.PolyDerived.instIsEquidecAddMagmaOfFalseAddOfTrue`,
  `AddMagma.PolyDerived.instIsEquidecAddMagmaOfTrueAddOfFalse`,
  `AddMagma.PolyDerived.addEquivOfTrueAddOfFalse`.
- **Left and right semiringoids, principal submagmas, and `CyclicFreeAddMagma` arithmetic**:
  `IsLeftAddSemiringoid`, `IsRightAddSemiringoid`, `isRightAddSemiringoid_mulOpposite_iff`,
  `isLeftAddSemiringoid_iff_mulOpposite`, `isLeftAddSemiringoid_mulOpposite_iff`,
  `isRightAddSemiringoid_iff_mulOpposite`, `AddMagma.leftPrincipalSubmagma`,
  `AddMagma.rightPrincipalSubmagma`, `AddSemiringoidHom`, `AddSemiringoidHom.mkAnti`,
  `AddSemiringoidEquiv`, `AddSemiringoidEquiv.mkAnti`, `AddSemiringoidEquiv.opAntiEquiv`,
  `AddSemiringoidEquiv.isLeftAddSemiringoid_iff_isRightAddSemiringoid_of_anti`,
  `instMonoidCyclicFreeAddMagma`, `CyclicFreeAddMagma.instIsLeftAddSemiringoid`,
  `CyclicFreeAddMagma.not_isRightAddSemiringoid`, `CyclicFreeAddMagma.pnatLength_mul`,
  `CyclicFreeAddMagma.pnatLengthSemiringoidHom`,
  `CyclicFreeAddMagma.closure_singleton_eq_leftPrincipalSubmagma`,
  `CyclicFreeAddMagma.eq_one_or_eq_one_of_mul_eq_gen_add`,
  `CyclicFreeAddMagma.irreducible_gen_add_rightComb`,
  `CyclicFreeAddMagma.not_exists_finset_mclosure_eq_top`, `CyclicFreeAddMagma.not_fg`,
  `CyclicFreeAddMagma.mul_left_cancel`, `CyclicFreeAddMagma.exists_mul_eq_of_le_pnatLength`,
  `CyclicFreeAddMagma.mulEquivFreeMonoid`, `CyclicFreeAddMagma.infinite_irreducible`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`):
- Section 3 (`\label{EquidecMagmas}`, lines 263–368):
  - Example 3.2 (`\label{ExampTrivial}`, lines 263–281):
    `IsMedialAddMagma`, `IsEquidecAddMagma.subsingleton_of_finite`,
    `IsEquidecAddMagma.nonempty_addEquiv_punit`, `IsEquidecAddMagma.subsingleton_of_addCommMagma`,
    `IsEquidecAddMagma.subsingleton_of_addSemigroup`,
    `IsEquidecAddMagma.subsingleton_of_exists_left_id`,
    `IsEquidecAddMagma.subsingleton_of_exists_right_id`,
    `IsEquidecAddMagma.subsingleton_of_addZeroClass`, `IsEquidecAddMagma.subsingleton_of_isMedial`.
  - Example 3.3 (lines 283–287):
    `PNat.not_isEquidecAddMagma`, `FreeAddMagma.not_isEquidecAddMagma_srange_pnatLength`,
    `IsEquidecAddMagma.not_forall_surjective_addHom`.
  - Proposition 3.5 (`\label{Equation}`, lines 298–311):
    `FreeAddMagma.eval_eq_on_varSet_of_eval_eq`, `FreeAddMagma.IsFullVarTerm.eval_injective`,
    `FreeAddMagma.IsFullVarTerm.subsingleton_solutions`,
    `FreeAddMagma.IsFullVarTerm.subsingleton_fin_solutions`.
  - Example 3.6 (lines 313–315):
    `AddMagma.PolyDerived`, `AddMagma.PolyDerived.isEquidecAddMagma`,
    `AddMagma.PolyDerived.instIsEquidecAddMagmaOfFalseAddOfTrue`.
  - Example 3.8 (lines 347–368):
    `IsLeftAddSemiringoid`, `IsRightAddSemiringoid`, `isLeftAddSemiringoid_iff_mulOpposite`,
    `AddMagma.leftPrincipalSubmagma`, `AddMagma.rightPrincipalSubmagma`, `AddSemiringoidHom`,
    `AddSemiringoidEquiv`, `instMonoidCyclicFreeAddMagma`,
    `CyclicFreeAddMagma.instIsLeftAddSemiringoid`, `CyclicFreeAddMagma.pnatLength_mul`,
    `CyclicFreeAddMagma.closure_singleton_eq_leftPrincipalSubmagma`,
    `CyclicFreeAddMagma.irreducible_gen_add_rightComb`, `CyclicFreeAddMagma.not_fg`,
    `CyclicFreeAddMagma.mulEquivFreeMonoid`, `CyclicFreeAddMagma.infinite_irreducible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17698

/-! ### 1. Finite Equidecomposable Magmas and Degeneracy of Equational Laws -/

/-- An additive magma `M` is medial (entropic) if `(x + y) + (z + w) = (x + z) + (y + w)` holds
for all `x, y, z, w : M`. -/
class IsMedialAddMagma (M : Type*) [Add M] : Prop where
  /-- The medial (entropic) identity `(x + y) + (z + w) = (x + z) + (y + w)`. -/
  medial : ∀ x y z w : M, (x + y) + (z + w) = (x + z) + (y + w)

section Medial

variable {M N : Type*} [Add M] [Add N]

variable (M) in
/-- Characterization of `IsMedialAddMagma M` via the four-variable medial identity. -/
lemma isMedialAddMagma_def :
    IsMedialAddMagma M ↔ ∀ x y z w : M, (x + y) + (z + w) = (x + z) + (y + w) :=
  ⟨fun h ↦ h.medial, fun h ↦ ⟨h⟩⟩

variable (M) in
/-- Every subsingleton additive magma is medial. -/
instance instIsMedialAddMagmaOfSubsingleton [Subsingleton M] : IsMedialAddMagma M :=
  ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The trivial one-element additive magma `PUnit` is medial. -/
instance PUnit.instIsMedialAddMagma : IsMedialAddMagma PUnit :=
  instIsMedialAddMagmaOfSubsingleton PUnit

/-- Every commutative additive semigroup (including `ℕ+`, `ℕ`, and `ℤ`) is a medial magma. -/
instance (priority := 100) instIsMedialAddMagmaOfAddCommSemigroup (A : Type*)
    [AddCommSemigroup A] : IsMedialAddMagma A := ⟨add_add_add_comm⟩

/-- Direct products of medial additive magmas are medial. -/
instance Prod.instIsMedialAddMagma [IsMedialAddMagma M] [IsMedialAddMagma N] :
    IsMedialAddMagma (M × N) :=
  ⟨fun x y z w ↦
    Prod.ext (IsMedialAddMagma.medial x.1 y.1 z.1 w.1) (IsMedialAddMagma.medial x.2 y.2 z.2 w.2)⟩

/-- Every submagma of a medial additive magma is medial. -/
instance AddSubsemigroup.instIsMedialAddMagma [IsMedialAddMagma M] (S : AddSubsemigroup M) :
    IsMedialAddMagma S :=
  ⟨fun x y z w ↦ Subtype.ext (IsMedialAddMagma.medial x.1 y.1 z.1 w.1)⟩

/-- Transfer of `IsMedialAddMagma` along an additive equivalence `e : M ≃+ N`. -/
theorem AddEquiv.isMedialAddMagma [IsMedialAddMagma N] (e : M ≃+ N) : IsMedialAddMagma M :=
  ⟨fun x y z w ↦ e.injective <| by
    simpa only [map_add] using IsMedialAddMagma.medial (e x) (e y) (e z) (e w)⟩

/-- Invariance of `IsMedialAddMagma` under additive magma isomorphism. -/
theorem AddEquiv.isMedialAddMagma_iff (e : M ≃+ N) :
    IsMedialAddMagma M ↔ IsMedialAddMagma N :=
  ⟨fun _ ↦ AddEquiv.isMedialAddMagma e.symm, fun _ ↦ AddEquiv.isMedialAddMagma e⟩

end Medial

section TrivialAndEquational

/-- Canonical additive isomorphism between a subsingleton magma `M` equipped with a distinguished
element `m : M` and the trivial magma `PUnit`. -/
def AddEquiv.punitOfSubsingleton (M : Type*) [Add M] [Subsingleton M] (m : M) : M ≃+ PUnit where
  toFun _ := PUnit.unit
  invFun _ := m
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := rfl

@[simp] theorem AddEquiv.punitOfSubsingleton_apply (M : Type*) [Add M] [Subsingleton M] (m x : M) :
    AddEquiv.punitOfSubsingleton M m x = PUnit.unit := rfl

@[simp] theorem AddEquiv.punitOfSubsingleton_symm_apply (M : Type*) [Add M] [Subsingleton M]
    (m : M) (u : PUnit) : (AddEquiv.punitOfSubsingleton M m).symm u = m := rfl

/-- Every finite equidecomposable additive magma has at most one element: injectivity of
`(x, y) ↦ x + y` forces `|M|^2 ≤ |M|`, hence `|M| ≤ 1`. -/
theorem IsEquidecAddMagma.subsingleton_of_finite (M : Type*) [Add M] [Finite M]
    [IsEquidecAddMagma M] : Subsingleton M := by
  cases nonempty_fintype M
  have hcard : Fintype.card (M × M) ≤ Fintype.card M :=
    Fintype.card_le_of_injective _ ((isEquidecAddMagma_iff_injective M).mp inferInstance)
  rw [Fintype.card_prod] at hcard
  apply Fintype.card_le_one_iff_subsingleton.mp
  by_contra! hgt
  have hlt := Nat.mul_lt_mul_of_pos_right hgt (Nat.zero_lt_of_lt hgt)
  omega

/-- Every finite nonempty equidecomposable additive magma is isomorphic to the trivial one-element
magma `PUnit`. -/
theorem IsEquidecAddMagma.nonempty_addEquiv_punit (M : Type*) [Add M] [Finite M] [Nonempty M]
    [IsEquidecAddMagma M] : Nonempty (M ≃+ PUnit) := by
  have := subsingleton_of_finite M
  obtain ⟨m⟩ := ‹Nonempty M›
  exact ⟨AddEquiv.punitOfSubsingleton M m⟩

/-- Every commutative equidecomposable additive magma is a subsingleton (`x + y = y + x` forces
`x = y`). -/
theorem IsEquidecAddMagma.subsingleton_of_addCommMagma (M : Type*) [AddCommMagma M]
    [IsEquidecAddMagma M] : Subsingleton M :=
  ⟨fun x y ↦ IsEquidecAddMagma.left (add_comm x y)⟩

/-- Every associative equidecomposable additive magma is a subsingleton:
`x + (y + x) = (x + y) + x` forces `x = x + y` and `y + x = x`, hence `x + y = y + x` and
`x = y`. -/
theorem IsEquidecAddMagma.subsingleton_of_addSemigroup (M : Type*) [AddSemigroup M]
    [IsEquidecAddMagma M] : Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨hx, hy⟩ := IsEquidecAddMagma.eq_of_add_eq_add (add_assoc x y x).symm
  exact IsEquidecAddMagma.left (hx.symm.trans hy.symm)

/-- An equidecomposable additive magma possessing a left neutral element `e` (`∀ x, e + x = x`) is
a subsingleton. -/
theorem IsEquidecAddMagma.subsingleton_of_exists_left_id {M : Type*} [Add M]
    [IsEquidecAddMagma M] (h : ∃ e : M, ∀ x : M, e + x = x) : Subsingleton M := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun x y ↦ (IsEquidecAddMagma.left (he (x + x))).symm.trans
    (IsEquidecAddMagma.left (he (y + y)))⟩

/-- An equidecomposable additive magma possessing a right neutral element `e` (`∀ x, x + e = x`) is
a subsingleton. -/
theorem IsEquidecAddMagma.subsingleton_of_exists_right_id {M : Type*} [Add M]
    [IsEquidecAddMagma M] (h : ∃ e : M, ∀ x : M, x + e = x) : Subsingleton M := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun x y ↦ (IsEquidecAddMagma.right (he (x + x))).symm.trans
    (IsEquidecAddMagma.right (he (y + y)))⟩

/-- Every equidecomposable additive magma with a two-sided neutral element `0` (`AddZeroClass`) is
a subsingleton. -/
theorem IsEquidecAddMagma.subsingleton_of_addZeroClass (M : Type*) [AddZeroClass M]
    [IsEquidecAddMagma M] : Subsingleton M :=
  subsingleton_of_exists_left_id ⟨0, zero_add⟩

/-- Every medial equidecomposable additive magma is a subsingleton. -/
theorem IsEquidecAddMagma.subsingleton_of_isMedial (M : Type*) [Add M] [IsMedialAddMagma M]
    [IsEquidecAddMagma M] : Subsingleton M :=
  ⟨fun y z ↦ IsEquidecAddMagma.right (IsEquidecAddMagma.left (IsMedialAddMagma.medial y y z y))⟩

/-- The cyclic free additive magma $\mathbb{M}$ is not medial. -/
theorem CyclicFreeAddMagma.not_isMedialAddMagma : ¬ IsMedialAddMagma CyclicFreeAddMagma := by
  intro h
  have := IsEquidecAddMagma.subsingleton_of_isMedial CyclicFreeAddMagma
  exact FreeAddMagma.of_ne_add () gen gen (Subsingleton.elim gen two)

end TrivialAndEquational

/-! ### 2. Non-Equidecomposability of `ℕ+` and Homomorphic Images -/

/-- The additive magma `(ℕ+, +)` of positive integers is not equidecomposable. -/
theorem PNat.not_isEquidecAddMagma : ¬ IsEquidecAddMagma ℕ+ := by
  intro h
  have := IsEquidecAddMagma.subsingleton_of_addCommMagma ℕ+
  exact absurd (Subsingleton.elim (1 : ℕ+) 2) (by decide)

/-- The homomorphic image submagma of `FreeAddMagma.pnatLength : CyclicFreeAddMagma →ₙ+ ℕ+` is not
equidecomposable, witnessing that equidecomposability is not preserved under homomorphic images. -/
theorem FreeAddMagma.not_isEquidecAddMagma_srange_pnatLength :
    ¬ IsEquidecAddMagma (FreeAddMagma.pnatLength (α := Unit)).srange := by
  intro h
  have hs : (FreeAddMagma.pnatLength (α := Unit)).srange = ⊤ :=
    AddHom.srange_eq_top_iff_surjective.mpr FreeAddMagma.pnatLength_surjective
  let e : ℕ+ ≃+ (FreeAddMagma.pnatLength (α := Unit)).srange :=
    AddSubsemigroup.topEquiv.symm.trans (AddEquiv.subsemigroupCongr hs.symm)
  exact PNat.not_isEquidecAddMagma (AddEquiv.isEquidecAddMagma e)

/-- The class of equidecomposable additive magmas is not closed under surjective magma
homomorphisms, witnessed by `FreeAddMagma.pnatLength : CyclicFreeAddMagma →ₙ+ ℕ+`. -/
theorem IsEquidecAddMagma.not_forall_surjective_addHom :
    ¬ ∀ (M N : Type) [Add M] [Add N] [IsEquidecAddMagma M] (f : M →ₙ+ N),
      Function.Surjective f → IsEquidecAddMagma N :=
  fun H ↦ PNat.not_isEquidecAddMagma
    (@H CyclicFreeAddMagma ℕ+ _ _ (FreeAddMagma.instIsEquidecAddMagma Unit)
      FreeAddMagma.pnatLength FreeAddMagma.pnatLength_surjective)

/-! ### 3. Uniqueness of Solutions to Polynomial Equations -/

namespace FreeAddMagma

open _root_.FreeAddMagma

section Equation

variable {α M : Type*} [Add M]

/-- In an equidecomposable magma `M`, if a magma polynomial term `P : FreeAddMagma α` evaluates to
the same element on two valuations `v, w : α → M`, then `v` and `w` agree on every variable
occurring in `P`. -/
theorem eval_eq_on_varSet_of_eval_eq [IsEquidecAddMagma M] {P : FreeAddMagma α} {v w : α → M}
    (h : eval P v = eval P w) : ∀ a ∈ varSet P, v a = w a := by
  induction P with
  | ih1 b => intro a ha; rw [varSet_of, Set.mem_singleton_iff] at ha; subst ha; exact h
  | ih2 _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := IsEquidecAddMagma.eq_of_add_eq_add h
    rintro a (ha | ha)
    · exact ih₁ h₁ a ha
    · exact ih₂ h₂ a ha

/-- In an equidecomposable magma `M`, two valuations yield equal evaluations of `P` iff they agree
on `varSet P`. -/
theorem eval_eq_iff_eq_on_varSet [IsEquidecAddMagma M] {P : FreeAddMagma α} {v w : α → M} :
    eval P v = eval P w ↔ ∀ a ∈ varSet P, v a = w a :=
  ⟨eval_eq_on_varSet_of_eval_eq, eval_congr⟩

/-- If every variable in `α` occurs in `P : FreeAddMagma α` (`IsFullVarTerm P`) and `M` is
equidecomposable, then polynomial evaluation `v ↦ eval P v` is injective on `α → M`. -/
theorem IsFullVarTerm.eval_injective [IsEquidecAddMagma M] {P : FreeAddMagma α}
    (hP : IsFullVarTerm P) : Function.Injective (fun v : α → M ↦ eval P v) :=
  fun _ _ h ↦ funext fun a ↦ eval_eq_on_varSet_of_eval_eq h a (hP a)

/-- Over any nontrivial equidecomposable magma `M`, polynomial evaluation `(α → M) → M` for `P` is
injective iff every variable of `α` occurs in `P`. -/
theorem eval_injective_iff_isFullVarTerm [IsEquidecAddMagma M] [Nontrivial M]
    {P : FreeAddMagma α} : Function.Injective (fun v : α → M ↦ eval P v) ↔ IsFullVarTerm P := by
  refine ⟨fun hinj a ↦ ?_, fun hP ↦ hP.eval_injective⟩
  classical
  by_contra ha
  obtain ⟨m₁, m₂, hne⟩ := exists_pair_ne M
  let v : α → M := fun _ ↦ m₁
  let w : α → M := fun b ↦ if b = a then m₂ else m₁
  have heval : eval P v = eval P w := eval_congr fun b hb ↦ by
    have hba : b ≠ a := fun hEq ↦ ha (hEq ▸ hb); simp [v, w, hba]
  exact hne (by simpa [v, w] using congrFun (hinj heval) a)

/-- For an equidecomposable magma `M`, a full-variable polynomial term `P : FreeAddMagma α`, and
any target `k : M`, the equation `eval P v = k` has at most one solution `v : α → M`. -/
theorem IsFullVarTerm.subsingleton_solutions [IsEquidecAddMagma M] {P : FreeAddMagma α}
    (hP : IsFullVarTerm P) (k : M) : {v : α → M | eval P v = k}.Subsingleton :=
  fun _ hv _ hw ↦ hP.eval_injective (hv.trans hw.symm)

end Equation

/-- Specialization of solution uniqueness to `n`-variable polynomials `P : FreeAddMagma (Fin n)`
over an equidecomposable magma `M`. -/
theorem IsFullVarTerm.subsingleton_fin_solutions {n : ℕ} {M : Type*} [Add M]
    [IsEquidecAddMagma M] {P : FreeAddMagma (Fin n)} (hP : IsFullVarTerm P) (k : M) :
    {v : Fin n → M | eval P v = k}.Subsingleton :=
  hP.subsingleton_solutions k

/-- Both `false` and `true` occur in the swapped binary sum `of false + of true`. -/
theorem isFullVarTerm_of_false_add_of_true :
    IsFullVarTerm (of false + of true : FreeAddMagma Bool) := fun b ↦ by cases b <;> simp

/-- Both `false` and `true` occur in the standard binary sum `of true + of false`. -/
theorem isFullVarTerm_of_true_add_of_false :
    IsFullVarTerm (of true + of false : FreeAddMagma Bool) := fun b ↦ by cases b <;> simp

end FreeAddMagma

/-! ### 4. Polynomial-Derived Equidecomposable Magmas -/

namespace AddMagma

/-- Type wrapper equipping a carrier `M` with the derived binary operation
`x + y = FreeAddMagma.eval P (fun b ↦ cond b x y)` induced by a binary magma polynomial
`P : FreeAddMagma Bool` (where `true` selects the left argument `x` and `false` selects `y`). -/
@[ext]
structure PolyDerived (M : Type*) (P : FreeAddMagma Bool) where
  /-- Wrap an element of `M` into `AddMagma.PolyDerived M P`. -/
  of ::
  /-- Extract the underlying element of `M`. -/
  val : M

namespace PolyDerived

section Carrier

variable {M : Type*} {P : FreeAddMagma Bool}

@[simp] theorem val_of (x : M) : (of (P := P) x).val = x := rfl
@[simp] theorem of_val (x : PolyDerived M P) : of x.val = x := rfl

variable (M P) in
/-- Canonical bijection between `AddMagma.PolyDerived M P` and `M`. -/
def equiv : PolyDerived M P ≃ M := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : PolyDerived M P) : equiv M P x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply (x : M) : (equiv M P).symm x = of x := rfl

/-- `PolyDerived M P` is nonempty whenever `M` is nonempty. -/
instance instNonempty [h : Nonempty M] : Nonempty (PolyDerived M P) := h.map of

/-- `PolyDerived M P` is a subsingleton whenever `M` is a subsingleton. -/
instance instSubsingleton [Subsingleton M] : Subsingleton (PolyDerived M P) :=
  (equiv M P).injective.subsingleton

/-- `PolyDerived M P` is nontrivial whenever `M` is nontrivial. -/
instance instNontrivial [Nontrivial M] : Nontrivial (PolyDerived M P) :=
  (equiv M P).symm.injective.nontrivial

/-- Decidable equality on `PolyDerived M P` inherited from `M`. -/
instance instDecidableEq [DecidableEq M] : DecidableEq (PolyDerived M P) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) PolyDerived.ext_iff.symm

end Carrier

section Add

variable {M : Type*} [Add M]

/-- Binary magma operation `x + y = of (FreeAddMagma.eval P (fun b ↦ cond b x.val y.val))` on
`PolyDerived M P`. -/
instance instAdd {P : FreeAddMagma Bool} : Add (PolyDerived M P) :=
  ⟨fun x y ↦ of (FreeAddMagma.eval P fun b ↦ cond b x.val y.val)⟩

@[simp, grind =] theorem add_def {P : FreeAddMagma Bool} (x y : PolyDerived M P) :
    x + y = of (FreeAddMagma.eval P fun b ↦ cond b x.val y.val) := rfl

theorem val_add {P : FreeAddMagma Bool} (x y : PolyDerived M P) :
    (x + y).val = FreeAddMagma.eval P (fun b ↦ cond b x.val y.val) := rfl

/-- If `(M, +)` is equidecomposable and `P : FreeAddMagma Bool` involves both variables
(`FreeAddMagma.IsFullVarTerm P`), then `PolyDerived M P` is an equidecomposable magma. -/
theorem isEquidecAddMagma [IsEquidecAddMagma M] {P : FreeAddMagma Bool}
    (hP : FreeAddMagma.IsFullVarTerm P) : IsEquidecAddMagma (PolyDerived M P) where
  eq_of_add_eq_add {x y x' y'} h := by
    have hfun := hP.eval_injective (congrArg val h)
    exact ⟨PolyDerived.ext (congrFun hfun true), PolyDerived.ext (congrFun hfun false)⟩

variable (M) in
/-- Typeclass instance equipping `PolyDerived M P` with `IsEquidecAddMagma` given
`[Fact (FreeAddMagma.IsFullVarTerm P)]`. -/
instance instIsEquidecAddMagmaOfFact [IsEquidecAddMagma M] (P : FreeAddMagma Bool)
    [hP : Fact (FreeAddMagma.IsFullVarTerm P)] : IsEquidecAddMagma (PolyDerived M P) :=
  isEquidecAddMagma hP.out

/-- Concrete `IsEquidecAddMagma` instance for the opposite operation `P = of false + of true`
(`x ⊙ y = y + x`). -/
instance instIsEquidecAddMagmaOfFalseAddOfTrue [IsEquidecAddMagma M] :
    IsEquidecAddMagma
      (PolyDerived M (_root_.FreeAddMagma.of false + _root_.FreeAddMagma.of true)) :=
  isEquidecAddMagma FreeAddMagma.isFullVarTerm_of_false_add_of_true

/-- Concrete `IsEquidecAddMagma` instance for the identity binary polynomial
`P = of true + of false` (`x ⊙ y = x + y`). -/
instance instIsEquidecAddMagmaOfTrueAddOfFalse [IsEquidecAddMagma M] :
    IsEquidecAddMagma
      (PolyDerived M (_root_.FreeAddMagma.of true + _root_.FreeAddMagma.of false)) :=
  isEquidecAddMagma FreeAddMagma.isFullVarTerm_of_true_add_of_false

variable (M) in
/-- For `P = of true + of false`, `PolyDerived M P` is canonically isomorphic to `M` as an additive
magma. -/
def addEquivOfTrueAddOfFalse :
    PolyDerived M (_root_.FreeAddMagma.of true + _root_.FreeAddMagma.of false) ≃+ M :=
  { equiv M _ with map_add' := fun _ _ ↦ rfl }

@[simp, grind =] theorem addEquivOfTrueAddOfFalse_apply
    (x : PolyDerived M (_root_.FreeAddMagma.of true + _root_.FreeAddMagma.of false)) :
    addEquivOfTrueAddOfFalse M x = x.val := rfl

@[simp, grind =] theorem addEquivOfTrueAddOfFalse_symm_apply (x : M) :
    (addEquivOfTrueAddOfFalse M).symm x = of x := rfl

end Add

end PolyDerived

end AddMagma

/-! ### 5. Algebraic Semiringoids and Principal Submagmas -/

/-- A left semiringoid `(M, +, *, 1)` is an additive magma `(M, +)` equipped with a multiplicative
monoid structure `(M, *, 1)` such that `x * (y + z) = x * y + x * z` holds for all `x, y, z : M`. -/
class IsLeftAddSemiringoid (M : Type*) [Add M] [Monoid M] : Prop where
  /-- Left distributivity of `*` over `+`. -/
  mul_add : ∀ x y z : M, x * (y + z) = x * y + x * z

/-- A right semiringoid `(M, +, *, 1)` is an additive magma `(M, +)` equipped with a multiplicative
monoid structure `(M, *, 1)` such that `(x + y) * z = x * z + y * z` holds for all `x, y, z : M`. -/
class IsRightAddSemiringoid (M : Type*) [Add M] [Monoid M] : Prop where
  /-- Right distributivity of `*` over `+`. -/
  add_mul : ∀ x y z : M, (x + y) * z = x * z + y * z

section Semiringoid

variable {M : Type*} [Add M] [Monoid M]

variable (M) in
lemma isLeftAddSemiringoid_def :
    IsLeftAddSemiringoid M ↔ ∀ x y z : M, x * (y + z) = x * y + x * z :=
  ⟨fun h ↦ h.mul_add, fun h ↦ ⟨h⟩⟩

variable (M) in
lemma isRightAddSemiringoid_def :
    IsRightAddSemiringoid M ↔ ∀ x y z : M, (x + y) * z = x * z + y * z :=
  ⟨fun h ↦ h.add_mul, fun h ↦ ⟨h⟩⟩

/-- Every `IsLeftAddSemiringoid` satisfies `LeftDistribClass`. -/
theorem IsLeftAddSemiringoid.toLeftDistribClass [IsLeftAddSemiringoid M] :
    LeftDistribClass M := ⟨IsLeftAddSemiringoid.mul_add⟩

/-- Every `IsRightAddSemiringoid` satisfies `RightDistribClass`. -/
theorem IsRightAddSemiringoid.toRightDistribClass [IsRightAddSemiringoid M] :
    RightDistribClass M := ⟨IsRightAddSemiringoid.add_mul⟩

/-- Positive integers `(ℕ+, +, *, 1)` form a left semiringoid. -/
instance PNat.instIsLeftAddSemiringoid : IsLeftAddSemiringoid ℕ+ := ⟨LeftDistribClass.left_distrib⟩

/-- Positive integers `(ℕ+, +, *, 1)` form a right semiringoid. -/
instance PNat.instIsRightAddSemiringoid : IsRightAddSemiringoid ℕ+ :=
  ⟨RightDistribClass.right_distrib⟩

/-- Every semiring is a left semiringoid. -/
instance (priority := 100) instIsLeftAddSemiringoidOfSemiring (R : Type*) [Semiring R] :
    IsLeftAddSemiringoid R := ⟨LeftDistribClass.left_distrib⟩

/-- Every semiring is a right semiringoid. -/
instance (priority := 100) instIsRightAddSemiringoidOfSemiring (R : Type*) [Semiring R] :
    IsRightAddSemiringoid R := ⟨RightDistribClass.right_distrib⟩

/-- `MulOpposite A` inherits `IsEquidecAddMagma` from `A`. -/
instance MulOpposite.instIsEquidecAddMagma {A : Type*} [Add A] [IsEquidecAddMagma A] :
    IsEquidecAddMagma Aᵐᵒᵖ := AddEquiv.isEquidecAddMagma MulOpposite.opAddEquiv.symm

/-- If `M` is a left semiringoid, its multiplicative opposite `Mᵐᵒᵖ` is a right semiringoid. -/
instance MulOpposite.instIsRightAddSemiringoid [IsLeftAddSemiringoid M] :
    IsRightAddSemiringoid Mᵐᵒᵖ where
  add_mul x y z := MulOpposite.unop_injective (IsLeftAddSemiringoid.mul_add z.unop x.unop y.unop)

/-- If `M` is a right semiringoid, its multiplicative opposite `Mᵐᵒᵖ` is a left semiringoid. -/
instance MulOpposite.instIsLeftAddSemiringoid [IsRightAddSemiringoid M] :
    IsLeftAddSemiringoid Mᵐᵒᵖ where
  mul_add x y z := MulOpposite.unop_injective (IsRightAddSemiringoid.add_mul y.unop z.unop x.unop)

variable (M) in
/-- Duality between left and right semiringoids via `MulOpposite`: `Mᵐᵒᵖ` is a right semiringoid
iff `M` is a left semiringoid. -/
@[simp] theorem isRightAddSemiringoid_mulOpposite_iff :
    IsRightAddSemiringoid Mᵐᵒᵖ ↔ IsLeftAddSemiringoid M :=
  ⟨fun _ ↦ ⟨fun x y z ↦ MulOpposite.op_injective
      (IsRightAddSemiringoid.add_mul (MulOpposite.op y) (MulOpposite.op z) (MulOpposite.op x))⟩,
    fun _ ↦ inferInstance⟩

variable (M) in
/-- Duality characterization: `M` is a left semiringoid iff `Mᵐᵒᵖ` is a right semiringoid. -/
theorem isLeftAddSemiringoid_iff_mulOpposite :
    IsLeftAddSemiringoid M ↔ IsRightAddSemiringoid Mᵐᵒᵖ :=
  (isRightAddSemiringoid_mulOpposite_iff M).symm

variable (M) in
/-- Duality between right and left semiringoids via `MulOpposite`: `Mᵐᵒᵖ` is a left semiringoid
iff `M` is a right semiringoid. -/
@[simp] theorem isLeftAddSemiringoid_mulOpposite_iff :
    IsLeftAddSemiringoid Mᵐᵒᵖ ↔ IsRightAddSemiringoid M :=
  ⟨fun _ ↦ ⟨fun x y z ↦ MulOpposite.op_injective
      (IsLeftAddSemiringoid.mul_add (MulOpposite.op z) (MulOpposite.op x) (MulOpposite.op y))⟩,
    fun _ ↦ inferInstance⟩

variable (M) in
/-- Duality characterization: `M` is a right semiringoid iff `Mᵐᵒᵖ` is a left semiringoid. -/
theorem isRightAddSemiringoid_iff_mulOpposite :
    IsRightAddSemiringoid M ↔ IsLeftAddSemiringoid Mᵐᵒᵖ :=
  (isLeftAddSemiringoid_mulOpposite_iff M).symm

end Semiringoid

namespace AddMagma
section PrincipalSubmagma
variable {M : Type*} [Add M] [Monoid M]

/-- The principal left submagma $a \cdot M = \{a * x \mid x \in M\}$ of a left semiringoid `M`
generated multiplicatively on the left by `a : M`. -/
def leftPrincipalSubmagma [IsLeftAddSemiringoid M] (a : M) : AddSubsemigroup M where
  carrier := Set.range (a * ·)
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, IsLeftAddSemiringoid.mul_add a x y⟩

lemma leftPrincipalSubmagma_def [IsLeftAddSemiringoid M] (a : M) :
    (leftPrincipalSubmagma a : Set M) = Set.range (a * ·) := rfl
@[simp, norm_cast] theorem coe_leftPrincipalSubmagma [IsLeftAddSemiringoid M] (a : M) :
    (leftPrincipalSubmagma a : Set M) = Set.range (a * ·) := rfl
@[simp, grind =] theorem mem_leftPrincipalSubmagma [IsLeftAddSemiringoid M] {a z : M} :
    z ∈ leftPrincipalSubmagma a ↔ ∃ x : M, a * x = z := Iff.rfl

/-- Every element `a` belongs to its own left principal submagma `leftPrincipalSubmagma a`. -/
theorem self_mem_leftPrincipalSubmagma [IsLeftAddSemiringoid M] (a : M) :
    a ∈ leftPrincipalSubmagma a := ⟨1, mul_one a⟩
@[simp] theorem leftPrincipalSubmagma_one [IsLeftAddSemiringoid M] :
    leftPrincipalSubmagma (1 : M) = ⊤ := by ext x; simp

/-- The principal right submagma $M \cdot a = \{x * a \mid x \in M\}$ of a right semiringoid `M`
generated multiplicatively on the right by `a : M`. -/
def rightPrincipalSubmagma [IsRightAddSemiringoid M] (a : M) : AddSubsemigroup M where
  carrier := Set.range (· * a)
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, IsRightAddSemiringoid.add_mul x y a⟩

lemma rightPrincipalSubmagma_def [IsRightAddSemiringoid M] (a : M) :
    (rightPrincipalSubmagma a : Set M) = Set.range (· * a) := rfl
@[simp, norm_cast] theorem coe_rightPrincipalSubmagma [IsRightAddSemiringoid M] (a : M) :
    (rightPrincipalSubmagma a : Set M) = Set.range (· * a) := rfl
@[simp, grind =] theorem mem_rightPrincipalSubmagma [IsRightAddSemiringoid M] {a z : M} :
    z ∈ rightPrincipalSubmagma a ↔ ∃ x : M, x * a = z := Iff.rfl

/-- Every element `a` belongs to its own right principal submagma `rightPrincipalSubmagma a`. -/
theorem self_mem_rightPrincipalSubmagma [IsRightAddSemiringoid M] (a : M) :
    a ∈ rightPrincipalSubmagma a := ⟨1, one_mul a⟩
@[simp] theorem rightPrincipalSubmagma_one [IsRightAddSemiringoid M] :
    rightPrincipalSubmagma (1 : M) = ⊤ := by ext x; simp
end PrincipalSubmagma
end AddMagma

/-! ### 6. Semiringoid Homomorphisms, Isomorphisms, and Anti-Morphisms -/

/-- Bundled homomorphism between semiringoid structures `(M, +, *, 1)` and `(N, +, *, 1)`,
preserving addition, multiplication, and `1`. An anti-homomorphism from `M` to `N` is represented
as an `AddSemiringoidHom M Nᵐᵒᵖ`. -/
structure AddSemiringoidHom (M N : Type*) [Add M] [MulOneClass M] [Add N] [MulOneClass N]
    extends M →* N, M →ₙ+ N

/-- Reinterpret an `AddSemiringoidHom` as a `MonoidHom`. -/
add_decl_doc AddSemiringoidHom.toMonoidHom
/-- Reinterpret an `AddSemiringoidHom` as an `AddHom`. -/
add_decl_doc AddSemiringoidHom.toAddHom

namespace AddSemiringoidHom

section Basic
variable {M N P : Type*} [Add M] [MulOneClass M] [Add N] [MulOneClass N] [Add P] [MulOneClass P]

/-- `FunLike` coercion for `AddSemiringoidHom M N`. -/
instance instFunLike : FunLike (AddSemiringoidHom M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `AddSemiringoidHom M N` preserves `1` and `*`. -/
instance instMonoidHomClass : MonoidHomClass (AddSemiringoidHom M N) M N where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

/-- `AddSemiringoidHom M N` preserves `+`. -/
instance instAddHomClass : AddHomClass (AddSemiringoidHom M N) M N where
  map_add f := f.map_add'

@[ext] theorem ext {f g : AddSemiringoidHom M N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_toMonoidHom (f : AddSemiringoidHom M N) : ⇑f.toMonoidHom = f := rfl
@[simp] theorem coe_toAddHom (f : AddSemiringoidHom M N) : ⇑f.toAddHom = f := rfl

variable (M) in
/-- Identity semiringoid homomorphism on `M`. -/
def id : AddSemiringoidHom M M := { MonoidHom.id M with map_add' := fun _ _ ↦ rfl }
@[simp, grind =] theorem id_apply (x : M) : AddSemiringoidHom.id M x = x := rfl

/-- Composition of semiringoid homomorphisms. -/
def comp (g : AddSemiringoidHom N P) (f : AddSemiringoidHom M N) : AddSemiringoidHom M P where
  __ := g.toMonoidHom.comp f.toMonoidHom
  map_add' x y := by simp [g.toMonoidHom.comp_apply]

@[simp, grind =] theorem comp_apply (g : AddSemiringoidHom N P) (f : AddSemiringoidHom M N)
    (x : M) : g.comp f x = g (f x) := rfl
@[simp] theorem comp_id (f : AddSemiringoidHom M N) : f.comp (AddSemiringoidHom.id M) = f :=
  ext fun _ ↦ rfl
@[simp] theorem id_comp (f : AddSemiringoidHom M N) : (AddSemiringoidHom.id N).comp f = f :=
  ext fun _ ↦ rfl
theorem comp_assoc {Q : Type*} [Add Q] [MulOneClass Q]
    (h : AddSemiringoidHom P Q) (g : AddSemiringoidHom N P) (f : AddSemiringoidHom M N) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Construct a semiringoid anti-homomorphism `AddSemiringoidHom M Nᵐᵒᵖ` from a map `f : M → N`
preserving `1` and `+` and reversing `*` (`f (x * y) = f y * f x`). -/
def mkAnti (f : M → N) (h1 : f 1 = 1) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = f y * f x) : AddSemiringoidHom M Nᵐᵒᵖ where
  toFun x := MulOpposite.op (f x)
  map_one' := congrArg MulOpposite.op h1
  map_mul' x y := congrArg MulOpposite.op (hmul x y)
  map_add' x y := congrArg MulOpposite.op (hadd x y)

@[simp, grind =] theorem unop_mkAnti_apply (f : M → N) (h1 : f 1 = 1)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmul : ∀ x y, f (x * y) = f y * f x) (x : M) :
    (mkAnti f h1 hadd hmul x).unop = f x := rfl

/-- Unwrapping an anti-homomorphism `f : AddSemiringoidHom M Nᵐᵒᵖ` reverses product order in `N`. -/
theorem unop_map_mul (f : AddSemiringoidHom M Nᵐᵒᵖ) (x y : M) :
    (f (x * y)).unop = (f y).unop * (f x).unop := by rw [map_mul, MulOpposite.unop_mul]
end Basic
end AddSemiringoidHom

/-- Bundled isomorphism between semiringoid structures `(M, +, *, 1)` and `(N, +, *, 1)`,
preserving addition, multiplication, and `1`. An anti-isomorphism from `M` to `N` is represented as
an `AddSemiringoidEquiv M Nᵐᵒᵖ`. -/
structure AddSemiringoidEquiv (M N : Type*) [Add M] [MulOneClass M] [Add N] [MulOneClass N]
    extends M ≃ N, M ≃* N, M ≃+ N

/-- Underlying plain equivalence of an `AddSemiringoidEquiv`. -/
add_decl_doc AddSemiringoidEquiv.toEquiv
/-- Underlying multiplicative equivalence of an `AddSemiringoidEquiv`. -/
add_decl_doc AddSemiringoidEquiv.toMulEquiv
/-- Underlying additive equivalence of an `AddSemiringoidEquiv`. -/
add_decl_doc AddSemiringoidEquiv.toAddEquiv

namespace AddSemiringoidEquiv

section Basic
variable {M N P : Type*} [Add M] [MulOneClass M] [Add N] [MulOneClass N] [Add P] [MulOneClass P]

/-- `EquivLike` instance for `AddSemiringoidEquiv M N`. -/
instance instEquivLike : EquivLike (AddSemiringoidEquiv M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- `AddSemiringoidEquiv M N` preserves `*` (and hence `1` via `MulEquivClass`). -/
instance instMulEquivClass : MulEquivClass (AddSemiringoidEquiv M N) M N where
  map_mul e := e.map_mul'

/-- `AddSemiringoidEquiv M N` preserves `+`. -/
instance instAddEquivClass : AddEquivClass (AddSemiringoidEquiv M N) M N where
  map_add e := e.map_add'

@[ext] theorem ext {e₁ e₂ : AddSemiringoidEquiv M N} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coerce a semiringoid isomorphism to a bundled `AddSemiringoidHom`. -/
def toAddSemiringoidHom (e : AddSemiringoidEquiv M N) : AddSemiringoidHom M N :=
  ⟨⟨⟨e, map_one e⟩, map_mul e⟩, map_add e⟩
@[simp, grind =] theorem toAddSemiringoidHom_apply (e : AddSemiringoidEquiv M N) (x : M) :
    e.toAddSemiringoidHom x = e x := rfl

variable (M) in
/-- Identity semiringoid isomorphism on `M`. -/
def refl : AddSemiringoidEquiv M M where
  __ := Equiv.refl M
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
@[simp, grind =] theorem refl_apply (x : M) : AddSemiringoidEquiv.refl M x = x := rfl

/-- Inverse of a semiringoid isomorphism. -/
def symm (e : AddSemiringoidEquiv M N) : AddSemiringoidEquiv N M where
  __ := e.toEquiv.symm
  map_mul' := e.toMulEquiv.symm.map_mul'
  map_add' := e.toAddEquiv.symm.map_add'

@[simp] theorem symm_symm (e : AddSemiringoidEquiv M N) : e.symm.symm = e := ext fun _ ↦ rfl
@[simp, grind =] theorem symm_apply_apply (e : AddSemiringoidEquiv M N) (x : M) :
    e.symm (e x) = x := e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : AddSemiringoidEquiv M N) (y : N) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of semiringoid isomorphisms. -/
def trans (e₁ : AddSemiringoidEquiv M N) (e₂ : AddSemiringoidEquiv N P) :
    AddSemiringoidEquiv M P where
  __ := e₁.toEquiv.trans e₂.toEquiv
  map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'
  map_add' := (e₁.toAddEquiv.trans e₂.toAddEquiv).map_add'
@[simp, grind =] theorem trans_apply (e₁ : AddSemiringoidEquiv M N) (e₂ : AddSemiringoidEquiv N P)
    (x : M) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Construct a semiringoid anti-isomorphism `AddSemiringoidEquiv M Nᵐᵒᵖ` from an equivalence
`e : M ≃ N` preserving `+` and reversing `*` (`e (x * y) = e y * e x`). -/
def mkAnti (e : M ≃ N) (hadd : ∀ x y, e (x + y) = e x + e y)
    (hmul : ∀ x y, e (x * y) = e y * e x) : AddSemiringoidEquiv M Nᵐᵒᵖ where
  __ := e.trans MulOpposite.opEquiv
  map_mul' x y := congrArg MulOpposite.op (hmul x y)
  map_add' x y := congrArg MulOpposite.op (hadd x y)

@[simp, grind =] theorem unop_mkAnti_apply (e : M ≃ N) (hadd : ∀ x y, e (x + y) = e x + e y)
    (hmul : ∀ x y, e (x * y) = e y * e x) (x : M) :
    (mkAnti e hadd hmul x).unop = e x := rfl

variable (M) in
/-- Canonical anti-isomorphism between any semiringoid `M` and its multiplicative opposite `Mᵐᵒᵖ`,
packaged as `AddSemiringoidEquiv M (Mᵐᵒᵖ)ᵐᵒᵖ`. -/
def opAntiEquiv : AddSemiringoidEquiv M (Mᵐᵒᵖ)ᵐᵒᵖ :=
  mkAnti MulOpposite.opEquiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem unop_opAntiEquiv_apply (x : M) :
    (opAntiEquiv M x).unop = MulOpposite.op x := rfl

end Basic

section Transfer

variable {M N : Type*} [Add M] [Monoid M] [Add N] [Monoid N]

/-- Semiringoid isomorphisms preserve `IsLeftAddSemiringoid`. -/
theorem isLeftAddSemiringoid_iff (e : AddSemiringoidEquiv M N) :
    IsLeftAddSemiringoid M ↔ IsLeftAddSemiringoid N := by
  refine ⟨fun _ ↦ ⟨fun x y z ↦ ?_⟩, fun _ ↦ ⟨fun x y z ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := EquivLike.surjective e x
    obtain ⟨b, rfl⟩ := EquivLike.surjective e y
    obtain ⟨c, rfl⟩ := EquivLike.surjective e z
    rw [← map_add, ← map_mul, IsLeftAddSemiringoid.mul_add, map_add, map_mul, map_mul]
  · apply EquivLike.injective e
    rw [map_mul, map_add, map_add, map_mul, map_mul, IsLeftAddSemiringoid.mul_add]

/-- Semiringoid isomorphisms preserve `IsRightAddSemiringoid`. -/
theorem isRightAddSemiringoid_iff (e : AddSemiringoidEquiv M N) :
    IsRightAddSemiringoid M ↔ IsRightAddSemiringoid N := by
  refine ⟨fun _ ↦ ⟨fun x y z ↦ ?_⟩, fun _ ↦ ⟨fun x y z ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := EquivLike.surjective e x
    obtain ⟨b, rfl⟩ := EquivLike.surjective e y
    obtain ⟨c, rfl⟩ := EquivLike.surjective e z
    rw [← map_add, ← map_mul, IsRightAddSemiringoid.add_mul, map_add, map_mul, map_mul]
  · apply EquivLike.injective e
    rw [map_mul, map_add, map_add, map_mul, map_mul, IsRightAddSemiringoid.add_mul]

/-- A semiringoid anti-isomorphism `e : AddSemiringoidEquiv M Nᵐᵒᵖ` exchanges left semiringoids and
right semiringoids. -/
theorem isLeftAddSemiringoid_iff_isRightAddSemiringoid_of_anti
    (e : AddSemiringoidEquiv M Nᵐᵒᵖ) : IsLeftAddSemiringoid M ↔ IsRightAddSemiringoid N :=
  e.isLeftAddSemiringoid_iff.trans (isLeftAddSemiringoid_mulOpposite_iff N)

end Transfer

end AddSemiringoidEquiv

/-! ### 7. Semiringoid Structure and Non-Finite Generation of `CyclicFreeAddMagma` -/

/-- Substitution monoid structure `(CyclicFreeAddMagma, *, 1)` with identity `1 = gen` and product
`x * y = FreeAddMagma.eval y (fun _ ↦ x)` obtained by substituting `x` for every leaf `1` of `y`. -/
scoped instance instMonoidCyclicFreeAddMagma : Monoid CyclicFreeAddMagma where
  one := CyclicFreeAddMagma.gen
  mul x y := FreeAddMagma.eval y (fun _ ↦ x)
  one_mul x := by
    change FreeAddMagma.eval x (fun _ ↦ CyclicFreeAddMagma.gen) = x
    have hfun : (fun _ : Unit ↦ CyclicFreeAddMagma.gen) = _root_.FreeAddMagma.of :=
      funext fun _ ↦ rfl
    rw [hfun, FreeAddMagma.eval_of_self]
  mul_one _ := rfl
  mul_assoc x y z := by
    induction z using _root_.FreeAddMagma.recOnAdd with
    | ih1 _ => rfl
    | ih2 _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

namespace CyclicFreeAddMagma

theorem one_def : (1 : CyclicFreeAddMagma) = gen := rfl
theorem mul_def (x y : CyclicFreeAddMagma) : x * y = FreeAddMagma.eval y (fun _ ↦ x) := rfl

@[simp, grind =] theorem mul_gen (x : CyclicFreeAddMagma) : x * gen = x := rfl
@[simp, grind =] theorem gen_mul (x : CyclicFreeAddMagma) : gen * x = x := one_mul x

/-- The cyclic free additive magma `(CyclicFreeAddMagma, +, *, 1)` is a left semiringoid. -/
instance instIsLeftAddSemiringoid : IsLeftAddSemiringoid CyclicFreeAddMagma :=
  ⟨fun _ _ _ ↦ rfl⟩

/-- `CyclicFreeAddMagma` is not a right semiringoid: `(1 + 2) * 2 ≠ 1 * 2 + 2 * 2`. -/
theorem not_isRightAddSemiringoid : ¬ IsRightAddSemiringoid CyclicFreeAddMagma := by
  intro h
  have hleft : (gen + two) + (gen + two) = two + (two + two) :=
    IsRightAddSemiringoid.add_mul gen two two
  have hlen := congrArg FreeAddMagma.pnatLength (FreeAddMagma.add_eq_add_iff.mp hleft).1
  revert hlen; decide

@[simp, grind =]
theorem pnatLength_one : FreeAddMagma.pnatLength (1 : CyclicFreeAddMagma) = 1 := rfl

/-- Positive length on `CyclicFreeAddMagma` is multiplicative with respect to substitution:
`pnatLength (x * y) = pnatLength x * pnatLength y`. -/
@[simp, grind =]
theorem pnatLength_mul (x y : CyclicFreeAddMagma) :
    FreeAddMagma.pnatLength (x * y) =
      FreeAddMagma.pnatLength x * FreeAddMagma.pnatLength y := by
  induction y using _root_.FreeAddMagma.recOnAdd with
  | ih1 _ => exact (mul_one _).symm
  | ih2 y₁ y₂ ih₁ ih₂ =>
    change FreeAddMagma.pnatLength (x * y₁ + x * y₂) = _
    rw [FreeAddMagma.pnatLength_add, ih₁, ih₂, ← mul_add, FreeAddMagma.pnatLength_add]

/-- Positive length upgraded to a surjective semiringoid homomorphism
`AddSemiringoidHom CyclicFreeAddMagma ℕ+`. -/
def pnatLengthSemiringoidHom : AddSemiringoidHom CyclicFreeAddMagma ℕ+ :=
  ⟨⟨⟨FreeAddMagma.pnatLength, rfl⟩, pnatLength_mul⟩, FreeAddMagma.pnatLength_add⟩

lemma pnatLengthSemiringoidHom_def :
    ⇑pnatLengthSemiringoidHom = FreeAddMagma.pnatLength := rfl

@[simp, grind =] theorem pnatLengthSemiringoidHom_apply (x : CyclicFreeAddMagma) :
    pnatLengthSemiringoidHom x = FreeAddMagma.pnatLength x := rfl

/-- `pnatLengthSemiringoidHom : AddSemiringoidHom CyclicFreeAddMagma ℕ+` is surjective. -/
theorem pnatLengthSemiringoidHom_surjective :
    Function.Surjective pnatLengthSemiringoidHom := FreeAddMagma.pnatLength_surjective

/-- Every cyclic submagma $\langle \{a\} \rangle$ of `CyclicFreeAddMagma` coincides with the left
principal submagma $a \cdot \mathbb{M}$. -/
theorem closure_singleton_eq_leftPrincipalSubmagma (a : CyclicFreeAddMagma) :
    AddSubsemigroup.closure {a} = AddMagma.leftPrincipalSubmagma a := by
  apply le_antisymm
  · exact AddSubsemigroup.closure_le.mpr
      (Set.singleton_subset_iff.mpr (AddMagma.self_mem_leftPrincipalSubmagma a))
  · rintro _ ⟨y, rfl⟩
    induction y using _root_.FreeAddMagma.recOnAdd with
    | ih1 _ => exact AddSubsemigroup.subset_closure (Set.mem_singleton a)
    | ih2 _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂

/-- An element of `CyclicFreeAddMagma` has positive length `1` iff it equals `1 = gen`. -/
theorem eq_one_of_pnatLength_eq_one {x : CyclicFreeAddMagma}
    (h : FreeAddMagma.pnatLength x = 1) : x = 1 := by
  have hlen : x.length = 1 := by rw [← FreeAddMagma.coe_pnatLength, h]; rfl
  obtain ⟨⟨⟩, rfl⟩ := FreeAddMagma.length_eq_one_iff.mp hlen
  rfl

/-- In `(CyclicFreeAddMagma, *, 1)`, a product equals `1` iff both factors equal `1`. -/
theorem mul_eq_one_iff {x y : CyclicFreeAddMagma} : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, one_mul]⟩
  have h1 := congrArg (fun z ↦ (FreeAddMagma.pnatLength z : ℕ)) h
  simp only [pnatLength_mul, PNat.mul_coe, FreeAddMagma.coe_pnatLength, pnatLength_one,
    PNat.one_coe] at h1
  obtain ⟨⟨⟩, rfl⟩ := FreeAddMagma.length_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_right h1)
  obtain ⟨⟨⟩, rfl⟩ := FreeAddMagma.length_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_left h1)
  exact ⟨rfl, rfl⟩

/-- The only multiplicative unit of `(CyclicFreeAddMagma, *, 1)` is `1`. -/
theorem isUnit_iff {x : CyclicFreeAddMagma} : IsUnit x ↔ x = 1 :=
  ⟨fun ⟨u, hu⟩ ↦ (mul_eq_one_iff.mp (hu ▸ u.val_inv)).1, fun h ↦ h ▸ isUnit_one⟩

/-- Every element of the form `gen + z` in `CyclicFreeAddMagma` has only trivial multiplicative
decompositions: `x * y = gen + z` implies `x = 1` or `y = 1`. -/
theorem eq_one_or_eq_one_of_mul_eq_gen_add {x y z : CyclicFreeAddMagma}
    (h : x * y = gen + z) : x = 1 ∨ y = 1 := by
  induction y using _root_.FreeAddMagma.recOnAdd with
  | ih1 _ => exact Or.inr rfl
  | ih2 y₁ y₂ _ _ =>
    change x * y₁ + x * y₂ = gen + z at h
    exact Or.inl (mul_eq_one_iff.mp (FreeAddMagma.add_eq_add_iff.mp h).1).1

/-- For every `z : CyclicFreeAddMagma`, `gen + z` is multiplicatively irreducible in
`(CyclicFreeAddMagma, *, 1)`. -/
theorem irreducible_gen_add (z : CyclicFreeAddMagma) : Irreducible (gen + z) where
  not_isUnit h := FreeAddMagma.add_ne_of gen z () (isUnit_iff.mp h)
  isUnit_or_isUnit _ _ h :=
    (eq_one_or_eq_one_of_mul_eq_gen_add h.symm).imp isUnit_iff.mpr isUnit_iff.mpr

/-- For every `n : ℕ+`, `gen + rightComb n` is multiplicatively irreducible in
`(CyclicFreeAddMagma, *, 1)`. -/
theorem irreducible_gen_add_rightComb (n : ℕ+) : Irreducible (gen + rightComb n) :=
  irreducible_gen_add (rightComb n)

private lemma mem_of_mem_mclosure_of_irreducible {S : Set CyclicFreeAddMagma}
    {w : CyclicFreeAddMagma} (hw : w ∈ Submonoid.closure S) (hirr : Irreducible w) : w ∈ S := by
  suffices ∀ z ∈ Submonoid.closure S, Irreducible z → z ∈ S from this w hw hirr
  intro z hz
  induction hz using Submonoid.closure_induction with
  | mem _ hx => exact fun _ ↦ hx
  | one => exact fun h ↦ (h.not_isUnit isUnit_one).elim
  | mul x y _ _ ihx ihy =>
    intro hxy
    rcases hxy.isUnit_or_isUnit rfl with hux | huy
    · rw [isUnit_iff.mp hux, one_mul] at hxy ⊢; exact ihy hxy
    · rw [isUnit_iff.mp huy, mul_one] at hxy ⊢; exact ihx hxy

/-- No finite subset of `CyclicFreeAddMagma` generates `(CyclicFreeAddMagma, *, 1)` as a monoid,
because every `gen + rightComb n` (`n : ℕ+`) must belong to any monoid generating set. -/
theorem not_exists_finset_mclosure_eq_top :
    ¬ ∃ S : Finset CyclicFreeAddMagma, Submonoid.closure (S : Set CyclicFreeAddMagma) = ⊤ := by
  rintro ⟨S, hS⟩
  have hsub : Set.range (fun n : ℕ+ ↦ gen + rightComb n) ⊆ (S : Set CyclicFreeAddMagma) := by
    rintro _ ⟨n, rfl⟩
    have hmem : gen + rightComb n ∈ (⊤ : Submonoid CyclicFreeAddMagma) := trivial
    rw [← hS] at hmem
    exact mem_of_mem_mclosure_of_irreducible hmem (irreducible_gen_add_rightComb n)
  have hinj : Function.Injective (fun n : ℕ+ ↦ gen + rightComb n) :=
    fun _ _ h ↦ rightComb_injective (FreeAddMagma.add_eq_add_iff.mp h).2
  exact Set.infinite_range_of_injective hinj (S.finite_toSet.subset hsub)

/-- The substitution monoid `(CyclicFreeAddMagma, *, 1)` is not finitely generated. -/
theorem not_fg : ¬ Monoid.FG CyclicFreeAddMagma :=
  fun h ↦ not_exists_finset_mclosure_eq_top (Monoid.isMulFG_iff.mp h)

/-- Left multiplicative cancellation in `(CyclicFreeAddMagma, *, 1)`: `x * z₁ = x * z₂ → z₁ = z₂`.
-/
theorem mul_left_cancel {x z₁ z₂ : CyclicFreeAddMagma} (h : x * z₁ = x * z₂) : z₁ = z₂ := by
  induction z₁ using _root_.FreeAddMagma.recOnAdd generalizing z₂ with
  | ih1 u =>
    cases u
    have hcoe := congrArg (fun t ↦ (FreeAddMagma.pnatLength t : ℕ)) h
    change (FreeAddMagma.pnatLength (x * gen) : ℕ) =
      (FreeAddMagma.pnatLength (x * z₂) : ℕ) at hcoe
    simp only [mul_gen, pnatLength_mul, PNat.mul_coe] at hcoe
    have hxpos : 0 < (FreeAddMagma.pnatLength x : ℕ) := (FreeAddMagma.pnatLength x).pos
    have hz1 : (FreeAddMagma.pnatLength z₂ : ℕ) = 1 :=
      (Nat.mul_left_cancel hxpos (by simpa [mul_one] using hcoe)).symm
    exact (eq_one_of_pnatLength_eq_one (Subtype.ext hz1)).symm
  | ih2 a b iha ihb =>
    induction z₂ using _root_.FreeAddMagma.recOnAdd with
    | ih1 u =>
      cases u
      have hcoe := congrArg (fun t ↦ (FreeAddMagma.pnatLength t : ℕ)) h
      change (FreeAddMagma.pnatLength (x * (a + b)) : ℕ) =
        (FreeAddMagma.pnatLength (x * gen) : ℕ) at hcoe
      simp only [mul_gen, pnatLength_mul, FreeAddMagma.pnatLength_add, PNat.mul_coe,
        PNat.add_coe] at hcoe
      have hxpos : 0 < (FreeAddMagma.pnatLength x : ℕ) := (FreeAddMagma.pnatLength x).pos
      have hapos : 0 < (FreeAddMagma.pnatLength a : ℕ) := (FreeAddMagma.pnatLength a).pos
      have hbpos : 0 < (FreeAddMagma.pnatLength b : ℕ) := (FreeAddMagma.pnatLength b).pos
      have h1 : (FreeAddMagma.pnatLength a : ℕ) + (FreeAddMagma.pnatLength b : ℕ) = 1 :=
        Nat.mul_left_cancel hxpos (by simpa [mul_one] using hcoe)
      omega
    | ih2 c d _ _ =>
      have h' : x * a + x * b = x * c + x * d := by
        simpa only [IsLeftAddSemiringoid.mul_add] using h
      obtain ⟨h₁, h₂⟩ := FreeAddMagma.add_eq_add_iff.mp h'
      exact congrArg₂ (· + ·) (iha h₁) (ihb h₂)

/-- Equidivisibility of `(CyclicFreeAddMagma, *, 1)`: if `x * y = u * v` and
`pnatLength x ≤ pnatLength u`, then `u = x * z` and `y = z * v` for some `z : CyclicFreeAddMagma`.
-/
theorem exists_mul_eq_of_le_pnatLength {x y u v : CyclicFreeAddMagma} (h : x * y = u * v)
    (hle : FreeAddMagma.pnatLength x ≤ FreeAddMagma.pnatLength u) :
    ∃ z : CyclicFreeAddMagma, x * z = u ∧ z * v = y := by
  induction y using _root_.FreeAddMagma.recOnAdd generalizing v with
  | ih1 u' =>
    cases u'
    have hcoe := congrArg (fun t ↦ (FreeAddMagma.pnatLength t : ℕ)) h
    change (FreeAddMagma.pnatLength (x * gen) : ℕ) =
      (FreeAddMagma.pnatLength (u * v) : ℕ) at hcoe
    simp only [mul_gen, pnatLength_mul, PNat.mul_coe] at hcoe
    have hle' : (FreeAddMagma.pnatLength x : ℕ) ≤ (FreeAddMagma.pnatLength u : ℕ) := hle
    have hupos : 0 < (FreeAddMagma.pnatLength u : ℕ) := (FreeAddMagma.pnatLength u).pos
    have hvpos : 0 < (FreeAddMagma.pnatLength v : ℕ) := (FreeAddMagma.pnatLength v).pos
    have hv1 : FreeAddMagma.pnatLength v = 1 := by
      apply Subtype.ext; change (FreeAddMagma.pnatLength v : ℕ) = 1
      by_contra hne
      have hvgt : 2 ≤ (FreeAddMagma.pnatLength v : ℕ) := by omega
      have hlt : (FreeAddMagma.pnatLength u : ℕ) <
          (FreeAddMagma.pnatLength u : ℕ) * (FreeAddMagma.pnatLength v : ℕ) :=
        Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hvgt)
      omega
    obtain rfl : v = 1 := eq_one_of_pnatLength_eq_one hv1
    exact ⟨gen, h.trans (mul_one u), one_mul 1⟩
  | ih2 y₁ y₂ ihy₁ ihy₂ =>
    induction v using _root_.FreeAddMagma.recOnAdd with
    | ih1 u' => cases u'; exact ⟨y₁ + y₂, h.trans (mul_one u), mul_one (y₁ + y₂)⟩
    | ih2 v₁ v₂ _ _ =>
      have h' : x * y₁ + x * y₂ = u * v₁ + u * v₂ := by
        simpa only [IsLeftAddSemiringoid.mul_add] using h
      obtain ⟨h₁, h₂⟩ := FreeAddMagma.add_eq_add_iff.mp h'
      obtain ⟨z₁, hz₁u, hz₁v⟩ := ihy₁ h₁
      obtain ⟨z₂, hz₂u, hz₂v⟩ := ihy₂ h₂
      obtain rfl : z₁ = z₂ := mul_left_cancel (hz₁u.trans hz₂u.symm)
      exact ⟨z₁, hz₁u, by change z₁ * v₁ + z₁ * v₂ = y₁ + y₂; rw [hz₁v, hz₂v]⟩

/-- Canonical monoid homomorphism from the free monoid on multiplicatively irreducible elements
of `CyclicFreeAddMagma` to `(CyclicFreeAddMagma, *, 1)`. -/
noncomputable def freeMonoidToMul :
    FreeMonoid {z : CyclicFreeAddMagma // Irreducible z} →* CyclicFreeAddMagma :=
  FreeMonoid.lift Subtype.val

@[simp, grind =] theorem freeMonoidToMul_of
    (a : {z : CyclicFreeAddMagma // Irreducible z}) :
    freeMonoidToMul (FreeMonoid.of a) = a.1 :=
  FreeMonoid.lift_eval_of _ a

/-- `freeMonoidToMul` is surjective: every element of `CyclicFreeAddMagma` factors into
multiplicatively irreducible elements. -/
theorem freeMonoidToMul_surjective : Function.Surjective freeMonoidToMul := by
  intro w
  suffices ∀ (n : ℕ) (x : CyclicFreeAddMagma), (FreeAddMagma.pnatLength x : ℕ) = n →
      x ∈ Set.range freeMonoidToMul from this (FreeAddMagma.pnatLength w : ℕ) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    by_cases hx1 : x = 1
    · exact ⟨1, by simp [hx1]⟩
    · have hxnu : ¬ IsUnit x := fun hu ↦ hx1 (isUnit_iff.mp hu)
      by_cases hirr : Irreducible x
      · exact ⟨FreeMonoid.of ⟨x, hirr⟩, by simp⟩
      · have hnot : ¬ ∀ a b : CyclicFreeAddMagma, x = a * b → IsUnit a ∨ IsUnit b :=
          fun hall ↦ hirr ⟨hxnu, hall⟩
        push Not at hnot
        obtain ⟨a, b, rfl, ha, hb⟩ := hnot
        have ha1 : a ≠ 1 := fun h ↦ ha (isUnit_iff.mpr h)
        have hb1 : b ≠ 1 := fun h ↦ hb (isUnit_iff.mpr h)
        have hxa : 2 ≤ (FreeAddMagma.pnatLength a : ℕ) := by
          have hapos := (FreeAddMagma.pnatLength a).pos
          by_contra! hle
          have ha_eq : FreeAddMagma.pnatLength a = 1 :=
            Subtype.ext (by change (FreeAddMagma.pnatLength a : ℕ) = 1; omega)
          exact ha1 (eq_one_of_pnatLength_eq_one ha_eq)
        have hxb : 2 ≤ (FreeAddMagma.pnatLength b : ℕ) := by
          have hbpos := (FreeAddMagma.pnatLength b).pos
          by_contra! hle
          have hb_eq : FreeAddMagma.pnatLength b = 1 :=
            Subtype.ext (by change (FreeAddMagma.pnatLength b : ℕ) = 1; omega)
          exact hb1 (eq_one_of_pnatLength_eq_one hb_eq)
        have hapos : 0 < (FreeAddMagma.pnatLength a : ℕ) := (FreeAddMagma.pnatLength a).pos
        have hbpos : 0 < (FreeAddMagma.pnatLength b : ℕ) := (FreeAddMagma.pnatLength b).pos
        have hln : (FreeAddMagma.pnatLength (a * b) : ℕ) =
            (FreeAddMagma.pnatLength a : ℕ) * (FreeAddMagma.pnatLength b : ℕ) := by
          simp [pnatLength_mul]
        have hna : (FreeAddMagma.pnatLength a : ℕ) < n := by
          rw [← hx, hln]
          exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hxb)
        have hnb : (FreeAddMagma.pnatLength b : ℕ) < n := by
          rw [← hx, hln]
          exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ hxa)
        obtain ⟨fa, hfa⟩ := ih _ hna a rfl
        obtain ⟨fb, hfb⟩ := ih _ hnb b rfl
        exact ⟨fa * fb, by rw [map_mul, hfa, hfb]⟩

/-- `freeMonoidToMul` is injective: factorization in `(CyclicFreeAddMagma, *, 1)` is unique. -/
theorem freeMonoidToMul_injective : Function.Injective freeMonoidToMul := by
  intro xs ys h
  induction xs using FreeMonoid.mulRecOn generalizing ys with
  | one =>
    induction ys using FreeMonoid.mulCasesOn with
    | one => rfl
    | of_mul b _ =>
      rw [map_one, map_mul, freeMonoidToMul_of] at h
      exact (b.2.not_isUnit (isUnit_iff.mpr (mul_eq_one_iff.mp h.symm).1)).elim
  | of_mul a xs' ih =>
    induction ys using FreeMonoid.mulCasesOn with
    | one =>
      rw [map_one, map_mul, freeMonoidToMul_of] at h
      exact (a.2.not_isUnit (isUnit_iff.mpr (mul_eq_one_iff.mp h).1)).elim
    | of_mul b ys' =>
      rw [map_mul, map_mul, freeMonoidToMul_of, freeMonoidToMul_of] at h
      have hfactor : ∀ {u v : {z : CyclicFreeAddMagma // Irreducible z}}
          {fu fv : CyclicFreeAddMagma},
          u.1 * fu = v.1 * fv → FreeAddMagma.pnatLength u.1 ≤ FreeAddMagma.pnatLength v.1 →
          u = v ∧ fu = fv := by
        intro u v fu fv huv hle
        obtain ⟨z, hzu, hzv⟩ := exists_mul_eq_of_le_pnatLength huv hle
        rcases v.2.isUnit_or_isUnit hzu.symm with hu | hz
        · exact (u.2.not_isUnit hu).elim
        · obtain rfl : z = 1 := isUnit_iff.mp hz
          rw [mul_one] at hzu; rw [one_mul] at hzv
          exact ⟨Subtype.ext hzu, hzv.symm⟩
      rcases le_total (FreeAddMagma.pnatLength a.1) (FreeAddMagma.pnatLength b.1) with hle | hle
      · obtain ⟨rfl, htail⟩ := hfactor h hle
        rw [ih htail]
      · obtain ⟨hba, htail⟩ := hfactor h.symm hle
        rw [hba, ih htail.symm]

/-- Multiplicative isomorphism between `(CyclicFreeAddMagma, *, 1)` and the free monoid on its
irreducible elements (`Example 3.8`). -/
noncomputable def mulEquivFreeMonoid :
    CyclicFreeAddMagma ≃* FreeMonoid {z : CyclicFreeAddMagma // Irreducible z} :=
  (MulEquiv.ofBijective freeMonoidToMul
    ⟨freeMonoidToMul_injective, freeMonoidToMul_surjective⟩).symm

/-- `(CyclicFreeAddMagma, *, 1)` has infinitely many multiplicatively irreducible elements. -/
theorem infinite_irreducible : Infinite {z : CyclicFreeAddMagma // Irreducible z} :=
  Infinite.of_injective
    (fun n : ℕ+ ↦ ⟨gen + rightComb n, irreducible_gen_add_rightComb n⟩)
    fun _ _ h ↦ rightComb_injective (FreeAddMagma.add_eq_add_iff.mp (congrArg Subtype.val h)).2

end CyclicFreeAddMagma

attribute [scoped simp, scoped grind =] CyclicFreeAddMagma.mul_eq_one_iff
  CyclicFreeAddMagma.isUnit_iff

end Papers.arxiv_2407_17698

