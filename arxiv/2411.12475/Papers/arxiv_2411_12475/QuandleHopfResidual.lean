module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Jan Kim, "Connections
   between conjugation quandles and their underlying groups via residual finiteness and the Hopf
   property", arXiv:2411.12475v2, https://arxiv.org/abs/2411.12475v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.UniversalQuotient
public import PaperLib.GroupTheory.Quotient.Hopfian
public import Mathlib.GroupTheory.Abelianization.Defs

import Mathlib.Data.Fintype.Card

/-!
# Conjugation Quandles, Dehn Quandles, Residual Finiteness, and the Hopf Property

Formalization under standard Lean axioms of Sections 1--3 of Mohamed Elhamdadi and Jan Kim,
*Connections between conjugation quandles and their underlying groups via residual finiteness and
the Hopf property* (`arXiv:2411.12475`), together with the supporting quandle-theoretic foundations
used throughout the paper.

Mathlib's `Quandle` class uses the left-action convention `x ◃ y` (with `x ◃ y = x * y * x⁻¹` and
`x ◃⁻¹ y = x⁻¹ * y * x` on `Quandle.Conj G`), whereas the source paper writes quandles with the
right-action operation `x * y = y⁻¹ * x * y` and right inverse `x *⁻¹ y = y * x * y⁻¹`. This module
bridges the two conventions via `rightAct x y = y ◃⁻¹ x` and `rightInvAct x y = y ◃ x`, proving
that `ShelfHom` coincides with right-quandle homomorphisms, and develops Dehn quandles, residual
finiteness, Hopficity, finite generation, Mal'cev's theorem for quandles, the abelianization
obstruction to finite generation, descent of Hopficity from `Quandle.Conj G` to `G`, and the
infinite cyclic counterexample separating group Hopficity from conjugation-quandle Hopficity.

## Main declarations (in `namespace Papers.arxiv_2411_12475`)

* `rightAct`, `rightInvAct`, `rightAct_self`, `existsUnique_rightAct`, `rightAct_right_distrib`,
  `conj_rightAct_eq`, `shelfHomOfMapRightAct`, `isTrivial_conj_of_commute`,
  `shelfHomOfIsTrivial`: right-quandle bridge, right-action quandle axioms, conjugation formulas,
  homomorphism equivalence, and trivial conjugation quandles.
* `conjugateClosure`, `dehnSubquandle`, `DehnQuandle`,
  `closure_eq_dehnSubquandle_of_closure_eq_top`, `closure_generators_dehnQuandle_eq_top`: Dehn
  subquandles and quandle generation by group-generating subsets (Dhanwani--Raundal--Singh).
* `IsResiduallyFiniteQuandle`, `IsHopfianQuandle`, `IsFGQuandle`,
  `instIsResiduallyFiniteQuandleSubrack`, `isResiduallyFiniteQuandle_of_isTrivial`,
  `instIsResiduallyFiniteQuandleConj`,
  `isHopfianQuandle_of_isFGQuandle_of_isResiduallyFiniteQuandle`,
  `isFGQuandle_dehnQuandle_of_closure_eq_top`,
  `not_isFGQuandle_conj_of_infinite_abelianization`: residual finiteness, Hopficity, finite
  generation, Bardakov--Singh--Singh permanence and Mal'cev theorem for quandles, and infinite
  generation of conjugation quandles with infinite abelianization.
* `group_isHopfian_of_isHopfianQuandle_conj`,
  `not_isHopfianQuandle_conj_of_not_group_isHopfian`,
  `not_isHopfianQuandle_conj_and_group_isHopfian_of_infinite_cyclic`,
  `not_isHopfianQuandle_conj_multiplicative_int`,
  `conj_multiplicative_int_infinitely_generated_residuallyFinite_not_hopfian`:
  Hopficity descent from `Conj(G)` to `G` and non-Hopficity of `Conj(G)` for infinite cyclic groups.

## Source correspondence

* `250815_ConjugationQuandles__1_.tex`:
  * Section 1 (lines 157--172) & Section 3 (line 226):
    `IsResiduallyFiniteQuandle`, `IsHopfianQuandle`, `IsFGQuandle`,
    `instIsResiduallyFiniteQuandleSubrack`, `isResiduallyFiniteQuandle_of_isTrivial`,
    `instIsResiduallyFiniteQuandleConj`,
    `isHopfianQuandle_of_isFGQuandle_of_isResiduallyFiniteQuandle`.
  * Section 2, Definition 2.1 (lines 181--204) & Definition 2.2
    (lines 208--210): `rightAct`, `rightInvAct`, `rightAct_self`, `existsUnique_rightAct`,
    `rightAct_right_distrib`, `conj_rightAct_eq`, `conj_rightInvAct_eq`, `shelfHomOfMapRightAct`.
  * Section 2, Definition 2.3 (lines 214--220) & Section 4 Claim (lines 329--341):
    `conjugateClosure`, `dehnSubquandle`, `DehnQuandle`,
    `closure_eq_dehnSubquandle_of_closure_eq_top`, `closure_eq_dehnSubquandle`,
    `closure_generators_dehnQuandle_eq_top`, `isFGQuandle_dehnQuandle_of_closure_eq_top`.
  * Section 3, Lemma 3.1 (lines 230--240):
    `group_isHopfian_of_isHopfianQuandle_conj`,
    `not_isHopfianQuandle_conj_of_not_group_isHopfian`.
  * Section 3, Theorem 3.2 (lines 244--260):
    `not_isHopfianQuandle_conj_and_group_isHopfian_of_infinite_cyclic`,
    `not_isHopfianQuandle_conj_multiplicative_int`,
    `conj_multiplicative_int_infinitely_generated_residuallyFinite_not_hopfian`.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2411_12475

universe u v

/-! ### Right-Quandle Bridge and Conjugation Formulas -/

/-- Right-quandle binary operation `x * y = y ◃⁻¹ x` associated to a quandle `Q`, matching the
right-conjugation convention `x * y = y⁻¹ * x * y` on `Quandle.Conj G`. -/
@[expose] def rightAct {Q : Type*} [Quandle Q] (x y : Q) : Q := y ◃⁻¹ x

/-- Inverse right-quandle binary operation `x *⁻¹ y = y ◃ x` associated to a quandle `Q`, matching
`x *⁻¹ y = y * x * y⁻¹` on `Quandle.Conj G`. -/
@[expose] def rightInvAct {Q : Type*} [Quandle Q] (x y : Q) : Q := y ◃ x

/-- Definitional unfolding of `rightAct` in terms of the inverse left action `◃⁻¹`. -/
theorem rightAct_def {Q : Type*} [Quandle Q] (x y : Q) : rightAct x y = y ◃⁻¹ x := rfl

/-- Definitional unfolding of `rightInvAct` in terms of the forward left action `◃`. -/
theorem rightInvAct_def {Q : Type*} [Quandle Q] (x y : Q) : rightInvAct x y = y ◃ x := rfl

/-- Right cancellation `(x *⁻¹ y) * y = x` for the right-quandle operations. -/
@[simp, grind =] theorem rightAct_rightInvAct {Q : Type*} [Quandle Q] (x y : Q) :
    rightAct (rightInvAct x y) y = x :=
  Rack.invAct_act_eq y x

/-- Right cancellation `(x * y) *⁻¹ y = x` for the right-quandle operations. -/
@[simp, grind =] theorem rightInvAct_rightAct {Q : Type*} [Quandle Q] (x y : Q) :
    rightInvAct (rightAct x y) y = x :=
  Rack.act_invAct_eq y x

/-- Idempotence `x * x = x` of the right-quandle operation. -/
@[simp, grind =] theorem rightAct_self {Q : Type*} [Quandle Q] (x : Q) : rightAct x x = x :=
  Quandle.fix_inv

/-- Idempotence `x *⁻¹ x = x` of the inverse right-quandle operation. -/
@[simp, grind =] theorem rightInvAct_self {Q : Type*} [Quandle Q] (x : Q) :
    rightInvAct x x = x :=
  Quandle.fix

/-- Unique right-divisibility in a quandle: for any `x, y : Q`, `rightInvAct x y` is the unique
element `z : Q` satisfying `x = rightAct z y`. -/
theorem existsUnique_rightAct {Q : Type*} [Quandle Q] (x y : Q) :
    ∃! z : Q, x = rightAct z y :=
  ⟨rightInvAct x y, (rightAct_rightInvAct x y).symm, fun z hz ↦ by
    simpa only [rightInvAct_rightAct] using (congrArg (fun w ↦ rightInvAct w y) hz).symm⟩

/-- Unique right-divisibility for the inverse right-quandle operation `rightInvAct`. -/
theorem existsUnique_rightInvAct {Q : Type*} [Quandle Q] (x y : Q) :
    ∃! z : Q, x = rightInvAct z y :=
  ⟨rightAct x y, (rightInvAct_rightAct x y).symm, fun z hz ↦ by
    simpa only [rightAct_rightInvAct] using (congrArg (fun w ↦ rightAct w y) hz).symm⟩

/-- Right self-distributivity `(x * y) * z = (x * z) * (y * z)` of `rightAct`. -/
theorem rightAct_right_distrib {Q : Type*} [Quandle Q] (x y z : Q) :
    rightAct (rightAct x y) z = rightAct (rightAct x z) (rightAct y z) :=
  Rack.self_distrib_inv

/-- Right self-distributivity `(x *⁻¹ y) *⁻¹ z = (x *⁻¹ z) *⁻¹ (y *⁻¹ z)` of `rightInvAct`. -/
theorem rightInvAct_right_distrib {Q : Type*} [Quandle Q] (x y z : Q) :
    rightInvAct (rightInvAct x y) z = rightInvAct (rightInvAct x z) (rightInvAct y z) :=
  Shelf.self_distrib

/-- Explicit right-conjugation formula `rightAct x y = y⁻¹ * x * y` on `Quandle.Conj G`. -/
@[simp, grind =] theorem conj_rightAct_eq {G : Type*} [Group G] (x y : Quandle.Conj G) :
    rightAct x y = ((y : G)⁻¹ * (x : G) * (y : G) : G) :=
  Quandle.conj_invAct_eq y x

/-- Explicit inverse right-conjugation formula `rightInvAct x y = y * x * y⁻¹` on
`Quandle.Conj G`. -/
@[simp, grind =] theorem conj_rightInvAct_eq {G : Type*} [Group G] (x y : Quandle.Conj G) :
    rightInvAct x y = ((y : G) * (x : G) * (y : G)⁻¹ : G) :=
  rfl

/-- Coercion of `rightAct u v` in a subquandle `U : Subquandle Q` to the ambient quandle `Q`. -/
@[simp, grind =] theorem coe_subquandle_rightAct {Q : Type*} [Quandle Q] (U : Subquandle Q)
    (u v : U) : ((rightAct u v : U) : Q) = rightAct (u : Q) (v : Q) :=
  rfl

/-- Coercion of `rightInvAct u v` in a subquandle `U : Subquandle Q` to the ambient quandle `Q`. -/
@[simp, grind =] theorem coe_subquandle_rightInvAct {Q : Type*} [Quandle Q] (U : Subquandle Q)
    (u v : U) : ((rightInvAct u v : U) : Q) = rightInvAct (u : Q) (v : Q) :=
  rfl

/-- Every quandle homomorphism `f : Q₁ →◃ Q₂` preserves `rightAct`. -/
@[simp, grind =] theorem map_rightAct {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) (x y : Q₁) : f (rightAct x y) = rightAct (f x) (f y) :=
  f.map_invAct y x

/-- Every quandle homomorphism `f : Q₁ →◃ Q₂` preserves `rightInvAct`. -/
@[simp, grind =] theorem map_rightInvAct {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) (x y : Q₁) : f (rightInvAct x y) = rightInvAct (f x) (f y) :=
  f.map_act

/-- Every map `f : Q₁ → Q₂` preserving `rightAct` upgrades to a quandle homomorphism `Q₁ →◃ Q₂`. -/
@[expose] def shelfHomOfMapRightAct {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ → Q₂) (hf : ∀ x y : Q₁, f (rightAct x y) = rightAct (f x) (f y)) : Q₁ →◃ Q₂ where
  toFun := f
  map_act' {x y} := by
    apply (Rack.left_cancel_inv (f x)).mp
    rw [Rack.invAct_act_eq]
    simpa only [rightAct_def, Rack.invAct_act_eq] using (hf (x ◃ y) x).symm

/-- Definitional unfolding of `shelfHomOfMapRightAct` on elements. -/
theorem shelfHomOfMapRightAct_def {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ → Q₂) (hf : ∀ x y : Q₁, f (rightAct x y) = rightAct (f x) (f y)) :
    ⇑(shelfHomOfMapRightAct f hf) = f :=
  rfl

/-- Evaluation of `shelfHomOfMapRightAct f hf` at `x : Q₁`. -/
@[simp, grind =] theorem shelfHomOfMapRightAct_apply {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ → Q₂) (hf : ∀ x y : Q₁, f (rightAct x y) = rightAct (f x) (f y)) (x : Q₁) :
    shelfHomOfMapRightAct f hf x = f x :=
  rfl

/-- A quandle `Q` is trivial (`Shelf.IsTrivial Q`) if and only if `rightAct x y = x` for all
`x, y : Q`. -/
theorem isTrivial_iff_rightAct {Q : Type*} [Quandle Q] :
    Shelf.IsTrivial Q ↔ ∀ x y : Q, rightAct x y = x := by
  rw [Rack.isTrivial_iff_invAct]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- If every pair of elements in `G` commutes, then `Quandle.Conj G` is a trivial quandle. -/
theorem isTrivial_conj_of_commute {G : Type*} [Group G] (h : ∀ x y : G, Commute x y) :
    Shelf.IsTrivial (Quandle.Conj G) :=
  Shelf.isTrivial_iff.mpr fun x y ↦ by
    rw [Quandle.conj_act_eq_conj, (h x y).eq, mul_inv_cancel_right]

/-- The conjugation quandle `Quandle.Conj G` of any commutative group `G` is trivial. -/
theorem isTrivial_conj_of_commGroup (G : Type*) [CommGroup G] :
    Shelf.IsTrivial (Quandle.Conj G) :=
  isTrivial_conj_of_commute fun x y ↦ mul_comm x y

/-- On any trivial shelf `Q`, every self-map `f : Q → Q` is a shelf endomorphism `Q →◃ Q`. -/
@[expose] def shelfHomOfIsTrivial {Q : Type*} [Shelf Q] (h : Shelf.IsTrivial Q)
    (f : Q → Q) : Q →◃ Q where
  toFun := f
  map_act' {x y} := by rw [Shelf.isTrivial_iff.mp h x y, Shelf.isTrivial_iff.mp h (f x) (f y)]

/-- Definitional unfolding of `shelfHomOfIsTrivial` as a function. -/
theorem shelfHomOfIsTrivial_def {Q : Type*} [Shelf Q] (h : Shelf.IsTrivial Q) (f : Q → Q) :
    ⇑(shelfHomOfIsTrivial h f) = f :=
  rfl

/-- Evaluation of `shelfHomOfIsTrivial h f` at `x : Q`. -/
@[simp, grind =] theorem shelfHomOfIsTrivial_apply {Q : Type*} [Shelf Q] (h : Shelf.IsTrivial Q)
    (f : Q → Q) (x : Q) : shelfHomOfIsTrivial h f x = f x :=
  rfl

/-- Functorial quandle isomorphism `Quandle.Conj G ≃◃ Quandle.Conj H` induced by a group
isomorphism `e : G ≃* H`. -/
@[expose] def conjMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Quandle.Conj G ≃◃ Quandle.Conj H where
  toEquiv := e.toEquiv
  map_act' := by
    intro x y
    exact (Quandle.Conj.map e.toMonoidHom).map_act

/-- Evaluation of `conjMulEquiv e` at `x : Quandle.Conj G`. -/
@[simp, grind =] theorem conjMulEquiv_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (x : Quandle.Conj G) : conjMulEquiv e x = e x :=
  rfl

/-! ### Dehn Quandles and Generation by Group Generators -/

/-- The set `X^G = {g⁻¹ * x * g | x ∈ X, g ∈ G}` of all `G`-conjugates of elements of `X`. -/
@[expose] def conjugateClosure (G : Type*) [Group G] (X : Set G) : Set G :=
  {w : G | ∃ x ∈ X, ∃ g : G, w = g⁻¹ * x * g}

/-- Definitional unfolding of `conjugateClosure`. -/
theorem conjugateClosure_def (G : Type*) [Group G] (X : Set G) :
    conjugateClosure G X = {w : G | ∃ x ∈ X, ∃ g : G, w = g⁻¹ * x * g} :=
  rfl

/-- Membership characterization for `conjugateClosure G X`. -/
@[simp, grind =] theorem mem_conjugateClosure_iff {G : Type*} [Group G] {X : Set G} {w : G} :
    w ∈ conjugateClosure G X ↔ ∃ x ∈ X, ∃ g : G, w = g⁻¹ * x * g :=
  Iff.rfl

/-- Every subset `X ⊆ G` is contained in its conjugate closure `conjugateClosure G X`. -/
theorem subset_conjugateClosure {G : Type*} [Group G] (X : Set G) :
    X ⊆ conjugateClosure G X :=
  fun x hx ↦ ⟨x, hx, 1, by simp⟩

/-- The Dehn subquandle `𝒟(X^G)` of `Quandle.Conj G` with carrier `conjugateClosure G X`. -/
@[expose] def dehnSubquandle (G : Type*) [Group G] (X : Set G) :
    Subquandle (Quandle.Conj G) where
  carrier := conjugateClosure G X
  act_mem' {u v} _ hv := by
    rcases hv with ⟨x, hx, g, rfl⟩
    exact ⟨x, hx, g * (u : G)⁻¹, by simp [Quandle.conj_act_eq_conj, mul_assoc]⟩
  invAct_mem' {u v} _ hv := by
    rcases hv with ⟨x, hx, g, rfl⟩
    exact ⟨x, hx, g * (u : G), by simp [Quandle.conj_invAct_eq, mul_assoc]⟩

/-- Underlying set of `dehnSubquandle G X` is `conjugateClosure G X`. -/
@[simp] theorem coe_dehnSubquandle (G : Type*) [Group G] (X : Set G) :
    (dehnSubquandle G X : Set (Quandle.Conj G)) = conjugateClosure G X :=
  rfl

/-- Membership characterization for `dehnSubquandle G X`. -/
@[simp, grind =] theorem mem_dehnSubquandle_iff {G : Type*} [Group G] {X : Set G}
    {w : Quandle.Conj G} :
    w ∈ dehnSubquandle G X ↔ ∃ x ∈ X, ∃ g : G, (w : G) = g⁻¹ * x * g :=
  Iff.rfl

/-- The Dehn quandle `𝒟(X^G)` of a group `G` with respect to a subset `X : Set G`, realized as
the subtype of `dehnSubquandle G X`. -/
abbrev DehnQuandle (G : Type*) [Group G] (X : Set G) : Type _ := dehnSubquandle G X

/-- `DehnQuandle G X` is nonempty whenever `X` is nonempty. -/
theorem nonempty_dehnQuandle {G : Type*} [Group G] {X : Set G} (hX : X.Nonempty) :
    Nonempty (DehnQuandle G X) :=
  let ⟨x, hx⟩ := hX
  ⟨⟨x, subset_conjugateClosure X hx⟩⟩

/-- If `S ⊆ X` generates `G` as a group (`Subgroup.closure S = ⊤`), then the subquandle of
`Quandle.Conj G` generated by `X` equals `dehnSubquandle G X` (Dhanwani--Raundal--Singh). -/
theorem closure_eq_dehnSubquandle_of_closure_eq_top {G : Type*} [Group G] {S X : Set G}
    (hSX : S ⊆ X) (hS : Subgroup.closure S = ⊤) :
    Subrack.closure (X : Set (Quandle.Conj G)) = dehnSubquandle G X := by
  refine le_antisymm (Subrack.closure_le.mpr (subset_conjugateClosure X)) ?_
  let C : Subquandle (Quandle.Conj G) := Subrack.closure (X : Set (Quandle.Conj G))
  have hconj : ∀ g : G,
      (∀ u : Quandle.Conj G, u ∈ C → ((g⁻¹ * (u : G) * g : G) : Quandle.Conj G) ∈ C) ∧
        (∀ u : Quandle.Conj G, u ∈ C → ((g * (u : G) * g⁻¹ : G) : Quandle.Conj G) ∈ C) := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (k := S)
      (p := fun g _ ↦
        (∀ u : Quandle.Conj G, u ∈ C → ((g⁻¹ * (u : G) * g : G) : Quandle.Conj G) ∈ C) ∧
          (∀ u : Quandle.Conj G, u ∈ C → ((g * (u : G) * g⁻¹ : G) : Quandle.Conj G) ∈ C))
      ?_ ?_ ?_ ?_ hg
    · intro s hs
      have hsC : (s : Quandle.Conj G) ∈ C := Subrack.subset_closure (hSX hs)
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · simpa only [Quandle.conj_invAct_eq] using C.invAct_mem hsC hu
      · simpa only [Quandle.conj_act_eq_conj] using C.act_mem hsC hu
    · exact ⟨fun u hu ↦ by simpa using hu, fun u hu ↦ by simpa using hu⟩
    · intro g₁ g₂ _ _ ih₁ ih₂
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have h₁ := ih₂.1 _ (ih₁.1 u hu)
        simpa only [mul_inv_rev, mul_assoc] using h₁
      · have h₂ := ih₁.2 _ (ih₂.2 u hu)
        simpa only [mul_inv_rev, mul_assoc] using h₂
    · intro g₀ _ ih
      exact ⟨fun u hu ↦ by simpa using ih.2 u hu, fun u hu ↦ by simpa using ih.1 u hu⟩
  rintro w ⟨x, hx, g, rfl⟩
  exact (hconj g).1 x (Subrack.subset_closure hx)

/-- If `X` generates `G` as a group, then `X` generates `dehnSubquandle G X` as a subquandle of
`Quandle.Conj G` (Dhanwani--Raundal--Singh). -/
theorem closure_eq_dehnSubquandle {G : Type*} [Group G] {X : Set G}
    (hX : Subgroup.closure X = ⊤) :
    Subrack.closure (X : Set (Quandle.Conj G)) = dehnSubquandle G X :=
  closure_eq_dehnSubquandle_of_closure_eq_top Set.Subset.rfl hX

/-- Intrinsic quandle generation of `DehnQuandle G X`: if `S ⊆ X` generates `G` as a group, then
`{u : DehnQuandle G X | (u : G) ∈ X}` generates `DehnQuandle G X` as a quandle. -/
theorem closure_generators_dehnQuandle_eq_top {G : Type*} [Group G] {S X : Set G}
    (hSX : S ⊆ X) (hS : Subgroup.closure S = ⊤) :
    Subrack.closure {u : DehnQuandle G X | (u : G) ∈ X} = ⊤ := by
  let U : Subquandle (DehnQuandle G X) := Subrack.closure {u : DehnQuandle G X | (u : G) ∈ X}
  have hX_le : (X : Set (Quandle.Conj G)) ⊆ U.map (dehnSubquandle G X).subtype := by
    intro x hx
    refine ⟨⟨x, subset_conjugateClosure X hx⟩, Subrack.subset_closure hx, rfl⟩
  have hdehn_le : dehnSubquandle G X ≤ U.map (dehnSubquandle G X).subtype :=
    (closure_eq_dehnSubquandle_of_closure_eq_top hSX hS).symm.le.trans
      (Subrack.closure_le.mpr hX_le)
  rw [eq_top_iff]
  intro w _
  obtain ⟨u, huU, huw⟩ := hdehn_le w.2
  exact Subtype.ext huw ▸ huU

/-! ### Residual Finiteness, Hopficity, and Finite Generation of Quandles -/

/-- A quandle `Q` is residually finite if every pair of distinct elements `x ≠ y` in `Q` can be
separated by a quandle homomorphism `ψ : Q →◃ P` into a finite quandle `P`. -/
class IsResiduallyFiniteQuandle (Q : Type u) [Quandle Q] : Prop where
  /-- Distinct elements of `Q` have distinct images under some homomorphism to a finite quandle. -/
  exists_finite_quandle_hom :
    ∀ ⦃x y : Q⦄, x ≠ y → ∃ (P : Type u) (_ : Quandle P) (_ : Fintype P) (ψ : Q →◃ P), ψ x ≠ ψ y

/-- Characterization of `IsResiduallyFiniteQuandle` via finite separating quotients in the same
universe. -/
@[simp, grind =] theorem isResiduallyFiniteQuandle_iff {Q : Type u} [Quandle Q] :
    IsResiduallyFiniteQuandle Q ↔
      ∀ x y : Q, x ≠ y →
        ∃ (P : Type u) (_ : Quandle P) (_ : Fintype P) (ψ : Q →◃ P), ψ x ≠ ψ y :=
  ⟨fun h _ _ hxy ↦ h.exists_finite_quandle_hom hxy, fun h ↦ ⟨fun _ _ hxy ↦ h _ _ hxy⟩⟩

/-- Transport a `Quandle` structure across an arbitrary bijection `e : P ≃ T`. -/
@[instance_reducible]
private def equivQuandle {P : Type*} {T : Type*} [Quandle P] (e : P ≃ T) : Quandle T where
  act t₁ t₂ := e (e.symm t₁ ◃ e.symm t₂)
  self_distrib {t₁ t₂ t₃} := by
    simp only [Equiv.symm_apply_apply]
    exact congrArg e Shelf.self_distrib
  invAct t₁ t₂ := e (e.symm t₁ ◃⁻¹ e.symm t₂)
  left_inv t₁ t₂ := by simp
  right_inv t₁ t₂ := by simp
  fix {t} := by simp

/-- Universe-independent characterization of `IsResiduallyFiniteQuandle Q` in terms of separating
homomorphisms into `Finite` quandles in any universe `Type v`. -/
theorem isResiduallyFiniteQuandle_iff_forall_finite {Q : Type u} [Quandle Q] :
    IsResiduallyFiniteQuandle Q ↔
      ∀ x y : Q, x ≠ y →
        ∃ (P : Type v) (_ : Quandle P) (_ : Finite P) (ψ : Q →◃ P), ψ x ≠ ψ y := by
  constructor
  · intro h x y hxy
    obtain ⟨P₀, _, _, ψ₀, hψ₀⟩ := h.exists_finite_quandle_hom hxy
    let e : P₀ ≃ ULift.{v} (Fin (Fintype.card P₀)) :=
      (Fintype.equivFin P₀).trans Equiv.ulift.symm
    let instQT : Quandle (ULift.{v} (Fin (Fintype.card P₀))) := equivQuandle e
    let ψ : Q →◃ ULift.{v} (Fin (Fintype.card P₀)) :=
      { toFun := fun q ↦ e (ψ₀ q)
        map_act' := fun {a b} ↦ by
          change e (ψ₀ (a ◃ b)) = e (e.symm (e (ψ₀ a)) ◃ e.symm (e (ψ₀ b)))
          simp [ψ₀.map_act] }
    exact ⟨ULift.{v} (Fin (Fintype.card P₀)), instQT, inferInstance, ψ,
      fun heq ↦ hψ₀ (e.injective heq)⟩
  · intro h
    refine ⟨fun {x y} hxy ↦ ?_⟩
    classical
    obtain ⟨P, _, _, ψ, hψ⟩ := h x y hxy
    have hfinRange : Finite ψ.rackRange := Subtype.finite
    have hfinQuot : Finite (Quotient (Setoid.ker ψ)) :=
      Finite.of_equiv ψ.rackRange (ShelfHom.quotientKerEquivRackRange ψ).toEquiv.symm
    refine ⟨Quotient (Setoid.ker ψ), inferInstance, Fintype.ofFinite (Quotient (Setoid.ker ψ)),
      Shelf.quotientMk (Setoid.ker ψ), ?_⟩
    intro heq
    exact hψ (Quotient.exact heq)

/-- A quandle `Q` is Hopfian if every surjective quandle endomorphism `φ : Q →◃ Q` is injective. -/
class IsHopfianQuandle (Q : Type u) [Quandle Q] : Prop where
  /-- Every surjective endomorphism of a Hopfian quandle is injective. -/
  injective_of_surjective : ∀ ⦃φ : Q →◃ Q⦄, Function.Surjective φ → Function.Injective φ

/-- Characterization of `IsHopfianQuandle` in terms of surjective endomorphisms. -/
@[simp, grind =] theorem isHopfianQuandle_iff {Q : Type u} [Quandle Q] :
    IsHopfianQuandle Q ↔ ∀ φ : Q →◃ Q, Function.Surjective φ → Function.Injective φ :=
  ⟨fun h _ hφ ↦ h.injective_of_surjective hφ, fun h ↦ ⟨fun _ hφ ↦ h _ hφ⟩⟩

/-- Every surjective endomorphism of a Hopfian quandle is bijective. -/
theorem IsHopfianQuandle.bijective_of_surjective {Q : Type*} [Quandle Q] [IsHopfianQuandle Q]
    {φ : Q →◃ Q} (hφ : Function.Surjective φ) : Function.Bijective φ :=
  ⟨IsHopfianQuandle.injective_of_surjective hφ, hφ⟩

/-- A quandle `Q` is Hopfian if and only if every surjective endomorphism `φ : Q →◃ Q` upgrades to
a quandle automorphism `Q ≃◃ Q`. -/
theorem isHopfianQuandle_iff_forall_surjective_automorphism {Q : Type*} [Quandle Q] :
    IsHopfianQuandle Q ↔ ∀ φ : Q →◃ Q, Function.Surjective φ → ∃ e : Q ≃◃ Q, e.toShelfHom = φ := by
  refine ⟨fun _ φ hφ ↦ ⟨ShelfEquiv.ofBijective φ (IsHopfianQuandle.bijective_of_surjective hφ),
    ShelfEquiv.toShelfHom_ofBijective φ _⟩, fun h ↦ ⟨fun φ hφ ↦ ?_⟩⟩
  obtain ⟨e, rfl⟩ := h φ hφ
  exact e.injective

/-- A quandle `Q` is finitely generated if there exists a finite subset `S : Finset Q` whose
subrack closure is `⊤`. -/
class IsFGQuandle (Q : Type u) [Quandle Q] : Prop where
  /-- Existence of a `Finset Q` generating `Q` as a quandle. -/
  out : ∃ S : Finset Q, Subrack.closure (S : Set Q) = ⊤

/-- Characterization of `IsFGQuandle Q` via a generating `Finset Q`. -/
theorem isFGQuandle_iff {Q : Type u} [Quandle Q] :
    IsFGQuandle Q ↔ ∃ S : Finset Q, Subrack.closure (S : Set Q) = ⊤ :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsFGQuandle Q` via a `Set.Finite` generating subset of `Q`. -/
theorem isFGQuandle_iff_exists_finite_set {Q : Type u} [Quandle Q] :
    IsFGQuandle Q ↔ ∃ S : Set Q, S.Finite ∧ Subrack.closure S = ⊤ := by
  rw [isFGQuandle_iff]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨(S : Set Q), S.finite_toSet, hS⟩,
    fun ⟨S, hfin, hS⟩ ↦ ⟨hfin.toFinset, by simpa using hS⟩⟩

/-- Finite generation of quandles descends along surjective quandle homomorphisms. -/
theorem IsFGQuandle.of_surjective {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] [IsFGQuandle Q₁]
    {f : Q₁ →◃ Q₂} (hf : Function.Surjective f) : IsFGQuandle Q₂ := by
  obtain ⟨S, hfin, hS⟩ := isFGQuandle_iff_exists_finite_set.mp ‹IsFGQuandle Q₁›
  refine isFGQuandle_iff_exists_finite_set.mpr ⟨f '' S, hfin.image f, ?_⟩
  rw [eq_top_iff]
  have hle : (⊤ : Subquandle Q₁) ≤ (Subrack.closure (f '' S)).comap f := by
    rw [← hS, Subrack.closure_le]
    intro x hx
    exact Subrack.subset_closure ⟨x, hx, rfl⟩
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  exact hle (Subrack.mem_top x)

/-- Any quandle admitting an injective homomorphism into a residually finite quandle is residually
finite (Bardakov--Singh--Singh). -/
theorem IsResiduallyFiniteQuandle.of_injective {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    [IsResiduallyFiniteQuandle Q₂] {f : Q₁ →◃ Q₂} (hf : Function.Injective f) :
    IsResiduallyFiniteQuandle Q₁ := by
  rw [isResiduallyFiniteQuandle_iff_forall_finite]
  intro x y hxy
  obtain ⟨P, _, _, ψ, hψ⟩ :=
    IsResiduallyFiniteQuandle.exists_finite_quandle_hom (hf.ne hxy)
  exact ⟨P, inferInstance, inferInstance, ψ.comp f, hψ⟩

/-- Residual finiteness of quandles is invariant under quandle isomorphism. -/
theorem ShelfEquiv.isResiduallyFiniteQuandle_iff {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (e : Q₁ ≃◃ Q₂) : IsResiduallyFiniteQuandle Q₁ ↔ IsResiduallyFiniteQuandle Q₂ :=
  ⟨fun _ ↦ IsResiduallyFiniteQuandle.of_injective (f := e.symm.toShelfHom) e.symm.injective,
    fun _ ↦ IsResiduallyFiniteQuandle.of_injective (f := e.toShelfHom) e.injective⟩

/-- Hopficity of quandles is invariant under quandle isomorphism. -/
theorem ShelfEquiv.isHopfianQuandle_iff {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (e : Q₁ ≃◃ Q₂) : IsHopfianQuandle Q₁ ↔ IsHopfianQuandle Q₂ := by
  refine ⟨fun h ↦ ⟨fun φ hφ ↦ ?_⟩, fun h ↦ ⟨fun φ hφ ↦ ?_⟩⟩
  · have hinj : Function.Injective ((e.symm.toShelfHom.comp φ).comp e.toShelfHom) :=
      h.injective_of_surjective (e.symm.surjective.comp (hφ.comp e.surjective))
    exact fun x y hxy ↦ e.symm.injective (hinj (by simp [hxy]))
  · have hinj : Function.Injective ((e.toShelfHom.comp φ).comp e.symm.toShelfHom) :=
      h.injective_of_surjective (e.surjective.comp (hφ.comp e.symm.surjective))
    exact fun x y hxy ↦ e.injective (hinj (by simp [hxy]))

/-- Finite generation of quandles is invariant under quandle isomorphism. -/
theorem ShelfEquiv.isFGQuandle_iff {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (e : Q₁ ≃◃ Q₂) : IsFGQuandle Q₁ ↔ IsFGQuandle Q₂ :=
  ⟨fun _ ↦ IsFGQuandle.of_surjective (f := e.toShelfHom) e.surjective,
    fun _ ↦ IsFGQuandle.of_surjective (f := e.symm.toShelfHom) e.symm.surjective⟩

/-- Every subquandle of a residually finite quandle is residually finite
(Bardakov--Singh--Singh). -/
instance instIsResiduallyFiniteQuandleSubrack {Q : Type*} [Quandle Q]
    [IsResiduallyFiniteQuandle Q] (U : Subquandle Q) : IsResiduallyFiniteQuandle U :=
  IsResiduallyFiniteQuandle.of_injective (f := U.subtype) Subtype.val_injective

/-- Every finite quandle is residually finite. -/
instance instIsResiduallyFiniteQuandleOfFinite {Q : Type*} [Quandle Q] [Finite Q] :
    IsResiduallyFiniteQuandle Q where
  exists_finite_quandle_hom {_ _} hxy := by
    classical
    exact ⟨Q, inferInstance, Fintype.ofFinite Q, ShelfHom.id Q, hxy⟩

/-- Every finite quandle is Hopfian. -/
instance instIsHopfianQuandleOfFinite {Q : Type*} [Quandle Q] [Finite Q] :
    IsHopfianQuandle Q where
  injective_of_surjective _ hφ := Finite.injective_iff_surjective.mpr hφ

/-- Every trivial quandle is residually finite, witnessed by two-valued indicator homomorphisms
into `Shelf.Trivial (ULift Bool)`. -/
theorem isResiduallyFiniteQuandle_of_isTrivial {Q : Type u} [Quandle Q] (h : Shelf.IsTrivial Q) :
    IsResiduallyFiniteQuandle Q where
  exists_finite_quandle_hom {x y} hxy := by
    classical
    let ψ : Q →◃ Shelf.Trivial (ULift.{u} Bool) :=
      { toFun := fun z ↦ Shelf.Trivial.ofVal (ULift.up (decide (z = x)))
        map_act' := fun {u v} ↦ by rw [Shelf.isTrivial_iff.mp h u v]; rfl }
    refine ⟨Shelf.Trivial (ULift.{u} Bool), inferInstance, inferInstance, ψ, fun heq ↦ ?_⟩
    have hbool : decide (x = x) = decide (y = x) :=
      congrArg (fun t ↦ ULift.down t.val) heq
    simp [hxy.symm] at hbool

/-- `Shelf.Trivial X` is residually finite for every type `X`. -/
instance instIsResiduallyFiniteQuandleTrivial (X : Type*) :
    IsResiduallyFiniteQuandle (Shelf.Trivial X) :=
  isResiduallyFiniteQuandle_of_isTrivial (Shelf.Trivial.isTrivial X)

/-- If `G` is a residually finite group, then its conjugation quandle `Quandle.Conj G` is
residually finite (Bardakov--Singh--Singh). -/
instance instIsResiduallyFiniteQuandleConj {G : Type u} [Group G] [Group.ResiduallyFinite G] :
    IsResiduallyFiniteQuandle (Quandle.Conj G) where
  exists_finite_quandle_hom {x y} hxy := by
    obtain ⟨H, instGH, instFH, φ, hφ⟩ :=
      (Group.residuallyFinite_iff_forall_exists_fintype_monoidHom G).mp inferInstance
        ((x : G) * (y : G)⁻¹) (fun h ↦ hxy (mul_inv_eq_one.mp h))
    refine ⟨Quandle.Conj H, inferInstance, instFH, Quandle.Conj.map φ, fun heq ↦ hφ ?_⟩
    have hφxy : φ x = φ y := heq
    rw [map_mul, map_inv, hφxy, mul_inv_cancel]

/-- **Mal'cev's theorem for quandles** (Bardakov--Singh--Singh): every finitely generated
residually finite quandle is Hopfian. -/
theorem isHopfianQuandle_of_isFGQuandle_of_isResiduallyFiniteQuandle {Q : Type*} [Quandle Q]
    [IsFGQuandle Q] [IsResiduallyFiniteQuandle Q] : IsHopfianQuandle Q where
  injective_of_surjective φ hφ x y hφxy := by
    by_contra hxy
    obtain ⟨S, hS⟩ := IsFGQuandle.out (Q := Q)
    obtain ⟨P, _, _, ψ, hψ⟩ := IsResiduallyFiniteQuandle.exists_finite_quandle_hom hxy
    let res : (Q →◃ P) → (S → P) := fun f s ↦ f s.1
    have hres_inj : Function.Injective res := by
      intro f₁ f₂ hf
      let E : Subquandle Q :=
        { carrier := {z : Q | f₁ z = f₂ z}
          act_mem' := fun {u v} (hu : f₁ u = f₂ u) (hv : f₁ v = f₂ v) ↦ by
            change f₁ (u ◃ v) = f₂ (u ◃ v)
            rw [f₁.map_act, f₂.map_act, hu, hv]
          invAct_mem' := fun {u v} (hu : f₁ u = f₂ u) (hv : f₁ v = f₂ v) ↦ by
            change f₁ (u ◃⁻¹ v) = f₂ (u ◃⁻¹ v)
            rw [f₁.map_invAct, f₂.map_invAct, hu, hv] }
      have htop : (⊤ : Subquandle Q) ≤ E := by
        rw [← hS, Subrack.closure_le]
        intro s hs
        exact congrFun hf ⟨s, hs⟩
      ext z
      exact htop (Subrack.mem_top z)
    have : Finite (Q →◃ P) := Finite.of_injective res hres_inj
    let precomp : (Q →◃ P) → (Q →◃ P) := fun g ↦ g.comp φ
    have hpre_inj : Function.Injective precomp := by
      intro g₁ g₂ hg
      ext z
      obtain ⟨w, rfl⟩ := hφ z
      exact DFunLike.congr_fun hg w
    obtain ⟨h, hh⟩ := Finite.surjective_of_injective hpre_inj ψ
    have hψ_eq : ψ x = ψ y := by
      rw [← hh]
      change h (φ x) = h (φ y)
      rw [hφxy]
    exact hψ hψ_eq

/-- Every finitely generated residually finite quandle is Hopfian (instance form). -/
instance (priority := 100) instIsHopfianQuandleOfFGResiduallyFinite {Q : Type*} [Quandle Q]
    [IsFGQuandle Q] [IsResiduallyFiniteQuandle Q] : IsHopfianQuandle Q :=
  isHopfianQuandle_of_isFGQuandle_of_isResiduallyFiniteQuandle

/-- If `X` is a finite subset of `G` containing a group-generating subset `S ⊆ X`, then the Dehn
quandle `DehnQuandle G X` is finitely generated. -/
theorem isFGQuandle_dehnQuandle_of_closure_eq_top {G : Type*} [Group G] {S X : Set G}
    (hSX : S ⊆ X) (hS : Subgroup.closure S = ⊤) (hX : X.Finite) :
    IsFGQuandle (DehnQuandle G X) :=
  isFGQuandle_iff_exists_finite_set.mpr
    ⟨{u : DehnQuandle G X | (u : G) ∈ X}, hX.preimage Subtype.val_injective.injOn,
      closure_generators_dehnQuandle_eq_top hSX hS⟩

/-! ### Infinite-Generation Criterion via Trivial Quotients and Abelianization -/

/-- In a trivial rack `T`, every subset `A : Set T` is already closed under `◃` and `◃⁻¹`, so its
subrack closure equals `A`. -/
theorem closure_eq_self_of_isTrivial {T : Type*} [Rack T] (hT : Shelf.IsTrivial T) (A : Set T) :
    (Subrack.closure A : Set T) = A := by
  let U : Subrack T :=
    { carrier := A
      act_mem' := fun {x y} _ hy ↦ by rwa [Shelf.isTrivial_iff.mp hT x y]
      invAct_mem' := fun {x y} _ hy ↦ by rwa [Rack.isTrivial_iff_invAct.mp hT x y] }
  exact Set.Subset.antisymm (Subrack.closure_le (U := U).mpr Set.Subset.rfl) Subrack.subset_closure

/-- Any trivial quandle receiving a surjective homomorphism from a finitely generated quandle is
finite. -/
theorem finite_of_surjective_isTrivial_of_isFGQuandle {Q T : Type*} [Quandle Q] [Quandle T]
    [IsFGQuandle Q] (hT : Shelf.IsTrivial T) {f : Q →◃ T} (hf : Function.Surjective f) :
    Finite T := by
  have : IsFGQuandle T := IsFGQuandle.of_surjective hf
  obtain ⟨S, hS⟩ := IsFGQuandle.out (Q := T)
  have huniv : (S : Set T) = Set.univ := by
    rw [← closure_eq_self_of_isTrivial hT (S : Set T), hS, Subrack.coe_top]
  exact Set.finite_univ_iff.mp (huniv ▸ S.finite_toSet)

/-- The universal trivialization `Rack.Trivialization Q` of any finitely generated quandle `Q` is
finite. -/
theorem finite_trivialization_of_isFGQuandle (Q : Type*) [Quandle Q] [IsFGQuandle Q] :
    Finite (Rack.Trivialization Q) :=
  finite_of_surjective_isTrivial_of_isFGQuandle (Rack.isTrivial_trivialization Q)
    (Rack.surjective_toTrivialization Q)

/-- If a group `G` admits a surjective group homomorphism onto an infinite commutative group `A`,
then its conjugation quandle `Quandle.Conj G` is not finitely generated. -/
theorem not_isFGQuandle_conj_of_surjective_commGroup {G A : Type*} [Group G] [CommGroup A]
    [Infinite A] {φ : G →* A} (hφ : Function.Surjective φ) :
    ¬ IsFGQuandle (Quandle.Conj G) := by
  intro _
  have : Finite A :=
    finite_of_surjective_isTrivial_of_isFGQuandle (isTrivial_conj_of_commGroup A)
      (f := Quandle.Conj.map φ) hφ
  exact not_finite A

/-- If the abelianization `Group.Abelianization G` of a group `G` is infinite, then the conjugation
quandle `Quandle.Conj G` is infinitely generated. -/
theorem not_isFGQuandle_conj_of_infinite_abelianization (G : Type*) [Group G]
    [Infinite (Group.Abelianization G)] : ¬ IsFGQuandle (Quandle.Conj G) :=
  not_isFGQuandle_conj_of_surjective_commGroup (A := Group.Abelianization G)
    (φ := Group.Abelianization.of)
    (fun q ↦ QuotientGroup.induction_on q fun g ↦ ⟨g, rfl⟩)

/-! ### Hopficity of Conjugation Quandles vs. Underlying Groups -/

/-- If the conjugation quandle `Quandle.Conj G` of a group `G` is Hopfian, then `G` is a Hopfian
group. -/
theorem group_isHopfian_of_isHopfianQuandle_conj {G : Type*} [Group G]
    (h : IsHopfianQuandle (Quandle.Conj G)) : Group.IsHopfian G where
  injective_of_surjective ψ hψ := h.injective_of_surjective (φ := Quandle.Conj.map ψ) hψ

/-- Contrapositive of `group_isHopfian_of_isHopfianQuandle_conj`: if `G` is a non-Hopfian group,
then `Quandle.Conj G` is a non-Hopfian quandle. -/
theorem not_isHopfianQuandle_conj_of_not_group_isHopfian {G : Type*} [Group G]
    (h : ¬ Group.IsHopfian G) : ¬ IsHopfianQuandle (Quandle.Conj G) :=
  mt group_isHopfian_of_isHopfianQuandle_conj h

/-- Shift-toward-zero map on `ℤ` (`0 ↦ 0`, `n ↦ n - 1` for `n > 0`, `-n ↦ -n + 1` for `n > 0`),
realizing the paper's surjective non-injective endomorphism on infinite cyclic conjugation
quandles. -/
private def intShiftTowardZero (k : ℤ) : ℤ :=
  if 0 < k then k - 1 else if k < 0 then k + 1 else 0

private lemma surjective_intShiftTowardZero : Function.Surjective intShiftTowardZero := by
  intro m
  by_cases hm : 0 ≤ m
  · refine ⟨m + 1, ?_⟩
    dsimp only [intShiftTowardZero]
    split_ifs <;> omega
  · refine ⟨m - 1, ?_⟩
    dsimp only [intShiftTowardZero]
    split_ifs <;> omega

/-- Canonical group isomorphism `Multiplicative ℤ ≃* G` sending `ofAdd k ↦ a ^ k` for an infinite
cyclic group `G` generated by `a`. -/
private noncomputable def infiniteCyclicEquiv {G : Type*} [Group G] [Infinite G] {a : G}
    (ha : Subgroup.zpowers a = ⊤) : Multiplicative ℤ ≃* G := by
  let f : Multiplicative ℤ →* G :=
    { toFun := fun k ↦ a ^ Multiplicative.toAdd k
      map_one' := zpow_zero a
      map_mul' := fun x y ↦ zpow_add a (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  have hsurj : Function.Surjective f := fun g ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha.symm ▸ Subgroup.mem_top g)
    exact ⟨Multiplicative.ofAdd k, rfl⟩
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    by_contra hx_ne
    let n : ℤ := Multiplicative.toAdd x
    have hn_ne : n ≠ 0 := fun h0 ↦ hx_ne (Multiplicative.toAdd.injective h0)
    have han : a ^ n = 1 := hx
    let M : ℕ := n.natAbs
    have hM_pos : 0 < M := Int.natAbs_pos.mpr hn_ne
    have haM : a ^ (M : ℤ) = 1 := by
      rcases Int.natAbs_eq n with hEq | hEq
      · exact hEq ▸ han
      · have hneg : (M : ℤ) = -n := by omega
        rw [hneg, zpow_neg, han, inv_one]
    have hfin_surj : Function.Surjective (fun i : Fin M ↦ a ^ (i.1 : ℤ)) := by
      intro g
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha.symm ▸ Subgroup.mem_top g)
      have hm_pos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM_pos
      have hnonneg : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k hm_pos.ne'
      have hlt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k hm_pos
      refine ⟨⟨(k % (M : ℤ)).toNat, ?_⟩, ?_⟩
      · omega
      · have htoNat : ((k % (M : ℤ)).toNat : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg hnonneg
        calc
          a ^ (((k % (M : ℤ)).toNat : ℤ))
            = a ^ (k % (M : ℤ)) * (a ^ (M : ℤ)) ^ (k / (M : ℤ)) := by
                rw [htoNat, haM, one_zpow, mul_one]
          _ = a ^ (k % (M : ℤ) + (M : ℤ) * (k / (M : ℤ))) := by
                rw [zpow_add, zpow_mul]
          _ = a ^ k := by rw [Int.emod_add_mul_ediv]
    have : Finite G := Finite.of_surjective _ hfin_surj
    exact not_finite G
  exact MulEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Concrete infinite cyclic separation on `Multiplicative ℤ`: the conjugation quandle
`Quandle.Conj (Multiplicative ℤ)` is non-Hopfian, whereas the underlying group `Multiplicative ℤ`
is Hopfian. -/
theorem not_isHopfianQuandle_conj_multiplicative_int :
    ¬ IsHopfianQuandle (Quandle.Conj (Multiplicative ℤ)) ∧
      Group.IsHopfian (Multiplicative ℤ) := by
  refine ⟨fun hHopf ↦ ?_, Group.isHopfian_multiplicative_int⟩
  let φ : Quandle.Conj (Multiplicative ℤ) →◃ Quandle.Conj (Multiplicative ℤ) :=
    shelfHomOfIsTrivial (isTrivial_conj_of_commGroup (Multiplicative ℤ))
      (fun x ↦ Multiplicative.ofAdd (intShiftTowardZero (Multiplicative.toAdd x)))
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨k, hk⟩ := surjective_intShiftTowardZero (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd k, Multiplicative.toAdd.injective (by simpa [φ] using hk)⟩
  have hinj := hHopf.injective_of_surjective hsurj
  have h01 : φ (Multiplicative.ofAdd 0) = φ (Multiplicative.ofAdd 1) := by
    simp [φ, intShiftTowardZero]
  have heq : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd (hinj h01)
  omega

/-- For any infinite cyclic group `G = ⟨a⟩` generated by `a`, the conjugation quandle
`Quandle.Conj G` is non-Hopfian, whereas the underlying group `G` is Hopfian. -/
theorem not_isHopfianQuandle_conj_and_group_isHopfian_of_infinite_cyclic
    {G : Type*} [Group G] [Infinite G] {a : G} (ha : Subgroup.zpowers a = ⊤) :
    ¬ IsHopfianQuandle (Quandle.Conj G) ∧ Group.IsHopfian G := by
  let e : Multiplicative ℤ ≃* G := infiniteCyclicEquiv ha
  exact ⟨fun hG ↦ not_isHopfianQuandle_conj_multiplicative_int.1
      ((ShelfEquiv.isHopfianQuandle_iff (conjMulEquiv e)).mpr hG),
    (MulEquiv.isHopfian_iff e).mp Group.isHopfian_multiplicative_int⟩

/-- `Quandle.Conj (Multiplicative ℤ)` is infinitely generated, residually finite, and non-Hopfian,
demonstrating that finite generation cannot be omitted from Mal'cev's theorem for quandles. -/
theorem conj_multiplicative_int_infinitely_generated_residuallyFinite_not_hopfian :
    ¬ IsFGQuandle (Quandle.Conj (Multiplicative ℤ)) ∧
      IsResiduallyFiniteQuandle (Quandle.Conj (Multiplicative ℤ)) ∧
      ¬ IsHopfianQuandle (Quandle.Conj (Multiplicative ℤ)) :=
  ⟨not_isFGQuandle_conj_of_surjective_commGroup (A := Multiplicative ℤ)
      (φ := MonoidHom.id (Multiplicative ℤ)) Function.surjective_id,
    inferInstance,
    not_isHopfianQuandle_conj_multiplicative_int.1⟩

end Papers.arxiv_2411_12475

end
