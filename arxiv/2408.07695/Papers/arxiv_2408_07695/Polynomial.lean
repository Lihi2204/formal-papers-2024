module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Bondarenko, Jose Ceniceros,
   Mohamed Elhamdadi, Brooke Jones, "Generalized Quandle Polynomials and Their Applications to
   Stuquandles, Stuck Links, and RNA Folding", arXiv:2408.07695,
   https://arxiv.org/abs/2408.07695. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07695.Stuquandle
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quandle Polynomials, Stuquandle Polynomials, and Substuquandle Polynomial Invariants

This module formalizes Sections 5 and 6 of Bondarenko, Ceniceros, Elhamdadi, and Jones
(`arXiv:2408.07695`): the classical quandle and subquandle polynomials, their multiset and
formal-exponential invariants, the generalized stuquandle polynomial `stqp(X)` and its
isomorphism invariance, the substuquandle polynomial `Sstqp(S ⊂ X)`, the substuquandle polynomial
invariants `Φ_{Sstqp}` and `ϕ_{Sstqp}` (including isomorphism invariance and enhancement of the
stuquandle counting invariant), and the explicit distinguishing calculations on `ℤ/4ℤ`.

As in `Papers.arxiv_2408_07695.Stuquandle`, the paper's right-action quandle operation $x \ast y$
corresponds to Mathlib's left-action notation `y ◃ x`, and the five binary operations
$(*, R_1, R_2, R_3, R_4)$ are uniformly indexed by `Stuquandle.op (i : Fin 5) x y`.

## Main declarations

- `Papers.arxiv_2408_07695.quandleColSet`, `Papers.arxiv_2408_07695.quandleRowSet`,
  `Papers.arxiv_2408_07695.quandleColCount`, `Papers.arxiv_2408_07695.quandleRowCount`,
  `Papers.arxiv_2408_07695.quandlePoly`, `Papers.arxiv_2408_07695.subquandlePoly`,
  `Papers.arxiv_2408_07695.subquandlePolyMultiset`,
  `Papers.arxiv_2408_07695.subquandlePolyForm`: quandle and subquandle polynomials and their
  isomorphism-invariant multiset and formal-exponential invariants.
- `Papers.arxiv_2408_07695.stuquandleColSet`, `Papers.arxiv_2408_07695.stuquandleRowSet`,
  `Papers.arxiv_2408_07695.stuquandleColCount`, `Papers.arxiv_2408_07695.stuquandleRowCount`,
  `Papers.arxiv_2408_07695.stuquandlePoly`: the 10-variable stuquandle polynomial `stqp(X)` in
  `MvPolynomial (Fin 5 × Bool) ℤ`.
- `Papers.arxiv_2408_07695.stuquandlePoly_eq_of_equiv`: isomorphism invariance of the
  stuquandle polynomial.
- `Papers.arxiv_2408_07695.substuquandlePoly`,
  `Papers.arxiv_2408_07695.substuquandlePolyMultiset`,
  `Papers.arxiv_2408_07695.substuquandlePolyForm`: the substuquandle polynomial `Sstqp(S ⊂ X)`
  and the multiset/polynomial-form invariants `Φ_{Sstqp}` and `ϕ_{Sstqp}`, with isomorphism
  invariance and counting-invariant enhancement theorems.
- `Papers.arxiv_2408_07695.example64X1`, `Papers.arxiv_2408_07695.example64X2`,
  `Papers.arxiv_2408_07695.example65Sub`: explicit `ℤ/4ℤ` stuquandles distinguished by `stqp`
  and the substuquandle `{1, 3} ⊂ X₁`.

## Source correspondence

`main.tex` (`arXiv:2408.07695`, Sections 5 and 6):
- Section 5:
  - Definition 5.1: `quandleColSet`, `quandleRowSet`, `quandleColCount`, `quandleRowCount`,
    `qpS`, `qpT`, `quandlePolyTerm`, `quandlePoly`.
  - Definition 5.2: `subquandlePoly`, `subquandlePoly_top`.
  - Definition 5.3: `subquandlePolyMultiset`, `subquandlePolyForm`,
    `subquandlePolyMultiset_eq_of_equiv`, `subquandlePolyForm_eq_of_equiv`.
- Section 6:
  - Definition 6.1: `stuquandleColSet`, `stuquandleRowSet`, `stuquandleColCount`,
    `stuquandleRowCount`, `stqpS`, `stqpT`, `stuquandlePolyTerm`, `stuquandlePoly`.
  - Proposition 6.2: `stuquandleColCount_map_equiv`,
    `stuquandleRowCount_map_equiv`, `stuquandlePoly_eq_of_equiv`.
  - Definition 6.3: `substuquandlePoly`, `substuquandlePoly_top`.
  - Example 6.4: `example64X1`, `example64X2`,
    `stuquandlePoly_example64X1`, `stuquandlePoly_example64X2`, `example64_stuquandlePoly_ne`,
    `example64_not_isomorphic`.
  - Example 6.5: `example65Sub`, `substuquandlePoly_example65Sub`.
  - Definition 6.6: `substuquandlePolyMultiset`, `substuquandlePolyForm`,
    `substuquandlePolyMultiset_eq_of_equiv`, `substuquandlePolyForm_eq_of_equiv`,
    `card_substuquandlePolyMultiset`, `sum_substuquandlePolyForm`.

## Formalization Notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2408_07695

/-! ### Quandle Polynomial and Subquandle Polynomial -/

section QuandlePolynomial

variable {Q Q' : Type*} [Quandle Q] [Quandle Q']

/-- The column-stabilizer set `C(x) = {y ∈ Q | y * x = y}` (in Mathlib notation, `x ◃ y = y`)
of elements on which `x` acts trivially. -/
def quandleColSet (x : Q) : Set Q := {y : Q | x ◃ y = y}

/-- The row-stabilizer set `R(x) = {y ∈ Q | x * y = x}` (in Mathlib notation, `y ◃ x = x`)
of elements that act trivially on `x`. -/
def quandleRowSet (x : Q) : Set Q := {y : Q | y ◃ x = x}

/-- Membership characterization for `quandleColSet`. -/
@[simp, grind =] theorem mem_quandleColSet {x y : Q} : y ∈ quandleColSet x ↔ x ◃ y = y := by
  rfl

/-- Membership characterization for `quandleRowSet`. -/
@[simp, grind =] theorem mem_quandleRowSet {x y : Q} : y ∈ quandleRowSet x ↔ y ◃ x = x := by
  rfl

/-- The column count `c(x) = |C(x)|` of an element `x` in a quandle `Q`. -/
noncomputable def quandleColCount (x : Q) : ℕ := (quandleColSet x).ncard

/-- The row count `r(x) = |R(x)|` of an element `x` in a quandle `Q`. -/
noncomputable def quandleRowCount (x : Q) : ℕ := (quandleRowSet x).ncard

/-- Definitional unfolding of `quandleColCount`. -/
theorem quandleColCount_def (x : Q) : quandleColCount x = (quandleColSet x).ncard := by rfl

/-- Definitional unfolding of `quandleRowCount`. -/
theorem quandleRowCount_def (x : Q) : quandleRowCount x = (quandleRowSet x).ncard := by rfl

/-- Computable `Finset.card` formula for `quandleColCount` on a finite decidable quandle. -/
theorem quandleColCount_eq_card_filter [Fintype Q] [DecidableEq Q] (x : Q) :
    quandleColCount x = (Finset.univ.filter (fun y : Q ↦ x ◃ y = y)).card := by
  rw [quandleColCount_def, Set.ncard_eq_toFinset_card (quandleColSet x) (Set.toFinite _)]
  congr 1
  ext y
  simp

/-- Computable `Finset.card` formula for `quandleRowCount` on a finite decidable quandle. -/
theorem quandleRowCount_eq_card_filter [Fintype Q] [DecidableEq Q] (x : Q) :
    quandleRowCount x = (Finset.univ.filter (fun y : Q ↦ y ◃ x = x)).card := by
  rw [quandleRowCount_def, Set.ncard_eq_toFinset_card (quandleRowSet x) (Set.toFinite _)]
  congr 1
  ext y
  simp

private theorem quandleColCount_le_map_equiv [Finite Q'] (e : Q ≃◃ Q') (x : Q) :
    quandleColCount x ≤ quandleColCount (e x) := by
  rw [quandleColCount_def, quandleColCount_def,
    ← Set.ncard_image_of_injective (quandleColSet x) e.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_quandleColSet] at hy ⊢
  rw [← e.map_act, hy]

private theorem quandleRowCount_le_map_equiv [Finite Q'] (e : Q ≃◃ Q') (x : Q) :
    quandleRowCount x ≤ quandleRowCount (e x) := by
  rw [quandleRowCount_def, quandleRowCount_def,
    ← Set.ncard_image_of_injective (quandleRowSet x) e.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_quandleRowSet] at hy ⊢
  rw [← e.map_act, hy]

/-- A quandle isomorphism preserves column counts: `c(e x) = c(x)`. -/
theorem quandleColCount_map_equiv [Finite Q] [Finite Q'] (e : Q ≃◃ Q') (x : Q) :
    quandleColCount (e x) = quandleColCount x := by
  refine le_antisymm ?_ (quandleColCount_le_map_equiv e x)
  have h := quandleColCount_le_map_equiv e.symm (e x)
  simpa using h

/-- A quandle isomorphism preserves row counts: `r(e x) = r(x)`. -/
theorem quandleRowCount_map_equiv [Finite Q] [Finite Q'] (e : Q ≃◃ Q') (x : Q) :
    quandleRowCount (e x) = quandleRowCount x := by
  refine le_antisymm ?_ (quandleRowCount_le_map_equiv e x)
  have h := quandleRowCount_le_map_equiv e.symm (e x)
  simpa using h

/-- The indeterminate `s` in `ℤ[s, t] = MvPolynomial (Fin 2) ℤ`. -/
noncomputable def qpS : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0

/-- The indeterminate `t` in `ℤ[s, t] = MvPolynomial (Fin 2) ℤ`. -/
noncomputable def qpT : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

/-- Definitional unfolding of `qpS`. -/
theorem qpS_def : qpS = MvPolynomial.X 0 := by rfl

/-- Definitional unfolding of `qpT`. -/
theorem qpT_def : qpT = MvPolynomial.X 1 := by rfl

/-- The monomial contribution `s^{r(x)} t^{c(x)}` of an element `x` to the quandle polynomial. -/
noncomputable def quandlePolyTerm (x : Q) : MvPolynomial (Fin 2) ℤ :=
  qpS ^ quandleRowCount x * qpT ^ quandleColCount x

/-- Definitional unfolding of `quandlePolyTerm`. -/
theorem quandlePolyTerm_def (x : Q) :
    quandlePolyTerm x = qpS ^ quandleRowCount x * qpT ^ quandleColCount x := by rfl

/-- A quandle isomorphism preserves the monomial term `s^{r(x)} t^{c(x)}`. -/
theorem quandlePolyTerm_map_equiv [Finite Q] [Finite Q'] (e : Q ≃◃ Q') (x : Q) :
    quandlePolyTerm (e x) = quandlePolyTerm x := by
  rw [quandlePolyTerm_def, quandlePolyTerm_def,
    quandleRowCount_map_equiv e x, quandleColCount_map_equiv e x]

end QuandlePolynomial

/-- The quandle polynomial `qp_Q(s, t) = ∑ x ∈ Q, s^{r(x)} t^{c(x)}` of a finite quandle `Q`. -/
noncomputable def quandlePoly (Q : Type*) [Quandle Q] [Fintype Q] : MvPolynomial (Fin 2) ℤ :=
  ∑ x : Q, quandlePolyTerm x

/-- Definitional unfolding of `quandlePoly`. -/
theorem quandlePoly_def (Q : Type*) [Quandle Q] [Fintype Q] :
    quandlePoly Q = ∑ x : Q, quandlePolyTerm x := by rfl

section QuandlePolynomial

variable {Q Q' : Type*} [Quandle Q] [Quandle Q']

/-- Isomorphic finite quandles have equal quandle polynomials. -/
theorem quandlePoly_eq_of_equiv [Fintype Q] [Fintype Q'] (e : Q ≃◃ Q') :
    quandlePoly Q = quandlePoly Q' := by
  rw [quandlePoly_def, quandlePoly_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ (quandlePolyTerm_map_equiv e x).symm

/-- The subquandle polynomial `qp_{S ⊂ Q}(s, t) = ∑ x ∈ S, s^{r(x)} t^{c(x)}` of a subquandle
`S` of a finite quandle `Q`, with row and column counts taken inside the ambient quandle `Q`. -/
noncomputable def subquandlePoly [Fintype Q] (S : Subquandle Q) : MvPolynomial (Fin 2) ℤ :=
  ∑ x ∈ (Set.toFinite (S : Set Q)).toFinset, quandlePolyTerm x

/-- Definitional unfolding of `subquandlePoly`. -/
theorem subquandlePoly_def [Fintype Q] (S : Subquandle Q) :
    subquandlePoly S = ∑ x ∈ (Set.toFinite (S : Set Q)).toFinset, quandlePolyTerm x := by rfl

/-- Rewriting `subquandlePoly` as a sum over any finset with the same membership as `S`. -/
theorem subquandlePoly_eq_sum_finset [Fintype Q] (S : Subquandle Q) (s : Finset Q)
    (hs : ∀ x : Q, x ∈ s ↔ x ∈ S) :
    subquandlePoly S = ∑ x ∈ s, quandlePolyTerm x := by
  rw [subquandlePoly_def]
  congr 1
  ext x
  simp [hs]

/-- Computable `Finset.filter` formula for `subquandlePoly`. -/
theorem subquandlePoly_eq_sum_filter [Fintype Q] (S : Subquandle Q) [DecidablePred (· ∈ S)] :
    subquandlePoly S = ∑ x ∈ Finset.univ.filter (· ∈ S), quandlePolyTerm x :=
  subquandlePoly_eq_sum_finset S _ fun x ↦ by simp

/-- The subquandle polynomial of the top subquandle `⊤` equals the quandle polynomial `qp_Q`. -/
@[simp] theorem subquandlePoly_top [Fintype Q] :
    subquandlePoly (⊤ : Subquandle Q) = quandlePoly Q := by
  rw [subquandlePoly_eq_sum_finset (⊤ : Subquandle Q) Finset.univ (fun _ ↦ by simp),
    quandlePoly_def]

/-- The subquandle polynomial of the empty subquandle `⊥` is `0`. -/
@[simp] theorem subquandlePoly_bot [Fintype Q] :
    subquandlePoly (⊥ : Subquandle Q) = 0 := by
  rw [subquandlePoly_eq_sum_finset (⊥ : Subquandle Q) ∅ (fun _ ↦ by simp)]
  simp

private def shelfHomPrecompEquiv {Q₀ Q₁ T : Type*} [Quandle Q₀] [Quandle Q₁] [Quandle T]
    (e : Q₀ ≃◃ Q₁) : (Q₁ →◃ T) ≃ (Q₀ →◃ T) where
  toFun f := f.comp e.toShelfHom
  invFun g := g.comp e.symm.toShelfHom
  left_inv f := by
    ext x
    change f (e (e.symm x)) = f x
    rw [e.apply_symm_apply]
  right_inv g := by
    ext x
    change g (e.symm (e x)) = g x
    rw [e.symm_apply_apply]

private theorem rackRange_comp_equiv {Q₀ Q₁ T : Type*} [Quandle Q₀] [Quandle Q₁] [Quandle T]
    (f : Q₁ →◃ T) (e : Q₀ ≃◃ Q₁) :
    (f.comp e.toShelfHom).rackRange = f.rackRange := by
  ext t
  simp only [ShelfHom.mem_rackRange]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.symm y, by change f (e (e.symm y)) = f y; rw [e.apply_symm_apply]⟩

/-- The subquandle polynomial multiset invariant
`Φ_{qp}(Q₀, T) = { qp_{Im(f) ⊂ T}(s, t) | f ∈ Hom(Q₀, T) }`. -/
noncomputable def subquandlePolyMultiset (Q₀ T : Type*) [Quandle Q₀] [Quandle T] [Fintype T]
    [Fintype (Q₀ →◃ T)] : Multiset (MvPolynomial (Fin 2) ℤ) :=
  Finset.univ.val.map fun f : Q₀ →◃ T ↦ subquandlePoly f.rackRange

/-- Definitional unfolding of `subquandlePolyMultiset`. -/
theorem subquandlePolyMultiset_def (Q₀ T : Type*) [Quandle Q₀] [Quandle T] [Fintype T]
    [Fintype (Q₀ →◃ T)] :
    subquandlePolyMultiset Q₀ T =
      Finset.univ.val.map fun f : Q₀ →◃ T ↦ subquandlePoly f.rackRange := by rfl

/-- The polynomial-style form of the subquandle polynomial invariant,
`ϕ_{qp}(Q₀, T) = ∑ f ∈ Hom(Q₀, T), u^{qp_{Im(f) ⊂ T}(s, t)}`, modeled in
`AddMonoidAlgebra ℤ (MvPolynomial (Fin 2) ℤ)` where `AddMonoidAlgebra.single P 1` represents
`u^P`. -/
noncomputable def subquandlePolyForm (Q₀ T : Type*) [Quandle Q₀] [Quandle T] [Fintype T]
    [Fintype (Q₀ →◃ T)] : AddMonoidAlgebra ℤ (MvPolynomial (Fin 2) ℤ) :=
  ∑ f : Q₀ →◃ T, AddMonoidAlgebra.single (subquandlePoly f.rackRange) 1

/-- Definitional unfolding of `subquandlePolyForm`. -/
theorem subquandlePolyForm_def (Q₀ T : Type*) [Quandle Q₀] [Quandle T] [Fintype T]
    [Fintype (Q₀ →◃ T)] :
    subquandlePolyForm Q₀ T =
      ∑ f : Q₀ →◃ T, AddMonoidAlgebra.single (subquandlePoly f.rackRange) 1 := by rfl

private theorem univ_val_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (Finset.univ : Finset α).val.map e = (Finset.univ : Finset β).val := by
  have hfin : Finset.univ.map e.toEmbedding = (Finset.univ : Finset β) := by
    ext b
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨e.symm b, e.apply_symm_apply b⟩
  have hval := congrArg Finset.val hfin
  rw [Finset.map_val] at hval
  exact hval

/-- Isomorphism invariance of `subquandlePolyMultiset` in the domain quandle. -/
theorem subquandlePolyMultiset_eq_of_equiv {Q₀ Q₁ : Type*} [Quandle Q₀] [Quandle Q₁]
    (e : Q₀ ≃◃ Q₁) (T : Type*) [Quandle T] [Fintype T]
    [Fintype (Q₀ →◃ T)] [Fintype (Q₁ →◃ T)] :
    subquandlePolyMultiset Q₀ T = subquandlePolyMultiset Q₁ T := by
  rw [subquandlePolyMultiset_def, subquandlePolyMultiset_def,
    ← univ_val_map_equiv (shelfHomPrecompEquiv e), Multiset.map_map]
  refine Multiset.map_congr rfl fun f _ ↦ ?_
  dsimp [shelfHomPrecompEquiv]
  rw [rackRange_comp_equiv]

/-- Isomorphism invariance of `subquandlePolyForm` in the domain quandle. -/
theorem subquandlePolyForm_eq_of_equiv {Q₀ Q₁ : Type*} [Quandle Q₀] [Quandle Q₁]
    (e : Q₀ ≃◃ Q₁) (T : Type*) [Quandle T] [Fintype T]
    [Fintype (Q₀ →◃ T)] [Fintype (Q₁ →◃ T)] :
    subquandlePolyForm Q₀ T = subquandlePolyForm Q₁ T := by
  rw [subquandlePolyForm_def, subquandlePolyForm_def]
  symm
  refine Fintype.sum_equiv (shelfHomPrecompEquiv e) _ _ fun f ↦ ?_
  dsimp [shelfHomPrecompEquiv]
  rw [rackRange_comp_equiv]

end QuandlePolynomial

/-! ### Generalized Stuquandle Polynomial and Substuquandle Polynomial -/

section StuquandlePolynomial

variable {X Y : Type*} [Stuquandle X] [Stuquandle Y]

/-- The `i`-th column-stabilizer set `C^{i+1}(x) = {y ∈ X | op_i(y, x) = y}` of an element `x`
in an oriented stuquandle `X`, where `op 0` is `x * y = y ◃ x` and `op 1..4` are `R₁..R₄`. -/
def stuquandleColSet (i : Fin 5) (x : X) : Set X :=
  {y : X | Stuquandle.op i y x = y}

/-- The `i`-th row-stabilizer set `R^{i+1}(x) = {y ∈ X | op_i(x, y) = x}` of an element `x`
in an oriented stuquandle `X`, where `op 0` is `x * y = y ◃ x` and `op 1..4` are `R₁..R₄`. -/
def stuquandleRowSet (i : Fin 5) (x : X) : Set X :=
  {y : X | Stuquandle.op i x y = x}

/-- Membership characterization for `stuquandleColSet`. -/
@[simp, grind =] theorem mem_stuquandleColSet {i : Fin 5} {x y : X} :
    y ∈ stuquandleColSet i x ↔ Stuquandle.op i y x = y := by rfl

/-- Membership characterization for `stuquandleRowSet`. -/
@[simp, grind =] theorem mem_stuquandleRowSet {i : Fin 5} {x y : X} :
    y ∈ stuquandleRowSet i x ↔ Stuquandle.op i x y = x := by rfl

/-- At index `0`, `stuquandleColSet 0 x` agrees with `quandleColSet x`. -/
@[simp] theorem stuquandleColSet_zero (x : X) : stuquandleColSet 0 x = quandleColSet x := by
  ext y; simp

/-- At index `0`, `stuquandleRowSet 0 x` agrees with `quandleRowSet x`. -/
@[simp] theorem stuquandleRowSet_zero (x : X) : stuquandleRowSet 0 x = quandleRowSet x := by
  ext y; simp

/-- The `i`-th column count `c^{i+1}(x) = |C^{i+1}(x)|` of an element `x` in a stuquandle `X`. -/
noncomputable def stuquandleColCount (i : Fin 5) (x : X) : ℕ :=
  (stuquandleColSet i x).ncard

/-- The `i`-th row count `r^{i+1}(x) = |R^{i+1}(x)|` of an element `x` in a stuquandle `X`. -/
noncomputable def stuquandleRowCount (i : Fin 5) (x : X) : ℕ :=
  (stuquandleRowSet i x).ncard

/-- Definitional unfolding of `stuquandleColCount`. -/
theorem stuquandleColCount_def (i : Fin 5) (x : X) :
    stuquandleColCount i x = (stuquandleColSet i x).ncard := by rfl

/-- Definitional unfolding of `stuquandleRowCount`. -/
theorem stuquandleRowCount_def (i : Fin 5) (x : X) :
    stuquandleRowCount i x = (stuquandleRowSet i x).ncard := by rfl

/-- At index `0`, `stuquandleColCount 0 x` equals `quandleColCount x`. -/
@[simp] theorem stuquandleColCount_zero (x : X) :
    stuquandleColCount 0 x = quandleColCount x := by
  rw [stuquandleColCount_def, stuquandleColSet_zero, quandleColCount_def]

/-- At index `0`, `stuquandleRowCount 0 x` equals `quandleRowCount x`. -/
@[simp] theorem stuquandleRowCount_zero (x : X) :
    stuquandleRowCount 0 x = quandleRowCount x := by
  rw [stuquandleRowCount_def, stuquandleRowSet_zero, quandleRowCount_def]

/-- Computable `Finset.card` formula for `stuquandleColCount` on a finite decidable stuquandle. -/
theorem stuquandleColCount_eq_card_filter [Fintype X] [DecidableEq X] (i : Fin 5) (x : X) :
    stuquandleColCount i x = (Finset.univ.filter (fun y : X ↦ Stuquandle.op i y x = y)).card := by
  rw [stuquandleColCount_def, Set.ncard_eq_toFinset_card (stuquandleColSet i x) (Set.toFinite _)]
  congr 1
  ext y
  simp

/-- Computable `Finset.card` formula for `stuquandleRowCount` on a finite decidable stuquandle. -/
theorem stuquandleRowCount_eq_card_filter [Fintype X] [DecidableEq X] (i : Fin 5) (x : X) :
    stuquandleRowCount i x = (Finset.univ.filter (fun y : X ↦ Stuquandle.op i x y = x)).card := by
  rw [stuquandleRowCount_def, Set.ncard_eq_toFinset_card (stuquandleRowSet i x) (Set.toFinite _)]
  congr 1
  ext y
  simp

/-- The indeterminate `s_{i+1}` in `ℤ[s₁, t₁, ..., s₅, t₅] = MvPolynomial (Fin 5 × Bool) ℤ`. -/
noncomputable def stqpS (i : Fin 5) : MvPolynomial (Fin 5 × Bool) ℤ :=
  MvPolynomial.X (i, false)

/-- The indeterminate `t_{i+1}` in `ℤ[s₁, t₁, ..., s₅, t₅] = MvPolynomial (Fin 5 × Bool) ℤ`. -/
noncomputable def stqpT (i : Fin 5) : MvPolynomial (Fin 5 × Bool) ℤ :=
  MvPolynomial.X (i, true)

/-- Definitional unfolding of `stqpS`. -/
theorem stqpS_def (i : Fin 5) : stqpS i = MvPolynomial.X (i, false) := by rfl

/-- Definitional unfolding of `stqpT`. -/
theorem stqpT_def (i : Fin 5) : stqpT i = MvPolynomial.X (i, true) := by rfl

/-- The monomial contribution `∏ i : Fin 5, s_{i+1}^{r^{i+1}(x)} t_{i+1}^{c^{i+1}(x)}` of an
element `x` to the stuquandle polynomial. -/
noncomputable def stuquandlePolyTerm (x : X) : MvPolynomial (Fin 5 × Bool) ℤ :=
  ∏ i : Fin 5, stqpS i ^ stuquandleRowCount i x * stqpT i ^ stuquandleColCount i x

/-- Definitional unfolding of `stuquandlePolyTerm`. -/
theorem stuquandlePolyTerm_def (x : X) :
    stuquandlePolyTerm x =
      ∏ i : Fin 5, stqpS i ^ stuquandleRowCount i x * stqpT i ^ stuquandleColCount i x := by rfl

/-- Explicit ten-factor expansion of `stuquandlePolyTerm x`. -/
theorem stuquandlePolyTerm_eq (x : X) :
    stuquandlePolyTerm x =
      stqpS 0 ^ stuquandleRowCount 0 x * stqpT 0 ^ stuquandleColCount 0 x *
      stqpS 1 ^ stuquandleRowCount 1 x * stqpT 1 ^ stuquandleColCount 1 x *
      stqpS 2 ^ stuquandleRowCount 2 x * stqpT 2 ^ stuquandleColCount 2 x *
      stqpS 3 ^ stuquandleRowCount 3 x * stqpT 3 ^ stuquandleColCount 3 x *
      stqpS 4 ^ stuquandleRowCount 4 x * stqpT 4 ^ stuquandleColCount 4 x := by
  rw [stuquandlePolyTerm_def, Fin.prod_univ_five]
  ring

end StuquandlePolynomial

/-- The stuquandle polynomial `stqp(X) = ∑ x ∈ X, ∏ i, s_{i+1}^{r^{i+1}(x)} t_{i+1}^{c^{i+1}(x)}`
of a finite oriented stuquandle `X`. -/
noncomputable def stuquandlePoly (X : Type*) [Stuquandle X] [Fintype X] :
    MvPolynomial (Fin 5 × Bool) ℤ :=
  ∑ x : X, stuquandlePolyTerm x

/-- Definitional unfolding of `stuquandlePoly`. -/
theorem stuquandlePoly_def (X : Type*) [Stuquandle X] [Fintype X] :
    stuquandlePoly X = ∑ x : X, stuquandlePolyTerm x := by rfl

section StuquandlePolynomial

variable {X Y : Type*} [Stuquandle X] [Stuquandle Y]

private theorem stuquandleColCount_le_map_equiv [Finite Y] (e : StuquandleEquiv X Y)
    (i : Fin 5) (x : X) :
    stuquandleColCount i x ≤ stuquandleColCount i (e x) := by
  rw [stuquandleColCount_def, stuquandleColCount_def,
    ← Set.ncard_image_of_injective (stuquandleColSet i x) e.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_stuquandleColSet] at hy ⊢
  simp only [StuquandleEquiv.coe_toEquiv]
  rw [← e.map_op, hy]

private theorem stuquandleRowCount_le_map_equiv [Finite Y] (e : StuquandleEquiv X Y)
    (i : Fin 5) (x : X) :
    stuquandleRowCount i x ≤ stuquandleRowCount i (e x) := by
  rw [stuquandleRowCount_def, stuquandleRowCount_def,
    ← Set.ncard_image_of_injective (stuquandleRowSet i x) e.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_stuquandleRowSet] at hy ⊢
  simp only [StuquandleEquiv.coe_toEquiv]
  rw [← e.map_op, hy]

/-- A stuquandle isomorphism preserves all five column counts: `c^{i+1}(e x) = c^{i+1}(x)`. -/
theorem stuquandleColCount_map_equiv [Finite X] [Finite Y] (e : StuquandleEquiv X Y)
    (i : Fin 5) (x : X) :
    stuquandleColCount i (e x) = stuquandleColCount i x := by
  refine le_antisymm ?_ (stuquandleColCount_le_map_equiv e i x)
  have h := stuquandleColCount_le_map_equiv e.symm i (e x)
  simpa using h

/-- A stuquandle isomorphism preserves all five row counts: `r^{i+1}(e x) = r^{i+1}(x)`. -/
theorem stuquandleRowCount_map_equiv [Finite X] [Finite Y] (e : StuquandleEquiv X Y)
    (i : Fin 5) (x : X) :
    stuquandleRowCount i (e x) = stuquandleRowCount i x := by
  refine le_antisymm ?_ (stuquandleRowCount_le_map_equiv e i x)
  have h := stuquandleRowCount_le_map_equiv e.symm i (e x)
  simpa using h

/-- A stuquandle isomorphism preserves the monomial term `stuquandlePolyTerm`. -/
theorem stuquandlePolyTerm_map_equiv [Finite X] [Finite Y] (e : StuquandleEquiv X Y) (x : X) :
    stuquandlePolyTerm (e x) = stuquandlePolyTerm x := by
  rw [stuquandlePolyTerm_def, stuquandlePolyTerm_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [stuquandleRowCount_map_equiv e i x, stuquandleColCount_map_equiv e i x]

/-- Isomorphic finite oriented stuquandles have equal stuquandle polynomials. -/
theorem stuquandlePoly_eq_of_equiv [Fintype X] [Fintype Y] (e : StuquandleEquiv X Y) :
    stuquandlePoly X = stuquandlePoly Y := by
  rw [stuquandlePoly_def, stuquandlePoly_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ (stuquandlePolyTerm_map_equiv e x).symm

/-- The substuquandle polynomial `Sstqp(S ⊂ X) = ∑ x ∈ S, stuquandlePolyTerm x` of a
substuquandle `S` of a finite oriented stuquandle `X`, with all row and column counts computed in
the ambient stuquandle `X`. -/
noncomputable def substuquandlePoly [Fintype X] (S : Substuquandle X) :
    MvPolynomial (Fin 5 × Bool) ℤ :=
  ∑ x ∈ (Set.toFinite (S : Set X)).toFinset, stuquandlePolyTerm x

/-- Definitional unfolding of `substuquandlePoly`. -/
theorem substuquandlePoly_def [Fintype X] (S : Substuquandle X) :
    substuquandlePoly S = ∑ x ∈ (Set.toFinite (S : Set X)).toFinset, stuquandlePolyTerm x := by
  rfl

/-- Rewriting `substuquandlePoly` as a sum over any finset with the same membership as `S`. -/
theorem substuquandlePoly_eq_sum_finset [Fintype X] (S : Substuquandle X) (s : Finset X)
    (hs : ∀ x : X, x ∈ s ↔ x ∈ S) :
    substuquandlePoly S = ∑ x ∈ s, stuquandlePolyTerm x := by
  rw [substuquandlePoly_def]
  congr 1
  ext x
  simp [hs]

/-- Computable `Finset.filter` formula for `substuquandlePoly`. -/
theorem substuquandlePoly_eq_sum_filter [Fintype X] (S : Substuquandle X)
    [DecidablePred (· ∈ S)] :
    substuquandlePoly S = ∑ x ∈ Finset.univ.filter (· ∈ S), stuquandlePolyTerm x :=
  substuquandlePoly_eq_sum_finset S _ fun x ↦ by simp

/-- The substuquandle polynomial of the top substuquandle `⊤` equals `stuquandlePoly X`. -/
@[simp] theorem substuquandlePoly_top [Fintype X] :
    substuquandlePoly (⊤ : Substuquandle X) = stuquandlePoly X := by
  rw [substuquandlePoly_eq_sum_finset (⊤ : Substuquandle X) Finset.univ (fun _ ↦ by simp),
    stuquandlePoly_def]

/-- The substuquandle polynomial of the empty substuquandle `⊥` is `0`. -/
@[simp] theorem substuquandlePoly_bot [Fintype X] :
    substuquandlePoly (⊥ : Substuquandle X) = 0 := by
  rw [substuquandlePoly_eq_sum_finset (⊥ : Substuquandle X) ∅ (fun _ ↦ by simp)]
  simp

/-! ### Substuquandle Polynomial Invariants `Φ_{Sstqp}` and `ϕ_{Sstqp}` -/

private def stuquandleHomPrecompEquiv {L₁ L₂ T : Type*} [Stuquandle L₁] [Stuquandle L₂]
    [Stuquandle T] (e : StuquandleEquiv L₁ L₂) :
    StuquandleHom L₂ T ≃ StuquandleHom L₁ T where
  toFun f := f.comp e.toStuquandleHom
  invFun g := g.comp e.symm.toStuquandleHom
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

/-- The substuquandle polynomial multiset invariant
`Φ_{Sstqp}(L, T) = { Sstqp(Im(f) ⊂ T) | f ∈ Hom(L, T) }`. -/
noncomputable def substuquandlePolyMultiset (L T : Type*) [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] : Multiset (MvPolynomial (Fin 5 × Bool) ℤ) :=
  Finset.univ.val.map fun f : StuquandleHom L T ↦ substuquandlePoly f.range

/-- Definitional unfolding of `substuquandlePolyMultiset`. -/
theorem substuquandlePolyMultiset_def (L T : Type*) [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] :
    substuquandlePolyMultiset L T =
      Finset.univ.val.map fun f : StuquandleHom L T ↦ substuquandlePoly f.range := by rfl

/-- The polynomial-style form of the substuquandle polynomial invariant,
`ϕ_{Sstqp}(L, T) = ∑ f ∈ Hom(L, T), u^{Sstqp(Im(f) ⊂ T)}`, modeled in
`AddMonoidAlgebra ℤ (MvPolynomial (Fin 5 × Bool) ℤ)` where `AddMonoidAlgebra.single P 1`
represents `u^P`. -/
noncomputable def substuquandlePolyForm (L T : Type*) [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] :
    AddMonoidAlgebra ℤ (MvPolynomial (Fin 5 × Bool) ℤ) :=
  ∑ f : StuquandleHom L T, AddMonoidAlgebra.single (substuquandlePoly f.range) 1

/-- Definitional unfolding of `substuquandlePolyForm`. -/
theorem substuquandlePolyForm_def (L T : Type*) [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] :
    substuquandlePolyForm L T =
      ∑ f : StuquandleHom L T, AddMonoidAlgebra.single (substuquandlePoly f.range) 1 := by rfl

/-- Isomorphism invariance of `substuquandlePolyMultiset` in the domain stuquandle. -/
theorem substuquandlePolyMultiset_eq_of_equiv {L₁ L₂ T : Type*} [Stuquandle L₁] [Stuquandle L₂]
    [Stuquandle T] [Fintype T] [Fintype (StuquandleHom L₁ T)] [Fintype (StuquandleHom L₂ T)]
    (e : StuquandleEquiv L₁ L₂) :
    substuquandlePolyMultiset L₁ T = substuquandlePolyMultiset L₂ T := by
  rw [substuquandlePolyMultiset_def, substuquandlePolyMultiset_def,
    ← univ_val_map_equiv (stuquandleHomPrecompEquiv e), Multiset.map_map]
  refine Multiset.map_congr rfl fun f _ ↦ ?_
  dsimp [stuquandleHomPrecompEquiv]
  rw [StuquandleHom.range_comp_of_surjective f e.surjective]

/-- Isomorphism invariance of `substuquandlePolyForm` in the domain stuquandle. -/
theorem substuquandlePolyForm_eq_of_equiv {L₁ L₂ T : Type*} [Stuquandle L₁] [Stuquandle L₂]
    [Stuquandle T] [Fintype T] [Fintype (StuquandleHom L₁ T)] [Fintype (StuquandleHom L₂ T)]
    (e : StuquandleEquiv L₁ L₂) :
    substuquandlePolyForm L₁ T = substuquandlePolyForm L₂ T := by
  rw [substuquandlePolyForm_def, substuquandlePolyForm_def]
  symm
  refine Fintype.sum_equiv (stuquandleHomPrecompEquiv e) _ _ fun f ↦ ?_
  dsimp [stuquandleHomPrecompEquiv]
  rw [StuquandleHom.range_comp_of_surjective f e.surjective]

/-- The multiset invariant `Φ_{Sstqp}(L, T)` enhances the stuquandle counting invariant: its
cardinality recovers `|Hom(L, T)|`. -/
theorem card_substuquandlePolyMultiset (L T : Type*) [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] :
    (substuquandlePolyMultiset L T).card = Fintype.card (StuquandleHom L T) := by
  rw [substuquandlePolyMultiset_def, Multiset.card_map]
  rfl

/-- Evaluating the formal-exponential invariant `ϕ_{Sstqp}(L, T)` at `u = 1` (summing all
coefficients) recovers the stuquandle counting invariant `|Hom(L, T)|`. -/
theorem sum_substuquandlePolyForm (L T : Type*) [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] :
    (substuquandlePolyForm L T).coeff.sum (fun _ c ↦ c) = Fintype.card (StuquandleHom L T) := by
  classical
  rw [substuquandlePolyForm_def]
  have hcoeff :
      (∑ f : StuquandleHom L T,
        AddMonoidAlgebra.single (substuquandlePoly f.range) (1 : ℤ)).coeff =
      ∑ f : StuquandleHom L T, Finsupp.single (substuquandlePoly f.range) (1 : ℤ) := by
    simp
  rw [hcoeff]
  have hsum : ∀ s : Finset (StuquandleHom L T),
      (∑ f ∈ s, Finsupp.single (substuquandlePoly f.range) (1 : ℤ)).sum (fun _ c ↦ c) =
        (s.card : ℤ) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one, add_comm]
  exact hsum Finset.univ

/-- The coefficient of `u^P` in `ϕ_{Sstqp}(L, T)` equals the multiplicity of `P` in the multiset
`Φ_{Sstqp}(L, T)`. -/
theorem coeff_substuquandlePolyForm (L T : Type*) [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] (P : MvPolynomial (Fin 5 × Bool) ℤ) :
    (substuquandlePolyForm L T).coeff P = ((substuquandlePolyMultiset L T).count P : ℤ) := by
  classical
  rw [substuquandlePolyForm_def, substuquandlePolyMultiset_def]
  have hcoeff :
      (∑ f : StuquandleHom L T,
        AddMonoidAlgebra.single (substuquandlePoly f.range) (1 : ℤ)).coeff P =
      ∑ f : StuquandleHom L T, (Finsupp.single (substuquandlePoly f.range) (1 : ℤ)) P := by
    simp
  rw [hcoeff, Multiset.count_map]
  simp only [Finsupp.single_apply, Finset.sum_boole]
  congr 1
  change (Finset.univ.filter fun f : StuquandleHom L T ↦ substuquandlePoly f.range = P).card =
    (Finset.univ.val.filter fun f : StuquandleHom L T ↦ P = substuquandlePoly f.range).card
  rw [Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun f _ ↦ eq_comm

/-- Computing `substuquandlePolyForm L T` via an equivalence `e : StuquandleHom L T ≃ ι` that
tracks the image substuquandle `f.range`. -/
theorem substuquandlePolyForm_eq_of_equiv_hom {L T ι : Type*} [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] [Fintype ι]
    (e : StuquandleHom L T ≃ ι) (S : ι → Substuquandle T)
    (hS : ∀ f : StuquandleHom L T, f.range = S (e f)) :
    substuquandlePolyForm L T = ∑ i : ι, AddMonoidAlgebra.single (substuquandlePoly (S i)) 1 := by
  rw [substuquandlePolyForm_def]
  refine Fintype.sum_equiv e _ _ fun f ↦ ?_
  rw [hS f]

/-- Computing `substuquandlePolyMultiset L T` via an equivalence `e : StuquandleHom L T ≃ ι` that
tracks the image substuquandle `f.range`. -/
theorem substuquandlePolyMultiset_eq_of_equiv_hom {L T ι : Type*} [Stuquandle L] [Stuquandle T]
    [Fintype T] [Fintype (StuquandleHom L T)] [Fintype ι]
    (e : StuquandleHom L T ≃ ι) (S : ι → Substuquandle T)
    (hS : ∀ f : StuquandleHom L T, f.range = S (e f)) :
    substuquandlePolyMultiset L T = Finset.univ.val.map (fun i : ι ↦ substuquandlePoly (S i)) := by
  rw [substuquandlePolyMultiset_def, ← univ_val_map_equiv e, Multiset.map_map]
  refine Multiset.map_congr rfl fun f _ ↦ ?_
  simp [hS f]

end StuquandlePolynomial

/-! ### Explicit Calculations on `ℤ/4ℤ` -/

section Examples

/-- The first `ℤ/4ℤ` oriented stuquandle `X₁` with operations `x * y = 3x + 2y`,
`R₁(x, y) = 2x + 3y`, `R₂(x, y) = x`, `R₃(x, y) = 3x + 2y`, and `R₄(x, y) = y`. -/
abbrev example64X1 := ZModAffineStuquandle 4 (-1 : (ZMod 4)ˣ) 2 2

/-- The second `ℤ/4ℤ` oriented stuquandle `X₂` with operations `x * y = x`, `R₁(x, y) = y`,
`R₂(x, y) = x`, `R₃(x, y) = y`, and `R₄(x, y) = x`. -/
abbrev example64X2 := ZModAffineStuquandle 4 (1 : (ZMod 4)ˣ) 0 1

/-- Verification of the quandle operation `x * y = 3x + 2y` on `example64X1`. -/
theorem example64X1_act (y x : example64X1) :
    y ◃ x = AffineStuquandle.ofVal (3 * x.val + 2 * y.val) := by
  ext
  change (-1 : ZMod 4) * x.val + (1 - (-1 : ZMod 4)) * y.val = 3 * x.val + 2 * y.val
  have h1 : (-1 : ZMod 4) = 3 := by decide
  have h2 : (1 - (3 : ZMod 4)) = 2 := by decide
  rw [h1, h2]

/-- Verification of `R₁(x, y) = 2x + 3y` on `example64X1`. -/
theorem example64X1_R₁ (x y : example64X1) :
    Singquandle.R₁ x y = AffineStuquandle.ofVal (2 * x.val + 3 * y.val) := by
  ext
  change (2 : ZMod 4) * x.val + (1 - (2 : ZMod 4)) * y.val = 2 * x.val + 3 * y.val
  have h : (1 - (2 : ZMod 4)) = 3 := by decide
  rw [h]

/-- Verification of `R₂(x, y) = x` on `example64X1`. -/
theorem example64X1_R₂ (x y : example64X1) :
    Singquandle.R₂ x y = x := by
  ext
  change ((-1 : ZMod 4) * (1 - 2)) * x.val + (1 - (-1 : ZMod 4) * (1 - 2)) * y.val = x.val
  have h1 : (-1 : ZMod 4) * (1 - 2) = 1 := by decide
  rw [h1]
  ring

/-- Verification of `R₃(x, y) = 3x + 2y` on `example64X1`. -/
theorem example64X1_R₃ (x y : example64X1) :
    Stuquandle.R₃ x y = AffineStuquandle.ofVal (3 * x.val + 2 * y.val) := by
  ext
  change (1 - (2 : ZMod 4)) * x.val + (2 : ZMod 4) * y.val = 3 * x.val + 2 * y.val
  have h : (1 - (2 : ZMod 4)) = 3 := by decide
  rw [h]

/-- Verification of `R₄(x, y) = y` on `example64X1`. -/
theorem example64X1_R₄ (x y : example64X1) :
    Stuquandle.R₄ x y = y := by
  ext
  change (1 - (-1 : ZMod 4) * (1 - 2)) * x.val + ((-1 : ZMod 4) * (1 - 2)) * y.val = y.val
  have h1 : (-1 : ZMod 4) * (1 - 2) = 1 := by decide
  rw [h1]
  ring

/-- Verification of the quandle operation `x * y = x` on `example64X2`. -/
theorem example64X2_act (y x : example64X2) : y ◃ x = x := by
  ext
  change (1 : ZMod 4) * x.val + (1 - (1 : ZMod 4)) * y.val = x.val
  ring

/-- Verification of `R₁(x, y) = y` on `example64X2`. -/
theorem example64X2_R₁ (x y : example64X2) : Singquandle.R₁ x y = y := by
  ext
  change (0 : ZMod 4) * x.val + (1 - (0 : ZMod 4)) * y.val = y.val
  ring

/-- Verification of `R₂(x, y) = x` on `example64X2`. -/
theorem example64X2_R₂ (x y : example64X2) : Singquandle.R₂ x y = x := by
  ext
  change ((1 : ZMod 4) * (1 - 0)) * x.val + (1 - (1 : ZMod 4) * (1 - 0)) * y.val = x.val
  ring

/-- Verification of `R₃(x, y) = y` on `example64X2`. -/
theorem example64X2_R₃ (x y : example64X2) : Stuquandle.R₃ x y = y := by
  ext
  change (1 - (1 : ZMod 4)) * x.val + (1 : ZMod 4) * y.val = y.val
  ring

/-- Verification of `R₄(x, y) = x` on `example64X2`. -/
theorem example64X2_R₄ (x y : example64X2) : Stuquandle.R₄ x y = x := by
  ext
  change (1 - (1 : ZMod 4) * (1 - 1)) * x.val + ((1 : ZMod 4) * (1 - 1)) * y.val = x.val
  ring

private theorem card_filter_affine {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype M] {a : Rˣ} {b e : R}
    (P : AffineStuquandle R M a b e → Prop) (Q : M → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ m : M, P (AffineStuquandle.ofVal m) ↔ Q m) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (h x.val).1 hx
  · intro x₁ _ x₂ _ heq
    exact AffineStuquandle.ext heq
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨AffineStuquandle.ofVal m, by simp [(h m).2 hm], rfl⟩

private theorem example64X1_counts (x : example64X1) :
    stuquandleRowCount 0 x = 2 ∧ stuquandleColCount 0 x = 2 ∧
    stuquandleRowCount 1 x = 1 ∧ stuquandleColCount 1 x = 1 ∧
    stuquandleRowCount 2 x = 4 ∧ stuquandleColCount 2 x = 4 ∧
    stuquandleRowCount 3 x = 2 ∧ stuquandleColCount 3 x = 2 ∧
    stuquandleRowCount 4 x = 1 ∧ stuquandleColCount 4 x = 1 := by
  rcases x with ⟨v⟩
  simp only [stuquandleRowCount_eq_card_filter, stuquandleColCount_eq_card_filter,
    Stuquandle.op_zero, Stuquandle.op_one, Stuquandle.op_two, Stuquandle.op_three,
    Stuquandle.op_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ 3 * v + 2 * y = v)
      fun y ↦ by rw [example64X1_act]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ 3 * y + 2 * v = y)
      fun y ↦ by rw [example64X1_act]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ 2 * v + 3 * y = v)
      fun y ↦ by rw [example64X1_R₁]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ 2 * y + 3 * v = y)
      fun y ↦ by rw [example64X1_R₁]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X1_R₂]; simp]
    decide
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X1_R₂]; simp]
    decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ 3 * v + 2 * y = v)
      fun y ↦ by rw [example64X1_R₃]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ 3 * y + 2 * v = y)
      fun y ↦ by rw [example64X1_R₃]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ y = v)
      fun y ↦ by rw [example64X1_R₄]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ v = y)
      fun y ↦ by rw [example64X1_R₄]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide

/-- Monomial term of every element of `example64X1`. -/
theorem stuquandlePolyTerm_example64X1 (x : example64X1) :
    stuquandlePolyTerm x =
      stqpS 0 ^ 2 * stqpT 0 ^ 2 * stqpS 1 * stqpT 1 *
      stqpS 2 ^ 4 * stqpT 2 ^ 4 * stqpS 3 ^ 2 * stqpT 3 ^ 2 * stqpS 4 * stqpT 4 := by
  obtain ⟨r0, c0, r1, c1, r2, c2, r3, c3, r4, c4⟩ := example64X1_counts x
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4]
  ring

/-- Explicit stuquandle polynomial of `example64X1`. -/
theorem stuquandlePoly_example64X1 :
    stuquandlePoly example64X1 =
      4 * (stqpS 0 ^ 2 * stqpT 0 ^ 2 * stqpS 1 * stqpT 1 *
        stqpS 2 ^ 4 * stqpT 2 ^ 4 * stqpS 3 ^ 2 * stqpT 3 ^ 2 * stqpS 4 * stqpT 4) := by
  rw [stuquandlePoly_def]
  simp only [stuquandlePolyTerm_example64X1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card example64X1 = 4 := by
    rw [Fintype.card_congr (AffineStuquandle.equiv (ZMod 4) (ZMod 4) _ _ _), ZMod.card]
  rw [hcard]
  norm_num

private theorem example64X2_counts (x : example64X2) :
    stuquandleRowCount 0 x = 4 ∧ stuquandleColCount 0 x = 4 ∧
    stuquandleRowCount 1 x = 1 ∧ stuquandleColCount 1 x = 1 ∧
    stuquandleRowCount 2 x = 4 ∧ stuquandleColCount 2 x = 4 ∧
    stuquandleRowCount 3 x = 1 ∧ stuquandleColCount 3 x = 1 ∧
    stuquandleRowCount 4 x = 4 ∧ stuquandleColCount 4 x = 4 := by
  rcases x with ⟨v⟩
  simp only [stuquandleRowCount_eq_card_filter, stuquandleColCount_eq_card_filter,
    Stuquandle.op_zero, Stuquandle.op_one, Stuquandle.op_two, Stuquandle.op_three,
    Stuquandle.op_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X2_act]; simp]
    decide
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X2_act]; simp]
    decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ y = v)
      fun y ↦ by rw [example64X2_R₁]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ v = y)
      fun y ↦ by rw [example64X2_R₁]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X2_R₂]; simp]
    decide
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X2_R₂]; simp]
    decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ y = v)
      fun y ↦ by rw [example64X2_R₃]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun y : ZMod 4 ↦ v = y)
      fun y ↦ by rw [example64X2_R₃]; simp [AffineStuquandle.ext_iff]]
    fin_cases v <;> decide
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X2_R₄]; simp]
    decide
  · rw [card_filter_affine _ (fun _ : ZMod 4 ↦ True) fun y ↦ by rw [example64X2_R₄]; simp]
    decide

/-- Monomial term of every element of `example64X2`. -/
theorem stuquandlePolyTerm_example64X2 (x : example64X2) :
    stuquandlePolyTerm x =
      stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpT 1 *
      stqpS 2 ^ 4 * stqpT 2 ^ 4 * stqpS 3 * stqpT 3 * stqpS 4 ^ 4 * stqpT 4 ^ 4 := by
  obtain ⟨r0, c0, r1, c1, r2, c2, r3, c3, r4, c4⟩ := example64X2_counts x
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4]
  ring

/-- Explicit stuquandle polynomial of `example64X2`. -/
theorem stuquandlePoly_example64X2 :
    stuquandlePoly example64X2 =
      4 * (stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpT 1 *
        stqpS 2 ^ 4 * stqpT 2 ^ 4 * stqpS 3 * stqpT 3 * stqpS 4 ^ 4 * stqpT 4 ^ 4) := by
  rw [stuquandlePoly_def]
  simp only [stuquandlePolyTerm_example64X2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card example64X2 = 4 := by
    rw [Fintype.card_congr (AffineStuquandle.equiv (ZMod 4) (ZMod 4) _ _ _), ZMod.card]
  rw [hcard]
  norm_num

/-- The stuquandle polynomials of `example64X1` and `example64X2` are distinct. -/
theorem example64_stuquandlePoly_ne :
    stuquandlePoly example64X1 ≠ stuquandlePoly example64X2 := by
  intro h
  let φ : Fin 5 × Bool → ℤ := fun v ↦ if v = (0, false) then 2 else 1
  have hev := congrArg (MvPolynomial.eval φ) h
  rw [stuquandlePoly_example64X1, stuquandlePoly_example64X2] at hev
  simp only [stqpS_def, stqpT_def, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, φ] at hev
  norm_num at hev

/-- Consequently, `example64X1` and `example64X2` are not isomorphic as oriented stuquandles. -/
theorem example64_not_isomorphic : IsEmpty (StuquandleEquiv example64X1 example64X2) :=
  ⟨fun e ↦ example64_stuquandlePoly_ne (stuquandlePoly_eq_of_equiv e)⟩

/-- The substuquandle `S = {1, 3}` of `example64X1`. -/
def example65Sub : Substuquandle example64X1 where
  carrier := {AffineStuquandle.ofVal (1 : ZMod 4), AffineStuquandle.ofVal (3 : ZMod 4)}
  act_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · rw [example64X1_act]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, AffineStuquandle.ofVal.injEq]
        decide
  invAct_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · simp only [AffineStuquandle.invAct_eq, inv_neg, inv_one, Units.val_neg, Units.val_one,
          smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff, AffineStuquandle.ofVal.injEq]
        decide
  R₁_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · rw [example64X1_R₁]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, AffineStuquandle.ofVal.injEq]
        decide
  R₂_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · rw [example64X1_R₂]; simp
  R₃_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · rw [example64X1_R₃]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, AffineStuquandle.ofVal.injEq]
        decide
  R₄_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · rw [example64X1_R₄]; simp

/-- Membership characterization for `example65Sub`. -/
@[simp] theorem mem_example65Sub {x : example64X1} :
    x ∈ example65Sub ↔
      x = AffineStuquandle.ofVal (1 : ZMod 4) ∨ x = AffineStuquandle.ofVal (3 : ZMod 4) := by
  rfl

/-- Explicit substuquandle polynomial of `example65Sub ⊂ example64X1`. -/
theorem substuquandlePoly_example65Sub :
    substuquandlePoly example65Sub =
      2 * (stqpS 0 ^ 2 * stqpT 0 ^ 2 * stqpS 1 * stqpT 1 *
        stqpS 2 ^ 4 * stqpT 2 ^ 4 * stqpS 3 ^ 2 * stqpT 3 ^ 2 * stqpS 4 * stqpT 4) := by
  have hne : (AffineStuquandle.ofVal (1 : ZMod 4) : example64X1) ≠
      AffineStuquandle.ofVal (3 : ZMod 4) := by
    intro h
    exact absurd (congrArg AffineStuquandle.val h) (by decide)
  rw [substuquandlePoly_eq_sum_finset example65Sub
    ({AffineStuquandle.ofVal (1 : ZMod 4), AffineStuquandle.ofVal (3 : ZMod 4)} : Finset _)
    (fun x ↦ by simp)]
  rw [Finset.sum_pair hne, stuquandlePolyTerm_example64X1, stuquandlePolyTerm_example64X1]
  ring

end Examples

end Papers.arxiv_2408_07695
