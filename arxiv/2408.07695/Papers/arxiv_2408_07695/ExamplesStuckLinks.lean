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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_07695.Polynomial
public import Papers.arxiv_2408_07695.StuckReidemeister

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7 Stuck Link Examples (Examples 7.1 and 7.2)

Formalization of Examples 7.1 and 7.2 in Section 7 of Bondarenko, Ceniceros, Elhamdadi, and Jones
(`arXiv:2408.07695`), showing that `ϕ_{Sstqp}(D, X)` strictly enhances the stuquandle counting
invariant and separates stuck links with identical `\hat{X}` polynomial.

## Main declarations

- Example 7.1 (`\label{Example71}`, Figures 11–12, Tables 1–2): `Example71X`,
  `stuckInfinityDiagram`, `countingInvariant_stuckInfinity_example71X`,
  `countingInvariant_stuckTrefoil_example71X`, `example71PEven`, `example71POdd`,
  `substuquandlePolyForm_stuckInfinity_example71X`,
  `substuquandlePolyForm_stuckTrefoil_example71X`, `not_stuckLinkEquiv_stuckInfinity_stuckTrefoil`.
- Example 7.2 (Figures 13–14, Tables 3–4): `Example72X`, `example72K1Diagram`,
  `example72K2Diagram`, `countingInvariant_example72K1_example72X`,
  `countingInvariant_example72K2_example72X`, `example72Q0`, `example72Q1`, `example72Q2`,
  `example72PrintedQ2`, `substuquandlePolyForm_example72K1_example72X`,
  `substuquandlePolyForm_example72K2_example72X`, `not_stuckLinkEquiv_example72K1_K2`.
- Example 7.2 errata disproofs: `example72K1_printed_0101_not_coloring`,
  `example72K1_printed_1010_not_coloring`, `example72K2_printed_0202_not_coloring`,
  `example72K2_printed_2020_not_coloring`, `stuquandlePolyTerm_example72X_two_ne_printed`,
  `substuquandlePolyForm_example72K1_ne_printed`, `substuquandlePolyForm_example72K2_ne_printed`.

## Formalization Notes

Two discrepancies in Example 7.2 (`main.tex:997-1000,1055-1080`) are disproved and repaired:
1. The non-constant coloring tuples of `K₁` and `K₂` in `main.tex:997-1000` and Tables 3–4 swap
   `c` and `d` (`(0,1,0,1),(1,0,1,0)` vs. `(0,1,1,0),(1,0,0,1)` for `K₁`;
   `(0,2,0,2),(2,0,2,0)` vs. `(0,2,2,0),(2,0,0,2)` for `K₂`).
2. The monomial of `2 ∈ ℤ/3ℤ` is printed with `s₂` instead of `s₂²` in Tables 3–4 and
   `main.tex:1076,1080`, contradicting `r²(2) = 2`; the repaired invariants still separate
   `K₁` and `K₂`.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2408_07695

/-! ### Private Helpers -/

private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x : α, P x ↔ Q (e x)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e h)

private theorem rowCount_eq_card_equiv {X β : Type*} [Stuquandle X] [Fintype β] [DecidableEq β]
    (e : X ≃ β) (i : Fin 5) (x : X) :
    stuquandleRowCount i x =
      (Finset.univ.filter fun y : β ↦ e (Stuquandle.op i x (e.symm y)) = e x).card := by
  let _ : Fintype X := Fintype.ofEquiv β e.symm; classical
  rw [stuquandleRowCount_eq_card_filter]
  exact card_filter_equiv e _ _ fun y ↦ by simp [e.apply_eq_iff_eq]

private theorem colCount_eq_card_equiv {X β : Type*} [Stuquandle X] [Fintype β] [DecidableEq β]
    (e : X ≃ β) (i : Fin 5) (x : X) :
    stuquandleColCount i x =
      (Finset.univ.filter fun y : β ↦ e (Stuquandle.op i (e.symm y) x) = y).card := by
  let _ : Fintype X := Fintype.ofEquiv β e.symm; classical
  rw [stuquandleColCount_eq_card_filter]
  exact card_filter_equiv e _ _ fun y ↦ by simp [e.apply_eq_iff_eq]

private theorem rowCount_eq_card_op {X β : Type*} [Stuquandle X] [Fintype β] [DecidableEq β]
    (e : X ≃ β) (i : Fin 5) (op : β → β → β)
    (hop : ∀ a b : β, e (Stuquandle.op i (e.symm a) (e.symm b)) = op a b) (x : X) :
    stuquandleRowCount i x = (Finset.univ.filter fun y : β ↦ op (e x) y = e x).card := by
  rw [rowCount_eq_card_equiv e]
  congr 1; ext y; simp [← hop]

private theorem colCount_eq_card_op {X β : Type*} [Stuquandle X] [Fintype β] [DecidableEq β]
    (e : X ≃ β) (i : Fin 5) (op : β → β → β)
    (hop : ∀ a b : β, e (Stuquandle.op i (e.symm a) (e.symm b)) = op a b) (x : X) :
    stuquandleColCount i x = (Finset.univ.filter fun y : β ↦ op y (e x) = y).card := by
  rw [colCount_eq_card_equiv e]
  congr 1; ext y; simp [← hop]

private def substuquandleOfPred {X : Type*} [Stuquandle X] (P : X → Prop)
    (h : (∀ x y, P x → P y → P (x ◃ y)) ∧ (∀ x y, P x → P y → P (x ◃⁻¹ y)) ∧
         (∀ x y, P x → P y → P (Singquandle.R₁ x y)) ∧
         (∀ x y, P x → P y → P (Singquandle.R₂ x y)) ∧
         (∀ x y, P x → P y → P (Stuquandle.R₃ x y)) ∧
         (∀ x y, P x → P y → P (Stuquandle.R₄ x y))) : Substuquandle X where
  carrier := {x | P x}
  act_mem' hx hy := h.1 _ _ hx hy; invAct_mem' hx hy := h.2.1 _ _ hx hy
  R₁_mem' hx hy := h.2.2.1 _ _ hx hy; R₂_mem' hx hy := h.2.2.2.1 _ _ hx hy
  R₃_mem' hx hy := h.2.2.2.2.1 _ _ hx hy; R₄_mem' hx hy := h.2.2.2.2.2 _ _ hx hy

private theorem substuquandlePoly_singleton {X : Type*} [Stuquandle X] [Fintype X]
    (S : Substuquandle X) (a : X) (hS : ∀ x, x ∈ S ↔ x = a) :
    substuquandlePoly S = stuquandlePolyTerm a := by
  rw [substuquandlePoly_eq_sum_finset S {a} fun x ↦ by simp [hS], Finset.sum_singleton]

private theorem substuquandlePoly_pair {X : Type*} [Stuquandle X] [Fintype X]
    (S : Substuquandle X) {a b : X} (hne : a ≠ b) (hS : ∀ x, x ∈ S ↔ x = a ∨ x = b) :
    substuquandlePoly S = stuquandlePolyTerm a + stuquandlePolyTerm b := by
  classical
  rw [substuquandlePoly_eq_sum_finset S {a, b} fun x ↦ by simp [hS], Finset.sum_pair hne]

private theorem closure_range_eq_singleton {ι X : Type*} [Stuquandle X] (g : ι → X)
    (S : Substuquandle X) (a : X) (hS : ∀ x, x ∈ S ↔ x = a) (i₀ : ι) (hsub : ∀ i, g i = a) :
    Substuquandle.closure (Set.range g) = S := by
  apply le_antisymm
  · rw [Substuquandle.closure_le]; rintro _ ⟨i, rfl⟩; exact (hS _).2 (hsub i)
  · intro x hx; rw [(hS x).1 hx]; exact Substuquandle.subset_closure ⟨i₀, hsub i₀⟩

private theorem closure_range_eq_pair {ι X : Type*} [Stuquandle X] (g : ι → X)
    (S : Substuquandle X) (a b : X) (hS : ∀ x, x ∈ S ↔ x = a ∨ x = b) (i₀ i₁ : ι)
    (hsub : ∀ i, g i = a ∨ g i = b) (ha : g i₀ = a) (hb : g i₁ = b) :
    Substuquandle.closure (Set.range g) = S := by
  apply le_antisymm
  · rw [Substuquandle.closure_le]; rintro _ ⟨i, rfl⟩; exact (hS _).2 (hsub i)
  · intro x hx; rcases (hS x).1 hx with rfl | rfl
    · exact Substuquandle.subset_closure ⟨i₀, ha⟩
    · exact Substuquandle.subset_closure ⟨i₁, hb⟩

/-! ### Example 7.1: `0_1^{k+}` vs. `2_1^{k-}` over `ℤ/4ℤ` -/

section Example71

/-- The 4-element oriented stuquandle on `ℤ/4ℤ` from Example 7.1: `x * y = 3x + 2y`,
`R₁(x, y) = x + 2y²`, `R₂(x, y) = 2x² + y`, `R₃(x, y) = 3x`, `R₄(x, y) = 2x + y`. -/
@[ext] structure Example71X where
  /-- Construct an element of `Example71X` from a residue in `ZMod 4`. -/
  ofVal ::
  /-- Underlying residue in `ZMod 4`. -/
  val : ZMod 4
  deriving DecidableEq

namespace Example71X

/-- Canonical equivalence `Example71X ≃ ZMod 4`. -/
def equiv : Example71X ≃ ZMod 4 := ⟨val, ofVal, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `Example71X.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : Example71X) : equiv x = x.val := by rfl
/-- Evaluation of `Example71X.equiv.symm`. -/
@[simp, grind =] theorem equiv_symm_apply (v : ZMod 4) : equiv.symm v = ofVal v := by rfl
/-- `Fintype` instance on `Example71X` inherited from `ZMod 4`. -/
instance instFintype : Fintype Example71X := Fintype.ofEquiv (ZMod 4) equiv.symm

/-- Oriented stuquandle instance on `Example71X`. -/
instance instStuquandle : Stuquandle Example71X :=
  Stuquandle.ofOps (fun x y ↦ ofVal (3 * x.val + 2 * y.val))
    (fun x y ↦ ofVal (3 * x.val + 2 * y.val)) (fun x y ↦ ofVal (x.val + 2 * y.val ^ 2))
    (fun x y ↦ ofVal (2 * x.val ^ 2 + y.val)) (fun x _ ↦ ofVal (3 * x.val))
    (fun x y ↦ ofVal (2 * x.val + y.val)) (by
      have h : IsStuquandleOps (fun x y : ZMod 4 ↦ 3 * x + 2 * y)
          (fun x y : ZMod 4 ↦ 3 * x + 2 * y) (fun x y : ZMod 4 ↦ x + 2 * y ^ 2)
          (fun x y : ZMod 4 ↦ 2 * x ^ 2 + y) (fun x _ : ZMod 4 ↦ 3 * x)
          (fun x y : ZMod 4 ↦ 2 * x + y) := by decide
      exact h.of_equiv equiv)

/-- Quandle operation `x * y = 3x + 2y` on `Example71X`. -/
@[simp, grind =] theorem act_eq (y x : Example71X) : y ◃ x = ofVal (3 * x.val + 2 * y.val) := by rfl
/-- Inverse quandle operation `x \bar{*} y = 3x + 2y` on `Example71X`. -/
@[simp, grind =] theorem invAct_eq (y x : Example71X) :
    y ◃⁻¹ x = ofVal (3 * x.val + 2 * y.val) := by rfl
/-- Operation `R₁(x, y) = x + 2y²` on `Example71X`. -/
@[simp, grind =] theorem R₁_eq (x y : Example71X) :
    Singquandle.R₁ x y = ofVal (x.val + 2 * y.val ^ 2) := by rfl
/-- Operation `R₂(x, y) = 2x² + y` on `Example71X`. -/
@[simp, grind =] theorem R₂_eq (x y : Example71X) :
    Singquandle.R₂ x y = ofVal (2 * x.val ^ 2 + y.val) := by rfl
/-- Operation `R₃(x, y) = 3x` on `Example71X`. -/
@[simp, grind =] theorem R₃_eq (x y : Example71X) : Stuquandle.R₃ x y = ofVal (3 * x.val) := by rfl
/-- Operation `R₄(x, y) = 2x + y` on `Example71X`. -/
@[simp, grind =] theorem R₄_eq (x y : Example71X) :
    Stuquandle.R₄ x y = ofVal (2 * x.val + y.val) := by rfl
/-- `Fintype` instance on homomorphisms from a fundamental stuquandle into `Example71X`. -/
instance instFintypeHom (D : StuckLinkDiagram) [Fintype (D.Coloring Example71X)] :
    Fintype (StuquandleHom (FundamentalStuquandle D) Example71X) :=
  Fintype.ofEquiv (D.Coloring Example71X) (FundamentalStuquandle.homEquivColoring D Example71X).symm

end Example71X

/-- The stuck knot infinity diagram `0_1^{k+}` (Figure 11) with semiarcs `a = 0`, `b = 1`
and one positive stuck crossing imposing `a = R₁(a, b)` and `b = R₂(a, b)`. -/
@[expose] def stuckInfinityDiagram : StuckLinkDiagram where
  Arc := Fin 2; crossings := [.posStuck 0 1 0 1]

/-- Explicit coloring condition for the stuck knot infinity `0_1^{k+}`. -/
theorem stuckInfinity_isColoring_iff {X : Type*} [Stuquandle X] (col : Fin 2 → X) :
    stuckInfinityDiagram.IsColoring col ↔
      col 0 = Singquandle.R₁ (col 0) (col 1) ∧ col 1 = Singquandle.R₂ (col 0) (col 1) := by
  have h := StuckLinkDiagram.isColoring_iff stuckInfinityDiagram col
  change stuckInfinityDiagram.IsColoring col ↔
    ∀ c ∈ ([.posStuck 0 1 0 1] : List (StuckCrossing (Fin 2))), c.Satisfies col at h
  simp only [List.mem_singleton, forall_eq, StuckCrossing.satisfies_posStuck] at h; exact h

/-- Characterization of `Example71X`-colorings of `0_1^{k+}`: `a, b ∈ {0, 2}`. -/
theorem stuckInfinity_isColoring_example71X_iff (col : Fin 2 → Example71X) :
    stuckInfinityDiagram.IsColoring col ↔
      (col 0 = .ofVal 0 ∨ col 0 = .ofVal 2) ∧ (col 1 = .ofVal 0 ∨ col 1 = .ofVal 2) := by
  rw [stuckInfinity_isColoring_iff]
  simp only [Example71X.R₁_eq, Example71X.R₂_eq, Example71X.ext_iff]
  exact (by decide : ∀ a b : ZMod 4,
    (a = a + 2 * b ^ 2 ∧ b = 2 * a ^ 2 + b) ↔ ((a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)))
    (col 0).val (col 1).val

/-- Explicit bijection between `Example71X`-colorings of `0_1^{k+}` and `Bool × Bool`. -/
def stuckInfinityColoringEquiv : stuckInfinityDiagram.Coloring Example71X ≃ Bool × Bool where
  toFun c := (decide (c.1 (0 : Fin 2) = .ofVal 2), decide (c.1 (1 : Fin 2) = .ofVal 2))
  invFun p := ⟨![if p.1 then .ofVal 2 else .ofVal 0, if p.2 then .ofVal 2 else .ofVal 0], by
    rw [stuckInfinity_isColoring_example71X_iff]; rcases p with ⟨_ | _, _ | _⟩ <;> decide⟩
  left_inv c := by
    obtain ⟨col, hcol⟩ := c; obtain ⟨h0, h1⟩ := (stuckInfinity_isColoring_example71X_iff col).1 hcol
    have hne : Example71X.ofVal 0 ≠ Example71X.ofVal 2 := by decide
    ext j; change Fin 2 at j
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> (fin_cases j <;> simp [h0, h1, hne])
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> decide

/-- `Fintype` instance on `Example71X`-colorings of `0_1^{k+}`. -/
instance instFintypeColoringStuckInfinityExample71X :
    Fintype (stuckInfinityDiagram.Coloring Example71X) :=
  Fintype.ofEquiv (Bool × Bool) stuckInfinityColoringEquiv.symm
/-- The stuquandle counting invariant of `0_1^{k+}` with respect to `Example71X` is `4`. -/
theorem countingInvariant_stuckInfinity_example71X :
    stuckInfinityDiagram.countingInvariant Example71X = 4 := by
  rw [StuckLinkDiagram.countingInvariant_def, Fintype.card_congr stuckInfinityColoringEquiv]; decide

/-- Characterization of `Example71X`-colorings of `2_1^{k-}`: `(a, 3a, 3a, a)`. -/
theorem stuckTrefoil_isColoring_example71X_iff (col : Fin 4 → Example71X) :
    stuckTrefoilDiagram.IsColoring col ↔
      col 1 = .ofVal (3 * (col 0).val) ∧ col 2 = .ofVal (3 * (col 0).val) ∧ col 3 = col 0 := by
  rw [stuckTrefoil_isColoring_iff]
  simp only [Example71X.invAct_eq, Example71X.R₃_eq, Example71X.R₄_eq, Example71X.ext_iff]
  exact (by decide : ∀ a b c d : ZMod 4,
    (a = 3 * d + 2 * b ∧ c = 3 * b + 2 * a ∧ b = 3 * a ∧ d = 2 * a + c) ↔
      (b = 3 * a ∧ c = 3 * a ∧ d = a))
    (col 0).val (col 1).val (col 2).val (col 3).val

/-- Explicit bijection between `Example71X`-colorings of `2_1^{k-}` and `ZMod 4`. -/
def stuckTrefoilColoringEquiv : stuckTrefoilDiagram.Coloring Example71X ≃ ZMod 4 where
  toFun c := (c.1 (0 : Fin 4)).val
  invFun a := ⟨![.ofVal a, .ofVal (3 * a), .ofVal (3 * a), .ofVal a], by
    rw [stuckTrefoil_isColoring_example71X_iff]; simp⟩
  left_inv c := by
    obtain ⟨col, hcol⟩ := c
    obtain ⟨h1, h2, h3⟩ := (stuckTrefoil_isColoring_example71X_iff col).1 hcol
    ext j; change Fin 4 at j; fin_cases j <;> simp [h1, h2, h3]
  right_inv _ := rfl

/-- `Fintype` instance on `Example71X`-colorings of `stuckTrefoilDiagram`. -/
instance instFintypeColoringStuckTrefoilExample71X :
    Fintype (stuckTrefoilDiagram.Coloring Example71X) :=
  Fintype.ofEquiv (ZMod 4) stuckTrefoilColoringEquiv.symm
/-- The stuquandle counting invariant of `2_1^{k-}` with respect to `Example71X` is `4`. -/
theorem countingInvariant_stuckTrefoil_example71X :
    stuckTrefoilDiagram.countingInvariant Example71X = 4 := by
  rw [StuckLinkDiagram.countingInvariant_def, Fintype.card_congr stuckTrefoilColoringEquiv,
    ZMod.card]

/-- Row and column counts `r^i(x)` and `c^i(x)` for all `x ∈ Example71X`: `r¹=c¹=r²=c⁴=2`,
`r³=c³=r⁵=c⁵=1`, and `c²=r⁴=4` for `x ∈ {0, 2}` vs. `0` for `x ∈ {1, 3}`. -/
theorem example71X_counts (x : Example71X) :
    stuquandleRowCount 0 x = 2 ∧ stuquandleColCount 0 x = 2 ∧
    stuquandleRowCount 1 x = 2 ∧
    stuquandleColCount 1 x = (if x = .ofVal 0 ∨ x = .ofVal 2 then 4 else 0) ∧
    stuquandleRowCount 2 x = 1 ∧ stuquandleColCount 2 x = 1 ∧
    stuquandleRowCount 3 x = (if x = .ofVal 0 ∨ x = .ofVal 2 then 4 else 0) ∧
    stuquandleColCount 3 x = 2 ∧ stuquandleRowCount 4 x = 1 ∧ stuquandleColCount 4 x = 1 := by
  have h0 : ∀ a b : ZMod 4,
      Example71X.equiv (Stuquandle.op 0 (Example71X.equiv.symm a) (Example71X.equiv.symm b)) =
        3 * a + 2 * b := fun _ _ ↦ by simp
  have h1 : ∀ a b : ZMod 4,
      Example71X.equiv (Stuquandle.op 1 (Example71X.equiv.symm a) (Example71X.equiv.symm b)) =
        a + 2 * b ^ 2 := fun _ _ ↦ by simp
  have h2 : ∀ a b : ZMod 4,
      Example71X.equiv (Stuquandle.op 2 (Example71X.equiv.symm a) (Example71X.equiv.symm b)) =
        2 * a ^ 2 + b := fun _ _ ↦ by simp
  have h3 : ∀ a b : ZMod 4,
      Example71X.equiv (Stuquandle.op 3 (Example71X.equiv.symm a) (Example71X.equiv.symm b)) =
        3 * a := fun _ _ ↦ by simp
  have h4 : ∀ a b : ZMod 4,
      Example71X.equiv (Stuquandle.op 4 (Example71X.equiv.symm a) (Example71X.equiv.symm b)) =
        2 * a + b := fun _ _ ↦ by simp
  rw [rowCount_eq_card_op Example71X.equiv 0 _ h0, colCount_eq_card_op Example71X.equiv 0 _ h0,
    rowCount_eq_card_op Example71X.equiv 1 _ h1, colCount_eq_card_op Example71X.equiv 1 _ h1,
    rowCount_eq_card_op Example71X.equiv 2 _ h2, colCount_eq_card_op Example71X.equiv 2 _ h2,
    rowCount_eq_card_op Example71X.equiv 3 _ h3, colCount_eq_card_op Example71X.equiv 3 _ h3,
    rowCount_eq_card_op Example71X.equiv 4 _ h4, colCount_eq_card_op Example71X.equiv 4 _ h4]
  rcases x with ⟨v⟩; fin_cases v <;> decide

/-- Monomial `s₁² t₁² s₂² t₂⁴ s₃ t₃ s₄⁴ t₄² s₅ t₅` for `0, 2 ∈ Example71X`. -/
noncomputable abbrev example71PEven : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 2 * stqpT 0 ^ 2 * stqpS 1 ^ 2 * stqpT 1 ^ 4 *
  stqpS 2 * stqpT 2 * stqpS 3 ^ 4 * stqpT 3 ^ 2 * stqpS 4 * stqpT 4
/-- Monomial `s₁² t₁² s₂² s₃ t₃ t₄² s₅ t₅` for `1, 3 ∈ Example71X`. -/
noncomputable abbrev example71POdd : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 2 * stqpT 0 ^ 2 * stqpS 1 ^ 2 * stqpS 2 * stqpT 2 * stqpT 3 ^ 2 * stqpS 4 * stqpT 4

/-- Monomial term of `x ∈ {0, 2}` in `Example71X`. -/
theorem stuquandlePolyTerm_example71X_even {x : Example71X} (hx : x = .ofVal 0 ∨ x = .ofVal 2) :
    stuquandlePolyTerm x = example71PEven := by
  obtain ⟨r0, c0, r1, c1, r2, c2, r3, c3, r4, c4⟩ := example71X_counts x
  simp only [hx, ite_true] at c1 r3
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4]; ring
/-- Monomial term of `x ∈ {1, 3}` in `Example71X`. -/
theorem stuquandlePolyTerm_example71X_odd {x : Example71X} (hx : x = .ofVal 1 ∨ x = .ofVal 3) :
    stuquandlePolyTerm x = example71POdd := by
  obtain ⟨r0, c0, r1, c1, r2, c2, r3, c3, r4, c4⟩ := example71X_counts x
  have hne : ¬ (x = .ofVal 0 ∨ x = .ofVal 2) := by rcases hx with rfl | rfl <;> decide
  simp only [hne, ite_false] at c1 r3
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4]; ring

private def example71Sub0 : Substuquandle Example71X :=
  substuquandleOfPred (fun x ↦ x = .ofVal 0) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
private def example71Sub2 : Substuquandle Example71X :=
  substuquandleOfPred (fun x ↦ x = .ofVal 2) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
private def example71SubEven : Substuquandle Example71X :=
  substuquandleOfPred (fun x ↦ x = .ofVal 0 ∨ x = .ofVal 2)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
private def example71SubOdd : Substuquandle Example71X :=
  substuquandleOfPred (fun x ↦ x = .ofVal 1 ∨ x = .ofVal 3)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)

private def stuckInfinityImage : Bool × Bool → Substuquandle Example71X
  | (false, false) => example71Sub0 | (true, true) => example71Sub2 | _ => example71SubEven

/-- Explicit substuquandle polynomial invariant of `0_1^{k+}` with respect to `Example71X`
(Example 7.1, Table 1): `2 u^{2 P_even} + 2 u^{P_even}`. -/
theorem substuquandlePolyForm_stuckInfinity_example71X :
    substuquandlePolyForm (FundamentalStuquandle stuckInfinityDiagram) Example71X =
      2 • AddMonoidAlgebra.single (2 * example71PEven) 1 +
      2 • AddMonoidAlgebra.single example71PEven 1 := by
  let e := (FundamentalStuquandle.homEquivColoring stuckInfinityDiagram Example71X).trans
    stuckInfinityColoringEquiv
  have hS : ∀ f, f.range = stuckInfinityImage (e f) := fun f ↦ by
    rw [FundamentalStuquandle.range_eq_closure]
    obtain ⟨h0, h1⟩ := (stuckInfinity_isColoring_example71X_iff _).1
      (FundamentalStuquandle.homEquivColoring stuckInfinityDiagram Example71X f).2
    have hne : Example71X.ofVal 0 ≠ Example71X.ofVal 2 := by decide
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · rw [show e f = (false, false) by simp [e, stuckInfinityColoringEquiv, h0, h1, hne]]
      exact closure_range_eq_singleton _ example71Sub0 _ (fun _ ↦ Iff.rfl) (0 : Fin 2)
        fun i ↦ by change Fin 2 at i; fin_cases i <;> simp [h0, h1]
    · rw [show e f = (false, true) by simp [e, stuckInfinityColoringEquiv, h0, h1, hne]]
      exact closure_range_eq_pair _ example71SubEven _ _ (fun _ ↦ Iff.rfl) (0 : Fin 2) (1 : Fin 2)
        (fun i ↦ by change Fin 2 at i; fin_cases i <;> simp [h0, h1]) h0 h1
    · rw [show e f = (true, false) by simp [e, stuckInfinityColoringEquiv, h0, h1, hne]]
      exact closure_range_eq_pair _ example71SubEven _ _ (fun _ ↦ Iff.rfl) (1 : Fin 2) (0 : Fin 2)
        (fun i ↦ by change Fin 2 at i; fin_cases i <;> simp [h0, h1]) h1 h0
    · rw [show e f = (true, true) by simp [e, stuckInfinityColoringEquiv, h0, h1]]
      exact closure_range_eq_singleton _ example71Sub2 _ (fun _ ↦ Iff.rfl) (0 : Fin 2)
        fun i ↦ by change Fin 2 at i; fin_cases i <;> simp [h0, h1]
  rw [substuquandlePolyForm_eq_of_equiv_hom e stuckInfinityImage hS, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, stuckInfinityImage,
    substuquandlePoly_singleton example71Sub0 _ (fun _ ↦ Iff.rfl),
    substuquandlePoly_singleton example71Sub2 _ (fun _ ↦ Iff.rfl),
    substuquandlePoly_pair example71SubEven (by decide : Example71X.ofVal 0 ≠ .ofVal 2)
      (fun _ ↦ Iff.rfl), stuquandlePolyTerm_example71X_even (Or.inl rfl),
    stuquandlePolyTerm_example71X_even (Or.inr rfl), two_mul, two_smul]; abel

private def stuckTrefoilImage : ZMod 4 → Substuquandle Example71X
  | ⟨0, _⟩ => example71Sub0 | ⟨2, _⟩ => example71Sub2 | _ => example71SubOdd

/-- Explicit substuquandle polynomial invariant of `2_1^{k-}` with respect to `Example71X`
(Example 7.1, Table 2): `2 u^{P_even} + 2 u^{2 P_odd}`. -/
theorem substuquandlePolyForm_stuckTrefoil_example71X :
    substuquandlePolyForm (FundamentalStuquandle stuckTrefoilDiagram) Example71X =
      2 • AddMonoidAlgebra.single example71PEven 1 +
      2 • AddMonoidAlgebra.single (2 * example71POdd) 1 := by
  let e := (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X).trans
    stuckTrefoilColoringEquiv
  have hS : ∀ f, f.range = stuckTrefoilImage (e f) := fun f ↦ by
    rw [FundamentalStuquandle.range_eq_closure]
    obtain ⟨h1, h2, h3⟩ := (stuckTrefoil_isColoring_example71X_iff _).1
      (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).2
    rcases h0 : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
      (0 : Fin 4) with ⟨a⟩
    rw [h0] at h1 h2 h3
    rw [show e f = a by
      change ((FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
        (0 : Fin 4)).val = a; rw [h0]]
    fin_cases a
    · have h0' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (0 : Fin 4) = .ofVal 0 := h0.trans (by decide)
      have h1' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (1 : Fin 4) = .ofVal 0 := h1.trans (by decide)
      have h2' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (2 : Fin 4) = .ofVal 0 := h2.trans (by decide)
      have h3' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (3 : Fin 4) = .ofVal 0 := h3.trans (by decide)
      exact closure_range_eq_singleton _ example71Sub0 _ (fun _ ↦ Iff.rfl) (0 : Fin 4)
        fun i ↦ by change Fin 4 at i; fin_cases i <;> simp [h0', h1', h2', h3']
    · have h0' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (0 : Fin 4) = .ofVal 1 := h0.trans (by decide)
      have h1' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (1 : Fin 4) = .ofVal 3 := h1.trans (by decide)
      have h2' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (2 : Fin 4) = .ofVal 3 := h2.trans (by decide)
      have h3' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (3 : Fin 4) = .ofVal 1 := h3.trans (by decide)
      exact closure_range_eq_pair _ example71SubOdd _ _ (fun _ ↦ Iff.rfl) (0 : Fin 4) (1 : Fin 4)
        (fun i ↦ by change Fin 4 at i; fin_cases i <;> simp [h0', h1', h2', h3'])
        h0' h1'
    · have h0' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (0 : Fin 4) = .ofVal 2 := h0.trans (by decide)
      have h1' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (1 : Fin 4) = .ofVal 2 := h1.trans (by decide)
      have h2' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (2 : Fin 4) = .ofVal 2 := h2.trans (by decide)
      have h3' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (3 : Fin 4) = .ofVal 2 := h3.trans (by decide)
      exact closure_range_eq_singleton _ example71Sub2 _ (fun _ ↦ Iff.rfl) (0 : Fin 4)
        fun i ↦ by change Fin 4 at i; fin_cases i <;> simp [h0', h1', h2', h3']
    · have h0' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (0 : Fin 4) = .ofVal 3 := h0.trans (by decide)
      have h1' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (1 : Fin 4) = .ofVal 1 := h1.trans (by decide)
      have h2' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (2 : Fin 4) = .ofVal 1 := h2.trans (by decide)
      have h3' : (FundamentalStuquandle.homEquivColoring stuckTrefoilDiagram Example71X f).val
          (3 : Fin 4) = .ofVal 3 := h3.trans (by decide)
      exact closure_range_eq_pair _ example71SubOdd _ _ (fun _ ↦ Iff.rfl) (1 : Fin 4) (0 : Fin 4)
        (fun i ↦ by change Fin 4 at i; fin_cases i <;> simp [h0', h1', h2', h3'])
        h1' h0'
  rw [substuquandlePolyForm_eq_of_equiv_hom e stuckTrefoilImage hS]
  change ∑ a : Fin 4, AddMonoidAlgebra.single (substuquandlePoly (stuckTrefoilImage a)) 1 = _
  rw [Fin.sum_univ_four, show stuckTrefoilImage (0 : Fin 4) = example71Sub0 from rfl,
    show stuckTrefoilImage (1 : Fin 4) = example71SubOdd from rfl,
    show stuckTrefoilImage (2 : Fin 4) = example71Sub2 from rfl,
    show stuckTrefoilImage (3 : Fin 4) = example71SubOdd from rfl]
  simp only [substuquandlePoly_singleton example71Sub0 _ (fun _ ↦ Iff.rfl),
    substuquandlePoly_singleton example71Sub2 _ (fun _ ↦ Iff.rfl),
    substuquandlePoly_pair example71SubOdd (by decide : Example71X.ofVal 1 ≠ .ofVal 3)
      (fun _ ↦ Iff.rfl), stuquandlePolyTerm_example71X_even (Or.inl rfl),
    stuquandlePolyTerm_example71X_even (Or.inr rfl),
    stuquandlePolyTerm_example71X_odd (Or.inl rfl),
    stuquandlePolyTerm_example71X_odd (Or.inr rfl), two_mul, two_smul]; abel

/-- The substuquandle polynomial invariants of `0_1^{k+}` and `2_1^{k-}` with respect to
`Example71X` are distinct. -/
theorem substuquandlePolyForm_stuckInfinity_ne_stuckTrefoil :
    substuquandlePolyForm (FundamentalStuquandle stuckInfinityDiagram) Example71X ≠
      substuquandlePolyForm (FundamentalStuquandle stuckTrefoilDiagram) Example71X := by
  intro h
  have h1 : 2 * example71PEven ≠ example71PEven := fun heq ↦ by
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ))) heq
    simp only [stqpS_def, stqpT_def, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at hev
    norm_num at hev
  have h2 : 2 * example71PEven ≠ 2 * example71POdd := fun heq ↦ by
    let φ : Fin 5 × Bool → ℤ := fun v ↦ if v = (1, true) then 2 else 1
    have hev := congrArg (MvPolynomial.eval φ) heq
    simp only [stqpS_def, stqpT_def, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, φ] at hev
    norm_num at hev
  have hcoeff := congrArg (fun f ↦ f.coeff (2 * example71PEven)) h
  rw [substuquandlePolyForm_stuckInfinity_example71X,
    substuquandlePolyForm_stuckTrefoil_example71X] at hcoeff
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    h1.symm, h2.symm, ite_true, ite_false] at hcoeff; norm_num at hcoeff

/-- Consequently, `0_1^{k+}` and `2_1^{k-}` are not equivalent stuck links, even though both have
counting invariant `4` with respect to `Example71X`. -/
theorem not_stuckLinkEquiv_stuckInfinity_stuckTrefoil :
    ¬ StuckLinkEquiv stuckInfinityDiagram stuckTrefoilDiagram :=
  fun h ↦ substuquandlePolyForm_stuckInfinity_ne_stuckTrefoil
    (h.substuquandlePolyForm_eq Example71X)

end Example71

/-! ### Example 7.2: `K₁` vs. `K₂` over `ℤ/3ℤ` (with Errata Disproofs and Repairs) -/

section Example72

/-- The 3-element oriented stuquandle on `ℤ/3ℤ` from Example 7.2: `x * y = x`, `R₁(x, y) = 2y²`,
`R₂(x, y) = 2x²`, `R₃(x, y) = 2x + 2x²`, `R₄(x, y) = 2y + 2y²`. -/
@[ext] structure Example72X where
  /-- Construct an element of `Example72X` from a residue in `ZMod 3`. -/
  ofVal ::
  /-- Underlying residue in `ZMod 3`. -/
  val : ZMod 3
  deriving DecidableEq

namespace Example72X

/-- Canonical equivalence `Example72X ≃ ZMod 3`. -/
def equiv : Example72X ≃ ZMod 3 := ⟨val, ofVal, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `Example72X.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : Example72X) : equiv x = x.val := by rfl
/-- Evaluation of `Example72X.equiv.symm`. -/
@[simp, grind =] theorem equiv_symm_apply (v : ZMod 3) : equiv.symm v = ofVal v := by rfl
/-- `Fintype` instance on `Example72X` inherited from `ZMod 3`. -/
instance instFintype : Fintype Example72X := Fintype.ofEquiv (ZMod 3) equiv.symm

/-- Oriented stuquandle instance on `Example72X`. -/
instance instStuquandle : Stuquandle Example72X :=
  Stuquandle.ofOps (fun x _ ↦ x) (fun x _ ↦ x) (fun _ y ↦ ofVal (2 * y.val ^ 2))
    (fun x _ ↦ ofVal (2 * x.val ^ 2)) (fun x _ ↦ ofVal (2 * x.val + 2 * x.val ^ 2))
    (fun _ y ↦ ofVal (2 * y.val + 2 * y.val ^ 2)) (by
      have h : IsStuquandleOps (fun x _ : ZMod 3 ↦ x) (fun x _ : ZMod 3 ↦ x)
          (fun _ y : ZMod 3 ↦ 2 * y ^ 2) (fun x _ : ZMod 3 ↦ 2 * x ^ 2)
          (fun x _ : ZMod 3 ↦ 2 * x + 2 * x ^ 2)
          (fun _ y : ZMod 3 ↦ 2 * y + 2 * y ^ 2) := by decide
      exact h.of_equiv equiv)

/-- Quandle operation `x * y = x` on `Example72X`. -/
@[simp, grind =] theorem act_eq (y x : Example72X) : y ◃ x = x := by rfl
/-- Inverse quandle operation `x \bar{*} y = x` on `Example72X`. -/
@[simp, grind =] theorem invAct_eq (y x : Example72X) : y ◃⁻¹ x = x := by rfl
/-- Operation `R₁(x, y) = 2y²` on `Example72X`. -/
@[simp, grind =] theorem R₁_eq (x y : Example72X) :
    Singquandle.R₁ x y = ofVal (2 * y.val ^ 2) := by rfl
/-- Operation `R₂(x, y) = 2x²` on `Example72X`. -/
@[simp, grind =] theorem R₂_eq (x y : Example72X) :
    Singquandle.R₂ x y = ofVal (2 * x.val ^ 2) := by rfl
/-- Operation `R₃(x, y) = 2x + 2x²` on `Example72X`. -/
@[simp, grind =] theorem R₃_eq (x y : Example72X) :
    Stuquandle.R₃ x y = ofVal (2 * x.val + 2 * x.val ^ 2) := by rfl
/-- Operation `R₄(x, y) = 2y + 2y²` on `Example72X`. -/
@[simp, grind =] theorem R₄_eq (x y : Example72X) :
    Stuquandle.R₄ x y = ofVal (2 * y.val + 2 * y.val ^ 2) := by rfl
/-- `Fintype` instance on homomorphisms from a fundamental stuquandle into `Example72X`. -/
instance instFintypeHom (D : StuckLinkDiagram) [Fintype (D.Coloring Example72X)] :
    Fintype (StuquandleHom (FundamentalStuquandle D) Example72X) :=
  Fintype.ofEquiv (D.Coloring Example72X) (FundamentalStuquandle.homEquivColoring D Example72X).symm

end Example72X

/-- The stuck link diagram `K₁` (Figure 13): semiarcs `a = 0, b = 1, c = 2, d = 3` and two
negative stuck crossings `d = R₃(a, b)`, `c = R₄(a, b)`, `b = R₃(c, d)`, `a = R₄(c, d)`. -/
@[expose] def example72K1Diagram : StuckLinkDiagram where
  Arc := Fin 4; crossings := [.negStuck 0 1 3 2, .negStuck 2 3 1 0]

/-- The stuck link diagram `K₂` (Figure 14): semiarcs `a = 0, b = 1, c = 2, d = 3` and two
positive stuck crossings `d = R₁(b, a)`, `c = R₂(b, a)`, `b = R₁(d, c)`, `a = R₂(d, c)`. -/
@[expose] def example72K2Diagram : StuckLinkDiagram where
  Arc := Fin 4; crossings := [.posStuck 1 0 3 2, .posStuck 3 2 1 0]

/-- Explicit coloring condition for `K₁`. -/
theorem example72K1_isColoring_iff {X : Type*} [Stuquandle X] (col : Fin 4 → X) :
    example72K1Diagram.IsColoring col ↔
      col 3 = Stuquandle.R₃ (col 0) (col 1) ∧ col 2 = Stuquandle.R₄ (col 0) (col 1) ∧
      col 1 = Stuquandle.R₃ (col 2) (col 3) ∧ col 0 = Stuquandle.R₄ (col 2) (col 3) := by
  have h := StuckLinkDiagram.isColoring_iff example72K1Diagram col
  change example72K1Diagram.IsColoring col ↔
    ∀ c ∈ ([.negStuck 0 1 3 2, .negStuck 2 3 1 0] : List (StuckCrossing (Fin 4))),
      c.Satisfies col at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    StuckCrossing.satisfies_negStuck, and_assoc] at h; exact h

/-- Explicit coloring condition for `K₂`. -/
theorem example72K2_isColoring_iff {X : Type*} [Stuquandle X] (col : Fin 4 → X) :
    example72K2Diagram.IsColoring col ↔
      col 3 = Singquandle.R₁ (col 1) (col 0) ∧ col 2 = Singquandle.R₂ (col 1) (col 0) ∧
      col 1 = Singquandle.R₁ (col 3) (col 2) ∧ col 0 = Singquandle.R₂ (col 3) (col 2) := by
  have h := StuckLinkDiagram.isColoring_iff example72K2Diagram col
  change example72K2Diagram.IsColoring col ↔
    ∀ c ∈ ([.posStuck 1 0 3 2, .posStuck 3 2 1 0] : List (StuckCrossing (Fin 4))),
      c.Satisfies col at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    StuckCrossing.satisfies_posStuck, and_assoc] at h; exact h

/-- Exact characterization of `Example72X`-colorings of `K₁`: `(a, b, b, a)` with
`a, b ∈ {0, 1}`. -/
theorem example72K1_isColoring_example72X_iff (col : Fin 4 → Example72X) :
    example72K1Diagram.IsColoring col ↔
      (col 0 = .ofVal 0 ∨ col 0 = .ofVal 1) ∧ (col 1 = .ofVal 0 ∨ col 1 = .ofVal 1) ∧
      col 2 = col 1 ∧ col 3 = col 0 := by
  rw [example72K1_isColoring_iff]
  simp only [Example72X.R₃_eq, Example72X.R₄_eq, Example72X.ext_iff]
  exact (by decide : ∀ a b c d : ZMod 3,
    (d = 2 * a + 2 * a ^ 2 ∧ c = 2 * b + 2 * b ^ 2 ∧ b = 2 * c + 2 * c ^ 2 ∧
      a = 2 * d + 2 * d ^ 2) ↔ ((a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = b ∧ d = a))
    (col 0).val (col 1).val (col 2).val (col 3).val

/-- Exact characterization of `Example72X`-colorings of `K₂`: `(a, b, b, a)` with
`a, b ∈ {0, 2}`. -/
theorem example72K2_isColoring_example72X_iff (col : Fin 4 → Example72X) :
    example72K2Diagram.IsColoring col ↔
      (col 0 = .ofVal 0 ∨ col 0 = .ofVal 2) ∧ (col 1 = .ofVal 0 ∨ col 1 = .ofVal 2) ∧
      col 2 = col 1 ∧ col 3 = col 0 := by
  rw [example72K2_isColoring_iff]
  simp only [Example72X.R₁_eq, Example72X.R₂_eq, Example72X.ext_iff]
  exact (by decide : ∀ a b c d : ZMod 3,
    (d = 2 * a ^ 2 ∧ c = 2 * b ^ 2 ∧ b = 2 * c ^ 2 ∧ a = 2 * d ^ 2) ↔
      ((a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ c = b ∧ d = a))
    (col 0).val (col 1).val (col 2).val (col 3).val

/-- Erratum 1 disproof: `(0, 1, 0, 1)` is not a valid `Example72X`-coloring of `K₁`. -/
theorem example72K1_printed_0101_not_coloring : ¬ example72K1Diagram.IsColoring
    ![Example72X.ofVal 0, Example72X.ofVal 1, Example72X.ofVal 0, Example72X.ofVal 1] := by
  rw [example72K1_isColoring_example72X_iff]; decide
/-- Erratum 1 disproof: `(1, 0, 1, 0)` is not a valid `Example72X`-coloring of `K₁`. -/
theorem example72K1_printed_1010_not_coloring : ¬ example72K1Diagram.IsColoring
    ![Example72X.ofVal 1, Example72X.ofVal 0, Example72X.ofVal 1, Example72X.ofVal 0] := by
  rw [example72K1_isColoring_example72X_iff]; decide
/-- Erratum 1 disproof: `(0, 2, 0, 2)` is not a valid `Example72X`-coloring of `K₂`. -/
theorem example72K2_printed_0202_not_coloring : ¬ example72K2Diagram.IsColoring
    ![Example72X.ofVal 0, Example72X.ofVal 2, Example72X.ofVal 0, Example72X.ofVal 2] := by
  rw [example72K2_isColoring_example72X_iff]; decide
/-- Erratum 1 disproof: `(2, 0, 2, 0)` is not a valid `Example72X`-coloring of `K₂`. -/
theorem example72K2_printed_2020_not_coloring : ¬ example72K2Diagram.IsColoring
    ![Example72X.ofVal 2, Example72X.ofVal 0, Example72X.ofVal 2, Example72X.ofVal 0] := by
  rw [example72K2_isColoring_example72X_iff]; decide

private def pair4ColoringEquiv (cs : List (StuckCrossing (Fin 4))) (a₁ : Example72X)
    (hne : Example72X.ofVal 0 ≠ a₁)
    (hchar : ∀ col : Fin 4 → Example72X,
      ({ Arc := Fin 4, crossings := cs } : StuckLinkDiagram).IsColoring col ↔
      (col 0 = .ofVal 0 ∨ col 0 = a₁) ∧ (col 1 = .ofVal 0 ∨ col 1 = a₁) ∧
      col 2 = col 1 ∧ col 3 = col 0) :
    ({ Arc := Fin 4, crossings := cs } : StuckLinkDiagram).Coloring Example72X ≃ Bool × Bool where
  toFun c := (decide (c.1 (0 : Fin 4) = a₁), decide (c.1 (1 : Fin 4) = a₁))
  invFun p :=
    let a := if p.1 then a₁ else .ofVal 0; let b := if p.2 then a₁ else .ofVal 0
    ⟨![a, b, b, a], (hchar _).2 (by rcases p with ⟨_ | _, _ | _⟩ <;> simp [a, b])⟩
  left_inv c := by
    obtain ⟨col, hcol⟩ := c; obtain ⟨h0, h1, h2, h3⟩ := (hchar col).1 hcol
    ext j; change Fin 4 at j
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      (fin_cases j <;> simp [h0, h1, h2, h3, hne])
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp [hne]

/-- Explicit bijection between `Example72X`-colorings of `K₁` and `Bool × Bool`. -/
def example72K1ColoringEquiv : example72K1Diagram.Coloring Example72X ≃ Bool × Bool :=
  pair4ColoringEquiv [.negStuck 0 1 3 2, .negStuck 2 3 1 0] (.ofVal 1) (by decide)
    example72K1_isColoring_example72X_iff
/-- `Fintype` instance on `Example72X`-colorings of `K₁`. -/
instance instFintypeColoringExample72K1 : Fintype (example72K1Diagram.Coloring Example72X) :=
  Fintype.ofEquiv (Bool × Bool) example72K1ColoringEquiv.symm
/-- The stuquandle counting invariant of `K₁` with respect to `Example72X` is `4`. -/
theorem countingInvariant_example72K1_example72X :
    example72K1Diagram.countingInvariant Example72X = 4 := by
  rw [StuckLinkDiagram.countingInvariant_def, Fintype.card_congr example72K1ColoringEquiv]; decide

/-- Explicit bijection between `Example72X`-colorings of `K₂` and `Bool × Bool`. -/
def example72K2ColoringEquiv : example72K2Diagram.Coloring Example72X ≃ Bool × Bool :=
  pair4ColoringEquiv [.posStuck 1 0 3 2, .posStuck 3 2 1 0] (.ofVal 2) (by decide)
    example72K2_isColoring_example72X_iff
/-- `Fintype` instance on `Example72X`-colorings of `K₂`. -/
instance instFintypeColoringExample72K2 : Fintype (example72K2Diagram.Coloring Example72X) :=
  Fintype.ofEquiv (Bool × Bool) example72K2ColoringEquiv.symm
/-- The stuquandle counting invariant of `K₂` with respect to `Example72X` is `4`. -/
theorem countingInvariant_example72K2_example72X :
    example72K2Diagram.countingInvariant Example72X = 4 := by
  rw [StuckLinkDiagram.countingInvariant_def, Fintype.card_congr example72K2ColoringEquiv]; decide

/-- Complete table of row and column counts `r^i(x)` and `c^i(x)` in `Example72X`
(in particular, `r²(2) = 2`). -/
theorem example72X_counts :
    (stuquandleRowCount 0 (Example72X.ofVal 0) = 3 ∧
     stuquandleColCount 0 (Example72X.ofVal 0) = 3 ∧
     stuquandleRowCount 1 (Example72X.ofVal 0) = 1 ∧
     stuquandleColCount 1 (Example72X.ofVal 0) = 1 ∧
     stuquandleRowCount 2 (Example72X.ofVal 0) = 3 ∧
     stuquandleColCount 2 (Example72X.ofVal 0) = 2 ∧
     stuquandleRowCount 3 (Example72X.ofVal 0) = 3 ∧
     stuquandleColCount 3 (Example72X.ofVal 0) = 2 ∧
     stuquandleRowCount 4 (Example72X.ofVal 0) = 2 ∧
     stuquandleColCount 4 (Example72X.ofVal 0) = 1) ∧
    (stuquandleRowCount 0 (Example72X.ofVal 1) = 3 ∧
     stuquandleColCount 0 (Example72X.ofVal 1) = 3 ∧
     stuquandleRowCount 1 (Example72X.ofVal 1) = 0 ∧
     stuquandleColCount 1 (Example72X.ofVal 1) = 1 ∧
     stuquandleRowCount 2 (Example72X.ofVal 1) = 0 ∧
     stuquandleColCount 2 (Example72X.ofVal 1) = 2 ∧
     stuquandleRowCount 3 (Example72X.ofVal 1) = 3 ∧
     stuquandleColCount 3 (Example72X.ofVal 1) = 2 ∧
     stuquandleRowCount 4 (Example72X.ofVal 1) = 1 ∧
     stuquandleColCount 4 (Example72X.ofVal 1) = 1) ∧
    (stuquandleRowCount 0 (Example72X.ofVal 2) = 3 ∧
     stuquandleColCount 0 (Example72X.ofVal 2) = 3 ∧
     stuquandleRowCount 1 (Example72X.ofVal 2) = 2 ∧
     stuquandleColCount 1 (Example72X.ofVal 2) = 1 ∧
     stuquandleRowCount 2 (Example72X.ofVal 2) = 3 ∧
     stuquandleColCount 2 (Example72X.ofVal 2) = 2 ∧
     stuquandleRowCount 3 (Example72X.ofVal 2) = 0 ∧
     stuquandleColCount 3 (Example72X.ofVal 2) = 2 ∧
     stuquandleRowCount 4 (Example72X.ofVal 2) = 0 ∧
     stuquandleColCount 4 (Example72X.ofVal 2) = 1) := by
  have h0 : ∀ a b : ZMod 3,
      Example72X.equiv (Stuquandle.op 0 (Example72X.equiv.symm a) (Example72X.equiv.symm b)) =
        a := fun _ _ ↦ by simp
  have h1 : ∀ a b : ZMod 3,
      Example72X.equiv (Stuquandle.op 1 (Example72X.equiv.symm a) (Example72X.equiv.symm b)) =
        2 * b ^ 2 := fun _ _ ↦ by simp
  have h2 : ∀ a b : ZMod 3,
      Example72X.equiv (Stuquandle.op 2 (Example72X.equiv.symm a) (Example72X.equiv.symm b)) =
        2 * a ^ 2 := fun _ _ ↦ by simp
  have h3 : ∀ a b : ZMod 3,
      Example72X.equiv (Stuquandle.op 3 (Example72X.equiv.symm a) (Example72X.equiv.symm b)) =
        2 * a + 2 * a ^ 2 := fun _ _ ↦ by simp
  have h4 : ∀ a b : ZMod 3,
      Example72X.equiv (Stuquandle.op 4 (Example72X.equiv.symm a) (Example72X.equiv.symm b)) =
        2 * b + 2 * b ^ 2 := fun _ _ ↦ by simp
  simp only [
    rowCount_eq_card_op Example72X.equiv 0 _ h0, colCount_eq_card_op Example72X.equiv 0 _ h0,
    rowCount_eq_card_op Example72X.equiv 1 _ h1, colCount_eq_card_op Example72X.equiv 1 _ h1,
    rowCount_eq_card_op Example72X.equiv 2 _ h2, colCount_eq_card_op Example72X.equiv 2 _ h2,
    rowCount_eq_card_op Example72X.equiv 3 _ h3, colCount_eq_card_op Example72X.equiv 3 _ h3,
    rowCount_eq_card_op Example72X.equiv 4 _ h4, colCount_eq_card_op Example72X.equiv 4 _ h4]
  decide

/-- Monomial `Q₀ = s₁³ t₁³ s₂ t₂ s₃³ t₃² s₄³ t₄² s₅² t₅` for `0 ∈ Example72X`. -/
noncomputable abbrev example72Q0 : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 3 * stqpT 0 ^ 3 * stqpS 1 * stqpT 1 *
  stqpS 2 ^ 3 * stqpT 2 ^ 2 * stqpS 3 ^ 3 * stqpT 3 ^ 2 * stqpS 4 ^ 2 * stqpT 4
/-- Monomial `Q₁ = s₁³ t₁³ t₂ t₃² s₄³ t₄² s₅ t₅` for `1 ∈ Example72X`. -/
noncomputable abbrev example72Q1 : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 3 * stqpT 0 ^ 3 * stqpT 1 *
  stqpT 2 ^ 2 * stqpS 3 ^ 3 * stqpT 3 ^ 2 * stqpS 4 * stqpT 4
/-- True monomial `Q₂ = s₁³ t₁³ s₂² t₂ s₃³ t₃² t₄² t₅` for `2 ∈ Example72X` (`r²(2) = 2`). -/
noncomputable abbrev example72Q2 : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 3 * stqpT 0 ^ 3 * stqpS 1 ^ 2 * stqpT 1 *
  stqpS 2 ^ 3 * stqpT 2 ^ 2 * stqpT 3 ^ 2 * stqpT 4
/-- Printed monomial `s₁³ t₁³ s₂ t₂ s₃³ t₃² t₄² t₅` from Tables 3–4 and `main.tex:1076,1080`. -/
noncomputable abbrev example72PrintedQ2 : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 3 * stqpT 0 ^ 3 * stqpS 1 * stqpT 1 *
  stqpS 2 ^ 3 * stqpT 2 ^ 2 * stqpT 3 ^ 2 * stqpT 4

/-- Monomial term of `0 ∈ Example72X`. -/
theorem stuquandlePolyTerm_example72X_zero :
    stuquandlePolyTerm (Example72X.ofVal 0) = example72Q0 := by
  obtain ⟨r0, c0, r1, c1, r2, c2, r3, c3, r4, c4⟩ := example72X_counts.1
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4]; ring
/-- Monomial term of `1 ∈ Example72X`. -/
theorem stuquandlePolyTerm_example72X_one :
    stuquandlePolyTerm (Example72X.ofVal 1) = example72Q1 := by
  obtain ⟨r0, c0, r1, c1, r2, c2, r3, c3, r4, c4⟩ := example72X_counts.2.1
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4]; ring
/-- Monomial term of `2 ∈ Example72X`. -/
theorem stuquandlePolyTerm_example72X_two :
    stuquandlePolyTerm (Example72X.ofVal 2) = example72Q2 := by
  obtain ⟨r0, c0, r1, c1, r2, c2, r3, c3, r4, c4⟩ := example72X_counts.2.2
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4]; ring

/-- Erratum 2 disproof: the true monomial term of `2 ∈ Example72X` differs from the printed
monomial `example72PrintedQ2` (`s₂²` vs. `s₂`). -/
theorem stuquandlePolyTerm_example72X_two_ne_printed :
    stuquandlePolyTerm (Example72X.ofVal 2) ≠ example72PrintedQ2 := by
  rw [stuquandlePolyTerm_example72X_two]; intro h
  let φ : Fin 5 × Bool → ℤ := fun v ↦ if v = (1, false) then 2 else 1
  have hev := congrArg (MvPolynomial.eval φ) h
  simp only [stqpS_def, stqpT_def, map_mul, map_pow, MvPolynomial.eval_X, φ] at hev; norm_num at hev

private def example72Sub0 : Substuquandle Example72X :=
  substuquandleOfPred (fun x ↦ x = .ofVal 0) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
private def example72Sub02 : Substuquandle Example72X :=
  substuquandleOfPred (fun x ↦ x = .ofVal 0 ∨ x = .ofVal 2)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)

private theorem substuquandlePoly_example72Top :
    substuquandlePoly (⊤ : Substuquandle Example72X) = example72Q0 + example72Q1 + example72Q2 := by
  have h01 : Example72X.ofVal 0 ≠ .ofVal 1 := by decide
  have h02 : Example72X.ofVal 0 ≠ .ofVal 2 := by decide
  have h12 : Example72X.ofVal 1 ≠ .ofVal 2 := by decide
  rw [substuquandlePoly_eq_sum_finset (⊤ : Substuquandle Example72X)
    {Example72X.ofVal 0, Example72X.ofVal 1, Example72X.ofVal 2} fun x ↦ by
      rcases x with ⟨v⟩; fin_cases v <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        Substuquandle.mem_top, iff_true] <;> decide]
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
    stuquandlePolyTerm_example72X_zero, stuquandlePolyTerm_example72X_one,
    stuquandlePolyTerm_example72X_two, add_assoc]

private theorem closure_eq_top_of_mem_one {s : Set Example72X} (h1 : Example72X.ofVal 1 ∈ s) :
    Substuquandle.closure s = ⊤ := by
  apply Substuquandle.ext; intro x; simp only [Substuquandle.mem_top, iff_true]
  have h1c : Example72X.ofVal 1 ∈ Substuquandle.closure s := Substuquandle.subset_closure h1
  have h2c : Example72X.ofVal 2 ∈ Substuquandle.closure s := by
    have hr := Substuquandle.R₁_mem (Substuquandle.closure s) h1c h1c
    rwa [show Singquandle.R₁ (Example72X.ofVal 1) (.ofVal 1) = .ofVal 2 by decide] at hr
  have h0c : Example72X.ofVal 0 ∈ Substuquandle.closure s := by
    have hr := Substuquandle.R₃_mem (Substuquandle.closure s) h2c h2c
    rwa [show Stuquandle.R₃ (Example72X.ofVal 2) (.ofVal 2) = .ofVal 0 by decide] at hr
  rcases x with ⟨v⟩; fin_cases v <;> assumption

private theorem closure_eq_sub02_of_mem_two {s : Set Example72X}
    (hs : s ⊆ (example72Sub02 : Set Example72X)) (h2 : Example72X.ofVal 2 ∈ s) :
    Substuquandle.closure s = example72Sub02 := by
  apply le_antisymm (Substuquandle.closure_le.2 hs)
  have h2c : Example72X.ofVal 2 ∈ Substuquandle.closure s := Substuquandle.subset_closure h2
  have h0c : Example72X.ofVal 0 ∈ Substuquandle.closure s := by
    have hr := Substuquandle.R₃_mem (Substuquandle.closure s) h2c h2c
    rwa [show Stuquandle.R₃ (Example72X.ofVal 2) (.ofVal 2) = .ofVal 0 by decide] at hr
  intro x hx; rcases hx with rfl | rfl <;> assumption

private def example72K1Image : Bool × Bool → Substuquandle Example72X
  | (false, false) => example72Sub0 | _ => ⊤

/-- Repaired substuquandle polynomial invariant of `K₁` with respect to `Example72X`:
`u^{Q₀} + 3 u^{Q₀ + Q₁ + Q₂}`. -/
theorem substuquandlePolyForm_example72K1_example72X :
    substuquandlePolyForm (FundamentalStuquandle example72K1Diagram) Example72X =
      AddMonoidAlgebra.single example72Q0 1 +
      AddMonoidAlgebra.single (example72Q0 + example72Q1 + example72Q2) 3 := by
  let e := (FundamentalStuquandle.homEquivColoring example72K1Diagram Example72X).trans
    example72K1ColoringEquiv
  have hS : ∀ f, f.range = example72K1Image (e f) := fun f ↦ by
    rw [FundamentalStuquandle.range_eq_closure]
    obtain ⟨h0, h1, h2, h3⟩ := (example72K1_isColoring_example72X_iff _).1
      (FundamentalStuquandle.homEquivColoring example72K1Diagram Example72X f).2
    have hne : Example72X.ofVal 0 ≠ Example72X.ofVal 1 := by decide
    have he : e f = (decide ((FundamentalStuquandle.homEquivColoring example72K1Diagram
        Example72X f).val (0 : Fin 4) = .ofVal 1), decide ((FundamentalStuquandle.homEquivColoring
        example72K1Diagram Example72X f).val (1 : Fin 4) = .ofVal 1)) := rfl
    rw [he]; rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp only [h0, h1, hne,
      decide_true, decide_false, example72K1Image]
    · exact closure_range_eq_singleton _ example72Sub0 _ (fun _ ↦ Iff.rfl) (0 : Fin 4)
        fun i ↦ by change Fin 4 at i; fin_cases i <;> simp [h0, h1, h2, h3]
    · exact closure_eq_top_of_mem_one ⟨(1 : Fin 4), h1⟩
    · exact closure_eq_top_of_mem_one ⟨(0 : Fin 4), h0⟩
    · exact closure_eq_top_of_mem_one ⟨(0 : Fin 4), h0⟩
  rw [substuquandlePolyForm_eq_of_equiv_hom e example72K1Image hS, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, example72K1Image,
    substuquandlePoly_singleton example72Sub0 _ (fun _ ↦ Iff.rfl),
    stuquandlePolyTerm_example72X_zero, substuquandlePoly_example72Top]
  rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, AddMonoidAlgebra.single_add,
    AddMonoidAlgebra.single_add]; abel

private def example72K2Image : Bool × Bool → Substuquandle Example72X
  | (false, false) => example72Sub0 | _ => example72Sub02

/-- Repaired substuquandle polynomial invariant of `K₂` with respect to `Example72X`:
`u^{Q₀} + 3 u^{Q₀ + Q₂}`. -/
theorem substuquandlePolyForm_example72K2_example72X :
    substuquandlePolyForm (FundamentalStuquandle example72K2Diagram) Example72X =
      AddMonoidAlgebra.single example72Q0 1 +
      AddMonoidAlgebra.single (example72Q0 + example72Q2) 3 := by
  let e := (FundamentalStuquandle.homEquivColoring example72K2Diagram Example72X).trans
    example72K2ColoringEquiv
  have hS : ∀ f, f.range = example72K2Image (e f) := fun f ↦ by
    rw [FundamentalStuquandle.range_eq_closure]
    obtain ⟨h0, h1, h2, h3⟩ := (example72K2_isColoring_example72X_iff _).1
      (FundamentalStuquandle.homEquivColoring example72K2Diagram Example72X f).2
    have hne : Example72X.ofVal 0 ≠ Example72X.ofVal 2 := by decide
    have hsub : Set.range (FundamentalStuquandle.homEquivColoring example72K2Diagram
        Example72X f).val ⊆ (example72Sub02 : Set Example72X) := by
      rintro _ ⟨i, rfl⟩; change Fin 4 at i
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> (fin_cases i <;>
        simp [← Substuquandle.mem_carrier, example72Sub02, substuquandleOfPred, h0, h1, h2, h3])
    have he : e f = (decide ((FundamentalStuquandle.homEquivColoring example72K2Diagram
        Example72X f).val (0 : Fin 4) = .ofVal 2), decide ((FundamentalStuquandle.homEquivColoring
        example72K2Diagram Example72X f).val (1 : Fin 4) = .ofVal 2)) := rfl
    rw [he]; rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp only [h0, h1, hne,
      decide_true, decide_false, example72K2Image]
    · exact closure_range_eq_singleton _ example72Sub0 _ (fun _ ↦ Iff.rfl) (0 : Fin 4)
        fun i ↦ by change Fin 4 at i; fin_cases i <;> simp [h0, h1, h2, h3]
    · exact closure_eq_sub02_of_mem_two hsub ⟨(1 : Fin 4), h1⟩
    · exact closure_eq_sub02_of_mem_two hsub ⟨(0 : Fin 4), h0⟩
    · exact closure_eq_sub02_of_mem_two hsub ⟨(0 : Fin 4), h0⟩
  rw [substuquandlePolyForm_eq_of_equiv_hom e example72K2Image hS, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, example72K2Image,
    substuquandlePoly_singleton example72Sub0 _ (fun _ ↦ Iff.rfl),
    substuquandlePoly_pair example72Sub02 (by decide : Example72X.ofVal 0 ≠ .ofVal 2)
      (fun _ ↦ Iff.rfl), stuquandlePolyTerm_example72X_zero, stuquandlePolyTerm_example72X_two]
  rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, AddMonoidAlgebra.single_add,
    AddMonoidAlgebra.single_add]; abel

private theorem example72_eval_ones :
    MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ)) example72Q0 = 1 ∧
    MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ)) example72Q1 = 1 ∧
    MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ)) example72Q2 = 1 := by
  simp [stqpS_def, stqpT_def]

private theorem example72_single_sum_ne {P Q R : MvPolynomial (Fin 5 × Bool) ℤ}
    (h1 : P ≠ Q) (h2 : R ≠ Q) :
    AddMonoidAlgebra.single P (1 : ℤ) + AddMonoidAlgebra.single Q 3 ≠
      AddMonoidAlgebra.single P 1 + AddMonoidAlgebra.single R 3 := by
  intro h; have hcoeff := congrArg (fun f ↦ f.coeff Q) h
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, h1, h2, ite_true, ite_false] at hcoeff; norm_num at hcoeff

/-- Erratum 2 disproof for `K₁`: the true invariant `ϕ_{Sstqp}(K₁, X)` disagrees with the
formula printed in `main.tex:1076` (which uses `s₂` instead of `s₂²`). -/
theorem substuquandlePolyForm_example72K1_ne_printed :
    substuquandlePolyForm (FundamentalStuquandle example72K1Diagram) Example72X ≠
      AddMonoidAlgebra.single example72Q0 1 +
      AddMonoidAlgebra.single (example72Q0 + example72Q1 + example72PrintedQ2) 3 := by
  rw [substuquandlePolyForm_example72K1_example72X]
  refine example72_single_sum_ne (fun heq ↦ ?_) (fun heq ↦
    stuquandlePolyTerm_example72X_two_ne_printed
      (by rw [stuquandlePolyTerm_example72X_two]; exact (add_left_cancel heq).symm))
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ))) heq
  simp only [map_add, example72_eval_ones] at hev; norm_num at hev

/-- Erratum 2 disproof for `K₂`: the true invariant `ϕ_{Sstqp}(K₂, X)` disagrees with the
formula printed in `main.tex:1080` (which uses `s₂` instead of `s₂²`). -/
theorem substuquandlePolyForm_example72K2_ne_printed :
    substuquandlePolyForm (FundamentalStuquandle example72K2Diagram) Example72X ≠
      AddMonoidAlgebra.single example72Q0 1 +
      AddMonoidAlgebra.single (example72Q0 + example72PrintedQ2) 3 := by
  rw [substuquandlePolyForm_example72K2_example72X]
  refine example72_single_sum_ne (fun heq ↦ ?_) (fun heq ↦
    stuquandlePolyTerm_example72X_two_ne_printed
      (by rw [stuquandlePolyTerm_example72X_two]; exact (add_left_cancel heq).symm))
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ))) heq
  simp only [map_add, example72_eval_ones] at hev; norm_num at hev

/-- The repaired substuquandle polynomial invariants of `K₁` and `K₂` with respect to `Example72X`
are distinct. -/
theorem substuquandlePolyForm_example72K1_ne_K2 :
    substuquandlePolyForm (FundamentalStuquandle example72K1Diagram) Example72X ≠
      substuquandlePolyForm (FundamentalStuquandle example72K2Diagram) Example72X := by
  rw [substuquandlePolyForm_example72K1_example72X, substuquandlePolyForm_example72K2_example72X]
  refine example72_single_sum_ne (fun heq ↦ ?_) (fun heq ↦ ?_) <;>
    (have hev := congrArg (MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ))) heq;
     simp only [map_add, example72_eval_ones] at hev; norm_num at hev)

/-- Consequently, `K₁` and `K₂` are not equivalent stuck links, even though both have counting
invariant `4` with respect to `Example72X` (and equal `\hat{X}` polynomial). -/
theorem not_stuckLinkEquiv_example72K1_K2 :
    ¬ StuckLinkEquiv example72K1Diagram example72K2Diagram :=
  fun h ↦ substuquandlePolyForm_example72K1_ne_K2 (h.substuquandlePolyForm_eq Example72X)

end Example72

end Papers.arxiv_2408_07695
