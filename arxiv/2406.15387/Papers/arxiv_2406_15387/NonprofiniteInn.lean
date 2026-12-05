module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Byard, Brian Cai, Nathan P.
   Jones, Lucy H. Vuong, David N. Yetter, "On Profinite Quandles", arXiv:2406.15387v1,
   https://arxiv.org/abs/2406.15387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2406_15387.Basic
public import Papers.arxiv_2406_15387.InverseSystem
public import Papers.arxiv_2406_15387.Constructions
public import Papers.arxiv_2406_15387.ProfiniteInn

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# A Profinite Quandle with Non-Profinite Inner Automorphism Group

Formalization of the infinite product of 2-cycle conjugation subquandles and the non-profiniteness
of its algebraic inner automorphism group from Byard, Cai, Jones, Vuong, and Yetter, *On Profinite
Quandles* (`arXiv:2406.15387v1`), proved under standard Lean axioms.

For each `n : ℕ`, `TwoCycleQuandle n` (`M_n`) is the subquandle of `RightConj (Equiv.Perm (Fin n))`
consisting of all transpositions (`2`-cycles), equipped with the discrete topology. For `n = 3`,
`TwoCycleQuandle 3` is isomorphic to the 3-element Tait quandle `TaitQuandle`, and for all `n ≥ 3`,
`RightInn (TwoCycleQuandle n)` is canonically isomorphic to `Equiv.Perm (Fin n)` (and to
`(Equiv.Perm (Fin n))ᵐᵒᵖ`). Forming the countable product `TwoCycleProdQuandle := ∏_{n ≥ 2} M_n`
and its sequential prefix inverse system `twoCyclePrefixSystem` (`M_2 ← M_2 × M_3 ← ⋯`), we
construct the explicit limit element `ellDiagram` whose `n`-th coordinate is the even-length cycle
`(1 2 … 2⌊n/2⌋)` on `Fin n`. Because every element of `RightInn TwoCycleProdQuandle` has uniformly
bounded transposition word length (and uniformly bounded support cardinality) across all coordinates
`n ≥ 3`, `ellDiagram` lies outside the dense image of `RightInn TwoCycleProdQuandle` inside
`ProfiniteInnDiagram twoCyclePrefixSystem _`. Consequently, `RightInn TwoCycleProdQuandle` is
neither profinite under the subspace topology in `\widehat{\mathrm{Inn}}_D(Q)` nor isomorphic as an
abstract group to any profinite (or compact Hausdorff topological) group.

## Main declarations

- `twoCycleSubquandle`, `TwoCycleQuandle`, `twoCycleQuandleThreeEquivTait`,
  `isInvolutory_twoCycleQuandle`, `symmInn_mul_self_twoCycleQuandle`: the 2-cycle conjugation
  subquandle `M_n`, its profinite discrete structure, isomorphism `M_3 ≃◃ TaitQuandle`, and
  order-dividing-2 symmetries.
- `subsingleton_twoCycleQuandle_two`, `not_nonempty_rightInn_twoCycle_two_mulEquiv_perm`,
  `permToRightAut`, `permToRightInn`, `rightInnTwoCycleEquivPerm`, `rightInnTwoCycleEquivPermOp`:
  triviality of `RightInn (TwoCycleQuandle 2)` at the boundary `n = 2` and canonical group
  isomorphisms `RightInn (TwoCycleQuandle n) ≃* Equiv.Perm (Fin n)` and
  `RightInn (TwoCycleQuandle n) ≃* (Equiv.Perm (Fin n))ᵐᵒᵖ` for all `n ≥ 3`.
- `IdxGeTwo`, `TwoCycleProdQuandle`, `isProfiniteQuandle_twoCycleProdQuandle`,
  `orderOf_symmInn_twoCycleProdQuandle`, `twoCyclePrefixSystem`,
  `isSurjective_twoCyclePrefixSystem`, `twoCycleProdTopEquivPrefixLimit`: the profinite product
  quandle `Q = ∏_{n=2}^∞ M_n`, its sequential prefix inverse system `D`, and their topological
  quandle isomorphism.
- `evenPrefixCycle`, `isCycle_evenPrefixCycle`, `card_support_evenPrefixCycle`,
  `sign_evenPrefixCycle`, `not_exists_even_swap_list_evenPrefixCycle`, `ellDiagram`,
  `exists_uniform_swap_word_rightInn_twoCycleProd`,
  `exists_support_card_bound_rightInn_twoCycleProd`,
  `ellDiagram_notMem_range_rightInnToDiagramOfEquiv`, `ellDiagram_notMem_range_rightInnToDiagram`:
  the explicit `2⌊n/2⌋`-cycle `\ell_n`, parity and support properties, uniform word-length and
  support bounds on `RightInn TwoCycleProdQuandle`, and separation of `ellDiagram` from the image
  of `RightInn`.
- `not_isClosed_range_rightInnToDiagram_twoCyclePrefix`,
  `not_isProfiniteGroup_range_rightInnToDiagram_twoCyclePrefix`,
  `not_exists_compact_t2_topologicalGroup_rightInn_twoCycleProd`,
  `not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd_univ`,
  `not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd`,
  `exists_profiniteQuandle_nonprofinite_rightInn`: both subspace non-profiniteness in
  `\widehat{\mathrm{Inn}}_D(Q)` and abstract group non-profiniteness of
  `RightInn TwoCycleProdQuandle`.

## Source correspondence

- `main.tex` (`arXiv:2406.15387v1`, Section 4, Counterexample 4.3
  `\label{nonprofiniteInn}`, lines 1156–1179):
  - 2-cycle subquandle `M_n ⊆ \mathrm{Conj}(\mathfrak{S}_n)`, aside `M_3 = T`, and
    `\mathrm{Inn}(M_n) ≅ \mathfrak{S}_n` (line 1159): `twoCycleSubquandle`, `TwoCycleQuandle`,
    `twoCycleQuandleThreeEquivTait`, `rightInnTwoCycleEquivPerm`, `rightInnTwoCycleEquivPermOp`.
  - Infinite product `Q = ∏_{n=2}^∞ M_n`, sequential prefix system `D`, and order-2 symmetries
    (lines 1159–1163): `TwoCycleProdQuandle`, `twoCyclePrefixSystem`,
    `twoCycleProdTopEquivPrefixLimit`, `orderOf_symmInn_twoCycleProdQuandle`.
  - Explicit limit thread `\ell = ⟨\ell_n⟩` with `\ell_n = (1 2 … 2⌊n/2⌋)`, uniform transposition
    bound on `\mathrm{Inn}(Q)`, and non-profiniteness of `\mathrm{Inn}(Q)` (lines 1165–1178):
    `evenPrefixCycle`, `ellDiagram`, `exists_uniform_swap_word_rightInn_twoCycleProd`,
    `ellDiagram_notMem_range_rightInnToDiagram`,
    `not_isProfiniteGroup_range_rightInnToDiagram_twoCyclePrefix`,
    `not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd`.
-/

@[expose] public section

open scoped Quandles Topology

namespace Papers.arxiv_2406_15387

universe u

/-! ### 1. The 2-Cycle Subquandle `TwoCycleQuandle n` and Its Inner Automorphisms -/

section TwoCycleSubquandle

private theorem conj_swap_eq {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (a b : α) :
    τ⁻¹ * Equiv.swap a b * τ = Equiv.swap (τ⁻¹ a) (τ⁻¹ b) := by
  ext x
  by_cases hxa : x = τ⁻¹ a
  · subst hxa; simp
  · by_cases hxb : x = τ⁻¹ b
    · subst hxb; simp
    · have hτa : τ x ≠ a := fun h ↦ hxa (by simpa using congrArg τ.symm h)
      have hτb : τ x ≠ b := fun h ↦ hxb (by simpa using congrArg τ.symm h)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτa hτb,
        Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact τ.symm_apply_apply x

private theorem isSwap_conj_inv_right {α : Type*} [DecidableEq α] {σ : Equiv.Perm α}
    (hσ : σ.IsSwap) (τ : Equiv.Perm α) : (τ⁻¹ * σ * τ).IsSwap := by
  obtain ⟨a, b, hab, rfl⟩ := hσ
  exact ⟨τ⁻¹ a, τ⁻¹ b, τ⁻¹.injective.ne hab, conj_swap_eq τ a b⟩

private theorem isSwap_conj_inv_left {α : Type*} [DecidableEq α] {σ : Equiv.Perm α}
    (hσ : σ.IsSwap) (τ : Equiv.Perm α) : (τ * σ * τ⁻¹).IsSwap := by
  simpa using isSwap_conj_inv_right hσ τ⁻¹

/-- Subquandle of `RightConj (Equiv.Perm (Fin n))` consisting of all transpositions (`2`-cycles). -/
def twoCycleSubquandle (n : ℕ) : Subquandle (RightConj (Equiv.Perm (Fin n))) where
  carrier := { x | x.val.IsSwap }
  act_mem' {_ _} _ hx := by exact isSwap_conj_inv_right hx _
  invAct_mem' {_ _} _ hx := by exact isSwap_conj_inv_left hx _

/-- Membership in `twoCycleSubquandle n` holds iff the underlying permutation is a transposition. -/
@[simp, grind =] theorem mem_twoCycleSubquandle {n : ℕ} {x : RightConj (Equiv.Perm (Fin n))} :
    x ∈ twoCycleSubquandle n ↔ x.val.IsSwap := Iff.rfl

/-- Finite discrete quandle `M_n` of all `2`-cycles in `Equiv.Perm (Fin n)` under right
conjugation. -/
def TwoCycleQuandle (n : ℕ) : Type := twoCycleSubquandle n

namespace TwoCycleQuandle

/-- Quandle structure on `TwoCycleQuandle n` inherited from `twoCycleSubquandle n`. -/
instance instQuandle (n : ℕ) : Quandle (TwoCycleQuandle n) :=
  inferInstanceAs (Quandle (twoCycleSubquandle n))

/-- Underlying permutation in `Equiv.Perm (Fin n)` of an element of `TwoCycleQuandle n`. -/
def val {n : ℕ} (x : TwoCycleQuandle n) : Equiv.Perm (Fin n) := x.1.val

/-- Every element of `TwoCycleQuandle n` is a transposition in `Equiv.Perm (Fin n)`. -/
theorem isSwap {n : ℕ} (x : TwoCycleQuandle n) : x.val.IsSwap := x.2

/-- Two elements of `TwoCycleQuandle n` are equal iff their underlying permutations are equal. -/
@[ext] theorem ext {n : ℕ} {x y : TwoCycleQuandle n} (h : x.val = y.val) : x = y :=
  Subtype.ext (RightConj.ext h)

/-- Decidable equality on `TwoCycleQuandle n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (TwoCycleQuandle n) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨ext, congrArg val⟩

/-- Finiteness of `TwoCycleQuandle n`. -/
instance instFinite (n : ℕ) : Finite (TwoCycleQuandle n) :=
  inferInstanceAs (Finite (twoCycleSubquandle n))

/-- Discrete topology on `TwoCycleQuandle n`. -/
instance instTopologicalSpace (n : ℕ) : TopologicalSpace (TwoCycleQuandle n) := ⊥

/-- `DiscreteTopology` witness for `TwoCycleQuandle n`. -/
instance instDiscreteTopology (n : ℕ) : DiscreteTopology (TwoCycleQuandle n) := ⟨rfl⟩

/-- `TwoCycleQuandle n` is a topological quandle under the discrete topology. -/
instance instIsTopologicalQuandle (n : ℕ) : IsTopologicalQuandle (TwoCycleQuandle n) :=
  inferInstance

/-- `TwoCycleQuandle n` is a profinite quandle for every `n : ℕ`. -/
instance instIsProfiniteQuandle (n : ℕ) : IsProfiniteQuandle (TwoCycleQuandle n) :=
  IsProfiniteQuandle.of_finite_discrete

/-- Canonical quandle isomorphism between `TwoCycleQuandle n` and `twoCycleSubquandle n`. -/
def equivSubquandle (n : ℕ) : TwoCycleQuandle n ≃◃ twoCycleSubquandle n :=
  ShelfEquiv.refl (twoCycleSubquandle n)

/-- Constructs an element of `TwoCycleQuandle n` from distinct indices `a ≠ b` in `Fin n`. -/
def mkSwap {n : ℕ} (a b : Fin n) (hab : a ≠ b) : TwoCycleQuandle n :=
  ⟨RightConj.ofVal (Equiv.swap a b), ⟨a, b, hab, rfl⟩⟩

/-- Underlying permutation of `mkSwap a b hab` is `Equiv.swap a b`. -/
@[simp, grind =] theorem val_mkSwap {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (mkSwap a b hab).val = Equiv.swap a b := rfl

/-- Symmetry `mkSwap a b hab = mkSwap b a hab.symm` reflecting `Equiv.swap_comm`. -/
theorem mkSwap_comm {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    mkSwap a b hab = mkSwap b a hab.symm :=
  ext (Equiv.swap_comm a b)

/-- Distinguished transposition `(0 1)` in `TwoCycleQuandle n` for `2 ≤ n`. -/
def baseSwap (n : ℕ) (hn : 2 ≤ n) : TwoCycleQuandle n :=
  mkSwap ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)

/-- Underlying permutation of `baseSwap n hn`. -/
@[simp, grind =] theorem val_baseSwap (n : ℕ) (hn : 2 ≤ n) :
    (baseSwap n hn).val = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl

/-- Nonemptiness of `TwoCycleQuandle n` whenever `2 ≤ n`. -/
theorem nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nonempty (TwoCycleQuandle n) :=
  ⟨baseSwap n hn⟩

/-- Every underlying permutation in `TwoCycleQuandle n` squares to `1`. -/
@[simp, grind =] theorem val_mul_self {n : ℕ} (x : TwoCycleQuandle n) : x.val * x.val = 1 := by
  obtain ⟨a, b, _, h⟩ := x.isSwap
  rw [h, Equiv.swap_mul_self]

/-- Every underlying permutation in `TwoCycleQuandle n` equals its own inverse. -/
@[simp, grind =] theorem val_inv {n : ℕ} (x : TwoCycleQuandle n) : x.val⁻¹ = x.val := by
  obtain ⟨a, b, _, h⟩ := x.isSwap
  rw [h, Equiv.swap_inv]

/-- Right action formula `(x ◁ y).val = y.val⁻¹ * x.val * y.val` in `TwoCycleQuandle n`. -/
@[simp, grind =] theorem val_rAct {n : ℕ} (x y : TwoCycleQuandle n) :
    (rAct x y).val = y.val⁻¹ * x.val * y.val := rfl

/-- Inverse right action formula `(x ◁⁻¹ y).val = y.val * x.val * y.val⁻¹` in `TwoCycleQuandle n`.
-/
@[simp, grind =] theorem val_rInvAct {n : ℕ} (x y : TwoCycleQuandle n) :
    (rInvAct x y).val = y.val * x.val * y.val⁻¹ := rfl

/-- Sign of the underlying permutation of any element of `TwoCycleQuandle n` is `-1`. -/
@[simp, grind =] theorem sign_val {n : ℕ} (x : TwoCycleQuandle n) :
    Equiv.Perm.sign x.val = -1 := by
  obtain ⟨a, b, hab, h⟩ := x.isSwap
  rw [h, Equiv.Perm.sign_swap hab]

/-- Support cardinality of the underlying permutation of any `x : TwoCycleQuandle n` is `2`. -/
@[simp, grind =] theorem card_support_val {n : ℕ} (x : TwoCycleQuandle n) :
    x.val.support.card = 2 := by
  obtain ⟨a, b, hab, h⟩ := x.isSwap
  rw [h, Equiv.Perm.support_swap hab, Finset.card_pair hab]

end TwoCycleQuandle

/-- `TwoCycleQuandle n` is involutory (a kei) for every `n : ℕ`. -/
theorem isInvolutory_twoCycleQuandle (n : ℕ) : Rack.IsInvolutory (TwoCycleQuandle n) := by
  rw [isInvolutory_iff_rAct]
  intro x y
  ext
  simp only [TwoCycleQuandle.val_rAct, TwoCycleQuandle.val_inv, ← mul_assoc,
    TwoCycleQuandle.val_mul_self, one_mul]
  rw [mul_assoc, TwoCycleQuandle.val_mul_self, mul_one]

/-- Every symmetry `symmInn x` in `RightInn (TwoCycleQuandle n)` satisfies `symmInn x ^ 2 = 1`. -/
@[simp, grind =] theorem symmInn_mul_self_twoCycleQuandle {n : ℕ} (x : TwoCycleQuandle n) :
    symmInn x * symmInn x = 1 := by
  refine RightInn.ext_rInnSmul fun y ↦ ?_
  rw [rInnSmul_mul, rInnSmul_symmInn, rInnSmul_symmInn, rInnSmul_one]
  exact isInvolutory_iff_rAct.mp (isInvolutory_twoCycleQuandle n) y x

/-- Maps each element of `TaitQuandle` to the `2`-cycle in `TwoCycleQuandle 3` fixing its index. -/
def taitToTwoCycleThree : TaitQuandle → TwoCycleQuandle 3 := fun x ↦
  match x.val with
  | 0 => TwoCycleQuandle.mkSwap 1 2 (by decide)
  | 1 => TwoCycleQuandle.mkSwap 0 2 (by decide)
  | 2 => TwoCycleQuandle.mkSwap 0 1 (by decide)

/-- Maps each `2`-cycle in `TwoCycleQuandle 3` to its unique fixed point in `TaitQuandle`. -/
def twoCycleThreeToTait : TwoCycleQuandle 3 → TaitQuandle := fun x ↦
  if x.val 0 = 0 then TaitQuandle.ofFin 0
  else if x.val 1 = 1 then TaitQuandle.ofFin 1
  else TaitQuandle.ofFin 2

/-- Canonical quandle isomorphism between `TwoCycleQuandle 3` and the 3-element Tait quandle
`TaitQuandle`, matching each `2`-cycle in `Equiv.Perm (Fin 3)` with its unique fixed point. -/
def twoCycleQuandleThreeEquivTait : TwoCycleQuandle 3 ≃◃ TaitQuandle :=
  ({ toFun := taitToTwoCycleThree
     invFun := twoCycleThreeToTait
     left_inv := fun x ↦ by obtain ⟨i⟩ := x; fin_cases i <;> decide
     right_inv := fun y ↦ by
       obtain ⟨a, b, hab, h⟩ := y.isSwap
       apply TwoCycleQuandle.ext
       unfold twoCycleThreeToTait
       rw [h]
       fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide
     map_act' := fun {x y} ↦ by
       obtain ⟨i⟩ := x; obtain ⟨j⟩ := y
       fin_cases i <;> fin_cases j <;> apply TwoCycleQuandle.ext <;> decide } :
    TaitQuandle ≃◃ TwoCycleQuandle 3).symm

/-- `TwoCycleQuandle 2` has at most one element (the unique transposition `(0 1)`). -/
theorem subsingleton_twoCycleQuandle_two : Subsingleton (TwoCycleQuandle 2) := by
  refine ⟨fun x y ↦ TwoCycleQuandle.ext ?_⟩
  obtain ⟨a, b, hab, hx⟩ := x.isSwap
  obtain ⟨c, d, hcd, hy⟩ := y.isSwap
  rw [hx, hy]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | exact False.elim (hab rfl) | exact False.elim (hcd rfl) | decide

/-- `RightInn (TwoCycleQuandle 2)` has at most one element. -/
theorem subsingleton_rightInn_twoCycle_two : Subsingleton (RightInn (TwoCycleQuandle 2)) := by
  have _ : Subsingleton (TwoCycleQuandle 2) := subsingleton_twoCycleQuandle_two
  exact ⟨fun _ _ ↦ RightInn.ext_rInnSmul fun _ ↦ Subsingleton.elim _ _⟩

/-- At the boundary `n = 2`, `RightInn (TwoCycleQuandle 2)` is not isomorphic to
`(Equiv.Perm (Fin 2))ᵐᵒᵖ` because `TwoCycleQuandle 2` is a singleton while `Equiv.Perm (Fin 2)` has
order `2`. -/
theorem not_nonempty_rightInn_twoCycle_two_mulEquiv_perm :
    ¬ Nonempty (RightInn (TwoCycleQuandle 2) ≃* (Equiv.Perm (Fin 2))ᵐᵒᵖ) := by
  rintro ⟨e⟩
  have _ : Subsingleton (RightInn (TwoCycleQuandle 2)) := subsingleton_rightInn_twoCycle_two
  have hne : (MulOpposite.op (1 : Equiv.Perm (Fin 2))) ≠
      MulOpposite.op (Equiv.swap (0 : Fin 2) 1) := by
    intro h
    have h' : (1 : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := MulOpposite.op_injective h
    exact absurd h' (by decide)
  exact hne (e.symm.injective (Subsingleton.elim _ _))

/-- At `n = 2`, `RightInn (TwoCycleQuandle 2)` is also not isomorphic to `Equiv.Perm (Fin 2)`. -/
theorem not_nonempty_rightInn_twoCycle_two_mulEquiv_perm_unop :
    ¬ Nonempty (RightInn (TwoCycleQuandle 2) ≃* Equiv.Perm (Fin 2)) := by
  rintro ⟨e⟩
  exact not_nonempty_rightInn_twoCycle_two_mulEquiv_perm
    ⟨e.trans (MulEquiv.inv' (Equiv.Perm (Fin 2)))⟩

/-- Right-conjugation quandle automorphism `x ↦ σ⁻¹ * x * σ` on `TwoCycleQuandle n`. -/
def conjTwoCycleShelfEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    TwoCycleQuandle n ≃◃ TwoCycleQuandle n where
  toFun x := ⟨RightConj.ofVal (σ⁻¹ * x.val * σ), by exact isSwap_conj_inv_right x.isSwap σ⟩
  invFun x := ⟨RightConj.ofVal (σ * x.val * σ⁻¹), by exact isSwap_conj_inv_left x.isSwap σ⟩
  left_inv x := by apply TwoCycleQuandle.ext; change σ * (σ⁻¹ * x.val * σ) * σ⁻¹ = x.val; group
  right_inv x := by apply TwoCycleQuandle.ext; change σ⁻¹ * (σ * x.val * σ⁻¹) * σ = x.val; group
  map_act' {y x} := by
    apply TwoCycleQuandle.ext
    change σ⁻¹ * (y.val⁻¹ * x.val * y.val) * σ =
      (σ⁻¹ * y.val * σ)⁻¹ * (σ⁻¹ * x.val * σ) * (σ⁻¹ * y.val * σ)
    group

/-- Right-conjugation group homomorphism `Equiv.Perm (Fin n) →* RightAut (TwoCycleQuandle n)`
sending `σ` to `x ↦ σ⁻¹ * x * σ`. -/
def permToRightAut (n : ℕ) : Equiv.Perm (Fin n) →* RightAut (TwoCycleQuandle n) where
  toFun σ := MulOpposite.op (conjTwoCycleShelfEquiv n σ)
  map_one' := by
    apply MulOpposite.unop_injective
    apply ShelfEquiv.ext; intro x; apply TwoCycleQuandle.ext
    change (1 : Equiv.Perm (Fin n))⁻¹ * x.val * 1 = x.val
    group
  map_mul' σ τ := by
    apply MulOpposite.unop_injective
    apply ShelfEquiv.ext; intro x; apply TwoCycleQuandle.ext
    change (σ * τ)⁻¹ * x.val * (σ * τ) = τ⁻¹ * (σ⁻¹ * x.val * σ) * τ
    group

/-- Opposite-group right-conjugation homomorphism
`(Equiv.Perm (Fin n))ᵐᵒᵖ →* RightAut (TwoCycleQuandle n)` sending `op σ` to `x ↦ σ * x * σ⁻¹`. -/
def permOpToRightAut (n : ℕ) : (Equiv.Perm (Fin n))ᵐᵒᵖ →* RightAut (TwoCycleQuandle n) :=
  (permToRightAut n).comp (MulEquiv.inv' (Equiv.Perm (Fin n))).symm.toMonoidHom

/-- Action formula `(rAutSmul x (permToRightAut n σ)).val = σ⁻¹ * x.val * σ`. -/
@[simp, grind =] theorem val_rAutSmul_permToRightAut {n : ℕ} (x : TwoCycleQuandle n)
    (σ : Equiv.Perm (Fin n)) :
    (rAutSmul x (permToRightAut n σ)).val = σ⁻¹ * x.val * σ := rfl

/-- `permToRightAut n` sends the permutation `x.val` of any `x : TwoCycleQuandle n` to the quandle
symmetry `symmAut x`. -/
@[simp, grind =] theorem permToRightAut_val {n : ℕ} (x : TwoCycleQuandle n) :
    permToRightAut n x.val = symmAut x := by
  apply MulOpposite.unop_injective
  apply ShelfEquiv.ext; intro y; rfl

private theorem closure_isSwap_fin (n : ℕ) :
    Subgroup.closure { σ : Equiv.Perm (Fin n) | σ.IsSwap } = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  rw [mem_closure_isSwap']
  exact Set.toFinite _

/-- Every permutation `σ : Equiv.Perm (Fin n)` maps into `RightInn (TwoCycleQuandle n)` under
`permToRightAut n`. -/
theorem permToRightAut_mem_rightInn (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permToRightAut n σ ∈ RightInn (TwoCycleQuandle n) := by
  have hσ : σ ∈ Subgroup.closure { τ : Equiv.Perm (Fin n) | τ.IsSwap } := by
    rw [closure_isSwap_fin n]; trivial
  induction hσ using Subgroup.closure_induction with
  | mem τ hτ =>
    let q : TwoCycleQuandle n := ⟨RightConj.ofVal τ, hτ⟩
    have hq : permToRightAut n τ = symmAut q := permToRightAut_val q
    rw [hq]
    exact symmAut_mem_rightInn q
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
  | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

/-- Canonical surjective group homomorphism `Equiv.Perm (Fin n) →* RightInn (TwoCycleQuandle n)`
sending `σ` to right conjugation by `σ`. -/
def permToRightInn (n : ℕ) : Equiv.Perm (Fin n) →* RightInn (TwoCycleQuandle n) where
  toFun σ := ⟨permToRightAut n σ, by exact permToRightAut_mem_rightInn n σ⟩
  map_one' := by exact Subtype.ext (permToRightAut n).map_one
  map_mul' σ τ := by exact Subtype.ext ((permToRightAut n).map_mul σ τ)

/-- Action formula `(rInnSmul x (permToRightInn n σ)).val = σ⁻¹ * x.val * σ`. -/
@[grind =] theorem val_rInnSmul_permToRightInn {n : ℕ} (x : TwoCycleQuandle n)
    (σ : Equiv.Perm (Fin n)) :
    (rInnSmul x (permToRightInn n σ)).val = σ⁻¹ * x.val * σ := rfl

/-- `permToRightInn n` sends `x.val` to `symmInn x` for every `x : TwoCycleQuandle n`. -/
@[simp, grind =] theorem permToRightInn_val {n : ℕ} (x : TwoCycleQuandle n) :
    permToRightInn n x.val = symmInn x :=
  Subtype.ext (permToRightAut_val x)

/-- Surjectivity of `permToRightInn n` for every `n : ℕ`. -/
theorem surjective_permToRightInn (n : ℕ) : Function.Surjective (permToRightInn n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← RightInn.closure_range_symmInn (TwoCycleQuandle n),
    Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, permToRightInn_val x⟩

/-- Injectivity of `permToRightInn n` whenever `3 ≤ n`. -/
theorem injective_permToRightInn {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (permToRightInn n) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  by_contra hne
  have hex : ∃ a : Fin n, σ a ≠ a := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hex
  have hex_c : ∃ c : Fin n, c ≠ a ∧ c ≠ σ a := by
    let u₀ : Fin n := ⟨0, by omega⟩
    let u₁ : Fin n := ⟨1, by omega⟩
    let u₂ : Fin n := ⟨2, by omega⟩
    by_contra hno
    push Not at hno
    have h₀ : 0 = a.1 ∨ 0 = (σ a).1 := by
      by_cases h : u₀ = a
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val (hno u₀ h))
    have h₁ : 1 = a.1 ∨ 1 = (σ a).1 := by
      by_cases h : u₁ = a
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val (hno u₁ h))
    have h₂ : 2 = a.1 ∨ 2 = (σ a).1 := by
      by_cases h : u₂ = a
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val (hno u₂ h))
    omega
  obtain ⟨c, hca, hcσa⟩ := hex_c
  let q : TwoCycleQuandle n := TwoCycleQuandle.mkSwap a c hca.symm
  have hfix : (rInnSmul q (permToRightInn n σ)).val = q.val :=
    congrArg TwoCycleQuandle.val (by rw [MonoidHom.mem_ker.mp hσ, rInnSmul_one])
  rw [val_rInnSmul_permToRightInn, TwoCycleQuandle.val_mkSwap, conj_swap_eq] at hfix
  have happ := congrArg (fun τ : Equiv.Perm (Fin n) ↦ σ (τ a)) hfix
  simp only [Equiv.swap_apply_left] at happ
  have hne₁ : a ≠ σ⁻¹ a := fun h ↦ ha (by simpa using congrArg σ h)
  have hne₂ : a ≠ σ⁻¹ c := fun h ↦ hcσa (by simpa using (congrArg σ h).symm)
  rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂] at happ
  have hac_eq : a = c := by simpa using happ
  exact hca hac_eq.symm

/-- Canonical group isomorphism `RightInn (TwoCycleQuandle n) ≃* Equiv.Perm (Fin n)` for all
`3 ≤ n`. -/
noncomputable def rightInnTwoCycleEquivPerm {n : ℕ} (hn : 3 ≤ n) :
    RightInn (TwoCycleQuandle n) ≃* Equiv.Perm (Fin n) :=
  (MulEquiv.ofBijective (permToRightInn n)
    ⟨injective_permToRightInn hn, surjective_permToRightInn n⟩).symm

/-- Inverse of `rightInnTwoCycleEquivPerm hn` is `permToRightInn n`. -/
@[simp, grind =] theorem rightInnTwoCycleEquivPerm_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (rightInnTwoCycleEquivPerm hn).symm σ = permToRightInn n σ := rfl

/-- `rightInnTwoCycleEquivPerm hn` maps `permToRightInn n σ` back to `σ`. -/
@[simp, grind =] theorem rightInnTwoCycleEquivPerm_permToRightInn {n : ℕ} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    rightInnTwoCycleEquivPerm hn (permToRightInn n σ) = σ :=
  (MulEquiv.ofBijective (permToRightInn n)
    ⟨injective_permToRightInn hn, surjective_permToRightInn n⟩).symm_apply_apply σ

/-- `rightInnTwoCycleEquivPerm hn` maps every symmetry `symmInn x` to the transposition `x.val`. -/
@[simp, grind =] theorem rightInnTwoCycleEquivPerm_symmInn {n : ℕ} (hn : 3 ≤ n)
    (x : TwoCycleQuandle n) :
    rightInnTwoCycleEquivPerm hn (symmInn x) = x.val := by
  rw [← permToRightInn_val x, rightInnTwoCycleEquivPerm_permToRightInn]

/-- Canonical group isomorphism `RightInn (TwoCycleQuandle n) ≃* (Equiv.Perm (Fin n))ᵐᵒᵖ` for all
`3 ≤ n`. -/
noncomputable def rightInnTwoCycleEquivPermOp {n : ℕ} (hn : 3 ≤ n) :
    RightInn (TwoCycleQuandle n) ≃* (Equiv.Perm (Fin n))ᵐᵒᵖ :=
  (rightInnTwoCycleEquivPerm hn).trans (MulEquiv.inv' (Equiv.Perm (Fin n)))

/-- For `3 ≤ n`, every symmetry `symmInn x` in `RightInn (TwoCycleQuandle n)` has order `2`. -/
theorem orderOf_symmInn_twoCycleQuandle {n : ℕ} (hn : 3 ≤ n) (x : TwoCycleQuandle n) :
    orderOf (symmInn x) = 2 := by
  have hdvd : orderOf (symmInn x) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by rw [sq, symmInn_mul_self_twoCycleQuandle])
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exfalso
    have hx1 : symmInn x = 1 := orderOf_eq_one_iff.mp h1
    have hval := congrArg (rightInnTwoCycleEquivPerm hn) hx1
    rw [rightInnTwoCycleEquivPerm_symmInn, map_one] at hval
    have hcard := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card) hval
    simp [TwoCycleQuandle.card_support_val] at hcard
  · exact h2

end TwoCycleSubquandle

/-! ### 2. Infinite Product `TwoCycleProdQuandle` and Sequential Prefix System -/

section ProductAndPrefixSystem

/-- Index subtype `{ n : ℕ // 2 ≤ n }` for the infinite product `∏_{n=2}^∞ M_n`. -/
abbrev IdxGeTwo : Type := { n : ℕ // 2 ≤ n }

/-- Infinite Cartesian product quandle `Q = ∏_{n=2}^∞ M_n` of the `2`-cycle subquandles. -/
abbrev TwoCycleProdQuandle : Type := ∀ i : IdxGeTwo, TwoCycleQuandle i.1

/-- Distinguished basepoint in `TwoCycleProdQuandle` having `(0 1)` in every coordinate. -/
def baseTwoCycleProd : TwoCycleProdQuandle :=
  fun i ↦ TwoCycleQuandle.baseSwap i.1 i.2

/-- `TwoCycleProdQuandle` is inhabited by `baseTwoCycleProd`. -/
scoped instance instInhabitedTwoCycleProdQuandle : Inhabited TwoCycleProdQuandle :=
  ⟨baseTwoCycleProd⟩

/-- `TwoCycleProdQuandle` is a profinite quandle under the product topology. -/
theorem isProfiniteQuandle_twoCycleProdQuandle : IsProfiniteQuandle TwoCycleProdQuandle :=
  inferInstance

/-- `TwoCycleProdQuandle` is involutory (a kei). -/
theorem isInvolutory_twoCycleProdQuandle : Rack.IsInvolutory TwoCycleProdQuandle := by
  rw [isInvolutory_iff_rAct]
  intro x y
  funext i
  exact isInvolutory_iff_rAct.mp (isInvolutory_twoCycleQuandle i.1) (x i) (y i)

/-- Every symmetry `symmInn q` of `TwoCycleProdQuandle` squares to `1`. -/
@[simp, grind =] theorem symmInn_mul_self_twoCycleProdQuandle (q : TwoCycleProdQuandle) :
    symmInn q * symmInn q = 1 := by
  refine RightInn.ext_rInnSmul fun x ↦ ?_
  rw [rInnSmul_mul, rInnSmul_symmInn, rInnSmul_symmInn, rInnSmul_one]
  exact isInvolutory_iff_rAct.mp isInvolutory_twoCycleProdQuandle x q

/-- Surjectivity of coordinate evaluation `ShelfHom.piEval _ i` on any product of nonempty
`TwoCycleQuandle` factors. -/
theorem surjective_twoCyclePiEval {ι : Type*} {f : ι → ℕ} (hf : ∀ i : ι, 2 ≤ f i) (i : ι) :
    Function.Surjective (ShelfHom.piEval (fun j : ι ↦ TwoCycleQuandle (f j)) i) := by
  intro y
  classical
  refine ⟨fun j ↦ if h : j = i then h ▸ y else TwoCycleQuandle.baseSwap (f j) (hf j), ?_⟩
  change (if h : i = i then h ▸ y else TwoCycleQuandle.baseSwap (f i) (hf i)) = y
  simp

/-- Every symmetry `symmInn q` of `TwoCycleProdQuandle` has order `2`. -/
theorem orderOf_symmInn_twoCycleProdQuandle (q : TwoCycleProdQuandle) :
    orderOf (symmInn q) = 2 := by
  let i₃ : IdxGeTwo := ⟨3, by decide⟩
  have hdvd : orderOf (symmInn q) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by rw [sq, symmInn_mul_self_twoCycleProdQuandle])
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exfalso
    have hq1 : symmInn q = 1 := orderOf_eq_one_iff.mp h1
    have hmap := congrArg
      (RightInn.map (ShelfHom.piEval (fun j : IdxGeTwo ↦ TwoCycleQuandle j.1) i₃)
        (surjective_twoCyclePiEval (fun j : IdxGeTwo ↦ j.2) i₃)) hq1
    rw [RightInn.map_symmInn, ShelfHom.piEval_apply, map_one] at hmap
    have hord := congrArg orderOf hmap
    rw [orderOf_symmInn_twoCycleQuandle (by decide : 3 ≤ 3) (q i₃), orderOf_one] at hord
    omega
  · exact h2

/-- Finite index subtype `{ k : ℕ // 2 ≤ k ∧ k ≤ N + 2 }` for the `N`-th finite prefix product
`∏_{k=2}^{N+2} M_k`. -/
abbrev PrefixIdx (N : ℕ) : Type := { k : ℕ // 2 ≤ k ∧ k ≤ N + 2 }

/-- Finiteness of `PrefixIdx N` for every `N : ℕ`. -/
scoped instance instFinitePrefixIdx (N : ℕ) : Finite (PrefixIdx N) :=
  Finite.of_injective (fun j : PrefixIdx N ↦ (⟨j.1, by omega⟩ : Fin (N + 3)))
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Fin.val h)

/-- Sequential inverse system `M_2 ← M_2 × M_3 ← M_2 × M_3 × M_4 ← ⋯` indexed by `ℕ`, whose
`N`-th object is `∏_{k=2}^{N+2} TwoCycleQuandle k` and whose transition maps project onto prefixes.
-/
def twoCyclePrefixSystem : QuandleInverseSystem.{0, 0} ℕ where
  obj N := ∀ j : PrefixIdx N, TwoCycleQuandle j.1
  map {_ _} h :=
    { toFun := fun x j ↦ x ⟨j.1, j.2.1, by have := j.2.2; omega⟩
      map_act' := rfl }
  map_refl _ := DFunLike.ext _ _ fun _ ↦ funext fun _ ↦ rfl
  map_trans {_ _ _} _ _ := DFunLike.ext _ _ fun _ ↦ funext fun _ ↦ rfl

/-- Component type of `twoCyclePrefixSystem` at `N : ℕ`. -/
theorem twoCyclePrefixSystem_obj (N : ℕ) :
    twoCyclePrefixSystem.obj N = (∀ j : PrefixIdx N, TwoCycleQuandle j.1) := rfl

/-- Pointwise evaluation of transition maps in `twoCyclePrefixSystem`. -/
@[simp, grind =] theorem twoCyclePrefixSystem_map_apply {N M : ℕ} (h : N ≤ M)
    (x : twoCyclePrefixSystem.obj M) (j : PrefixIdx N) :
    twoCyclePrefixSystem.map h x j = x ⟨j.1, j.2.1, by have := j.2.2; omega⟩ := rfl

/-- Every component quandle `twoCyclePrefixSystem.obj N` is finite. -/
instance instFiniteTwoCyclePrefixObj (N : ℕ) : Finite (twoCyclePrefixSystem.obj N) :=
  inferInstanceAs (Finite (∀ j : PrefixIdx N, TwoCycleQuandle j.1))

/-- Every transition map in `twoCyclePrefixSystem` is surjective. -/
theorem isSurjective_twoCyclePrefixSystem : twoCyclePrefixSystem.IsSurjective := by
  intro N M h x
  refine ⟨fun j ↦ if hj : j.1 ≤ N + 2 then x ⟨j.1, j.2.1, hj⟩
      else TwoCycleQuandle.baseSwap j.1 j.2.1, funext fun j ↦ ?_⟩
  change (if hj : j.1 ≤ N + 2 then x ⟨j.1, j.2.1, hj⟩ else _) = x j
  split_ifs with hj
  · rfl
  · exact False.elim (hj j.2.2)

/-- Every projection `twoCyclePrefixSystem.proj N` from `twoCyclePrefixSystem.Limit` is surjective.
-/
theorem surjective_proj_twoCyclePrefixSystem (N : ℕ) :
    Function.Surjective (twoCyclePrefixSystem.proj N) :=
  twoCyclePrefixSystem.surjective_proj isSurjective_twoCyclePrefixSystem N

/-- Canonical topological quandle isomorphism between `TwoCycleProdQuandle` and
`twoCyclePrefixSystem.Limit`. -/
def twoCycleProdTopEquivPrefixLimit :
    TopQuandleEquiv TwoCycleProdQuandle twoCyclePrefixSystem.Limit where
  toFun q := ⟨fun _ j ↦ q ⟨j.1, j.2.1⟩, fun _ _ _ ↦ rfl⟩
  invFun x i := x (i.1 - 2) ⟨i.1, i.2, by omega⟩
  left_inv _ := funext fun _ ↦ rfl
  right_inv x := by
    refine QuandleInverseSystem.Limit.ext fun N ↦ funext fun j ↦ ?_
    have hle : j.1 - 2 ≤ N := by have := j.2.2; omega
    exact congrFun (x.2 hle) ⟨j.1, j.2.1, by omega⟩
  map_act' := rfl
  continuous_toFun := by
    have hcont_N : ∀ N : ℕ,
        @Continuous TwoCycleProdQuandle (twoCyclePrefixSystem.obj N) inferInstance ⊥
          (fun q j ↦ q ⟨j.1, j.2.1⟩) := fun N ↦ by
      have hc : Continuous (fun (q : TwoCycleProdQuandle) (j : PrefixIdx N) ↦ q ⟨j.1, j.2.1⟩) :=
        continuous_pi fun j ↦ continuous_apply (⟨j.1, j.2.1⟩ : IdxGeTwo)
      exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
        (isOpen_discrete (α := ∀ j : PrefixIdx N, TwoCycleQuandle j.1) U).preimage hc
    let _ : ∀ N : ℕ, TopologicalSpace (twoCyclePrefixSystem.obj N) := fun _ ↦ ⊥
    exact continuous_induced_rng.mpr (continuous_pi hcont_N)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    let _ : TopologicalSpace (twoCyclePrefixSystem.obj (i.1 - 2)) := ⊥
    have _ : DiscreteTopology (twoCyclePrefixSystem.obj (i.1 - 2)) := ⟨rfl⟩
    exact (continuous_of_discreteTopology
      (f := fun y : twoCyclePrefixSystem.obj (i.1 - 2) ↦ y ⟨i.1, i.2, by omega⟩)).comp
      (twoCyclePrefixSystem.continuous_proj (i.1 - 2))

/-- Coordinate evaluation of `twoCycleProdTopEquivPrefixLimit`. -/
@[simp, grind =] theorem twoCycleProdTopEquivPrefixLimit_apply
    (q : TwoCycleProdQuandle) (N : ℕ) (j : PrefixIdx N) :
    twoCycleProdTopEquivPrefixLimit q N j = q ⟨j.1, j.2.1⟩ := rfl

/-- Coordinate evaluation of `twoCycleProdTopEquivPrefixLimit.symm`. -/
@[simp, grind =] theorem twoCycleProdTopEquivPrefixLimit_symm_apply
    (x : twoCyclePrefixSystem.Limit) (i : IdxGeTwo) :
    twoCycleProdTopEquivPrefixLimit.symm x i = x (i.1 - 2) ⟨i.1, i.2, by omega⟩ := rfl

end ProductAndPrefixSystem

/-! ### 3. The `2⌊n/2⌋`-Cycle `evenPrefixCycle`, `ellDiagram`, and Uniform Support Bounds -/

section EvenPrefixCycleAndEll

/-- Product `(0 1)(1 2)…(k-1 k)` of the first `k` adjacent transpositions in `Equiv.Perm (Fin n)`
for `k < n`, forming the `(k + 1)`-cycle `(0 1 … k)`. -/
def adjCyclePerm (n : ℕ) : ∀ (k : ℕ), k < n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | k + 1, hk => adjCyclePerm n k (by omega) * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩

private theorem adjCyclePerm_apply (n : ℕ) : ∀ (k : ℕ) (hk : k < n) (x : Fin n),
    adjCyclePerm n k hk x =
      if hx : x.1 < k then ⟨x.1 + 1, by omega⟩
      else if x.1 = k then ⟨0, by omega⟩
      else x
  | 0, _, x => by
    change x = _
    split_ifs with h₁ h₂
    · omega
    · exact Fin.ext h₂
    · rfl
  | k + 1, hk, x => by
    simp only [adjCyclePerm, Equiv.Perm.mul_apply]
    by_cases hlt : x.1 < k
    · have hne₁ : x ≠ ⟨k, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
      have hne₂ : x ≠ ⟨k + 1, hk⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂, adjCyclePerm_apply n k _ x]
      have hlt' : x.1 < k + 1 := by omega
      simp [hlt, hlt']
    · by_cases heq : x.1 = k
      · have hx : x = ⟨k, by omega⟩ := Fin.ext heq
        rw [hx, Equiv.swap_apply_left, adjCyclePerm_apply n k _ ⟨k + 1, hk⟩]
        simp
      · by_cases heq1 : x.1 = k + 1
        · have hx : x = ⟨k + 1, hk⟩ := Fin.ext heq1
          rw [hx, Equiv.swap_apply_right, adjCyclePerm_apply n k _ ⟨k, by omega⟩]
          simp
        · have hne₁ : x ≠ ⟨k, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
          have hne₂ : x ≠ ⟨k + 1, hk⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂, adjCyclePerm_apply n k _ x]
          have hnlt : ¬ x.1 < k := by omega
          have hnlt1 : ¬ x.1 < k + 1 := by omega
          simp [hnlt, hnlt1, heq, heq1]

private theorem sign_adjCyclePerm (n : ℕ) : ∀ (k : ℕ) (hk : k < n),
    Equiv.Perm.sign (adjCyclePerm n k hk) = (-1 : ℤˣ) ^ k
  | 0, _ => by simp [adjCyclePerm]
  | k + 1, hk => by
    rw [adjCyclePerm, map_mul, sign_adjCyclePerm n k, Equiv.Perm.sign_swap (by simp), pow_succ]

/-- Explicit `2⌊n/2⌋`-cycle `(0 1 … 2⌊n/2⌋ - 1)` in `Equiv.Perm (Fin n)` for `2 ≤ n`
(corresponding to `(1 2 … 2⌊n/2⌋)` on `{1, …, n}`). -/
def evenPrefixCycle (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  adjCyclePerm n (2 * (n / 2) - 1) (by omega)

/-- Pointwise evaluation formula for `evenPrefixCycle n hn`. -/
theorem evenPrefixCycle_apply {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    evenPrefixCycle n hn x =
      if hx : x.1 < 2 * (n / 2) - 1 then ⟨x.1 + 1, by omega⟩
      else if x.1 = 2 * (n / 2) - 1 then ⟨0, by omega⟩
      else x :=
  adjCyclePerm_apply n (2 * (n / 2) - 1) (by omega) x

/-- Characterization of the support of `evenPrefixCycle n hn`: `x` is moved iff `x < 2 * (n / 2)`.
-/
@[grind =] theorem mem_support_evenPrefixCycle {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    x ∈ (evenPrefixCycle n hn).support ↔ x.1 < 2 * (n / 2) := by
  rw [Equiv.Perm.mem_support, evenPrefixCycle_apply]
  split_ifs with h₁ h₂
  · refine ⟨fun _ ↦ by omega, fun _ h ↦ ?_⟩
    simp [Fin.ext_iff] at h
  · refine ⟨fun _ ↦ by omega, fun _ h ↦ ?_⟩
    simp [Fin.ext_iff] at h; omega
  · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ by omega⟩

/-- Support cardinality of `evenPrefixCycle n hn` equals `2 * (n / 2)`. -/
@[simp, grind =] theorem card_support_evenPrefixCycle (n : ℕ) (hn : 2 ≤ n) :
    (evenPrefixCycle n hn).support.card = 2 * (n / 2) := by
  let emb : Fin (2 * (n / 2)) ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsupp : (evenPrefixCycle n hn).support = Finset.univ.map emb := by
    ext x
    simp only [mem_support_evenPrefixCycle, Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨j, hj⟩ ↦ by subst hj; exact j.2⟩
  rw [hsupp, Finset.card_map, Finset.card_fin]

private theorem evenPrefixCycle_pow_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ {j : ℕ} (hj : j < 2 * (n / 2)),
      ((evenPrefixCycle n hn ^ j) ⟨0, by omega⟩ : Fin n) = ⟨j, by omega⟩
  | 0, _ => rfl
  | j + 1, hj => by
    rw [pow_succ', Equiv.Perm.mul_apply, evenPrefixCycle_pow_zero hn (by omega),
      evenPrefixCycle_apply]
    have hlt : j < 2 * (n / 2) - 1 := by omega
    simp [hlt]

/-- `evenPrefixCycle n hn` is a single cycle in `Equiv.Perm (Fin n)` for every `2 ≤ n`. -/
theorem isCycle_evenPrefixCycle (n : ℕ) (hn : 2 ≤ n) : (evenPrefixCycle n hn).IsCycle := by
  refine ⟨⟨0, by omega⟩, ?_, fun y hy ↦ ?_⟩
  · rw [← Equiv.Perm.mem_support, mem_support_evenPrefixCycle]
    dsimp only
    omega
  · have hy_lt : y.1 < 2 * (n / 2) :=
      (mem_support_evenPrefixCycle hn y).mp (Equiv.Perm.mem_support.mpr hy)
    exact ⟨(y.1 : ℤ), by simpa using evenPrefixCycle_pow_zero hn hy_lt⟩

/-- For every `2 ≤ n`, `evenPrefixCycle n hn` is an odd permutation (`sign = -1`). -/
@[simp, grind =] theorem sign_evenPrefixCycle (n : ℕ) (hn : 2 ≤ n) :
    Equiv.Perm.sign (evenPrefixCycle n hn) = -1 := by
  rw [evenPrefixCycle, sign_adjCyclePerm]
  have hodd : ∃ m : ℕ, 2 * (n / 2) - 1 = 2 * m + 1 := ⟨n / 2 - 1, by omega⟩
  obtain ⟨m, hm⟩ := hodd
  rw [hm, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem sign_list_prod_swaps {n : ℕ} :
    ∀ (l : List (Equiv.Perm (Fin n))), (∀ σ ∈ l, σ.IsSwap) →
      Equiv.Perm.sign l.prod = (-1 : ℤˣ) ^ l.length
  | [], _ => by simp
  | σ :: l, hl => by
    obtain ⟨a, b, hab, rfl⟩ := hl σ List.mem_cons_self
    rw [List.prod_cons, map_mul, Equiv.Perm.sign_swap hab,
      sign_list_prod_swaps l (fun τ hτ ↦ hl τ (List.mem_cons_of_mem _ hτ)),
      List.length_cons, pow_succ']

/-- Because `evenPrefixCycle n hn` (`2 ≤ n`) has odd parity (`sign = -1`), no list of `2 * (n / 2)`
transpositions in `Equiv.Perm (Fin n)` has product equal to `evenPrefixCycle n hn`. -/
theorem not_exists_even_swap_list_evenPrefixCycle {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ l : List (Equiv.Perm (Fin n)),
      l.length = 2 * (n / 2) ∧ (∀ σ ∈ l, σ.IsSwap) ∧ l.prod = evenPrefixCycle n hn := by
  rintro ⟨l, hlen, hswap, hprod⟩
  have hs := sign_list_prod_swaps l hswap
  rw [hprod, sign_evenPrefixCycle n hn, hlen, pow_mul, neg_one_sq, one_pow] at hs
  exact absurd hs (by decide)

/-- Ordered left-to-right product `f 0 * f 1 * ⋯ * f (K - 1)` of a `Fin K`-indexed sequence in a
monoid. -/
def finProd {G : Type*} [Monoid G] : ∀ {K : ℕ}, (Fin K → G) → G
  | 0, _ => 1
  | _ + 1, f => finProd (fun r ↦ f r.castSucc) * f (Fin.last _)

private theorem map_finProd {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) :
    ∀ {K : ℕ} (f : Fin K → G), φ (finProd f) = finProd (fun r ↦ φ (f r))
  | 0, _ => φ.map_one
  | _ + 1, f => by rw [finProd, φ.map_mul, map_finProd φ, finProd]

private theorem rInnSmul_finProd_pi {ι : Type*} {Q : ι → Type*} [∀ i, Quandle (Q i)] :
    ∀ {K : ℕ} (f : Fin K → ∀ i, Q i) (x : ∀ i, Q i) (i : ι),
      rInnSmul x (finProd (fun r ↦ symmInn (f r))) i =
        rInnSmul (x i) (finProd (fun r ↦ symmInn (f r i)))
  | 0, _, _, _ => rfl
  | _ + 1, f, x, i => by
    rw [finProd, rInnSmul_mul, rInnSmul_symmInn, rAct_pi, finProd, rInnSmul_mul,
      rInnSmul_symmInn, rInnSmul_finProd_pi]

/-- Sequence of the first `k` adjacent `2`-cycles `(r, r + 1)` in `TwoCycleQuandle n` (`k < n`). -/
def adjSwapFin (n k : ℕ) (hk : k < n) : Fin k → TwoCycleQuandle n :=
  fun r ↦ TwoCycleQuandle.mkSwap ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (by simp [Fin.ext_iff])

private theorem finProd_val_adjSwapFin (n : ℕ) : ∀ (k : ℕ) (hk : k < n),
    finProd (fun r ↦ (adjSwapFin n k hk r).val) = adjCyclePerm n k hk
  | 0, _ => rfl
  | k + 1, hk => by
    rw [finProd, adjCyclePerm, ← finProd_val_adjSwapFin n k (by omega)]
    congr 1

/-- Extends `adjSwapFin n k hk` by `2 * d` copies of `baseSwap n hn` so its length is `k + 2 * d`
while preserving the product in `Equiv.Perm (Fin n)`. -/
def padSwapFin (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) (d : ℕ) :
    Fin (k + 2 * d) → TwoCycleQuandle n :=
  fun r ↦ if hr : r.1 < k then adjSwapFin n k hk ⟨r.1, hr⟩ else TwoCycleQuandle.baseSwap n hn

private theorem finProd_val_padSwapFin (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    ∀ (d : ℕ), finProd (fun r ↦ (padSwapFin n hn k hk d r).val) = adjCyclePerm n k hk
  | 0 => by
    change finProd (fun r : Fin k ↦ (padSwapFin n hn k hk 0 r).val) = adjCyclePerm n k hk
    have heq : (fun r : Fin k ↦ (padSwapFin n hn k hk 0 r).val) =
        fun r : Fin k ↦ (adjSwapFin n k hk r).val := by
      funext r
      unfold padSwapFin
      split_ifs with hr
      · rfl
      · exact False.elim (hr r.2)
    rw [heq, finProd_val_adjSwapFin]
  | d + 1 => by
    change finProd (fun r : Fin ((k + 2 * d) + 1 + 1) ↦ (padSwapFin n hn k hk (d + 1) r).val) = _
    rw [finProd, finProd]
    have hlast₁ : (padSwapFin n hn k hk (d + 1) (Fin.last (k + 2 * d + 1))).val =
        (TwoCycleQuandle.baseSwap n hn).val := by
      unfold padSwapFin
      split_ifs with hr
      · exfalso; rw [Fin.val_last] at hr; omega
      · rfl
    have hlast₂ : (padSwapFin n hn k hk (d + 1) (Fin.last (k + 2 * d)).castSucc).val =
        (TwoCycleQuandle.baseSwap n hn).val := by
      unfold padSwapFin
      split_ifs with hr
      · exfalso; rw [Fin.val_castSucc, Fin.val_last] at hr; omega
      · rfl
    have hinit : (fun r : Fin (k + 2 * d) ↦
        (padSwapFin n hn k hk (d + 1) r.castSucc.castSucc).val) =
        fun r : Fin (k + 2 * d) ↦ (padSwapFin n hn k hk d r).val := by
      funext r
      simp [padSwapFin, Fin.val_castSucc]
    rw [hlast₁, hlast₂, hinit, mul_assoc, TwoCycleQuandle.val_mul_self, mul_one,
      finProd_val_padSwapFin n hn k hk d]

private theorem finProd_cast {G : Type*} [Monoid G] {K₁ K₂ : ℕ} (h : K₁ = K₂) (f : Fin K₂ → G) :
    finProd (fun r : Fin K₁ ↦ f (r.cast h)) = finProd f := by
  subst h; rfl

/-- Sequence of `2 * m - 1` transpositions in `TwoCycleQuandle n` (`2 ≤ n`, `n / 2 ≤ m`) whose
product in `Equiv.Perm (Fin n)` equals `evenPrefixCycle n hn`. -/
def paddedEvenPrefixSwaps (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : n / 2 ≤ m) :
    Fin (2 * m - 1) → TwoCycleQuandle n :=
  fun r ↦ padSwapFin n hn (2 * (n / 2) - 1) (by omega) (m - n / 2)
    (r.cast (by omega))

/-- Multiplying the underlying transpositions of `paddedEvenPrefixSwaps n hn m hm` recovers
`evenPrefixCycle n hn`. -/
theorem finProd_val_paddedEvenPrefixSwaps (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : n / 2 ≤ m) :
    finProd (fun r ↦ (paddedEvenPrefixSwaps n hn m hm r).val) = evenPrefixCycle n hn := by
  unfold paddedEvenPrefixSwaps evenPrefixCycle
  rw [finProd_cast (by omega) (fun r ↦ (padSwapFin n hn (2 * (n / 2) - 1) (by omega)
    (m - n / 2) r).val), finProd_val_padSwapFin]

/-- `N`-th prefix inner automorphism in `RightInn (twoCyclePrefixSystem.obj N)` acting at every
coordinate `j` (`2 ≤ j ≤ N + 2`) by `evenPrefixCycle j.1 j.2.1`. -/
def ellPrefix (N : ℕ) : RightInn (twoCyclePrefixSystem.obj N) :=
  finProd fun r : Fin (2 * ((N + 2) / 2) - 1) ↦
    symmInn (fun j : PrefixIdx N ↦
      paddedEvenPrefixSwaps j.1 j.2.1 ((N + 2) / 2) (by have := j.2.2; omega) r)

/-- Pointwise action of `ellPrefix N` on `x : twoCyclePrefixSystem.obj N` at coordinate `j`. -/
@[simp, grind =] theorem rInnSmul_ellPrefix (N : ℕ) (x : twoCyclePrefixSystem.obj N)
    (j : PrefixIdx N) :
    rInnSmul x (ellPrefix N) j =
      rInnSmul (x j) (permToRightInn j.1 (evenPrefixCycle j.1 j.2.1)) := by
  have hpi : rInnSmul x (ellPrefix N) j =
      rInnSmul (x j) (finProd fun r : Fin (2 * ((N + 2) / 2) - 1) ↦
        symmInn (paddedEvenPrefixSwaps j.1 j.2.1 ((N + 2) / 2) (by have := j.2.2; omega) r)) :=
    rInnSmul_finProd_pi (Q := fun k : PrefixIdx N ↦ TwoCycleQuandle k.1)
      (fun r k ↦ paddedEvenPrefixSwaps k.1 k.2.1 ((N + 2) / 2) (by have := k.2.2; omega) r) x j
  rw [hpi]
  have hhom : finProd (fun r : Fin (2 * ((N + 2) / 2) - 1) ↦
      symmInn (paddedEvenPrefixSwaps j.1 j.2.1 ((N + 2) / 2) (by have := j.2.2; omega) r)) =
      permToRightInn j.1 (evenPrefixCycle j.1 j.2.1) := by
    simp only [← permToRightInn_val]
    rw [← map_finProd (permToRightInn j.1), finProd_val_paddedEvenPrefixSwaps]
  rw [hhom]

/-- Explicit thread `\ell = ⟨\ell_n⟩` in `ProfiniteInnDiagram twoCyclePrefixSystem _`, whose
component at level `N` acts on each coordinate `j` (`2 ≤ j ≤ N + 2`) by the `2⌊j/2⌋`-cycle
`evenPrefixCycle j`. -/
noncomputable def ellDiagram :
    ProfiniteInnDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem :=
  ⟨ellPrefix, by
    intro N M h
    change ellPrefix N = RightInn.map (twoCyclePrefixSystem.map h)
      (twoCyclePrefixSystem.isSurjective_iff.mp isSurjective_twoCyclePrefixSystem h) (ellPrefix M)
    refine RightInn.ext_rInnSmul fun y ↦ ?_
    obtain ⟨x, rfl⟩ := isSurjective_twoCyclePrefixSystem h y
    rw [RightInn.rInnSmul_map]
    funext j
    rw [twoCyclePrefixSystem_map_apply, rInnSmul_ellPrefix, rInnSmul_ellPrefix,
      twoCyclePrefixSystem_map_apply]⟩

/-- Component evaluation of `ellDiagram` at `N : ℕ` equals `ellPrefix N`. -/
@[simp, grind =] theorem ellDiagram_apply (N : ℕ) : ellDiagram N = ellPrefix N := rfl

/-- Group homomorphism `RightInn TwoCycleProdQuandle →* Equiv.Perm (Fin n)` extracting the
induced permutation at coordinate `n` for `3 ≤ n`. -/
noncomputable def coordPermHom (n : ℕ) (hn : 3 ≤ n) :
    RightInn TwoCycleProdQuandle →* Equiv.Perm (Fin n) :=
  let i : IdxGeTwo := ⟨n, by omega⟩
  (rightInnTwoCycleEquivPerm hn).toMonoidHom.comp
    (RightInn.map (ShelfHom.piEval (fun j : IdxGeTwo ↦ TwoCycleQuandle j.1) i)
      (surjective_twoCyclePiEval (fun j : IdxGeTwo ↦ j.2) i))

/-- `coordPermHom n hn` sends a symmetry `symmInn q` to `(q ⟨n, _⟩).val`. -/
@[simp, grind =] theorem coordPermHom_symmInn (n : ℕ) (hn : 3 ≤ n)
    (q : TwoCycleProdQuandle) :
    coordPermHom n hn (symmInn q) = (q ⟨n, by omega⟩).val := by
  simp [coordPermHom]

/-- Surjectivity of `coordPermHom n hn` for every `3 ≤ n`. -/
theorem surjective_coordPermHom (n : ℕ) (hn : 3 ≤ n) :
    Function.Surjective (coordPermHom n hn) :=
  (rightInnTwoCycleEquivPerm hn).surjective.comp
    (RightInn.surjective_map _
      (surjective_twoCyclePiEval (fun j : IdxGeTwo ↦ j.2) ⟨n, by omega⟩))

private theorem reverse_prod_swaps_eq_inv {n : ℕ} :
    ∀ (l : List (Equiv.Perm (Fin n))), (∀ σ ∈ l, σ.IsSwap) → l.reverse.prod = l.prod⁻¹
  | [], _ => by simp
  | σ :: l, hl => by
    obtain ⟨a, b, _, rfl⟩ := hl σ List.mem_cons_self
    rw [List.reverse_cons, List.prod_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, mul_inv_rev, Equiv.swap_inv,
      reverse_prod_swaps_eq_inv l (fun τ hτ ↦ hl τ (List.mem_cons_of_mem _ hτ))]

/-- Every element `g : RightInn TwoCycleProdQuandle` admits a single word length `k : ℕ` such that
for all `n ≥ 3`, `coordPermHom n hn g` is a product of `k` transpositions in `Equiv.Perm (Fin n)`.
-/
theorem exists_uniform_swap_word_rightInn_twoCycleProd (g : RightInn TwoCycleProdQuandle) :
    ∃ k : ℕ, ∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ l : List (Equiv.Perm (Fin n)),
        l.length = k ∧ (∀ σ ∈ l, σ.IsSwap) ∧ l.prod = coordPermHom n hn g := by
  have hg : g ∈ Subgroup.closure (Set.range (symmInn : TwoCycleProdQuandle → _)) := by
    rw [RightInn.closure_range_symmInn]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨q, rfl⟩ := hu
    refine ⟨1, fun n hn ↦ ⟨[(q ⟨n, by omega⟩).val], rfl, ?_, by simp⟩⟩
    intro σ hσ
    rcases List.mem_singleton.mp hσ with rfl
    exact (q ⟨n, by omega⟩).isSwap
  | one =>
    exact ⟨0, fun n hn ↦ ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨k₁, hk₁⟩ := ihu
    obtain ⟨k₂, hk₂⟩ := ihv
    refine ⟨k₁ + k₂, fun n hn ↦ ?_⟩
    obtain ⟨l₁, hl₁_len, hl₁_swap, hl₁_prod⟩ := hk₁ n hn
    obtain ⟨l₂, hl₂_len, hl₂_swap, hl₂_prod⟩ := hk₂ n hn
    refine ⟨l₁ ++ l₂, by rw [List.length_append, hl₁_len, hl₂_len], ?_, ?_⟩
    · intro σ hσ
      rcases List.mem_append.mp hσ with h | h
      · exact hl₁_swap σ h
      · exact hl₂_swap σ h
    · rw [List.prod_append, hl₁_prod, hl₂_prod, map_mul]
  | inv u _ ihu =>
    obtain ⟨k, hk⟩ := ihu
    refine ⟨k, fun n hn ↦ ?_⟩
    obtain ⟨l, hl_len, hl_swap, hl_prod⟩ := hk n hn
    refine ⟨l.reverse, by rw [List.length_reverse, hl_len], ?_, ?_⟩
    · intro σ hσ; exact hl_swap σ (List.mem_reverse.mp hσ)
    · rw [reverse_prod_swaps_eq_inv l hl_swap, hl_prod, map_inv]

/-- Uniform support cardinality bound on `RightInn TwoCycleProdQuandle`: for every
`g : RightInn TwoCycleProdQuandle`, there exists `B : ℕ` bounding `(coordPermHom n hn g).support`
for all `n ≥ 3`. -/
theorem exists_support_card_bound_rightInn_twoCycleProd (g : RightInn TwoCycleProdQuandle) :
    ∃ B : ℕ, ∀ (n : ℕ) (hn : 3 ≤ n), (coordPermHom n hn g).support.card ≤ B := by
  have hg : g ∈ Subgroup.closure (Set.range (symmInn : TwoCycleProdQuandle → _)) := by
    rw [RightInn.closure_range_symmInn]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨q, rfl⟩ := hu
    exact ⟨2, fun n hn ↦ by rw [coordPermHom_symmInn, TwoCycleQuandle.card_support_val]⟩
  | one =>
    exact ⟨0, fun n hn ↦ by simp⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨B₁, hB₁⟩ := ihu
    obtain ⟨B₂, hB₂⟩ := ihv
    refine ⟨B₁ + B₂, fun n hn ↦ ?_⟩
    rw [map_mul]
    exact ((Finset.card_le_card (Equiv.Perm.support_mul_le _ _)).trans
      (Finset.card_union_le _ _)).trans (Nat.add_le_add (hB₁ n hn) (hB₂ n hn))
  | inv u _ ihu =>
    obtain ⟨B, hB⟩ := ihu
    refine ⟨B, fun n hn ↦ ?_⟩
    rw [map_inv, Equiv.Perm.support_inv]
    exact hB n hn

/-- `ellDiagram` does not belong to the range of `rightInnToDiagramOfEquiv` from
`RightInn TwoCycleProdQuandle` into `ProfiniteInnDiagram twoCyclePrefixSystem _`. -/
theorem ellDiagram_notMem_range_rightInnToDiagramOfEquiv :
    ellDiagram ∉ Set.range
      (rightInnToDiagramOfEquiv twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
        surjective_proj_twoCyclePrefixSystem twoCycleProdTopEquivPrefixLimit.toShelfEquiv) := by
  rintro ⟨g, hg⟩
  obtain ⟨B, hB⟩ := exists_support_card_bound_rightInn_twoCycleProd g
  let n : ℕ := 2 * (B + 2)
  let N : ℕ := n - 2
  let i : IdxGeTwo := ⟨n, by omega⟩
  let j : PrefixIdx N := ⟨n, by omega, by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hN : rightInnToDiagramOfEquiv twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
      surjective_proj_twoCyclePrefixSystem twoCycleProdTopEquivPrefixLimit.toShelfEquiv g N =
      ellPrefix N :=
    congrArg (fun w : ProfiniteInnDiagram twoCyclePrefixSystem _ ↦ w N) hg
  let πj : twoCyclePrefixSystem.obj N →◃ TwoCycleQuandle n :=
    ShelfHom.piEval (fun k : PrefixIdx N ↦ TwoCycleQuandle k.1) j
  have hπj : Function.Surjective πj :=
    surjective_twoCyclePiEval (fun k : PrefixIdx N ↦ k.2.1) j
  have hcoord : RightInn.map (ShelfHom.piEval (fun k : IdxGeTwo ↦ TwoCycleQuandle k.1) i)
      (surjective_twoCyclePiEval (fun k : IdxGeTwo ↦ k.2) i) g =
      RightInn.map πj hπj (ellPrefix N) := by
    rw [← hN, rightInnToDiagramOfEquiv_apply]
    refine RightInn.ext_rInnSmul fun y ↦ ?_
    obtain ⟨q, rfl⟩ := surjective_twoCyclePiEval (fun k : IdxGeTwo ↦ k.2) i y
    have hq : πj (twoCyclePrefixSystem.proj N (twoCycleProdTopEquivPrefixLimit.toShelfEquiv q)) =
        ShelfHom.piEval (fun k : IdxGeTwo ↦ TwoCycleQuandle k.1) i q := rfl
    rw [RightInn.rInnSmul_map]
    conv_rhs => rw [← hq]
    rw [RightInn.rInnSmul_map, RightInn.rInnSmul_map, RightInn.rInnSmul_mulEquivCongr]
    rfl
  have hell_j : RightInn.map πj hπj (ellPrefix N) =
      permToRightInn n (evenPrefixCycle n (by omega)) := by
    refine RightInn.ext_rInnSmul fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hπj y
    rw [RightInn.rInnSmul_map]
    exact rInnSmul_ellPrefix N x j
  have hperm : coordPermHom n hn3 g = evenPrefixCycle n (by omega) := by
    unfold coordPermHom
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hcoord, hell_j,
      rightInnTwoCycleEquivPerm_permToRightInn]
  have hcard := hB n hn3
  rw [hperm, card_support_evenPrefixCycle] at hcard
  have hval : 2 * (n / 2) = 2 * (B + 2) := by change 2 * ((2 * (B + 2)) / 2) = 2 * (B + 2); omega
  omega

/-- `ellDiagram` does not belong to the range of `rightInnToDiagram` from
`RightInn twoCyclePrefixSystem.Limit` into `ProfiniteInnDiagram twoCyclePrefixSystem _`. -/
theorem ellDiagram_notMem_range_rightInnToDiagram :
    ellDiagram ∉ Set.range
      (rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
        surjective_proj_twoCyclePrefixSystem) := by
  rintro ⟨g, hg⟩
  refine ellDiagram_notMem_range_rightInnToDiagramOfEquiv
    ⟨(RightInn.mulEquivCongr twoCycleProdTopEquivPrefixLimit.toShelfEquiv).symm g, ?_⟩
  apply GroupInverseSystem.Limit.ext
  intro N
  rw [rightInnToDiagramOfEquiv_apply, MulEquiv.apply_symm_apply, ← rightInnToDiagram_apply, hg]

end EvenPrefixCycleAndEll

/-! ### 4. Subspace Non-Profiniteness and Abstract Group Non-Profiniteness -/

section NonProfiniteness

/-- The embedded subgroup `(rightInnToDiagram twoCyclePrefixSystem …).range` is dense in
`ProfiniteInnDiagram twoCyclePrefixSystem _`. -/
theorem dense_range_rightInnToDiagram_twoCyclePrefix :
    Dense ((rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
      surjective_proj_twoCyclePrefixSystem).range :
      Set (ProfiniteInnDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem)) :=
  dense_range_rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
    surjective_proj_twoCyclePrefixSystem

/-- The embedded subgroup `(rightInnToDiagram twoCyclePrefixSystem …).range` is a proper subgroup of
`ProfiniteInnDiagram twoCyclePrefixSystem _`. -/
theorem range_rightInnToDiagram_twoCyclePrefix_ne_top :
    (rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
      surjective_proj_twoCyclePrefixSystem).range ≠ ⊤ := by
  intro htop
  apply ellDiagram_notMem_range_rightInnToDiagram
  change ellDiagram ∈ ((rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
    surjective_proj_twoCyclePrefixSystem).range : Set _)
  rw [htop]
  trivial

/-- The embedded image of `RightInn twoCyclePrefixSystem.Limit` in
`ProfiniteInnDiagram twoCyclePrefixSystem _` is not closed. -/
theorem not_isClosed_range_rightInnToDiagram_twoCyclePrefix :
    ¬ IsClosed ((rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
      surjective_proj_twoCyclePrefixSystem).range :
      Set (ProfiniteInnDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem)) := by
  intro hClosed
  apply ellDiagram_notMem_range_rightInnToDiagram
  change ellDiagram ∈ ((rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
    surjective_proj_twoCyclePrefixSystem).range : Set _)
  rw [← hClosed.closure_eq, dense_range_rightInnToDiagram_twoCyclePrefix.closure_eq]
  trivial

/-- Under the subspace topology inside `\widehat{\mathrm{Inn}}_D(Q)`, the image of
`RightInn twoCyclePrefixSystem.Limit` is not a profinite group. -/
theorem not_isProfiniteGroup_range_rightInnToDiagram_twoCyclePrefix :
    ¬ IsProfiniteGroup
      (rightInnToDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
        surjective_proj_twoCyclePrefixSystem).range := by
  rw [isProfiniteGroup_subgroup_iff_isClosed]
  exact not_isClosed_range_rightInnToDiagram_twoCyclePrefix

/-- Under the subspace topology inside `\widehat{\mathrm{Inn}}_D(Q)`, the image of
`RightInn TwoCycleProdQuandle` is not a profinite group. -/
theorem not_isProfiniteGroup_range_rightInnToDiagramOfEquiv_twoCycleProd :
    ¬ IsProfiniteGroup
      (rightInnToDiagramOfEquiv twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
        surjective_proj_twoCyclePrefixSystem twoCycleProdTopEquivPrefixLimit.toShelfEquiv).range :=
  by
  let Ψ := rightInnToDiagramOfEquiv twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
    surjective_proj_twoCyclePrefixSystem twoCycleProdTopEquivPrefixLimit.toShelfEquiv
  rw [isProfiniteGroup_subgroup_iff_isClosed]
  intro hClosed
  apply ellDiagram_notMem_range_rightInnToDiagramOfEquiv
  change ellDiagram ∈ (Ψ.range :
    Set (ProfiniteInnDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem))
  have hDense : Dense (Ψ.range :
      Set (ProfiniteInnDiagram twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem)) := by
    rw [MonoidHom.coe_range]
    exact denseRange_rightInnToDiagramOfEquiv twoCyclePrefixSystem isSurjective_twoCyclePrefixSystem
      surjective_proj_twoCyclePrefixSystem twoCycleProdTopEquivPrefixLimit.toShelfEquiv
  rw [← hClosed.closure_eq, hDense.closure_eq]
  trivial

/-- Product element equal to `x` at coordinate `m` and `baseSwap` at all other coordinates. -/
def singleCoordSwapProd (m : ℕ) (x : TwoCycleQuandle m) : TwoCycleProdQuandle :=
  fun i ↦ if h : i.1 = m then h ▸ x else TwoCycleQuandle.baseSwap i.1 i.2

/-- Product of two symmetries supported at coordinate `m`, acting as `x.val * y.val` at coordinate
`m` and trivially at all coordinates `i ≠ m`. -/
def singleCoordPair (m : ℕ) (x y : TwoCycleQuandle m) : RightInn TwoCycleProdQuandle :=
  symmInn (singleCoordSwapProd m x) * symmInn (singleCoordSwapProd m y)

private theorem rInnSmul_singleCoordPair_ne {m : ℕ} (x y : TwoCycleQuandle m)
    (z : TwoCycleProdQuandle) {i : IdxGeTwo} (hi : i.1 ≠ m) :
    rInnSmul z (singleCoordPair m x y) i = z i := by
  unfold singleCoordPair
  rw [rInnSmul_mul, rInnSmul_symmInn, rInnSmul_symmInn, rAct_pi, rAct_pi]
  have h₁ : singleCoordSwapProd m x i = TwoCycleQuandle.baseSwap i.1 i.2 := by
    simp [singleCoordSwapProd, hi]
  have h₂ : singleCoordSwapProd m y i = TwoCycleQuandle.baseSwap i.1 i.2 := by
    simp [singleCoordSwapProd, hi]
  rw [h₁, h₂]
  exact isInvolutory_iff_rAct.mp (isInvolutory_twoCycleQuandle i.1) (z i)
    (TwoCycleQuandle.baseSwap i.1 i.2)

private theorem singleCoordSwapProd_self {m : ℕ} (hm : 2 ≤ m) (x : TwoCycleQuandle m) :
    singleCoordSwapProd m x ⟨m, hm⟩ = x := by
  simp [singleCoordSwapProd]

private theorem coordPermHom_singleCoordPair {m : ℕ} (hm : 3 ≤ m) (x y : TwoCycleQuandle m) :
    coordPermHom m hm (singleCoordPair m x y) = x.val * y.val := by
  unfold singleCoordPair
  rw [map_mul, coordPermHom_symmInn, coordPermHom_symmInn,
    singleCoordSwapProd_self (by omega) x, singleCoordSwapProd_self (by omega) y]

private theorem rInnSmul_singleCoordPair_eq {m : ℕ} (hm : 2 ≤ m) (x y : TwoCycleQuandle m)
    (z : TwoCycleProdQuandle) :
    rInnSmul z (singleCoordPair m x y) ⟨m, hm⟩ =
      rAct (rAct (z ⟨m, hm⟩) x) y := by
  unfold singleCoordPair
  rw [rInnSmul_mul, rInnSmul_symmInn, rInnSmul_symmInn, rAct_pi, rAct_pi,
    singleCoordSwapProd_self hm x, singleCoordSwapProd_self hm y]

/-- For `4 ≤ m`, an element `g : RightInn TwoCycleProdQuandle` lies in the kernel of the `m`-th
coordinate projection `coordPermHom m _` if and only if `g` commutes with every two-swap test
element `singleCoordPair m x y` supported at coordinate `m`. -/
theorem mem_ker_coordPermHom_iff_comm_singleCoordPair {m : ℕ} (hm4 : 4 ≤ m)
    (g : RightInn TwoCycleProdQuandle) :
    g ∈ (coordPermHom m (by omega)).ker ↔
      ∀ x y : TwoCycleQuandle m, g * singleCoordPair m x y = singleCoordPair m x y * g := by
  let im : IdxGeTwo := ⟨m, by omega⟩
  have hm3 : 3 ≤ m := by omega
  constructor
  · intro hg x y
    have hg_map : RightInn.map (ShelfHom.piEval (fun j : IdxGeTwo ↦ TwoCycleQuandle j.1) im)
        (surjective_twoCyclePiEval (fun j : IdxGeTwo ↦ j.2) im) g = 1 :=
      (rightInnTwoCycleEquivPerm hm3).injective
        (by simpa [coordPermHom] using MonoidHom.mem_ker.mp hg)
    have hfix : ∀ w : TwoCycleProdQuandle, rInnSmul w g im = w im := fun w ↦ by
      have h := RightInn.rInnSmul_map (ShelfHom.piEval (fun j : IdxGeTwo ↦ TwoCycleQuandle j.1) im)
        (surjective_twoCyclePiEval (fun j : IdxGeTwo ↦ j.2) im) w g
      change rInnSmul (w im) _ = rInnSmul w g im at h
      rw [hg_map, rInnSmul_one] at h
      exact h.symm
    refine RightInn.ext_rInnSmul fun z ↦ funext fun i ↦ ?_
    by_cases him : i = im
    · subst him
      rw [rInnSmul_mul, rInnSmul_mul, hfix (rInnSmul z (singleCoordPair m x y)),
        rInnSmul_singleCoordPair_eq (by omega) x y (rInnSmul z g),
        rInnSmul_singleCoordPair_eq (by omega) x y z, hfix z]
    · have hne : i.1 ≠ m := fun h ↦ him (Subtype.ext h)
      rw [rInnSmul_mul, rInnSmul_singleCoordPair_ne x y (rInnSmul z g) hne, rInnSmul_mul]
      have h₁ := RightInn.rInnSmul_map
        (ShelfHom.piEval (fun j : IdxGeTwo ↦ TwoCycleQuandle j.1) i)
        (surjective_twoCyclePiEval (fun j : IdxGeTwo ↦ j.2) i) z g
      have h₂ := RightInn.rInnSmul_map
        (ShelfHom.piEval (fun j : IdxGeTwo ↦ TwoCycleQuandle j.1) i)
        (surjective_twoCyclePiEval (fun j : IdxGeTwo ↦ j.2) i)
        (rInnSmul z (singleCoordPair m x y)) g
      change rInnSmul (z i) _ = rInnSmul z g i at h₁
      change rInnSmul (rInnSmul z (singleCoordPair m x y) i) _ =
        rInnSmul (rInnSmul z (singleCoordPair m x y)) g i at h₂
      rw [rInnSmul_singleCoordPair_ne x y z hne] at h₂
      exact h₁.symm.trans h₂
  · intro hcomm
    rw [MonoidHom.mem_ker]
    set σ : Equiv.Perm (Fin m) := coordPermHom m hm3 g
    by_contra hne
    have hex_a : ∃ a : Fin m, σ a ≠ a := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    obtain ⟨a, ha⟩ := hex_a
    set b : Fin m := σ a
    have hcard_gt : 1 < ((Finset.univ : Finset (Fin m)) \ {a, b}).card := by
      have h₁ : ({a, b} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      have h₂ := Finset.le_card_sdiff ({a, b} : Finset (Fin m)) Finset.univ
      rw [Finset.card_fin] at h₂
      omega
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp hcard_gt
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hc hd
    have hca : c ≠ a := hc.1
    have hcb : c ≠ b := hc.2
    have hda : d ≠ a := hd.1
    have hdb : d ≠ b := hd.2
    let x : TwoCycleQuandle m := TwoCycleQuandle.mkSwap a c hca.symm
    let y : TwoCycleQuandle m := TwoCycleQuandle.mkSwap c d hcd
    have hπ := congrArg (coordPermHom m hm3) (hcomm x y)
    rw [map_mul, map_mul, coordPermHom_singleCoordPair hm3 x y] at hπ
    change σ * (x.val * y.val) = x.val * y.val * σ at hπ
    have happ := congrArg (fun τ : Equiv.Perm (Fin m) ↦ τ a) hπ
    simp only [x, y, TwoCycleQuandle.val_mkSwap, Equiv.Perm.mul_apply] at happ
    rw [Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm, Equiv.swap_apply_left] at happ
    change σ c = Equiv.swap a c (Equiv.swap c d b) at happ
    rw [Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm,
      Equiv.swap_apply_of_ne_of_ne ha hcb.symm] at happ
    exact hca (σ.injective happ)

/-- `RightInn TwoCycleProdQuandle` admits no compact Hausdorff group topology. -/
theorem not_exists_compact_t2_topologicalGroup_rightInn_twoCycleProd :
    ¬ ∃ (τ : TopologicalSpace (RightInn TwoCycleProdQuandle)),
      @IsTopologicalGroup (RightInn TwoCycleProdQuandle) τ _ ∧
      @CompactSpace (RightInn TwoCycleProdQuandle) τ ∧
      @T2Space (RightInn TwoCycleProdQuandle) τ := by
  rintro ⟨τ, hTopGrp, hComp, hT2⟩
  let H := RightInn TwoCycleProdQuandle
  let _ : TopologicalSpace H := τ
  have _ : IsTopologicalGroup H := hTopGrp
  have _ : CompactSpace H := hComp
  have _ : T2Space H := hT2
  have hKerClosed : ∀ (m : ℕ) (hm4 : 4 ≤ m),
      IsClosed ((coordPermHom m (by omega)).ker : Set H) := by
    intro m hm4
    have heq : ((coordPermHom m (by omega)).ker : Set H) =
        ⋂ (x : TwoCycleQuandle m) (y : TwoCycleQuandle m),
          { g : H | g * singleCoordPair m x y = singleCoordPair m x y * g } := by
      ext g
      simp only [SetLike.mem_coe, mem_ker_coordPermHom_iff_comm_singleCoordPair hm4,
        Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
    exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hFiberClosed : ∀ (m : ℕ) (hm4 : 4 ≤ m) (σ : Equiv.Perm (Fin m)),
      IsClosed (coordPermHom m (by omega) ⁻¹' {σ}) := by
    intro m hm4 σ
    obtain ⟨g₀, rfl⟩ := surjective_coordPermHom m (by omega) σ
    let π := coordPermHom m (by omega)
    have hpre : (π ⁻¹' {π g₀} : Set H) =
        (fun g : H ↦ g * g₀⁻¹) ⁻¹' (π.ker : Set H) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, mul_inv_eq_one]
    rw [hpre]
    exact (hKerClosed m hm4).preimage (continuous_id.mul continuous_const)
  let K : ℕ → Set H := fun M ↦
    ⋂ (m : { k : ℕ // 4 ≤ k ∧ k ≤ M + 4 }),
      coordPermHom m.1 (by have := m.2.1; omega) ⁻¹'
        {evenPrefixCycle m.1 (by have := m.2.1; omega)}
  have hK_closed : ∀ M : ℕ, IsClosed (K M) := fun M ↦
    isClosed_iInter fun m ↦ hFiberClosed m.1 m.2.1 _
  have hK_compact : ∀ M : ℕ, IsCompact (K M) := fun M ↦ (hK_closed M).isCompact
  have hK_dir : Directed (· ⊇ ·) K := by
    intro M₁ M₂
    refine ⟨max M₁ M₂, ?_, ?_⟩
    · intro g hg
      rw [Set.mem_iInter] at hg ⊢
      intro m
      exact hg ⟨m.1, m.2.1, by have := m.2.2; omega⟩
    · intro g hg
      rw [Set.mem_iInter] at hg ⊢
      intro m
      exact hg ⟨m.1, m.2.1, by have := m.2.2; omega⟩
  have hK_ne : ∀ M : ℕ, (K M).Nonempty := by
    intro M
    let p : ℕ := (M + 4) / 2
    let seq : Fin (2 * p - 1) → TwoCycleProdQuandle := fun r i ↦
      if hi : i.1 ≤ M + 4 then
        paddedEvenPrefixSwaps i.1 i.2 p (by omega) r
      else
        TwoCycleQuandle.baseSwap i.1 i.2
    refine ⟨finProd (fun r ↦ symmInn (seq r)), ?_⟩
    rw [Set.mem_iInter]
    intro m
    have hm3 : 3 ≤ m.1 := by have := m.2.1; omega
    have hm2 : 2 ≤ m.1 := by have := m.2.1; omega
    change coordPermHom m.1 hm3 (finProd (fun r ↦ symmInn (seq r))) = evenPrefixCycle m.1 hm2
    rw [map_finProd]
    have hseq : (fun r : Fin (2 * p - 1) ↦ coordPermHom m.1 hm3 (symmInn (seq r))) =
        fun r : Fin (2 * p - 1) ↦
          (paddedEvenPrefixSwaps m.1 hm2 p (by have := m.2.2; omega) r).val := by
      funext r
      rw [coordPermHom_symmInn]
      change (if hi : m.1 ≤ M + 4 then paddedEvenPrefixSwaps m.1 _ p _ r else _).val = _
      split_ifs with hi
      · rfl
      · exact False.elim (hi m.2.2)
    rw [hseq, finProd_val_paddedEvenPrefixSwaps]
  obtain ⟨g, hg⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir hK_ne
      hK_compact hK_closed
  obtain ⟨B, hB⟩ := exists_support_card_bound_rightInn_twoCycleProd g
  let m : ℕ := 2 * (B + 2)
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm : coordPermHom m hm3 g = evenPrefixCycle m hm2 := by
    rw [Set.mem_iInter] at hg
    have hg_m := hg m
    rw [Set.mem_iInter] at hg_m
    exact hg_m ⟨m, by omega, by omega⟩
  have hcard := hB m hm3
  rw [hm, card_support_evenPrefixCycle] at hcard
  have hval : 2 * (m / 2) = 2 * (B + 2) := by change 2 * ((2 * (B + 2)) / 2) = 2 * (B + 2); omega
  omega

/-- `RightInn TwoCycleProdQuandle` admits no topology making it a profinite group. -/
theorem not_exists_isProfiniteGroup_topology_rightInn_twoCycleProd :
    ¬ ∃ (τ : TopologicalSpace (RightInn TwoCycleProdQuandle)),
      @IsProfiniteGroup (RightInn TwoCycleProdQuandle) _ τ := by
  rintro ⟨τ, hProf⟩
  exact not_exists_compact_t2_topologicalGroup_rightInn_twoCycleProd
    ⟨τ, @IsProfiniteGroup.isTopologicalGroup _ _ τ hProf,
      @IsProfiniteGroup.compactSpace _ _ τ hProf,
      @IsProfiniteGroup.t2Space _ _ τ hProf⟩

/-- Abstract non-profiniteness (universe-polymorphic): `RightInn TwoCycleProdQuandle` is not
isomorphic as a group to any profinite group `G : Type u`. -/
theorem not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd_univ :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G),
      IsProfiniteGroup G ∧ Nonempty (RightInn TwoCycleProdQuandle ≃* G) := by
  rintro ⟨G, _, _, hProf, ⟨e⟩⟩
  have _ : IsTopologicalGroup G := inferInstance
  have _ : CompactSpace G := IsProfiniteGroup.compactSpace
  have _ : T2Space G := IsProfiniteGroup.t2Space
  let H := RightInn TwoCycleProdQuandle
  let τ : TopologicalSpace H := TopologicalSpace.induced e inferInstance
  let _ : TopologicalSpace H := τ
  let he : H ≃ₜ G :=
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by
        have hcomp : (⇑e ∘ e.toEquiv.invFun) = id := funext e.apply_symm_apply
        rw [hcomp]
        exact continuous_id) }
  have hTopGrp : IsTopologicalGroup H :=
    { continuous_mul := continuous_induced_rng.mpr (by
        have hmul : (e ∘ fun p : H × H ↦ p.1 * p.2) = fun p : H × H ↦ e p.1 * e p.2 :=
          funext fun p ↦ e.map_mul p.1 p.2
        rw [hmul]
        exact (he.continuous.comp continuous_fst).mul (he.continuous.comp continuous_snd))
      continuous_inv := continuous_induced_rng.mpr (by
        have hinv : (e ∘ fun g : H ↦ g⁻¹) = fun g : H ↦ (e g)⁻¹ := funext e.map_inv
        rw [hinv]
        exact he.continuous.inv) }
  have hComp : CompactSpace H := he.symm.compactSpace
  have hT2 : T2Space H := he.symm.t2Space
  exact not_exists_compact_t2_topologicalGroup_rightInn_twoCycleProd ⟨τ, hTopGrp, hComp, hT2⟩

/-- Abstract non-profiniteness in `Type`: `RightInn TwoCycleProdQuandle` is not isomorphic as a
group to any profinite group `G : Type`. -/
theorem not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd :
    ¬ ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsProfiniteGroup G ∧ Nonempty (RightInn TwoCycleProdQuandle ≃* G) :=
  not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd_univ.{0}

/-- Abstract non-profiniteness for `RightInn twoCyclePrefixSystem.Limit`. -/
theorem not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCyclePrefixLimit :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G),
      IsProfiniteGroup G ∧ Nonempty (RightInn twoCyclePrefixSystem.Limit ≃* G) := by
  rintro ⟨G, instGrp, topG, hProf, ⟨e⟩⟩
  exact not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd_univ
    ⟨G, instGrp, topG, hProf,
      ⟨(RightInn.mulEquivCongr twoCycleProdTopEquivPrefixLimit.toShelfEquiv).trans e⟩⟩

/-- Existence of a profinite quandle whose algebraic inner automorphism group is not isomorphic to
any profinite group. -/
theorem exists_profiniteQuandle_nonprofinite_rightInn :
    ∃ (Q : Type) (_ : Quandle Q) (_ : TopologicalSpace Q),
      IsProfiniteQuandle Q ∧
      ¬ ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
        IsProfiniteGroup G ∧ Nonempty (RightInn Q ≃* G) :=
  ⟨TwoCycleProdQuandle, inferInstance, inferInstance, isProfiniteQuandle_twoCycleProdQuandle,
    not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd⟩

end NonProfiniteness

end Papers.arxiv_2406_15387
