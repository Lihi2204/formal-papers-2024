module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekalign Regasa Ashale, Girum Aklilu Abebe,
   Kolluru Venkateswarlu, "Geometry of Autometrized Lattice Ordered Monoids", arXiv:2402.01907
   (v1, 2024-02-02), https://arxiv.org/abs/2402.01907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.SymmDiff
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Sets.Closeds
public import Papers.arxiv_2402_01907.Defs
public import Papers.arxiv_2402_01907.Triangles
public import Papers.arxiv_2402_01907.Examples
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Closed-Set Counterexample and Strict Inclusion of AL-Monoids

This module formalizes the lattice `TopologicalSpace.Closeds α` of closed subsets of a
topological space as a commutative `DRlSemigroup` and `RepresentableAutometrizedAlgebra`, together
with the concrete counterexample on `ℝ` showing that Axiom (4) fails and hence `ALMonoid` is a
strictly smaller class than `RepresentableAutometrizedAlgebra`
(`main.tex`, `arXiv:2402.01907v1`, lines 134–139 and 350–357),
under standard Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2402_01907`.

## Main declarations

* `Papers.arxiv_2402_01907.ClosedsAutometrized`: equips `TopologicalSpace.Closeds α` with
  `DRlSemigroup` (`dsub a b = a \ b`) and `RepresentableAutometrizedAlgebra`
  (`a ⋆ b = (a \ b) ⊔ (b \ a)`).
* `Papers.arxiv_2402_01907.ClosedsAutometrized.closedIcc02_closedIcc23_sup_inf_ne_zero` and
  `Papers.arxiv_2402_01907.ClosedsAutometrized.not_isRepresentable_closedsReal`: explicit
  witness `[0, 2]` and `[2, 3]` in `ClosedsAutometrized ℝ` violating Axiom (4) and Swamy
  representability.
* `Papers.arxiv_2402_01907.ClosedsAutometrized.isTriangle_closedsReal_witness`,
  `Papers.arxiv_2402_01907.ClosedsAutometrized.hasFixity_closedsReal_witness`,
  `Papers.arxiv_2402_01907.ClosedsAutometrized.not_forall_autometric_sup_inf_eq_zero_closedsReal`,
  `Papers.arxiv_2402_01907.ClosedsAutometrized.not_exists_alMonoid_closedsReal`, and
  `representableAutometrizedAlgebra_strictly_larger_than_alMonoid` (in
  `ClosedsAutometrized`): strict inclusion of `ALMonoid` inside `RepresentableAutometrizedAlgebra`
  deduced via the fixity triangle `([0, 2], [1, 3], [0, 1] ∪ [2, 3])`.

## Source correspondence

* `main.tex`, lines 134–139 (Example 2.8 `\label{ex}`,
  Remark 2.9): `ClosedsAutometrized`, `ClosedsAutometrized.closedIcc02_closedIcc23_sup_inf_coe`,
  `ClosedsAutometrized.closedIcc02_closedIcc23_sup_inf_ne_zero`, and
  `ClosedsAutometrized.not_isRepresentable_closedsReal`.
* `main.tex`, lines 350–357 (Theorem 3.23, Example 3.24):
  `ClosedsAutometrized.isTriangle_closedsReal_witness`,
  `ClosedsAutometrized.hasFixity_closedsReal_witness`,
  `ClosedsAutometrized.not_forall_autometric_sup_inf_eq_zero_closedsReal`,
  `ClosedsAutometrized.not_exists_alMonoid_closedsReal`, and
  `ClosedsAutometrized.representableAutometrizedAlgebra_strictly_larger_than_alMonoid`.

## Formalization Notes

* Line 135 writes `0` for `∅`, the bottom and additive identity of `Closeds ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01907

/-! ### Closed subsets of topological spaces and strictness of `ALMonoid` -/

/-- Wrapper equipping the lattice `TopologicalSpace.Closeds α` of closed subsets of a topological
space `α` with its `DRlSemigroup` and `RepresentableAutometrizedAlgebra` structure. -/
@[ext]
structure ClosedsAutometrized (α : Type*) [TopologicalSpace α] where
  /-- Wraps a `TopologicalSpace.Closeds α` into `ClosedsAutometrized α`. -/
  ofCloseds ::
  /-- Extracts the underlying `TopologicalSpace.Closeds α` from `ClosedsAutometrized α`. -/
  toCloseds : TopologicalSpace.Closeds α

namespace ClosedsAutometrized

/-- Unwrapping a wrapped closed set returns the original closed set. -/
@[simp] theorem toCloseds_ofCloseds {α : Type*} [TopologicalSpace α]
    (s : TopologicalSpace.Closeds α) : (ofCloseds s).toCloseds = s := rfl
/-- Wrapping the underlying closed set of `a : ClosedsAutometrized α` recovers `a`. -/
@[simp] theorem ofCloseds_toCloseds {α : Type*} [TopologicalSpace α]
    (a : ClosedsAutometrized α) : ofCloseds a.toCloseds = a := rfl

/-- Canonical equivalence between `ClosedsAutometrized α` and `TopologicalSpace.Closeds α`. -/
def equivCloseds (α : Type*) [TopologicalSpace α] :
    ClosedsAutometrized α ≃ TopologicalSpace.Closeds α where
  toFun := toCloseds
  invFun := ofCloseds
  left_inv := ofCloseds_toCloseds
  right_inv := toCloseds_ofCloseds

/-- Forward evaluation of `equivCloseds`. -/
@[simp, grind =] theorem equivCloseds_apply {α : Type*} [TopologicalSpace α]
    (a : ClosedsAutometrized α) : equivCloseds α a = a.toCloseds := rfl
/-- Inverse evaluation of `equivCloseds`. -/
@[simp, grind =] theorem equivCloseds_symm_apply {α : Type*} [TopologicalSpace α]
    (s : TopologicalSpace.Closeds α) : (equivCloseds α).symm s = ofCloseds s := rfl

section General

variable {α : Type*} [TopologicalSpace α]

/-- Distributive lattice structure on `ClosedsAutometrized α` lifted from
`TopologicalSpace.Closeds α`. -/
instance instDistribLattice : DistribLattice (ClosedsAutometrized α) where
  le a b := a.toCloseds ≤ b.toCloseds
  lt a b := a.toCloseds < b.toCloseds
  sup a b := ofCloseds (a.toCloseds ⊔ b.toCloseds)
  inf a b := ofCloseds (a.toCloseds ⊓ b.toCloseds)
  le_refl a := _root_.le_refl a.toCloseds
  le_trans _ _ _ := _root_.le_trans
  lt_iff_le_not_ge a b := _root_.lt_iff_le_not_ge (a := a.toCloseds) (b := b.toCloseds)
  le_antisymm _ _ hab hba := ClosedsAutometrized.ext (_root_.le_antisymm hab hba)
  le_sup_left a b := _root_.le_sup_left (a := a.toCloseds) (b := b.toCloseds)
  le_sup_right a b := _root_.le_sup_right (a := a.toCloseds) (b := b.toCloseds)
  sup_le _ _ _ := _root_.sup_le
  inf_le_left a b := _root_.inf_le_left (a := a.toCloseds) (b := b.toCloseds)
  inf_le_right a b := _root_.inf_le_right (a := a.toCloseds) (b := b.toCloseds)
  le_inf _ _ _ := _root_.le_inf
  le_sup_inf a b c := _root_.le_sup_inf (x := a.toCloseds) (y := b.toCloseds) (z := c.toCloseds)

/-- Order comparison on wrapped closed sets. -/
@[simp, grind =] theorem ofCloseds_le_ofCloseds {s t : TopologicalSpace.Closeds α} :
    ofCloseds s ≤ ofCloseds t ↔ s ≤ t := Iff.rfl
/-- Order comparison on unwrapped closed sets. -/
@[simp, grind =] theorem toCloseds_le_toCloseds {a b : ClosedsAutometrized α} :
    a.toCloseds ≤ b.toCloseds ↔ a ≤ b := Iff.rfl
/-- Projection of binary joins on `ClosedsAutometrized α`. -/
@[simp, grind =] theorem toCloseds_sup (a b : ClosedsAutometrized α) :
    (a ⊔ b).toCloseds = a.toCloseds ⊔ b.toCloseds := rfl
/-- Projection of binary meets on `ClosedsAutometrized α`. -/
@[simp, grind =] theorem toCloseds_inf (a b : ClosedsAutometrized α) :
    (a ⊓ b).toCloseds = a.toCloseds ⊓ b.toCloseds := rfl

/-- Bottom element `∅` on `ClosedsAutometrized α`. -/
instance instOrderBot : OrderBot (ClosedsAutometrized α) where
  bot := ofCloseds ⊥
  bot_le a := _root_.bot_le (a := a.toCloseds)

/-- Projection of `⊥` on `ClosedsAutometrized α`. -/
@[simp, grind =] theorem toCloseds_bot : (⊥ : ClosedsAutometrized α).toCloseds = ⊥ := rfl

/-- Zero element `0 = ⊥` (empty closed set) on `ClosedsAutometrized α`. -/
instance instZero : Zero (ClosedsAutometrized α) where zero := ⊥
/-- Addition `a + b = a ⊔ b` (union of closed sets) on `ClosedsAutometrized α`. -/
instance instAdd : Add (ClosedsAutometrized α) where add a b := a ⊔ b

/-- Commutative additive monoid structure on `ClosedsAutometrized α` with `0 = ⊥` and
`a + b = a ⊔ b`. -/
instance instAddCommMonoid : AddCommMonoid (ClosedsAutometrized α) where
  nsmul := nsmulRec
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm

/-- In `ClosedsAutometrized α`, `0` equals `⊥`. -/
theorem zero_eq_bot : (0 : ClosedsAutometrized α) = ⊥ := rfl
/-- Projection of `0` on `ClosedsAutometrized α`. -/
@[simp, grind =] theorem toCloseds_zero : (0 : ClosedsAutometrized α).toCloseds = ⊥ := rfl
/-- In `ClosedsAutometrized α`, addition equals binary join `a ⊔ b`. -/
theorem add_eq_sup (a b : ClosedsAutometrized α) : a + b = a ⊔ b := rfl
/-- Projection of addition on `ClosedsAutometrized α`. -/
@[simp, grind =] theorem toCloseds_add (a b : ClosedsAutometrized α) :
    (a + b).toCloseds = a.toCloseds ⊔ b.toCloseds := rfl

private theorem closeds_sdiff_eq_closure (s t : TopologicalSpace.Closeds α) :
    s \ t = TopologicalSpace.Closeds.closure ((s : Set α) \ (t : Set α)) := by
  refine le_antisymm ?_ ?_
  · rw [sdiff_le_iff]
    intro x hx
    by_cases hxt : x ∈ (t : Set α)
    · exact Or.inl hxt
    · exact Or.inr (subset_closure ⟨hx, hxt⟩)
  · rw [TopologicalSpace.Closeds.closure_le, Set.sdiff_subset_iff]
    intro x hx
    exact (sdiff_le_iff (a := s) (b := t) (c := s \ t)).mp le_rfl hx

private theorem coe_closeds_sdiff (s t : TopologicalSpace.Closeds α) :
    ((s \ t : TopologicalSpace.Closeds α) : Set α) = closure ((s : Set α) \ (t : Set α)) :=
  congrArg SetLike.coe (closeds_sdiff_eq_closure s t)

private theorem coe_closeds_symmDiff (s t : TopologicalSpace.Closeds α) :
    ((symmDiff s t : TopologicalSpace.Closeds α) : Set α) =
      closure ((s : Set α) \ (t : Set α)) ∪ closure ((t : Set α) \ (s : Set α)) := by
  rw [symmDiff_def, TopologicalSpace.Closeds.coe_sup, coe_closeds_sdiff, coe_closeds_sdiff]

/-- `ClosedsAutometrized α` is a commutative `DRlSemigroup` under union-addition and co-Heyting
difference `dsub a b = a \ b`. -/
instance instDRlSemigroup : DRlSemigroup (ClosedsAutometrized α) where
  __ := instAddCommMonoid
  __ := instDistribLattice.toLattice
  add_sup := sup_sup_distrib_left
  add_inf := sup_inf_left
  dsub a b := ofCloseds (a.toCloseds \ b.toCloseds)
  dsub_le_iff a b x := by
    change a.toCloseds \ b.toCloseds ≤ x.toCloseds ↔ a.toCloseds ≤ x.toCloseds ⊔ b.toCloseds
    exact sdiff_le_iff'
  dsub_sup_zero_add_le a b := by
    change (a.toCloseds \ b.toCloseds ⊔ ⊥) ⊔ b.toCloseds ≤ a.toCloseds ⊔ b.toCloseds
    rw [sup_bot_eq, sdiff_sup_self]
  zero_le_dsub_self _ := _root_.bot_le

/-- Projection of dual residuation on `ClosedsAutometrized α`. -/
@[simp, grind =] theorem toCloseds_dsub (a b : ClosedsAutometrized α) :
    (DRlSemigroup.dsub a b).toCloseds = a.toCloseds \ b.toCloseds := rfl

/-- Set-level formula for dual residuation on `ClosedsAutometrized α`. -/
theorem coe_toCloseds_dsub (a b : ClosedsAutometrized α) :
    ((DRlSemigroup.dsub a b).toCloseds : Set α) =
      closure ((a.toCloseds : Set α) \ (b.toCloseds : Set α)) :=
  coe_closeds_sdiff a.toCloseds b.toCloseds

/-- Symmetric closure-difference autometric `a ⋆ b := (a \ b) ⊔ (b \ a)` on
`ClosedsAutometrized α`. -/
instance instHasAutometric : HasAutometric (ClosedsAutometrized α) where
  autometric a b := ofCloseds (symmDiff a.toCloseds b.toCloseds)

/-- Unfolding formula for the autometric operation on `ClosedsAutometrized α`. -/
theorem autometric_def (a b : ClosedsAutometrized α) :
    a ⋆ b = ofCloseds (symmDiff a.toCloseds b.toCloseds) := rfl
/-- Projection of the autometric operation on `ClosedsAutometrized α`. -/
@[simp, grind =] theorem toCloseds_autometric (a b : ClosedsAutometrized α) :
    (a ⋆ b).toCloseds = symmDiff a.toCloseds b.toCloseds := rfl

/-- Set-level formula for the autometric distance on `ClosedsAutometrized α`:
`((a ⋆ b).toCloseds : Set α) = closure (a \ b) ∪ closure (b \ a)`. -/
theorem coe_toCloseds_autometric (a b : ClosedsAutometrized α) :
    ((a ⋆ b).toCloseds : Set α) =
      closure ((a.toCloseds : Set α) \ (b.toCloseds : Set α)) ∪
        closure ((b.toCloseds : Set α) \ (a.toCloseds : Set α)) :=
  coe_closeds_symmDiff a.toCloseds b.toCloseds

/-- Every `ClosedsAutometrized α` is a representable autometrized algebra. -/
instance instRepresentableAutometrizedAlgebra :
    RepresentableAutometrizedAlgebra (ClosedsAutometrized α) :=
  DRlSemigroup.representableAutometrizedAlgebraOfEq fun _ _ => rfl

/-- Join-recovery identity `(a ⋆ (a ⊓ b)) + b = a ⊔ b` in `ClosedsAutometrized α`. -/
theorem autometric_inf_add (a b : ClosedsAutometrized α) : (a ⋆ (a ⊓ b)) + b = a ⊔ b :=
  DRlSemigroup.autometric_inf_add_of_eq (fun _ _ => rfl) a b

/-- Meet-recovery identity `(a ⋆ (a ⊓ b)) + (a ⊓ b) = a` in `ClosedsAutometrized α`. -/
theorem autometric_inf_add_inf (a b : ClosedsAutometrized α) : (a ⋆ (a ⊓ b)) + (a ⊓ b) = a :=
  DRlSemigroup.autometric_inf_add_inf_of_eq (fun _ _ => rfl) a b

end General

section RealCounterexamples

/-- The closed interval `[0, 2]` in `ClosedsAutometrized ℝ`. -/
noncomputable def closedIcc02 : ClosedsAutometrized ℝ := ofCloseds ⟨Set.Icc 0 2, isClosed_Icc⟩
/-- The closed interval `[2, 3]` in `ClosedsAutometrized ℝ`. -/
noncomputable def closedIcc23 : ClosedsAutometrized ℝ := ofCloseds ⟨Set.Icc 2 3, isClosed_Icc⟩
/-- The closed interval `[1, 3]` in `ClosedsAutometrized ℝ`. -/
noncomputable def closedIcc13 : ClosedsAutometrized ℝ := ofCloseds ⟨Set.Icc 1 3, isClosed_Icc⟩
/-- The closed interval `[0, 1]` in `ClosedsAutometrized ℝ`. -/
noncomputable def closedIcc01 : ClosedsAutometrized ℝ := ofCloseds ⟨Set.Icc 0 1, isClosed_Icc⟩
/-- The closed union `[0, 1] ∪ [2, 3]` in `ClosedsAutometrized ℝ`. -/
noncomputable def closedUnion0123 : ClosedsAutometrized ℝ := closedIcc01 ⊔ closedIcc23

@[simp] private theorem coe_closedIcc02 : (closedIcc02.toCloseds : Set ℝ) = Set.Icc 0 2 := rfl
@[simp] private theorem coe_closedIcc23 : (closedIcc23.toCloseds : Set ℝ) = Set.Icc 2 3 := rfl
@[simp] private theorem coe_closedIcc13 : (closedIcc13.toCloseds : Set ℝ) = Set.Icc 1 3 := rfl
@[simp] private theorem coe_closedIcc01 : (closedIcc01.toCloseds : Set ℝ) = Set.Icc 0 1 := rfl
@[simp] private theorem coe_closedUnion0123 :
    (closedUnion0123.toCloseds : Set ℝ) = Set.Icc 0 1 ∪ Set.Icc 2 3 := rfl

private theorem sdiff_Icc_Icc_eq_Ico {a b c d : ℝ} (hbc : b ≤ c) (hcd : c ≤ d) :
    Set.Icc a c \ Set.Icc b d = Set.Ico a b := by
  ext y; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, not_and, not_le]
  exact ⟨fun ⟨⟨ha, hc⟩, hn⟩ => ⟨ha, lt_of_not_ge fun hb => (hn hb).not_ge (hc.trans hcd)⟩,
    fun ⟨ha, hb⟩ => ⟨⟨ha, hb.le.trans hbc⟩, fun hge => False.elim (hb.not_ge hge)⟩⟩

private theorem sdiff_Icc_Icc_eq_Ioc {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Set.Icc b d \ Set.Icc a c = Set.Ioc c d := by
  ext y; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc, not_and, not_le]
  exact ⟨fun ⟨⟨hb, hd⟩, hn⟩ => ⟨hn (hab.trans hb), hd⟩,
    fun ⟨hc, hd⟩ => ⟨⟨hbc.trans hc.le, hd⟩, fun _ => hc⟩⟩

private theorem sdiff_Icc_union_eq_Ioo {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a d \ (Set.Icc a b ∪ Set.Icc c d) = Set.Ioo b c := by
  ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_Ioo, not_or, not_and, not_le]
  exact ⟨fun ⟨⟨ha, hd⟩, hn1, hn2⟩ => ⟨hn1 ha, lt_of_not_ge fun hc => (hn2 hc).not_ge hd⟩,
    fun ⟨hb, hc⟩ => ⟨⟨hab.trans hb.le, hc.le.trans hcd⟩,
      ⟨fun _ => hb, fun hge => False.elim (hc.not_ge hge)⟩⟩⟩

/-- The join `[0, 2] ⊔ [2, 3]` in `ClosedsAutometrized ℝ` equals `[0, 3]`. -/
theorem closedIcc02_sup_closedIcc23_coe :
    ((closedIcc02 ⊔ closedIcc23).toCloseds : Set ℝ) = Set.Icc 0 3 := by
  ext x
  simp only [toCloseds_sup, TopologicalSpace.Closeds.coe_sup, coe_closedIcc02, coe_closedIcc23,
    Set.mem_union, Set.mem_Icc]
  exact ⟨fun h => h.elim (fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩)
      (fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩),
    fun ⟨h0, h3⟩ => (le_or_gt x 2).elim (fun hx2 => Or.inl ⟨h0, hx2⟩)
      (fun hx2 => Or.inr ⟨hx2.le, h3⟩)⟩

/-- `closedIcc02 ⋆ (closedIcc02 ⊔ closedIcc23)` has underlying set `[2, 3]`. -/
theorem closedIcc02_autometric_sup_coe :
    ((closedIcc02 ⋆ (closedIcc02 ⊔ closedIcc23)).toCloseds : Set ℝ) = Set.Icc 2 3 := by
  rw [coe_toCloseds_autometric, closedIcc02_sup_closedIcc23_coe, coe_closedIcc02]
  have h1 : Set.Icc (0 : ℝ) 2 \ Set.Icc 0 3 = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.Icc_subset_Icc le_rfl (by norm_num))
  have h2 := sdiff_Icc_Icc_eq_Ioc (a := (0 : ℝ)) (b := 0) (c := 2) (d := 3) le_rfl (by norm_num)
  rw [h1, h2, closure_empty, Set.empty_union, closure_Ioc (by norm_num : (2 : ℝ) ≠ 3)]

/-- `closedIcc23 ⋆ (closedIcc02 ⊔ closedIcc23)` has underlying set `[0, 2]`. -/
theorem closedIcc23_autometric_sup_coe :
    ((closedIcc23 ⋆ (closedIcc02 ⊔ closedIcc23)).toCloseds : Set ℝ) = Set.Icc 0 2 := by
  rw [coe_toCloseds_autometric, closedIcc02_sup_closedIcc23_coe, coe_closedIcc23]
  have h1 : Set.Icc (2 : ℝ) 3 \ Set.Icc 0 3 = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have h2 := sdiff_Icc_Icc_eq_Ico (a := (0 : ℝ)) (b := 2) (c := 3) (d := 3) (by norm_num) le_rfl
  rw [h1, h2, closure_empty, Set.empty_union, closure_Ico (by norm_num : (0 : ℝ) ≠ 2)]

/-- In `ClosedsAutometrized ℝ`, `(closedIcc02 ⋆ (closedIcc02 ⊔ closedIcc23)) ⊓ (closedIcc23 ⋆
(closedIcc02 ⊔ closedIcc23))` equals `{2}`. -/
theorem closedIcc02_closedIcc23_sup_inf_coe :
    (((closedIcc02 ⋆ (closedIcc02 ⊔ closedIcc23)) ⊓
      (closedIcc23 ⋆ (closedIcc02 ⊔ closedIcc23))).toCloseds : Set ℝ) = ({2} : Set ℝ) := by
  rw [toCloseds_inf, TopologicalSpace.Closeds.coe_inf, closedIcc02_autometric_sup_coe,
    closedIcc23_autometric_sup_coe]
  ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨h2l, _⟩, ⟨_, h2r⟩⟩ => le_antisymm h2r h2l, fun h => by subst h; norm_num⟩

/-- In `ClosedsAutometrized ℝ`, `(closedIcc02 ⋆ (closedIcc02 ⊔ closedIcc23)) ⊓ (closedIcc23 ⋆
(closedIcc02 ⊔ closedIcc23)) ≠ 0`. -/
theorem closedIcc02_closedIcc23_sup_inf_ne_zero :
    (closedIcc02 ⋆ (closedIcc02 ⊔ closedIcc23)) ⊓
      (closedIcc23 ⋆ (closedIcc02 ⊔ closedIcc23)) ≠ 0 := by
  intro h0
  have hset := congrArg (fun a : ClosedsAutometrized ℝ => (a.toCloseds : Set ℝ)) h0
  rw [closedIcc02_closedIcc23_sup_inf_coe, toCloseds_zero, TopologicalSpace.Closeds.coe_bot] at hset
  exact (hset ▸ Set.mem_singleton (2 : ℝ) : (2 : ℝ) ∈ (∅ : Set ℝ))

/-- `ClosedsAutometrized ℝ` is not representable in Swamy's sense (`DRlSemigroup.IsRepresentable`),
showing that not every `DRlSemigroup` becomes an `ALMonoid`. -/
theorem not_isRepresentable_closedsReal :
    ¬ DRlSemigroup.IsRepresentable (ClosedsAutometrized ℝ) := by
  intro hrep
  have h := (DRlSemigroup.forall_autometric_sup_inf_eq_zero_iff_of_eq
    (A := ClosedsAutometrized ℝ) fun _ _ => rfl).mpr hrep
  exact closedIcc02_closedIcc23_sup_inf_ne_zero (h closedIcc02 closedIcc23)

/-- The closed subsets `[0, 2]`, `[1, 3]`, and `[0, 1] ∪ [2, 3]` are pairwise distinct and hence
form a triangle in `ClosedsAutometrized ℝ`. -/
theorem isTriangle_closedsReal_witness :
    IsTriangle closedIcc02 closedIcc13 closedUnion0123 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : ℝ) ∈ (closedIcc13.toCloseds : Set ℝ) :=
      h ▸ (show (0 : ℝ) ∈ (closedIcc02.toCloseds : Set ℝ) by simp)
    simp only [coe_closedIcc13, Set.mem_Icc] at h0; linarith
  · intro h
    have hmid : (3 / 2 : ℝ) ∈ (closedUnion0123.toCloseds : Set ℝ) :=
      h ▸ (show (3 / 2 : ℝ) ∈ (closedIcc13.toCloseds : Set ℝ) by simp; norm_num)
    simp only [coe_closedUnion0123, Set.mem_union, Set.mem_Icc] at hmid
    rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · intro h
    have h3 : (3 : ℝ) ∈ (closedIcc02.toCloseds : Set ℝ) :=
      h ▸ (show (3 : ℝ) ∈ (closedUnion0123.toCloseds : Set ℝ) by
        rw [coe_closedUnion0123]; right; norm_num)
    simp only [coe_closedIcc02, Set.mem_Icc] at h3; linarith

private theorem closedIcc02_autometric_closedIcc13 :
    closedIcc02 ⋆ closedIcc13 = closedUnion0123 := by
  ext x
  rw [coe_toCloseds_autometric, coe_closedIcc02, coe_closedIcc13, coe_closedUnion0123]
  have h1 := sdiff_Icc_Icc_eq_Ico (a := (0 : ℝ)) (b := 1) (c := 2) (d := 3)
    (by norm_num) (by norm_num)
  have h2 := sdiff_Icc_Icc_eq_Ioc (a := (0 : ℝ)) (b := 1) (c := 2) (d := 3)
    (by norm_num) (by norm_num)
  rw [h1, h2, closure_Ico (by norm_num : (0 : ℝ) ≠ 1), closure_Ioc (by norm_num : (2 : ℝ) ≠ 3)]

private theorem closedIcc13_autometric_closedUnion0123 :
    closedIcc13 ⋆ closedUnion0123 = closedIcc02 := by
  ext x
  rw [coe_toCloseds_autometric, coe_closedIcc13, coe_closedUnion0123, coe_closedIcc02]
  have h1 : Set.Icc (1 : ℝ) 3 \ (Set.Icc 0 1 ∪ Set.Icc 2 3) = Set.Ioo 1 2 := by
    rw [show Set.Icc (1 : ℝ) 3 \ (Set.Icc 0 1 ∪ Set.Icc 2 3) =
      Set.Icc 1 3 \ (Set.Icc 1 1 ∪ Set.Icc 2 3) by
        ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc]
        exact ⟨fun ⟨⟨h1, h3⟩, hn⟩ => ⟨⟨h1, h3⟩, fun h => hn (h.elim (fun ⟨_, h'⟩ =>
          Or.inl ⟨by linarith, h'⟩) Or.inr)⟩, fun ⟨⟨h1, h3⟩, hn⟩ => ⟨⟨h1, h3⟩, fun h =>
          hn (h.elim (fun ⟨_, h'⟩ => Or.inl ⟨h1, h'⟩) Or.inr)⟩⟩]
    exact sdiff_Icc_union_eq_Ioo le_rfl (by norm_num)
  have h2 : (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) \ Set.Icc 1 3 = Set.Ico 0 1 := by
    rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr (Set.Icc_subset_Icc (by norm_num) le_rfl),
      Set.union_empty]
    exact sdiff_Icc_Icc_eq_Ico (by norm_num) (by norm_num)
  rw [h1, h2, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2), closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
  simp only [Set.mem_union, Set.mem_Icc]
  exact ⟨fun h => h.elim (fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩)
      (fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩),
    fun ⟨h0, h2⟩ => (le_or_gt x 1).elim (fun hx1 => Or.inr ⟨h0, hx1⟩)
      (fun hx1 => Or.inl ⟨hx1.le, h2⟩)⟩

private theorem closedUnion0123_autometric_closedIcc02 :
    closedUnion0123 ⋆ closedIcc02 = closedIcc13 := by
  ext x
  rw [coe_toCloseds_autometric, coe_closedUnion0123, coe_closedIcc02, coe_closedIcc13]
  have h1 : (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) \ Set.Icc 0 2 = Set.Ioc 2 3 := by
    rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr (Set.Icc_subset_Icc le_rfl (by norm_num)),
      Set.empty_union]
    exact sdiff_Icc_Icc_eq_Ioc (by norm_num) (by norm_num)
  have h2 : Set.Icc (0 : ℝ) 2 \ (Set.Icc 0 1 ∪ Set.Icc 2 3) = Set.Ioo 1 2 := by
    rw [show Set.Icc (0 : ℝ) 2 \ (Set.Icc 0 1 ∪ Set.Icc 2 3) =
      Set.Icc 0 2 \ (Set.Icc 0 1 ∪ Set.Icc 2 2) by
        ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc]
        exact ⟨fun ⟨⟨h0, h2⟩, hn⟩ => ⟨⟨h0, h2⟩, fun h => hn (h.elim Or.inl
          (fun ⟨h', _⟩ => Or.inr ⟨h', by linarith⟩))⟩, fun ⟨⟨h0, h2⟩, hn⟩ => ⟨⟨h0, h2⟩,
          fun h => hn (h.elim Or.inl (fun ⟨h', _⟩ => Or.inr ⟨h', h2⟩))⟩⟩]
    exact sdiff_Icc_union_eq_Ioo (by norm_num) le_rfl
  rw [h1, h2, closure_Ioc (by norm_num : (2 : ℝ) ≠ 3), closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
  simp only [Set.mem_union, Set.mem_Icc]
  exact ⟨fun h => h.elim (fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩)
      (fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩),
    fun ⟨h1, h3⟩ => (le_or_gt x 2).elim (fun hx2 => Or.inr ⟨h1, hx2⟩)
      (fun hx2 => Or.inl ⟨hx2.le, h3⟩)⟩

/-- The triangle `(closedIcc02, closedIcc13, closedUnion0123)` has fixity in
`ClosedsAutometrized ℝ`. -/
theorem hasFixity_closedsReal_witness :
    HasFixity closedIcc02 closedIcc13 closedUnion0123 :=
  ⟨closedIcc02_autometric_closedIcc13, closedIcc13_autometric_closedUnion0123,
    closedUnion0123_autometric_closedIcc02⟩

/-- The triple meet `closedIcc02 ⊓ closedIcc13 ⊓ closedUnion0123` equals `{1, 2}`. -/
theorem closedsReal_witness_triple_inf_coe :
    ((closedIcc02 ⊓ closedIcc13 ⊓ closedUnion0123).toCloseds : Set ℝ) = ({1, 2} : Set ℝ) := by
  simp only [toCloseds_inf, TopologicalSpace.Closeds.coe_inf, coe_closedIcc02, coe_closedIcc13,
    coe_closedUnion0123]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨_, hx2⟩, ⟨hx1, _⟩⟩, ⟨_, hx1'⟩ | ⟨hx2', _⟩⟩
    · exact Or.inl (le_antisymm hx1' hx1)
    · exact Or.inr (le_antisymm hx2 hx2')
  · rintro (rfl | rfl) <;> norm_num

/-- The triple meet `closedIcc02 ⊓ closedIcc13 ⊓ closedUnion0123` is nonzero. -/
theorem closedsReal_witness_triple_inf_ne_zero :
    closedIcc02 ⊓ closedIcc13 ⊓ closedUnion0123 ≠ 0 := by
  intro h0
  have hset := congrArg (fun a : ClosedsAutometrized ℝ => (a.toCloseds : Set ℝ)) h0
  rw [closedsReal_witness_triple_inf_coe, toCloseds_zero, TopologicalSpace.Closeds.coe_bot] at hset
  exact (hset ▸ Set.mem_insert (1 : ℝ) ({2} : Set ℝ) : (1 : ℝ) ∈ (∅ : Set ℝ))

/-- `ClosedsAutometrized ℝ` fails Axiom (4) of `ALMonoid`, deduced directly from the fixity
characterization `hasFixity_iff_sup_eq_and_inf_eq_zero` on `(closedIcc02, closedIcc13,
closedUnion0123)`. -/
theorem not_forall_autometric_sup_inf_eq_zero_closedsReal :
    ¬ ∀ a b : ClosedsAutometrized ℝ, (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0 := by
  intro h4
  let inst : ALMonoid (ClosedsAutometrized ℝ) :=
    { __ := ClosedsAutometrized.instAddCommMonoid
      __ := ClosedsAutometrized.instDistribLattice.toLattice
      __ := ClosedsAutometrized.instHasAutometric
      add_sup := DRlSemigroup.add_sup
      add_inf := DRlSemigroup.add_inf
      autometric_inf_add := autometric_inf_add
      isContraction_add_left := instRepresentableAutometrizedAlgebra.isContraction_add_left
      isContraction_sup_left := instRepresentableAutometrizedAlgebra.isContraction_sup_left
      isContraction_inf_left := instRepresentableAutometrizedAlgebra.isContraction_inf_left
      isContraction_autometric_left :=
        instRepresentableAutometrizedAlgebra.isContraction_autometric_left
      autometric_sup_inf_eq_zero := h4 }
  have hinf : closedIcc02 ⊓ closedIcc13 ⊓ closedUnion0123 = 0 :=
    ((@hasFixity_iff_sup_eq_and_inf_eq_zero _ inst _ _ _).mp hasFixity_closedsReal_witness).2.2
  exact closedsReal_witness_triple_inf_ne_zero hinf

end RealCounterexamples

/-- No `ALMonoid (ClosedsAutometrized ℝ)` structure can share the canonical addition, order, and
autometric of `ClosedsAutometrized ℝ`. -/
theorem not_exists_alMonoid_closedsReal :
    ¬ ∃ M : ALMonoid (ClosedsAutometrized ℝ),
      (∀ a b : ClosedsAutometrized ℝ,
        @HAdd.hAdd _ _ _ (@instHAdd _ M.toAddCommMonoid.toAdd) a b = a + b) ∧
        (∀ a b : ClosedsAutometrized ℝ, @LE.le _ M.toLattice.toLE a b ↔ a ≤ b) ∧
        (∀ a b : ClosedsAutometrized ℝ,
          @HasAutometric.autometric _ M.toHasAutometric a b = a ⋆ b) := by
  rintro ⟨M, _, hle, hstar⟩
  have hz : (0 : ClosedsAutometrized ℝ) ⋆ 0 = 0 := by ext; simp
  obtain ⟨hsup, hinf, hzero⟩ := alMonoid_agree_sup_inf_zero
    instRepresentableAutometrizedAlgebra.toLattice 0 hz M (fun a b => hle a b) hstar
  refine not_forall_autometric_sup_inf_eq_zero_closedsReal fun a b => ?_
  have hm := M.autometric_sup_inf_eq_zero a b
  change @Min.min _ M.toLattice.toMin
      (@HasAutometric.autometric _ M.toHasAutometric a (@Max.max _ M.toLattice.toMax a b))
      (@HasAutometric.autometric _ M.toHasAutometric b (@Max.max _ M.toLattice.toMax a b)) =
    @Zero.zero _ M.toZero at hm
  rwa [hsup a b, hstar, hstar, hinf, hzero] at hm

/-- Strict inclusion theorem: every `ALMonoid` is a `RepresentableAutometrizedAlgebra`, whereas
`ClosedsAutometrized ℝ` is both a `DRlSemigroup` and a `RepresentableAutometrizedAlgebra` admitting
a triangle with fixity and nonzero triple meet, and hence cannot satisfy the `ALMonoid` axioms. -/
theorem representableAutometrizedAlgebra_strictly_larger_than_alMonoid :
    (∀ (A : Type*) [ALMonoid A], Nonempty (RepresentableAutometrizedAlgebra A)) ∧
      Nonempty (RepresentableAutometrizedAlgebra (ClosedsAutometrized ℝ)) ∧
      Nonempty (DRlSemigroup (ClosedsAutometrized ℝ)) ∧
      IsTriangle closedIcc02 closedIcc13 closedUnion0123 ∧
      HasFixity closedIcc02 closedIcc13 closedUnion0123 ∧
      closedIcc02 ⊓ closedIcc13 ⊓ closedUnion0123 ≠ 0 ∧
      ¬ (∀ a b : ClosedsAutometrized ℝ, (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0) ∧
      ¬ (∃ M : ALMonoid (ClosedsAutometrized ℝ),
        (∀ a b : ClosedsAutometrized ℝ,
          @HAdd.hAdd _ _ _ (@instHAdd _ M.toAddCommMonoid.toAdd) a b = a + b) ∧
          (∀ a b : ClosedsAutometrized ℝ, @LE.le _ M.toLattice.toLE a b ↔ a ≤ b) ∧
          (∀ a b : ClosedsAutometrized ℝ,
            @HasAutometric.autometric _ M.toHasAutometric a b = a ⋆ b)) :=
  ⟨fun _ _ => ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, isTriangle_closedsReal_witness,
    hasFixity_closedsReal_witness, closedsReal_witness_triple_inf_ne_zero,
    not_forall_autometric_sup_inf_eq_zero_closedsReal, not_exists_alMonoid_closedsReal⟩

end ClosedsAutometrized

end Papers.arxiv_2402_01907
