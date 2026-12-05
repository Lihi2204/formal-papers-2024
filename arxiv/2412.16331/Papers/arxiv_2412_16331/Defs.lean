module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, "Efficient points in a sum of
   sets of alternatives", arXiv:2412.16331, https://arxiv.org/abs/2412.16331. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.LexicographicRefinement
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.Tactic.NormNum

/-!
# Foundations for Efficient Sets and Preference Relations on Groups

This module formalizes the foundational definitions and Section 2 properties from Anas Mifrani,
*Efficient points in a sum of sets of alternatives* (`arXiv:2412.16331`):

- Strict dominance `Order.StrictPart R` ($P$), incomparability `incomp R` ($I$), the efficient
  subset `efficientSet R S` ($\mathscr{E}(S)$), and stability `IsStable R S`.
- Preference axioms (P3) isotonicity (`IsIsotone R`), (P4) and (P5) scaling consistency on sums
  from a subset `B` (`IsPropP4 R B`, `IsPropP5 R B`), and their single-element specializations (P4')
  and (P5') (`IsPropP4' R B`, `IsPropP5' R B`), formulated over arbitrary (not necessarily abelian)
  additive groups `[AddGroup G]`.
- Transfer of properties (P1), (P2), (P3), (P4), and (P5) to `Order.StrictPart R`
  (`isTrans_strictPart`, `antisymm_strictPart`, `isIsotone_strictPart`, `isPropP4_strictPart`,
  `isPropP5_strictPart`), failure of reflexivity on nonempty carriers (`not_refl_strictPart`), and
  a counterexample showing (P4) and (P5) fail to transfer without (P1) and (P3).

## Main declarations

- `Papers.arxiv_2412_16331.incomp`, `Papers.arxiv_2412_16331.incomp_def`,
  `Papers.arxiv_2412_16331.incomp_iff`, `Papers.arxiv_2412_16331.incomp_symm`.
- `Papers.arxiv_2412_16331.efficientSet`, `Papers.arxiv_2412_16331.efficientSet_def`,
  `Papers.arxiv_2412_16331.mem_efficientSet_iff`,
  `Papers.arxiv_2412_16331.efficientSet_subset`.
- `Papers.arxiv_2412_16331.IsStable`, `Papers.arxiv_2412_16331.isStable_def`,
  `Papers.arxiv_2412_16331.isStable_iff`.
- `Papers.arxiv_2412_16331.IsIsotone`, `Papers.arxiv_2412_16331.isIsotone_def`,
  `Papers.arxiv_2412_16331.isIsotone_iff`.
- `Papers.arxiv_2412_16331.IsPropP4`, `Papers.arxiv_2412_16331.IsPropP5`,
  `Papers.arxiv_2412_16331.IsPropP4'`, `Papers.arxiv_2412_16331.IsPropP5'`,
  `Papers.arxiv_2412_16331.isPropP4_iff_list`,
  `Papers.arxiv_2412_16331.isPropP5_iff_list`.
- `Papers.arxiv_2412_16331.isTrans_strictPart`,
  `Papers.arxiv_2412_16331.not_refl_strictPart`,
  `Papers.arxiv_2412_16331.antisymm_strictPart`,
  `Papers.arxiv_2412_16331.isIsotone_strictPart`,
  `Papers.arxiv_2412_16331.isPropP4_strictPart`,
  `Papers.arxiv_2412_16331.isPropP5_strictPart`,
  `Papers.arxiv_2412_16331.exists_refl_isPropP4_isPropP5_not_strictPart`,
  `Papers.arxiv_2412_16331.not_refl_and_antisymm_strictPart_ge`.

## Source correspondence

- Section 1 & Section 2 (`sn-article.tex`, lines 168–230): `incomp`, `efficientSet`, `IsStable`,
  `IsIsotone` (P3), `IsPropP4` (P4), `IsPropP5` (P5), `IsPropP4'` (P4'), `IsPropP5'` (P5'),
  `isTrans_strictPart`, `not_refl_strictPart`, `antisymm_strictPart`, and transfer of (P1), (P3),
  (P4), (P5) to `Order.StrictPart R`.

## Formalization Notes

- Section 2 (`sn-article.tex`, line 213) states without qualification that whenever any one of
  (P1), (P3), (P4), or (P5) holds of `R`, it also holds of `P`, and asserts that neither
  reflexivity nor (P2) holds of `P`. While (P1) and (P3) transfer individually and reflexivity
  indeed fails on nonempty carriers (`not_refl_strictPart`), (P4) and (P5) require (P1) and (P3)
  as well (`exists_refl_isPropP4_isPropP5_not_strictPart`, `isPropP4_strictPart`,
  `isPropP5_strictPart`), and (P2) holds unconditionally for `Order.StrictPart R` by asymmetry
  (`antisymm_strictPart`, witnessed on `(ℤ, ≥)` in `not_refl_and_antisymm_strictPart_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16331

open Order

/-! ### Incomparability, efficiency, and stability -/

section RelationPrimitives

variable {G : Type*}

/-- Incomparability `x I y` with respect to a relation `R`: neither `R x y` nor `R y x` holds. -/
def incomp (R : G → G → Prop) (x y : G) : Prop :=
  ¬ R x y ∧ ¬ R y x

/-- Definitional equality for `incomp`. -/
theorem incomp_def (R : G → G → Prop) (x y : G) :
    incomp R x y = (¬ R x y ∧ ¬ R y x) := rfl

/-- Characterization of incomparability `incomp R x y`. -/
@[simp, grind =]
lemma incomp_iff {R : G → G → Prop} {x y : G} :
    incomp R x y ↔ ¬ R x y ∧ ¬ R y x := Iff.rfl

/-- Symmetry of incomparability (`x I y` implies `y I x`). -/
theorem incomp_symm {R : G → G → Prop} {x y : G} (h : incomp R x y) : incomp R y x :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for incomparability. -/
theorem incomp_comm {R : G → G → Prop} {x y : G} : incomp R x y ↔ incomp R y x :=
  ⟨incomp_symm, incomp_symm⟩

/-- Incomparability is invariant under `flip`. -/
theorem incomp_flip {R : G → G → Prop} {x y : G} : incomp (flip R) x y ↔ incomp R x y :=
  and_comm

/-- When `R` is reflexive, no element is incomparable with itself. -/
theorem not_incomp_self {R : G → G → Prop} (hRefl : ∀ x, R x x) (x : G) : ¬ incomp R x x :=
  fun h ↦ h.1 (hRefl x)

/-- Distinctness of incomparable elements under a reflexive relation. -/
theorem incomp.ne {R : G → G → Prop} (hRefl : ∀ x, R x x) {x y : G} (h : incomp R x y) :
    x ≠ y := by
  rintro rfl
  exact not_incomp_self hRefl x h

/-- An incomparable pair fails strict comparison in the forward direction. -/
theorem incomp.not_strictPart_left {R : G → G → Prop} {x y : G} (h : incomp R x y) :
    ¬ StrictPart R x y :=
  fun hp ↦ h.1 hp.1

/-- An incomparable pair fails strict comparison in the reversed direction. -/
theorem incomp.not_strictPart_right {R : G → G → Prop} {x y : G} (h : incomp R x y) :
    ¬ StrictPart R y x :=
  fun hp ↦ h.2 hp.1

/-- Property (P1) transfers to `Order.StrictPart R`: if `R` is transitive, so is `StrictPart R`. -/
theorem isTrans_strictPart {R : G → G → Prop} (hTrans : ∀ x y z, R x y → R y z → R x z) :
    ∀ x y z, StrictPart R x y → StrictPart R y z → StrictPart R x z := by
  have : IsTrans G R := ⟨hTrans⟩
  exact fun _ _ _ hxy hyz ↦ StrictPart.trans hxy hyz

/-- Reflexivity always fails for `Order.StrictPart R` whenever the carrier `G` is nonempty. -/
theorem not_refl_strictPart [Nonempty G] (R : G → G → Prop) :
    ¬ ∀ x, StrictPart R x x :=
  fun h ↦ strictPart_irrefl R (Classical.arbitrary G) (h (Classical.arbitrary G))

/-- Property (P2) (antisymmetry) holds unconditionally for `Order.StrictPart R` by asymmetry. -/
theorem antisymm_strictPart (R : G → G → Prop) :
    ∀ x y, StrictPart R x y → StrictPart R y x → x = y :=
  fun _ _ hxy hyx ↦ (strictPart_asymm hxy hyx).elim

/-- The efficient subset $\mathscr{E}(S)$ of `S : Set G` under relation `R`: all `g ∈ S` such
that no `g' ∈ S` satisfies `StrictPart R g' g`. -/
def efficientSet (R : G → G → Prop) (S : Set G) : Set G :=
  {g ∈ S | ∀ g' ∈ S, ¬ StrictPart R g' g}

/-- Definitional equality for `efficientSet`. -/
theorem efficientSet_def (R : G → G → Prop) (S : Set G) :
    efficientSet R S = {g ∈ S | ∀ g' ∈ S, ¬ StrictPart R g' g} := rfl

/-- Membership characterization for `efficientSet`. -/
@[simp, grind =]
lemma mem_efficientSet_iff {R : G → G → Prop} {S : Set G} {g : G} :
    g ∈ efficientSet R S ↔ g ∈ S ∧ ∀ g' ∈ S, ¬ StrictPart R g' g := Iff.rfl

/-- Implication form of membership in `efficientSet`. -/
theorem mem_efficientSet_iff_imp {R : G → G → Prop} {S : Set G} {g : G} :
    g ∈ efficientSet R S ↔ g ∈ S ∧ ∀ g' ∈ S, R g' g → R g g' := by
  simp only [mem_efficientSet_iff, strictPart_iff, not_and, not_not]

/-- Every efficient point of `S` belongs to `S`. -/
theorem efficientSet_subset (R : G → G → Prop) (S : Set G) : efficientSet R S ⊆ S :=
  fun _ hg ↦ hg.1

/-- The efficient set of the empty set is empty. -/
@[simp]
theorem efficientSet_empty (R : G → G → Prop) : efficientSet R ∅ = ∅ := by
  ext x
  simp

/-- The efficient set of any singleton `{a}` is `{a}`. -/
@[simp]
theorem efficientSet_singleton (R : G → G → Prop) (a : G) : efficientSet R {a} = {a} := by
  ext x
  simp only [mem_efficientSet_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ strictPart_irrefl R a⟩⟩

/-- A subset `S` is stable under `R` when every point of `S` is efficient in `S`. -/
def IsStable (R : G → G → Prop) (S : Set G) : Prop :=
  efficientSet R S = S

/-- Definitional equality for `IsStable`. -/
theorem isStable_def (R : G → G → Prop) (S : Set G) :
    IsStable R S = (efficientSet R S = S) := rfl

/-- Logical characterization of `IsStable`. -/
@[simp, grind =]
lemma isStable_iff {R : G → G → Prop} {S : Set G} :
    IsStable R S ↔ efficientSet R S = S := Iff.rfl

/-- Elementwise characterization of `IsStable`. -/
theorem isStable_iff_forall {R : G → G → Prop} {S : Set G} :
    IsStable R S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ StrictPart R y x := by
  refine ⟨fun h x hx y hy ↦ (h ▸ hx).2 y hy, fun h ↦ ?_⟩
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, h x hx⟩⟩

/-- Implication form of `IsStable`: within a stable set, `R y x` forces `R x y`. -/
theorem isStable_iff_imp {R : G → G → Prop} {S : Set G} :
    IsStable R S ↔ ∀ x ∈ S, ∀ y ∈ S, R y x → R x y := by
  simp only [isStable_iff_forall, strictPart_iff, not_and, not_not]

/-- The empty set is stable. -/
theorem isStable_empty (R : G → G → Prop) : IsStable R ∅ :=
  efficientSet_empty R

/-- Every singleton set is stable. -/
theorem isStable_singleton (R : G → G → Prop) (a : G) : IsStable R {a} :=
  efficientSet_singleton R a

/-- An unstable set has at least two distinct elements. -/
theorem exists_ne_of_not_isStable {R : G → G → Prop} {S : Set G} (h : ¬ IsStable R S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  rw [isStable_iff_forall] at h
  push Not at h
  obtain ⟨x, hx, y, hy, hyx⟩ := h
  refine ⟨x, hx, y, hy, ?_⟩
  rintro rfl
  exact strictPart_irrefl R x hyx

end RelationPrimitives

/-! ### Group preference axioms (P3), (P4), (P5), (P4'), (P5') -/

section GroupAxioms

variable {G : Type*} [AddGroup G]

/-- Property (P3): a relation `R` on an additive group `G` is isotone if it is preserved under
both left and right translations. -/
def IsIsotone (R : G → G → Prop) : Prop :=
  ∀ g g' z : G, R g g' → R (z + g) (z + g') ∧ R (g + z) (g' + z)

/-- Definitional equality for `IsIsotone`. -/
theorem isIsotone_def (R : G → G → Prop) :
    IsIsotone R = (∀ g g' z : G, R g g' → R (z + g) (z + g') ∧ R (g + z) (g' + z)) := rfl

/-- Characterization of `IsIsotone`. -/
@[simp, grind =]
lemma isIsotone_iff {R : G → G → Prop} :
    IsIsotone R ↔ ∀ g g' z : G, R g g' → R (z + g) (z + g') ∧ R (g + z) (g' + z) := Iff.rfl

/-- Isotonicity is invariant under `flip`. -/
theorem isIsotone_flip {R : G → G → Prop} : IsIsotone (flip R) ↔ IsIsotone R := by
  simp only [isIsotone_iff, flip]
  exact ⟨fun h g g' z hg ↦ h g' g z hg, fun h g g' z hg ↦ h g' g z hg⟩

/-- Left translation preservation under `IsIsotone`. -/
theorem IsIsotone.add_left {R : G → G → Prop} (hIso : IsIsotone R) (z : G) {g g' : G}
    (h : R g g') : R (z + g) (z + g') :=
  (hIso g g' z h).1

/-- Right translation preservation under `IsIsotone`. -/
theorem IsIsotone.add_right {R : G → G → Prop} (hIso : IsIsotone R) (z : G) {g g' : G}
    (h : R g g') : R (g + z) (g' + z) :=
  (hIso g g' z h).2

/-- Left translation cancellation under `IsIsotone`. -/
theorem IsIsotone.cancel_left {R : G → G → Prop} (hIso : IsIsotone R) {z g g' : G}
    (h : R (z + g) (z + g')) : R g g' := by
  simpa [neg_add_cancel_left] using hIso.add_left (-z) h

/-- Right translation cancellation under `IsIsotone`. -/
theorem IsIsotone.cancel_right {R : G → G → Prop} (hIso : IsIsotone R) {z g g' : G}
    (h : R (g + z) (g' + z)) : R g g' := by
  simpa [add_neg_cancel_right] using hIso.add_right (-z) h

/-- Left-translation equivalence under `IsIsotone`. -/
theorem IsIsotone.add_left_iff {R : G → G → Prop} (hIso : IsIsotone R) (z g g' : G) :
    R (z + g) (z + g') ↔ R g g' :=
  ⟨hIso.cancel_left, hIso.add_left z⟩

/-- Right-translation equivalence under `IsIsotone`. -/
theorem IsIsotone.add_right_iff {R : G → G → Prop} (hIso : IsIsotone R) (z g g' : G) :
    R (g + z) (g' + z) ↔ R g g' :=
  ⟨hIso.cancel_right, hIso.add_right z⟩

/-- Property (P3) transfers to the strict relation `Order.StrictPart R`. -/
theorem isIsotone_strictPart {R : G → G → Prop} (hIso : IsIsotone R) :
    IsIsotone (StrictPart R) := by
  intro g g' z h
  simp only [strictPart_iff, hIso.add_left_iff, hIso.add_right_iff]
  exact ⟨h, h⟩

/-- Incomparability is preserved under left translation by `IsIsotone`. -/
theorem IsIsotone.incomp_add_left_iff {R : G → G → Prop} (hIso : IsIsotone R) (z g g' : G) :
    incomp R (z + g) (z + g') ↔ incomp R g g' := by
  simp only [incomp_iff, hIso.add_left_iff]

/-- Incomparability is preserved under right translation by `IsIsotone`. -/
theorem IsIsotone.incomp_add_right_iff {R : G → G → Prop} (hIso : IsIsotone R) (z g g' : G) :
    incomp R (g + z) (g' + z) ↔ incomp R g g' := by
  simp only [incomp_iff, hIso.add_right_iff]

/-- Inductive preservation of `R x 0` under repeated addition when `R` is transitive and
isotone: if `R x 0`, then `R (p • x) 0` for all `p ≥ 1`. -/
theorem IsIsotone.nsmul_rel_zero {R : G → G → Prop}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R) {x : G} (hx : R x 0) :
    ∀ p : ℕ, 0 < p → R (p • x) 0 := by
  intro p hp
  induction p with
  | zero => exact (Nat.not_lt_zero 0 hp).elim
  | succ k ih =>
    cases k with
    | zero =>
      rw [one_nsmul]
      exact hx
    | succ m =>
      have hk : R ((m + 1) • x) 0 := ih (Nat.succ_pos m)
      have hstep : R (x + (m + 1) • x) (0 + (m + 1) • x) := hIso.add_right ((m + 1) • x) hx
      rw [zero_add, ← succ_nsmul'] at hstep
      exact hTrans _ _ _ hstep hk

/-- Inductive preservation of `R 0 x` under repeated addition when `R` is transitive and
isotone: if `R 0 x`, then `R 0 (p • x)` for all `p ≥ 1`. -/
theorem IsIsotone.zero_rel_nsmul {R : G → G → Prop}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R) {x : G} (hx : R 0 x) :
    ∀ p : ℕ, 0 < p → R 0 (p • x) :=
  IsIsotone.nsmul_rel_zero (R := flip R) (fun _ _ _ h1 h2 ↦ hTrans _ _ _ h2 h1)
    (isIsotone_flip.mpr hIso) hx

/-- Property (P4): for every nonempty finite sequence `b : Fin (m + 1) → G` in `B` and positive
multiplicities `p : Fin (m + 1) → ℕ`, `(p_0 • b_0 + ... + p_m • b_m) R 0` implies `R (b l) 0`
for some index `l`. -/
def IsPropP4 (R : G → G → Prop) (B : Set G) : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → G),
    (∀ i, 0 < p i) → (∀ i, b i ∈ B) →
    R (List.ofFn fun i ↦ p i • b i).sum 0 → ∃ l, R (b l) 0

/-- Definitional equality for `IsPropP4`. -/
theorem isPropP4_def (R : G → G → Prop) (B : Set G) :
    IsPropP4 R B = (∀ (m : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → G),
      (∀ i, 0 < p i) → (∀ i, b i ∈ B) →
      R (List.ofFn fun i ↦ p i • b i).sum 0 → ∃ l, R (b l) 0) := rfl

/-- Characterization of `IsPropP4`. -/
@[simp, grind =]
lemma isPropP4_iff {R : G → G → Prop} {B : Set G} :
    IsPropP4 R B ↔ ∀ (m : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → G),
      (∀ i, 0 < p i) → (∀ i, b i ∈ B) →
      R (List.ofFn fun i ↦ p i • b i).sum 0 → ∃ l, R (b l) 0 := Iff.rfl

/-- Property (P5): dual to (P4), `0 R (p_0 • b_0 + ... + p_m • b_m)` implies `R 0 (b l)` for
some index `l`. -/
def IsPropP5 (R : G → G → Prop) (B : Set G) : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → G),
    (∀ i, 0 < p i) → (∀ i, b i ∈ B) →
    R 0 (List.ofFn fun i ↦ p i • b i).sum → ∃ l, R 0 (b l)

/-- Definitional equality for `IsPropP5`. -/
theorem isPropP5_def (R : G → G → Prop) (B : Set G) :
    IsPropP5 R B = (∀ (m : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → G),
      (∀ i, 0 < p i) → (∀ i, b i ∈ B) →
      R 0 (List.ofFn fun i ↦ p i • b i).sum → ∃ l, R 0 (b l)) := rfl

/-- Characterization of `IsPropP5`. -/
@[simp, grind =]
lemma isPropP5_iff {R : G → G → Prop} {B : Set G} :
    IsPropP5 R B ↔ ∀ (m : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → G),
      (∀ i, 0 < p i) → (∀ i, b i ∈ B) →
      R 0 (List.ofFn fun i ↦ p i • b i).sum → ∃ l, R 0 (b l) := Iff.rfl

/-- `IsPropP5 R B` is identical to `IsPropP4 (flip R) B`. -/
theorem isPropP5_iff_isPropP4_flip {R : G → G → Prop} {B : Set G} :
    IsPropP5 R B ↔ IsPropP4 (flip R) B := Iff.rfl

/-- Property (P4'): single-element scaling consistency `R (p • b) 0 → R b 0` for `b ∈ B` and
`0 < p`. -/
def IsPropP4' (R : G → G → Prop) (B : Set G) : Prop :=
  ∀ (p : ℕ), 0 < p → ∀ b ∈ B, R (p • b) 0 → R b 0

/-- Definitional equality for `IsPropP4'`. -/
theorem isPropP4'_def (R : G → G → Prop) (B : Set G) :
    IsPropP4' R B = (∀ (p : ℕ), 0 < p → ∀ b ∈ B, R (p • b) 0 → R b 0) := rfl

/-- Characterization of `IsPropP4'`. -/
@[simp, grind =]
lemma isPropP4'_iff {R : G → G → Prop} {B : Set G} :
    IsPropP4' R B ↔ ∀ (p : ℕ), 0 < p → ∀ b ∈ B, R (p • b) 0 → R b 0 := Iff.rfl

/-- Property (P5'): single-element scaling consistency `R 0 (p • b) → R 0 b` for `b ∈ B` and
`0 < p`. -/
def IsPropP5' (R : G → G → Prop) (B : Set G) : Prop :=
  ∀ (p : ℕ), 0 < p → ∀ b ∈ B, R 0 (p • b) → R 0 b

/-- Definitional equality for `IsPropP5'`. -/
theorem isPropP5'_def (R : G → G → Prop) (B : Set G) :
    IsPropP5' R B = (∀ (p : ℕ), 0 < p → ∀ b ∈ B, R 0 (p • b) → R 0 b) := rfl

/-- Characterization of `IsPropP5'`. -/
@[simp, grind =]
lemma isPropP5'_iff {R : G → G → Prop} {B : Set G} :
    IsPropP5' R B ↔ ∀ (p : ℕ), 0 < p → ∀ b ∈ B, R 0 (p • b) → R 0 b := Iff.rfl

/-- Property (P4) implies property (P4'). -/
theorem IsPropP4.toP4' {R : G → G → Prop} {B : Set G} (h : IsPropP4 R B) : IsPropP4' R B := by
  intro p hp b hb hpb
  have h1 := h 0 (fun _ ↦ p) (fun _ ↦ b) (fun _ ↦ hp) (fun _ ↦ hb) (by simpa using hpb)
  exact h1.choose_spec

/-- Property (P5) implies property (P5'). -/
theorem IsPropP5.toP5' {R : G → G → Prop} {B : Set G} (h : IsPropP5 R B) : IsPropP5' R B :=
  IsPropP4.toP4' (R := flip R) h

/-- Equivalence of `IsPropP4` with arbitrary nonempty `List G` sums from `B`, valid in every
(possibly non-abelian) additive group `G`. -/
theorem isPropP4_iff_list {R : G → G → Prop} {B : Set G} :
    IsPropP4 R B ↔
      ∀ L : List G, L ≠ [] → (∀ x ∈ L, x ∈ B) → R L.sum 0 → ∃ x ∈ L, R x 0 := by
  constructor
  · intro hP4 L hne hmem hsum
    cases hlen : L.length with
    | zero => exact (hne (List.length_eq_zero_iff.mp hlen)).elim
    | succ m =>
      let b : Fin (m + 1) → G := fun i ↦ L[i.1]'(by omega)
      have hbmem : ∀ i, b i ∈ B := fun i ↦ hmem _ (List.getElem_mem _)
      have hofFn : (List.ofFn fun i : Fin (m + 1) ↦ 1 • b i) = L := by
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
        rw [List.getElem_ofFn, one_nsmul]
      rw [← hofFn] at hsum
      obtain ⟨l, hl⟩ := hP4 m (fun _ ↦ 1) b (fun _ ↦ Nat.one_pos) hbmem hsum
      exact ⟨b l, List.getElem_mem _, hl⟩
  · intro hList m p b hp hb hsum
    let L : List G := (List.ofFn fun i : Fin (m + 1) ↦ List.replicate (p i) (b i)).flatten
    have hLne : L ≠ [] := by
      intro hempty
      have hlen0 : L.length = 0 := by simp [hempty]
      have hmem0 : List.replicate (p 0) (b 0) ∈
          List.ofFn fun i : Fin (m + 1) ↦ List.replicate (p i) (b i) :=
        List.mem_ofFn.mpr ⟨0, rfl⟩
      have hle : (List.replicate (p 0) (b 0)).length ≤ L.length :=
        (List.sublist_flatten_of_mem hmem0).length_le
      have hpos : 0 < p 0 := hp 0
      simp only [hlen0, List.length_replicate] at hle
      omega
    have hLmem : ∀ x ∈ L, x ∈ B := by
      intro x hx
      simp only [L, List.mem_flatten, List.mem_ofFn] at hx
      obtain ⟨l, ⟨i, rfl⟩, hxrep⟩ := hx
      rw [(List.mem_replicate.mp hxrep).2]
      exact hb i
    have hLsum : L.sum = (List.ofFn fun i : Fin (m + 1) ↦ p i • b i).sum := by
      simp only [L, List.sum_flatten, List.map_ofFn, Function.comp_def, List.sum_replicate]
    obtain ⟨x, hxL, hxR⟩ := hList L hLne hLmem (hLsum ▸ hsum)
    simp only [L, List.mem_flatten, List.mem_ofFn] at hxL
    obtain ⟨l, ⟨i, rfl⟩, hxrep⟩ := hxL
    rw [(List.mem_replicate.mp hxrep).2] at hxR
    exact ⟨i, hxR⟩

/-- Equivalence of `IsPropP5` with arbitrary nonempty `List G` sums from `B`. -/
theorem isPropP5_iff_list {R : G → G → Prop} {B : Set G} :
    IsPropP5 R B ↔
      ∀ L : List G, L ≠ [] → (∀ x ∈ L, x ∈ B) → R 0 L.sum → ∃ x ∈ L, R 0 x :=
  isPropP4_iff_list (R := flip R) (B := B)

private lemma list_sum_rel_of_forall_zero_rel {R : G → G → Prop}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    {L : List G} (hL : L ≠ []) (h0 : ∀ x ∈ L, R 0 x) : R 0 L.sum := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons x xs ih =>
    have hx : R 0 x := h0 x List.mem_cons_self
    cases xs with
    | nil => simpa using hx
    | cons y ys =>
      have hxs : R 0 (y :: ys).sum :=
        ih (by simp) fun z hz ↦ h0 z (List.mem_cons_of_mem x hz)
      have hstep : R (y :: ys).sum (x + (y :: ys).sum) := by
        simpa using hIso.add_right (y :: ys).sum hx
      simpa using hTrans _ _ _ hxs hstep

private lemma filter_sum_rel_of_exists {R : G → G → Prop}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R)
    (L : List G) :
    (∀ x ∈ L, R 0 x) ∨
      ∃ L' : List G, L' ≠ [] ∧ (∀ x ∈ L', x ∈ L ∧ ¬ R 0 x) ∧
        (L'.sum = L.sum ∨ R L'.sum L.sum) := by
  classical
  induction L with
  | nil => exact Or.inl fun _ h ↦ (List.not_mem_nil h).elim
  | cons x xs ih =>
    by_cases hx : R 0 x
    · rcases ih with hxs | ⟨L', hLne, hLmem, hLsum⟩
      · exact Or.inl fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hx) (hxs z)
      · refine Or.inr ⟨L', hLne, fun z hz ↦ ⟨List.mem_cons_of_mem x (hLmem z hz).1,
          (hLmem z hz).2⟩, Or.inr ?_⟩
        have hstep : R xs.sum (x + xs.sum) := by
          simpa using hIso.add_right xs.sum hx
        rcases hLsum with heq | hrel
        · simpa [heq] using hstep
        · exact hTrans _ _ _ hrel (by simpa using hstep)
    · rcases ih with hxs | ⟨L', hLne, hLmem, hLsum⟩
      · refine Or.inr ⟨[x], by simp, fun z hz ↦ ?_, ?_⟩
        · obtain rfl := List.mem_singleton.mp hz
          exact ⟨List.mem_cons_self, hx⟩
        · cases xs with
          | nil => exact Or.inl (by simp)
          | cons y ys =>
            refine Or.inr ?_
            have hys : R 0 (y :: ys).sum := list_sum_rel_of_forall_zero_rel hTrans hIso
              (by simp) hxs
            simpa using hIso.add_left x hys
      · refine Or.inr ⟨x :: L', by simp, fun z hz ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨List.mem_cons_self, hx⟩
          · exact ⟨List.mem_cons_of_mem x (hLmem z hz').1, (hLmem z hz').2⟩
        · rcases hLsum with heq | hrel
          · exact Or.inl (by simp [heq])
          · exact Or.inr (by simpa using hIso.add_left x hrel)

/-- Property (P4) transfers to `Order.StrictPart R` whenever `R` is transitive and isotone. -/
theorem isPropP4_strictPart {R : G → G → Prop} {B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R) (hP4 : IsPropP4 R B) :
    IsPropP4 (StrictPart R) B := by
  rw [isPropP4_iff_list]
  intro L hne hmem hstrict
  rcases filter_sum_rel_of_exists hTrans hIso L with hall | ⟨L', hLne, hLmem, hLsum⟩
  · exact (hstrict.2 (list_sum_rel_of_forall_zero_rel hTrans hIso hne hall)).elim
  · have hLsumR0 : R L'.sum 0 := by
      rcases hLsum with heq | hrel
      · exact heq ▸ hstrict.1
      · exact hTrans _ _ _ hrel hstrict.1
    obtain ⟨x, hxL', hxR0⟩ := (isPropP4_iff_list.mp hP4) L' hLne
      (fun z hz ↦ hmem z (hLmem z hz).1) hLsumR0
    exact ⟨x, (hLmem x hxL').1, hxR0, (hLmem x hxL').2⟩

/-- Property (P5) transfers to `Order.StrictPart R` whenever `R` is transitive and isotone. -/
theorem isPropP5_strictPart {R : G → G → Prop} {B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R) (hP5 : IsPropP5 R B) :
    IsPropP5 (StrictPart R) B := by
  rw [isPropP5_iff_isPropP4_flip, ← strictPart_flip]
  exact isPropP4_strictPart (fun _ _ _ h1 h2 ↦ hTrans _ _ _ h2 h1)
    (isIsotone_flip.mpr hIso) hP5

/-- Without (P1) and (P3), properties (P4) and (P5) for a reflexive relation `R` do not imply
(P4) or (P5) for `Order.StrictPart R`. Witnessed on `ℤ` with `B = {1}`. -/
theorem exists_refl_isPropP4_isPropP5_not_strictPart :
    ∃ (R : ℤ → ℤ → Prop) (B : Set ℤ),
      (∀ x, R x x) ∧ IsPropP4 R B ∧ IsPropP5 R B ∧
        ¬ IsPropP4 (StrictPart R) B ∧ ¬ IsPropP5 (StrictPart R) B := by
  let R : ℤ → ℤ → Prop := fun x y ↦
    x = y ∨ ((x = 1 ∨ x = 2) ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = 3))
  refine ⟨R, {1}, fun _ ↦ Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · rw [isPropP4_iff_list]
    intro L hne hmem _
    cases L with
    | nil => exact (hne rfl).elim
    | cons x _ =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      obtain rfl := hmem x List.mem_cons_self
      exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
  · rw [isPropP5_iff_list]
    intro L hne hmem _
    cases L with
    | nil => exact (hne rfl).elim
    | cons x _ =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      obtain rfl := hmem x List.mem_cons_self
      exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  · intro hP4
    have hsum : StrictPart R (List.ofFn fun _ : Fin 1 ↦ 2 • (1 : ℤ)).sum 0 := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, add_zero,
        nsmul_eq_mul, mul_one, strictPart_iff]
      refine ⟨Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩), ?_⟩
      rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
    obtain ⟨_, hl⟩ := hP4 0 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ rfl) hsum
    exact hl.2 (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
  · intro hP5
    have hsum : StrictPart R 0 (List.ofFn fun _ : Fin 1 ↦ 3 • (1 : ℤ)).sum := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, add_zero,
        nsmul_eq_mul, mul_one, strictPart_iff]
      refine ⟨Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩), ?_⟩
      rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    obtain ⟨_, hl⟩ := hP5 0 (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ rfl) hsum
    exact hl.2 (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))

/-- Concrete witness on `(ℤ, ≥)` refuting the claim that `(P2)` fails for `Order.StrictPart R`:
`(· ≥ ·)` satisfies reflexivity, (P1), (P2), and (P3), while `Order.StrictPart (· ≥ ·)` fails
reflexivity and still satisfies (P2). -/
theorem not_refl_and_antisymm_strictPart_ge :
    (∀ x : ℤ, x ≥ x) ∧
    (∀ x y z : ℤ, x ≥ y → y ≥ z → x ≥ z) ∧
    (∀ x y : ℤ, x ≥ y → y ≥ x → x = y) ∧
    IsIsotone (· ≥ · : ℤ → ℤ → Prop) ∧
    ¬ (∀ x : ℤ, StrictPart (· ≥ ·) x x) ∧
    (∀ x y : ℤ, StrictPart (· ≥ ·) x y → StrictPart (· ≥ ·) y x → x = y) :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ h1 h2 ↦ le_trans h2 h1, fun _ _ h1 h2 ↦ le_antisymm h2 h1,
    fun _ _ z h ↦ ⟨Int.add_le_add_left h z, Int.add_le_add_right h z⟩,
    not_refl_strictPart _, antisymm_strictPart _⟩

end GroupAxioms

end Papers.arxiv_2412_16331
