module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nino Guallart, "Modal Semantics for
   Reasoning with Probability and Uncertainty", arXiv:2404.15461 (v1),
   https://arxiv.org/abs/2404.15461. Original paper copyright (c) 2024 Nino Guallart, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Augmented
public import PaperLib.MeasureTheory.Capacity.BeliefFunction
public import PaperLib.MeasureTheory.Capacity.BasicProbAssignment
public import Papers.arxiv_2404_15461.Defs

import Mathlib.Data.Fintype.Powerset

/-!
# Belief Neighbourhood Frames and Nested Threshold Neighbourhoods

This module formalizes the frame-theoretic foundations of Dempster–Shafer belief neighbourhood
semantics from Section 4.2 of Nino Guallart, *Modal Semantics for Reasoning with Probability and
Uncertainty* (`arXiv:2404.15461v1`), under standard Lean axioms:

- **Belief neighbourhood frames and nested threshold neighbourhoods**: `BeliefNbhdFrame W` (defined
  in `Papers.arxiv_2404_15461.Defs`) induces the nested Scott–Montague neighbourhood frames
  `BeliefNbhdFrame.nbhdGe F α` ($N_{\geqslant \alpha}$) and `BeliefNbhdFrame.nbhdGt F α`
  ($N_{> \alpha}$), which are monotonic, union-closed, and ordered by reverse threshold inclusion.
- **Closure, core, and augmentedness structure**: $N_{\geqslant 0}$ has trivial global necessity
  $\bm{\Box} X = W$, empty local core, complement closure, and augmentedness; $N_{\geqslant 1}$ is
  regular and (on finite carriers) core-containing and augmented with belief-`1` local core
  $\bigcap N_1(w)$, while complement closure fails on every nonempty carrier for $\alpha \in (0, 1]$
  in $N_{\geqslant \alpha}$ and $\alpha \in [0, 1)$ in $N_{> \alpha}$. Quantified across all belief
  neighbourhood frames on any finite carrier with $|W| \ge 3$, $\alpha \in \{0, 1\}$ are the unique
  thresholds in $[0, 1]$ at which $N_{\geqslant \alpha}$ is universally regular or augmented, and no
  $\alpha \in [0, 1)$ makes $N_{> \alpha}$ universally augmented.
- **Concrete four-world belief neighbourhood frame**: `BeliefNbhdFrame.example2Mass` and
  `BeliefNbhdFrame.example2Frame` construct the four-world non-additive belief neighbourhood frame
  from its seven-focal-set basic probability assignment and verify its belief evaluations and strict
  superadditivity.

## Main declarations

- `Papers.arxiv_2404_15461.BeliefNbhdFrame.nbhdGe`, `BeliefNbhdFrame.nbhdGt`,
  `BeliefNbhdFrame.mapEquiv`: induced threshold neighbourhood frames and transport along bijections.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.isMonotonic_nbhdGe`,
  `BeliefNbhdFrame.isMonotonic_nbhdGt`, `BeliefNbhdFrame.nbhdGe_toLocal_subset_nbhdGe_of_ge`,
  `BeliefNbhdFrame.nbhdGt_toLocal_subset_nbhdGe`,
  `BeliefNbhdFrame.nbhdGe_toLocal_subset_nbhdGt_of_gt`: monotonicity and threshold nesting.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.isAugmented_nbhdGe_zero`,
  `BeliefNbhdFrame.isAugmented_nbhdGe_one`, `BeliefNbhdFrame.forall_isAugmented_nbhdGe_iff`,
  `BeliefNbhdFrame.exists_not_isAugmented_nbhdGt`,
  `BeliefNbhdFrame.not_isComplClosed_nbhdGe_of_pos`, `BeliefNbhdFrame.not_isComplClosed_nbhdGt`,
  `BeliefNbhdFrame.univ_and_empty_mem_nbhdGe_iff`: structural properties and sharp threshold
  characterizations of nested neighbourhoods.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.example2Mass`, `BeliefNbhdFrame.example2Frame`,
  `BeliefNbhdFrame.example2Frame_strict_superadditive`: worked four-world non-additive belief
  neighbourhood frame.

## Source correspondence

- `main.tex`, Section 4.2 (lines 284–321):
  - Belief axioms on `BeliefNbhdFrame` (lines 284–294): `BeliefNbhdFrame.b_univ`,
    `BeliefNbhdFrame.b_empty`, `BeliefNbhdFrame.b_nonneg`, `BeliefNbhdFrame.b_le_one`,
    `BeliefNbhdFrame.b_mono`, `BeliefNbhdFrame.b_add_compl_le_one`.
  - `\label{monot-n}` and threshold neighbourhoods (lines 296–302, 320):
    `BeliefNbhdFrame.nbhdGe`, `BeliefNbhdFrame.nbhdGt`, `BeliefNbhdFrame.isMonotonic_nbhdGe`,
    `BeliefNbhdFrame.isMonotonic_nbhdGt`, `BeliefNbhdFrame.nbhdGe_zero_box_eq_univ`,
    `BeliefNbhdFrame.nbhdGe_zero_toLocal_eq_univ`.
  - Nesting of neighbourhoods (lines 304–312):
    `BeliefNbhdFrame.nbhdGe_toLocal_subset_nbhdGe_of_ge`,
    `BeliefNbhdFrame.nbhdGt_toLocal_subset_nbhdGe`,
    `BeliefNbhdFrame.nbhdGe_toLocal_subset_nbhdGt_of_gt`.
- `main.tex`, Section 4.2 `\label{propertiesn}` & `\label{example2}`
  (lines 366–406):
  - `\label{prop:N0-1aug}` (line 370): `BeliefNbhdFrame.core_nbhdGe_zero`,
    `BeliefNbhdFrame.isAugmented_nbhdGe_zero`, `BeliefNbhdFrame.isRegular_nbhdGe_one`,
    `BeliefNbhdFrame.containsCore_nbhdGe_one`, `BeliefNbhdFrame.isAugmented_nbhdGe_one`,
    `BeliefNbhdFrame.b_core_nbhdGe_one`, `BeliefNbhdFrame.forall_isAugmented_nbhdGe_iff`,
    `BeliefNbhdFrame.exists_not_isAugmented_nbhdGt`.
  - `\label{propertiesn}` items 2–3 (lines 371–373): `BeliefNbhdFrame.isRegular_nbhdGe_zero`,
    `BeliefNbhdFrame.isComplClosed_nbhdGe_zero`, `BeliefNbhdFrame.isUnionClosed_nbhdGe_zero`,
    `BeliefNbhdFrame.isUnionClosed_nbhdGe_one`, `BeliefNbhdFrame.forall_isRegular_nbhdGe_iff`,
    `BeliefNbhdFrame.not_isComplClosed_nbhdGe_of_pos`, `BeliefNbhdFrame.not_isComplClosed_nbhdGt`,
    `BeliefNbhdFrame.univ_and_empty_mem_nbhdGe_iff`, `BeliefNbhdFrame.not_empty_mem_nbhdGt`.
  - `\label{example2}` (lines 376–406): `BeliefNbhdFrame.example2Mass`,
    `BeliefNbhdFrame.isBasicProbAssignment_example2Mass`, `BeliefNbhdFrame.example2Frame`,
    `BeliefNbhdFrame.example2Frame_b_zero_one`, `BeliefNbhdFrame.example2Frame_b_two_three`,
    `BeliefNbhdFrame.example2Frame_strict_superadditive`,
    `BeliefNbhdFrame.example2Frame_b_compl_one`, `BeliefNbhdFrame.example2Frame_b_compl_three`.

## Formalization Notes

- In `\label{propertiesn}` item 1 (`\label{prop:N0-1aug}`, line 370), particular belief frames (for
  example the vacuous belief frame) can make $N_{\geqslant \alpha}$ augmented at intermediate
  thresholds; quantified over all belief neighbourhood frames on a finite carrier with $|W| \ge 3$,
  $\alpha \in \{0, 1\}$ are the unique values in $[0, 1]$ at which $N_{\geqslant \alpha}$ is
  universally augmented (`BeliefNbhdFrame.forall_isAugmented_nbhdGe_iff`). In item 2 (line 371),
  $N_{\geqslant 0}$ is closed under intersection, complement, and union, whereas $N_{\geqslant 1}$
  is closed under intersection and union (`BeliefNbhdFrame.isRegular_nbhdGe_one`,
  `BeliefNbhdFrame.isUnionClosed_nbhdGe_one`) while failing complement closure on every nonempty
  carrier (`BeliefNbhdFrame.not_isComplClosed_nbhdGe_one`, since $W \in N_{\geqslant 1}(w)$ and
  $W^c = \varnothing \notin N_{\geqslant 1}(w)$).
- In `\label{example2}` Table 1 and lines 401–403 (lines 384–404), row 3 column 3 writes
  `$b(\{w_4\}) = 0.4$` for $b(\{w_1, w_4\}) = 0.4$, row 4 column 3 writes `$b(w_3, \{w_4\}) = 0.6$`
  for $b(\{w_3, w_4\}) = 0.6$ (and line 403 writes `0.7` for the same pair after line 401 uses
  `0.6`), and row 2 column 4 writes `$b(W \setminus \{w_4\}) = 0.6$` whereas the underlying basic
  probability assignment determined by the singleton and pair rows sums to $1$ and yields
  $b(W \setminus \{w_4\}) = 0.5$ (`BeliefNbhdFrame.example2Frame_b_compl_three`).
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe w

/-! ### Basic Properties and Transport of Belief Neighbourhood Frames -/

namespace BeliefNbhdFrame

section Basic

variable {W : Type w}

/-- Every belief neighbourhood frame assigns belief `1` to `Set.univ` at every world. -/
@[simp, grind =]
theorem b_univ (F : BeliefNbhdFrame W) (w : W) : F.b w Set.univ = 1 :=
  (F.isBelief w).map_top

/-- Every belief neighbourhood frame assigns belief `0` to `∅` at every world. -/
@[simp, grind =]
theorem b_empty (F : BeliefNbhdFrame W) (w : W) : F.b w ∅ = 0 :=
  (F.isBelief w).map_bot

/-- Pointwise nonnegativity `0 ≤ F.b w X` of belief values. -/
theorem b_nonneg (F : BeliefNbhdFrame W) (w : W) (X : Set W) : 0 ≤ F.b w X :=
  (F.isBelief w).nonneg X

/-- Pointwise upper bound `F.b w X ≤ 1` of belief values. -/
theorem b_le_one (F : BeliefNbhdFrame W) (w : W) (X : Set W) : F.b w X ≤ 1 :=
  (F.isBelief w).apply_le_one X

/-- Every belief value `F.b w X` belongs to `Set.Icc 0 1`. -/
theorem b_mem_Icc (F : BeliefNbhdFrame W) (w : W) (X : Set W) : F.b w X ∈ Set.Icc 0 1 :=
  (F.isBelief w).mem_Icc X

/-- Monotonicity of `F.b w` with respect to subset inclusion. -/
theorem b_mono (F : BeliefNbhdFrame W) (w : W) : Monotone (F.b w) :=
  (F.isBelief w).mono

/-- Complement sub-normalization `F.b w X + F.b w Xᶜ ≤ 1` at every world `w`. -/
theorem b_add_compl_le_one (F : BeliefNbhdFrame W) (w : W) (X : Set W) :
    F.b w X + F.b w Xᶜ ≤ 1 :=
  (F.isBelief w).add_compl_le_one X

private lemma preimage_finset_inf {W₁ W₂ ι : Type*} (e : W₁ ≃ W₂) (J : Finset ι)
    (A : ι → Set W₂) : e ⁻¹' (J.inf A) = J.inf (fun i ↦ e ⁻¹' A i) := by
  classical
  induction J using Finset.cons_induction with
  | empty => rfl
  | cons i t hi ih =>
    rw [Finset.inf_cons, Finset.inf_cons]
    exact congrArg (e ⁻¹' A i ∩ ·) ih

private lemma preimage_finset_sup {W₁ W₂ ι : Type*} (e : W₁ ≃ W₂) (s : Finset ι)
    (A : ι → Set W₂) : e ⁻¹' (s.sup A) = s.sup (fun i ↦ e ⁻¹' A i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i t hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact congrArg (e ⁻¹' A i ∪ ·) ih

/-- Transport of a belief neighbourhood frame along a bijection `e : W₁ ≃ W₂`. -/
def mapEquiv {W₁ W₂ : Type*} (F : BeliefNbhdFrame W₁) (e : W₁ ≃ W₂) : BeliefNbhdFrame W₂ where
  b w X := F.b (e.symm w) (e ⁻¹' X)
  isBelief w := by
    rw [MeasureTheory.isBeliefFunction_iff]
    refine ⟨F.b_univ (e.symm w), F.b_empty (e.symm w),
      fun X ↦ F.b_nonneg (e.symm w) (e ⁻¹' X), fun n hn A ↦ ?_⟩
    have hmain := (MeasureTheory.isBeliefFunction_iff.mp (F.isBelief (e.symm w))).2.2.2 hn
      (fun i ↦ e ⁻¹' A i)
    simp_rw [← preimage_finset_inf e, ← preimage_finset_sup e] at hmain
    exact hmain

/-- Definitional expansion of `BeliefNbhdFrame.mapEquiv`. -/
lemma mapEquiv_def {W₁ W₂ : Type*} (F : BeliefNbhdFrame W₁) (e : W₁ ≃ W₂) :
    (F.mapEquiv e).b = fun w X ↦ F.b (e.symm w) (e ⁻¹' X) := rfl

/-- Pointwise belief evaluation on `F.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_b {W₁ W₂ : Type*} (F : BeliefNbhdFrame W₁) (e : W₁ ≃ W₂)
    (w : W₂) (X : Set W₂) : (F.mapEquiv e).b w X = F.b (e.symm w) (e ⁻¹' X) := rfl

/-! ### Induced Nested Threshold Neighbourhood Frames -/

/-- Weak threshold neighbourhood frame $N_{\geqslant \alpha}$ induced by a belief neighbourhood
frame `F`, with necessity operator $\bm{\Box}_{\geqslant \alpha} X = \{w \in W \mid \alpha \le
b(w, X)\}$. -/
def nbhdGe (F : BeliefNbhdFrame W) (α : ℝ) : NeighborhoodFrame W :=
  ⟨fun X ↦ {w : W | α ≤ F.b w X}⟩

/-- Definitional expansion of `BeliefNbhdFrame.nbhdGe`. -/
lemma nbhdGe_def (F : BeliefNbhdFrame W) (α : ℝ) :
    F.nbhdGe α = ⟨fun X ↦ {w : W | α ≤ F.b w X}⟩ := rfl

/-- Strict threshold neighbourhood frame $N_{> \alpha}$ induced by a belief neighbourhood frame
`F`, with necessity operator $\bm{\Box}_{> \alpha} X = \{w \in W \mid \alpha < b(w, X)\}$. -/
def nbhdGt (F : BeliefNbhdFrame W) (α : ℝ) : NeighborhoodFrame W :=
  ⟨fun X ↦ {w : W | α < F.b w X}⟩

/-- Definitional expansion of `BeliefNbhdFrame.nbhdGt`. -/
lemma nbhdGt_def (F : BeliefNbhdFrame W) (α : ℝ) :
    F.nbhdGt α = ⟨fun X ↦ {w : W | α < F.b w X}⟩ := rfl

/-- Membership characterization for `(F.nbhdGe α).box`. -/
@[simp, grind =] theorem mem_nbhdGe_box_iff {F : BeliefNbhdFrame W} {α : ℝ} {X : Set W} {w : W} :
    w ∈ (F.nbhdGe α).box X ↔ α ≤ F.b w X := Iff.rfl

/-- Membership characterization for `(F.nbhdGe α).toLocal`. -/
@[grind =] theorem mem_nbhdGe_toLocal_iff {F : BeliefNbhdFrame W} {α : ℝ} {X : Set W} {w : W} :
    X ∈ (F.nbhdGe α).toLocal w ↔ α ≤ F.b w X := Iff.rfl

/-- Membership characterization for `(F.nbhdGt α).box`. -/
@[simp, grind =] theorem mem_nbhdGt_box_iff {F : BeliefNbhdFrame W} {α : ℝ} {X : Set W} {w : W} :
    w ∈ (F.nbhdGt α).box X ↔ α < F.b w X := Iff.rfl

/-- Membership characterization for `(F.nbhdGt α).toLocal`. -/
@[grind =] theorem mem_nbhdGt_toLocal_iff {F : BeliefNbhdFrame W} {α : ℝ} {X : Set W} {w : W} :
    X ∈ (F.nbhdGt α).toLocal w ↔ α < F.b w X := Iff.rfl

/-- At threshold `1`, `w ∈ (F.nbhdGe 1).box X` holds if and only if `F.b w X = 1`. -/
@[grind =] theorem mem_nbhdGe_one_box_iff {F : BeliefNbhdFrame W} {X : Set W} {w : W} :
    w ∈ (F.nbhdGe 1).box X ↔ F.b w X = 1 :=
  ⟨fun h ↦ le_antisymm (F.b_le_one w X) (mem_nbhdGe_box_iff.mp h),
    fun h ↦ mem_nbhdGe_box_iff.mpr (h ▸ le_rfl)⟩

/-- At threshold `1`, `X ∈ (F.nbhdGe 1).toLocal w` holds if and only if `F.b w X = 1`. -/
@[grind =] theorem mem_nbhdGe_one_toLocal_iff {F : BeliefNbhdFrame W} {X : Set W} {w : W} :
    X ∈ (F.nbhdGe 1).toLocal w ↔ F.b w X = 1 :=
  NeighborhoodFrame.mem_toLocal_iff.trans mem_nbhdGe_one_box_iff

/-- Weak threshold neighbourhoods commute with `mapEquiv`. -/
@[simp] theorem nbhdGe_mapEquiv {W₁ W₂ : Type*} (F : BeliefNbhdFrame W₁) (e : W₁ ≃ W₂) (α : ℝ) :
    (F.mapEquiv e).nbhdGe α = (F.nbhdGe α).mapEquiv e := by
  ext X w
  simp [NeighborhoodFrame.mem_mapEquiv_box_iff]

/-- Strict threshold neighbourhoods commute with `mapEquiv`. -/
@[simp] theorem nbhdGt_mapEquiv {W₁ W₂ : Type*} (F : BeliefNbhdFrame W₁) (e : W₁ ≃ W₂) (α : ℝ) :
    (F.mapEquiv e).nbhdGt α = (F.nbhdGt α).mapEquiv e := by
  ext X w
  simp [NeighborhoodFrame.mem_mapEquiv_box_iff]

/-- Every weak threshold neighbourhood frame `F.nbhdGe α` is monotonic. -/
theorem isMonotonic_nbhdGe (F : BeliefNbhdFrame W) (α : ℝ) : (F.nbhdGe α).IsMonotonic :=
  NeighborhoodFrame.isMonotonic_iff.mpr fun _ _ hXY w hw ↦
    mem_nbhdGe_box_iff.mpr ((mem_nbhdGe_box_iff.mp hw).trans (F.b_mono w hXY))

/-- Every strict threshold neighbourhood frame `F.nbhdGt α` is monotonic. -/
theorem isMonotonic_nbhdGt (F : BeliefNbhdFrame W) (α : ℝ) : (F.nbhdGt α).IsMonotonic :=
  NeighborhoodFrame.isMonotonic_iff.mpr fun _ _ hXY w hw ↦
    mem_nbhdGt_box_iff.mpr ((mem_nbhdGt_box_iff.mp hw).trans_le (F.b_mono w hXY))

/-- At threshold `0`, every subset `X ⊆ W` is necessary at every world in `F.nbhdGe 0`. -/
@[simp]
theorem nbhdGe_zero_box_eq_univ (F : BeliefNbhdFrame W) (X : Set W) :
    (F.nbhdGe 0).box X = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun w ↦ mem_nbhdGe_box_iff.mpr (F.b_nonneg w X)

/-- At threshold `0`, the local neighbourhood collection `(F.nbhdGe 0).toLocal w` is the entire
power set `Set.univ`. -/
@[simp]
theorem nbhdGe_zero_toLocal_eq_univ (F : BeliefNbhdFrame W) (w : W) :
    (F.nbhdGe 0).toLocal w = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ NeighborhoodFrame.mem_toLocal_iff.mpr (by simp)

/-- Weak threshold neighbourhoods are antitone in the threshold: if `β ≤ α`, then
`(F.nbhdGe α).toLocal w ⊆ (F.nbhdGe β).toLocal w`. -/
theorem nbhdGe_toLocal_subset_nbhdGe_of_ge (F : BeliefNbhdFrame W) (w : W) {α β : ℝ}
    (hβα : β ≤ α) : (F.nbhdGe α).toLocal w ⊆ (F.nbhdGe β).toLocal w :=
  fun _ hX ↦ mem_nbhdGe_toLocal_iff.mpr (hβα.trans (mem_nbhdGe_toLocal_iff.mp hX))

/-- At any threshold `α`, the strict neighbourhood `(F.nbhdGt α).toLocal w` is contained in the
weak neighbourhood `(F.nbhdGe α).toLocal w`. -/
theorem nbhdGt_toLocal_subset_nbhdGe (F : BeliefNbhdFrame W) (w : W) (α : ℝ) :
    (F.nbhdGt α).toLocal w ⊆ (F.nbhdGe α).toLocal w :=
  fun _ hX ↦ mem_nbhdGe_toLocal_iff.mpr (mem_nbhdGt_toLocal_iff.mp hX).le

/-- If `β < α`, the weak neighbourhood `(F.nbhdGe α).toLocal w` is contained in the strict
neighbourhood `(F.nbhdGt β).toLocal w`. -/
theorem nbhdGe_toLocal_subset_nbhdGt_of_gt (F : BeliefNbhdFrame W) (w : W) {α β : ℝ}
    (hβα : β < α) : (F.nbhdGe α).toLocal w ⊆ (F.nbhdGt β).toLocal w :=
  fun _ hX ↦ mem_nbhdGt_toLocal_iff.mpr (hβα.trans_le (mem_nbhdGe_toLocal_iff.mp hX))

/-! ### Structural Properties of Nested Neighbourhoods -/

/-- The local core of `F.nbhdGe 0` at every world is `∅`. -/
@[simp]
theorem core_nbhdGe_zero (F : BeliefNbhdFrame W) (w : W) : (F.nbhdGe 0).core w = ∅ :=
  Set.subset_empty_iff.mp
    (NeighborhoodFrame.core_subset_of_mem_box (by simp : w ∈ (F.nbhdGe 0).box ∅))

/-- The threshold-`0` neighbourhood frame `F.nbhdGe 0` contains its local cores. -/
theorem containsCore_nbhdGe_zero (F : BeliefNbhdFrame W) : (F.nbhdGe 0).ContainsCore :=
  NeighborhoodFrame.containsCore_iff.mpr fun _ ↦ by simp

/-- The threshold-`0` neighbourhood frame `F.nbhdGe 0` is augmented. -/
theorem isAugmented_nbhdGe_zero (F : BeliefNbhdFrame W) : (F.nbhdGe 0).IsAugmented :=
  NeighborhoodFrame.isAugmented_iff.mpr ⟨F.isMonotonic_nbhdGe 0, F.containsCore_nbhdGe_zero⟩

/-- The threshold-`0` neighbourhood frame `F.nbhdGe 0` is regular (closed under binary and
nonempty finite intersections). -/
theorem isRegular_nbhdGe_zero (F : BeliefNbhdFrame W) : (F.nbhdGe 0).IsRegular :=
  F.isAugmented_nbhdGe_zero.isRegular

/-- The threshold-`0` neighbourhood frame `F.nbhdGe 0` is closed under complements. -/
theorem isComplClosed_nbhdGe_zero (F : BeliefNbhdFrame W) : (F.nbhdGe 0).IsComplClosed :=
  NeighborhoodFrame.isComplClosed_iff.mpr fun _ _ _ ↦ by simp

/-- Every weak threshold neighbourhood frame `F.nbhdGe α` is closed under binary and nonempty
finite unions. -/
theorem isUnionClosed_nbhdGe (F : BeliefNbhdFrame W) (α : ℝ) : (F.nbhdGe α).IsUnionClosed :=
  (F.isMonotonic_nbhdGe α).isUnionClosed

/-- The threshold-`0` neighbourhood frame `F.nbhdGe 0` is union-closed. -/
theorem isUnionClosed_nbhdGe_zero (F : BeliefNbhdFrame W) : (F.nbhdGe 0).IsUnionClosed :=
  F.isUnionClosed_nbhdGe 0

/-- Every strict threshold neighbourhood frame `F.nbhdGt α` is union-closed. -/
theorem isUnionClosed_nbhdGt (F : BeliefNbhdFrame W) (α : ℝ) : (F.nbhdGt α).IsUnionClosed :=
  (F.isMonotonic_nbhdGt α).isUnionClosed

/-- The threshold-`1` neighbourhood frame `F.nbhdGe 1` is regular (closed under binary and
nonempty finite intersections). -/
theorem isRegular_nbhdGe_one (F : BeliefNbhdFrame W) : (F.nbhdGe 1).IsRegular :=
  NeighborhoodFrame.isRegular_iff.mpr fun _ _ w ⟨hwX, hwY⟩ ↦
    mem_nbhdGe_one_box_iff.mpr ((F.isBelief w).inf_eq_one
      (mem_nbhdGe_one_box_iff.mp hwX) (mem_nbhdGe_one_box_iff.mp hwY))

/-- The threshold-`1` neighbourhood frame `F.nbhdGe 1` is union-closed. -/
theorem isUnionClosed_nbhdGe_one (F : BeliefNbhdFrame W) : (F.nbhdGe 1).IsUnionClosed :=
  F.isUnionClosed_nbhdGe 1

/-- On a finite world carrier `W`, the threshold-`1` neighbourhood frame `F.nbhdGe 1` contains its
local cores. -/
theorem containsCore_nbhdGe_one [Finite W] (F : BeliefNbhdFrame W) :
    (F.nbhdGe 1).ContainsCore :=
  NeighborhoodFrame.ContainsCore.of_finite F.isRegular_nbhdGe_one fun w ↦
    mem_nbhdGe_box_iff.mpr (by rw [F.b_univ])

/-- On a finite world carrier `W`, the threshold-`1` neighbourhood frame `F.nbhdGe 1` is
augmented. -/
theorem isAugmented_nbhdGe_one [Finite W] (F : BeliefNbhdFrame W) :
    (F.nbhdGe 1).IsAugmented :=
  NeighborhoodFrame.isAugmented_iff.mpr ⟨F.isMonotonic_nbhdGe 1, F.containsCore_nbhdGe_one⟩

/-- On a finite world carrier `W`, the local core `(F.nbhdGe 1).core w` has belief `1` at every
world `w`. -/
@[simp]
theorem b_core_nbhdGe_one [Finite W] (F : BeliefNbhdFrame W) (w : W) :
    F.b w ((F.nbhdGe 1).core w) = 1 :=
  mem_nbhdGe_one_box_iff.mp (NeighborhoodFrame.containsCore_iff.mp F.containsCore_nbhdGe_one w)

/-- Intersecting any proposition `X` with the local certainty core `(F.nbhdGe 1).core w` preserves
its belief value `F.b w X` on any finite world carrier. -/
theorem b_inter_core_nbhdGe_one [Finite W] (F : BeliefNbhdFrame W) (w : W) (X : Set W) :
    F.b w (X ∩ (F.nbhdGe 1).core w) = F.b w X := by
  let C := (F.nbhdGe 1).core w
  apply le_antisymm (F.b_mono w Set.inter_subset_left)
  have h2 := (F.isBelief w).sup_add_inf_ge X C
  have hC : F.b w C = 1 := F.b_core_nbhdGe_one w
  have hub : F.b w (X ∪ C) ≤ 1 := F.b_le_one w (X ∪ C)
  change F.b w X ≤ F.b w (X ∩ C)
  linarith

/-- On any nonempty world carrier `W`, `F.nbhdGe α` is not complement-closed for any threshold
`α ∈ (0, 1]`, because `Set.univ` belongs to `(F.nbhdGe α).toLocal w` while `Set.univᶜ = ∅` does
not. -/
theorem not_isComplClosed_nbhdGe_of_pos [Nonempty W] (F : BeliefNbhdFrame W) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) : ¬ (F.nbhdGe α).IsComplClosed := by
  intro hc
  obtain ⟨w⟩ := ‹Nonempty W›
  have huniv : w ∈ (F.nbhdGe α).box Set.univ :=
    mem_nbhdGe_box_iff.mpr (by rwa [F.b_univ])
  have hempty : w ∈ (F.nbhdGe α).box Set.univᶜ :=
    NeighborhoodFrame.isComplClosed_iff.mp hc Set.univ huniv
  rw [Set.compl_univ, mem_nbhdGe_box_iff, F.b_empty] at hempty
  linarith

/-- On any nonempty world carrier `W`, `F.nbhdGe 1` is not complement-closed. -/
theorem not_isComplClosed_nbhdGe_one [Nonempty W] (F : BeliefNbhdFrame W) :
    ¬ (F.nbhdGe 1).IsComplClosed :=
  F.not_isComplClosed_nbhdGe_of_pos zero_lt_one le_rfl

/-- On any nonempty world carrier `W`, `F.nbhdGt α` is not complement-closed for any threshold
`α ∈ [0, 1)`, because `Set.univ` belongs to `(F.nbhdGt α).toLocal w` while `Set.univᶜ = ∅` does
not. -/
theorem not_isComplClosed_nbhdGt [Nonempty W] (F : BeliefNbhdFrame W) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) : ¬ (F.nbhdGt α).IsComplClosed := by
  intro hc
  obtain ⟨w⟩ := ‹Nonempty W›
  have huniv : w ∈ (F.nbhdGt α).box Set.univ :=
    mem_nbhdGt_box_iff.mpr (by rwa [F.b_univ])
  have hempty : w ∈ (F.nbhdGt α).box Set.univᶜ :=
    NeighborhoodFrame.isComplClosed_iff.mp hc Set.univ huniv
  rw [Set.compl_univ, mem_nbhdGt_box_iff, F.b_empty] at hempty
  linarith

/-- For `α ∈ [0, 1]`, both `Set.univ` and `∅` belong to `(F.nbhdGe α).toLocal w` if and only if
`α = 0`. -/
theorem univ_and_empty_mem_nbhdGe_iff (F : BeliefNbhdFrame W) (w : W) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (Set.univ ∈ (F.nbhdGe α).toLocal w ∧ ∅ ∈ (F.nbhdGe α).toLocal w) ↔ α = 0 := by
  rw [mem_nbhdGe_toLocal_iff, mem_nbhdGe_toLocal_iff, F.b_univ, F.b_empty]
  exact ⟨fun ⟨_, h0⟩ ↦ le_antisymm h0 hα.1, fun h ↦ by subst h; exact ⟨zero_le_one, le_rfl⟩⟩

/-- For `0 ≤ α`, the empty set never belongs to `(F.nbhdGt α).toLocal w`. -/
theorem not_empty_mem_nbhdGt (F : BeliefNbhdFrame W) (w : W) {α : ℝ} (hα : 0 ≤ α) :
    ∅ ∉ (F.nbhdGt α).toLocal w := by
  rw [mem_nbhdGt_toLocal_iff, F.b_empty]
  linarith

end Basic

/-! ### Finite Mass Helpers and Sharp Threshold Characterizations -/

section SharpThresholds

variable {W : Type w}

private lemma indicator_singleton_nonneg {α : Type*} (x : α) {c : ℝ} (hc : 0 ≤ c) (y : α) :
    0 ≤ Set.indicator {x} (fun _ ↦ c) y := by
  by_cases hy : y = x
  · subst hy; simp [hc]
  · simp [hy]

private lemma sum_indicator_singleton {α : Type*} [Fintype α] (x : α) (c : ℝ) :
    (∑ y : α, Set.indicator {x} (fun _ ↦ c) y) = c := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; exact Set.indicator_of_notMem hy _
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma indicator_singleton_empty {W : Type*} {S : Set W} (hS : S.Nonempty) (c : ℝ) :
    Set.indicator {S} (fun _ ↦ c) ∅ = 0 :=
  Set.indicator_of_notMem (fun h ↦ hS.ne_empty (Set.mem_singleton_iff.mp h).symm) _

private lemma sum_subset_indicator_singleton {W : Type*} [Fintype (Set W)] (S X : Set W)
    (c : ℝ) :
    (∑ B : Set W, Set.indicator {B : Set W | B ⊆ X} (Set.indicator {S} (fun _ ↦ c)) B) =
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c) S := by
  rw [Finset.sum_eq_single S]
  · by_cases hSX : S ⊆ X <;> simp [hSX]
  · intro B _ hBS
    by_cases hBX : B ⊆ X
    · rw [Set.indicator_of_mem hBX, Set.indicator_of_notMem hBS]
    · exact Set.indicator_of_notMem hBX _
  · intro hS; exact False.elim (hS (Finset.mem_univ S))

private noncomputable def threeAtomMass (w₀ w₁ w₂ : W) (c₀ c₁ c₂ : ℝ) (A : Set W) : ℝ :=
  Set.indicator {{w₀}} (fun _ ↦ c₀) A +
  Set.indicator {{w₁}} (fun _ ↦ c₁) A +
  Set.indicator {{w₂}} (fun _ ↦ c₂) A

private lemma isBasicProbAssignment_threeAtomMass [Finite W] (w₀ w₁ w₂ : W) {c₀ c₁ c₂ : ℝ}
    (hc0 : 0 ≤ c₀) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hsum : c₀ + c₁ + c₂ = 1) :
    MeasureTheory.IsBasicProbAssignment (threeAtomMass w₀ w₁ w₂ c₀ c₁ c₂) := by
  classical
  cases nonempty_fintype (Set W)
  rw [MeasureTheory.isBasicProbAssignment_iff]
  refine ⟨?_, fun A ↦ ?_, ?_⟩
  · simp [threeAtomMass]
  · exact add_nonneg (add_nonneg (indicator_singleton_nonneg _ hc0 A)
      (indicator_singleton_nonneg _ hc1 A)) (indicator_singleton_nonneg _ hc2 A)
  · rw [tsum_fintype]
    simp only [threeAtomMass, Finset.sum_add_distrib, sum_indicator_singleton]
    exact hsum

private noncomputable def threeAtomFrame [Finite W] (w₀ w₁ w₂ : W) {c₀ c₁ c₂ : ℝ}
    (hc0 : 0 ≤ c₀) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hsum : c₀ + c₁ + c₂ = 1) :
    BeliefNbhdFrame W where
  b _ := MeasureTheory.beliefOfMass (threeAtomMass w₀ w₁ w₂ c₀ c₁ c₂)
  isBelief _ :=
    (isBasicProbAssignment_threeAtomMass w₀ w₁ w₂ hc0 hc1 hc2 hsum).isBeliefFunction_beliefOfMass

private lemma threeAtomFrame_b_eq [Finite W] (w₀ w₁ w₂ : W) {c₀ c₁ c₂ : ℝ}
    (hc0 : 0 ≤ c₀) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hsum : c₀ + c₁ + c₂ = 1) (w : W)
    (X : Set W) :
    (threeAtomFrame w₀ w₁ w₂ hc0 hc1 hc2 hsum).b w X =
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c₀) {w₀} +
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c₁) {w₁} +
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c₂) {w₂} := by
  classical
  cases nonempty_fintype (Set W)
  change MeasureTheory.beliefOfMass (threeAtomMass w₀ w₁ w₂ c₀ c₁ c₂) X = _
  rw [MeasureTheory.beliefOfMass_def, tsum_fintype]
  have hsplit : ∀ B : Set W,
      Set.indicator {B : Set W | B ⊆ X} (threeAtomMass w₀ w₁ w₂ c₀ c₁ c₂) B =
        Set.indicator {B : Set W | B ⊆ X} (Set.indicator {{w₀}} (fun _ ↦ c₀)) B +
        Set.indicator {B : Set W | B ⊆ X} (Set.indicator {{w₁}} (fun _ ↦ c₁)) B +
        Set.indicator {B : Set W | B ⊆ X} (Set.indicator {{w₂}} (fun _ ↦ c₂)) B := by
    intro B
    by_cases hBX : B ⊆ X <;> simp [threeAtomMass, hBX]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_subset_indicator_singleton]

private lemma exists_three_ne_of_three_le_card [Finite W] (hcard : 3 ≤ Nat.card W) :
    ∃ w₀ w₁ w₂ : W, w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ := by
  classical
  cases nonempty_fintype W
  rw [Nat.card_eq_fintype_card] at hcard
  let e := Fintype.equivFin W
  refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · intro h; have := e.symm.injective h; simp at this
  · intro h; have := e.symm.injective h; simp at this
  · intro h; have := e.symm.injective h; simp at this

private lemma exists_not_isRegular_nbhdGe_of_mem_Ioo [Finite W] (hcard : 3 ≤ Nat.card W) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : ∃ F : BeliefNbhdFrame W, ¬ (F.nbhdGe α).IsRegular := by
  obtain ⟨w₀, w₁, w₂, h01, h02, h12⟩ := exists_three_ne_of_three_le_card hcard
  by_cases hhalf : α ≤ 1 / 2
  · let F := threeAtomFrame w₀ w₁ w₂ (c₀ := 1 / 2) (c₁ := 1 / 2) (c₂ := 0)
      (by norm_num) (by norm_num) le_rfl (by norm_num)
    refine ⟨F, fun hreg ↦ ?_⟩
    have hw0 : w₀ ∈ (F.nbhdGe α).box {w₀} := by
      classical
      rw [mem_nbhdGe_box_iff, threeAtomFrame_b_eq]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff,
        Set.mem_singleton_iff, h01.symm, h02.symm, ↓reduceIte]
      linarith
    have hw1 : w₀ ∈ (F.nbhdGe α).box {w₁} := by
      classical
      rw [mem_nbhdGe_box_iff, threeAtomFrame_b_eq]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff,
        Set.mem_singleton_iff, h01, h12.symm, ↓reduceIte]
      linarith
    have hinter := NeighborhoodFrame.isRegular_iff.mp hreg {w₀} {w₁} ⟨hw0, hw1⟩
    have hdisj : ({w₀} : Set W) ∩ {w₁} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr h01)
    rw [hdisj, mem_nbhdGe_box_iff, F.b_empty] at hinter
    linarith
  · push Not at hhalf
    let F := threeAtomFrame w₀ w₁ w₂ (c₀ := 2 * α - 1) (c₁ := 1 - α) (c₂ := 1 - α)
      (by linarith) (by linarith) (by linarith) (by ring)
    refine ⟨F, fun hreg ↦ ?_⟩
    have hsub01 : ¬ ({w₂} : Set W) ⊆ {w₀, w₁} := by
      simp [Set.singleton_subset_iff, h02.symm, h12.symm]
    have hsub02 : ¬ ({w₁} : Set W) ⊆ {w₀, w₂} := by
      simp [Set.singleton_subset_iff, h01.symm, h12]
    have hw01 : w₀ ∈ (F.nbhdGe α).box {w₀, w₁} := by
      rw [mem_nbhdGe_box_iff, threeAtomFrame_b_eq]
      rw [Set.indicator_of_mem (by simp), Set.indicator_of_mem (by simp),
        Set.indicator_of_notMem hsub01]
      linarith
    have hw02 : w₀ ∈ (F.nbhdGe α).box {w₀, w₂} := by
      rw [mem_nbhdGe_box_iff, threeAtomFrame_b_eq]
      rw [Set.indicator_of_mem (by simp), Set.indicator_of_notMem hsub02,
        Set.indicator_of_mem (by simp)]
      linarith
    have hinter := NeighborhoodFrame.isRegular_iff.mp hreg {w₀, w₁} {w₀, w₂} ⟨hw01, hw02⟩
    have heq : ({w₀, w₁} : Set W) ∩ {w₀, w₂} = {w₀} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hx1 ↦ h2.elim id fun hx2 ↦
        False.elim (h12 (hx1 ▸ hx2)), fun hx ↦ ⟨Or.inl hx, Or.inl hx⟩⟩
    rw [heq, mem_nbhdGe_box_iff, threeAtomFrame_b_eq] at hinter
    simp only [Set.singleton_subset_iff, Set.mem_singleton_iff, h01.symm, h02.symm,
      Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true] at hinter
    linarith

/-- On any finite world carrier `W` with `3 ≤ Nat.card W` and any threshold `α ∈ [0, 1]`,
`F.nbhdGe α` is regular for all belief neighbourhood frames `F` on `W` if and only if
`α = 0 ∨ α = 1`. -/
theorem forall_isRegular_nbhdGe_iff [Finite W] (hcard : 3 ≤ Nat.card W) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ F : BeliefNbhdFrame W, (F.nbhdGe α).IsRegular) ↔ α = 0 ∨ α = 1 := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have h0 : 0 < α := lt_of_le_of_ne hα.1 hnot.1.symm
    have h1 : α < 1 := lt_of_le_of_ne hα.2 hnot.2
    obtain ⟨F, hF⟩ := exists_not_isRegular_nbhdGe_of_mem_Ioo hcard h0 h1
    exact hF (hall F)
  · rintro (rfl | rfl)
    · exact fun F ↦ F.isRegular_nbhdGe_zero
    · exact fun F ↦ F.isRegular_nbhdGe_one

/-- On any finite world carrier `W` with `3 ≤ Nat.card W` and any threshold `α ∈ [0, 1]`,
`F.nbhdGe α` is augmented for all belief neighbourhood frames `F` on `W` if and only if
`α = 0 ∨ α = 1`. -/
theorem forall_isAugmented_nbhdGe_iff [Finite W] (hcard : 3 ≤ Nat.card W) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ F : BeliefNbhdFrame W, (F.nbhdGe α).IsAugmented) ↔ α = 0 ∨ α = 1 := by
  refine ⟨fun hall ↦ (forall_isRegular_nbhdGe_iff hcard hα).mp fun F ↦ (hall F).isRegular, ?_⟩
  rintro (rfl | rfl)
  · exact fun F ↦ F.isAugmented_nbhdGe_zero
  · exact fun F ↦ F.isAugmented_nbhdGe_one

/-- On any finite world carrier `W` with `3 ≤ Nat.card W` and any threshold `α ∈ [0, 1)`, there
exists a belief neighbourhood frame `F` on `W` for which `F.nbhdGt α` is not augmented (and not
regular). -/
theorem exists_not_isAugmented_nbhdGt [Finite W] (hcard : 3 ≤ Nat.card W) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃ F : BeliefNbhdFrame W, ¬ (F.nbhdGt α).IsAugmented := by
  obtain ⟨w₀, w₁, w₂, h01, h02, h12⟩ := exists_three_ne_of_three_le_card hcard
  let F := threeAtomFrame w₀ w₁ w₂ (c₀ := α) (c₁ := (1 - α) / 2) (c₂ := (1 - α) / 2)
    hα.1 (by linarith [hα.2]) (by linarith [hα.2]) (by ring)
  refine ⟨F, fun haug ↦ ?_⟩
  have hsub01 : ¬ ({w₂} : Set W) ⊆ {w₀, w₁} := by
    simp [Set.singleton_subset_iff, h02.symm, h12.symm]
  have hsub02 : ¬ ({w₁} : Set W) ⊆ {w₀, w₂} := by
    simp [Set.singleton_subset_iff, h01.symm, h12]
  have hw01 : w₀ ∈ (F.nbhdGt α).box {w₀, w₁} := by
    rw [mem_nbhdGt_box_iff, threeAtomFrame_b_eq]
    rw [Set.indicator_of_mem (by simp), Set.indicator_of_mem (by simp),
      Set.indicator_of_notMem hsub01]
    linarith [hα.2]
  have hw02 : w₀ ∈ (F.nbhdGt α).box {w₀, w₂} := by
    rw [mem_nbhdGt_box_iff, threeAtomFrame_b_eq]
    rw [Set.indicator_of_mem (by simp), Set.indicator_of_notMem hsub02,
      Set.indicator_of_mem (by simp)]
    linarith [hα.2]
  have hinter := NeighborhoodFrame.isRegular_iff.mp haug.isRegular {w₀, w₁} {w₀, w₂} ⟨hw01, hw02⟩
  have heq : ({w₀, w₁} : Set W) ∩ {w₀, w₂} = {w₀} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hx1 ↦ h2.elim id fun hx2 ↦
      False.elim (h12 (hx1 ▸ hx2)), fun hx ↦ ⟨Or.inl hx, Or.inl hx⟩⟩
  rw [heq, mem_nbhdGt_box_iff, threeAtomFrame_b_eq] at hinter
  simp only [Set.singleton_subset_iff, Set.mem_singleton_iff, h01.symm, h02.symm,
    Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true] at hinter
  linarith

end SharpThresholds

/-! ### Worked Four-World Belief Neighbourhood Frame -/

/-- Basic probability assignment on `Fin 4` assigning `1/10` to `{0}`, `1/10` to `{1}`, `1/5` to
`{2}`, `3/10` to `{3}`, `1/10` to `{1, 2}`, `1/10` to `{1, 3}`, `1/10` to `{2, 3}`, and `0` to all
other subsets. -/
noncomputable def example2Mass (A : Set (Fin 4)) : ℝ :=
  Set.indicator {{0}} (fun _ ↦ 1 / 10) A +
  Set.indicator {{1}} (fun _ ↦ 1 / 10) A +
  Set.indicator {{2}} (fun _ ↦ 1 / 5) A +
  Set.indicator {{3}} (fun _ ↦ 3 / 10) A +
  Set.indicator {{1, 2}} (fun _ ↦ 1 / 10) A +
  Set.indicator {{1, 3}} (fun _ ↦ 1 / 10) A +
  Set.indicator {{2, 3}} (fun _ ↦ 1 / 10) A

/-- Definitional expansion of `BeliefNbhdFrame.example2Mass`. -/
lemma example2Mass_def (A : Set (Fin 4)) :
    example2Mass A =
      Set.indicator {{0}} (fun _ ↦ 1 / 10) A +
      Set.indicator {{1}} (fun _ ↦ 1 / 10) A +
      Set.indicator {{2}} (fun _ ↦ 1 / 5) A +
      Set.indicator {{3}} (fun _ ↦ 3 / 10) A +
      Set.indicator {{1, 2}} (fun _ ↦ 1 / 10) A +
      Set.indicator {{1, 3}} (fun _ ↦ 1 / 10) A +
      Set.indicator {{2, 3}} (fun _ ↦ 1 / 10) A := rfl

/-- `BeliefNbhdFrame.example2Mass` is a Shafer basic probability assignment on `Fin 4`. -/
theorem isBasicProbAssignment_example2Mass :
    MeasureTheory.IsBasicProbAssignment example2Mass := by
  classical
  cases nonempty_fintype (Set (Fin 4))
  rw [MeasureTheory.isBasicProbAssignment_iff]
  refine ⟨?_, fun A ↦ ?_, ?_⟩
  · rw [example2Mass_def]
    repeat rw [indicator_singleton_empty (by simp)]
    norm_num
  · rw [example2Mass_def]
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)
      ?_) ?_) ?_ <;> exact indicator_singleton_nonneg _ (by norm_num) A
  · rw [tsum_fintype]
    simp only [example2Mass_def, Finset.sum_add_distrib, sum_indicator_singleton]
    norm_num

/-- Four-world belief neighbourhood frame on `Fin 4` whose belief valuation at every world is
`MeasureTheory.beliefOfMass example2Mass`. -/
noncomputable def example2Frame : BeliefNbhdFrame (Fin 4) :=
  ⟨fun _ ↦ MeasureTheory.beliefOfMass example2Mass,
    fun _ ↦ isBasicProbAssignment_example2Mass.isBeliefFunction_beliefOfMass⟩

/-- Definitional expansion of `BeliefNbhdFrame.example2Frame`. -/
lemma example2Frame_def :
    example2Frame =
      ⟨fun _ ↦ MeasureTheory.beliefOfMass example2Mass,
        fun _ ↦ isBasicProbAssignment_example2Mass.isBeliefFunction_beliefOfMass⟩ := rfl

/-- Closed-form seven-focal-set decomposition of `example2Frame.b w X`. -/
theorem example2Frame_b_eq (w : Fin 4) (X : Set (Fin 4)) :
    example2Frame.b w X =
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 1 / 10) {0} +
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 1 / 10) {1} +
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 1 / 5) {2} +
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 3 / 10) {3} +
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 1 / 10) {1, 2} +
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 1 / 10) {1, 3} +
      Set.indicator {T : Set (Fin 4) | T ⊆ X} (fun _ ↦ 1 / 10) {2, 3} := by
  classical
  cases nonempty_fintype (Set (Fin 4))
  change MeasureTheory.beliefOfMass example2Mass X = _
  rw [MeasureTheory.beliefOfMass_def, tsum_fintype]
  have hsplit : ∀ B : Set (Fin 4),
      Set.indicator {B : Set (Fin 4) | B ⊆ X} example2Mass B =
        Set.indicator {B | B ⊆ X} (Set.indicator {{0}} (fun _ ↦ 1 / 10)) B +
        Set.indicator {B | B ⊆ X} (Set.indicator {{1}} (fun _ ↦ 1 / 10)) B +
        Set.indicator {B | B ⊆ X} (Set.indicator {{2}} (fun _ ↦ 1 / 5)) B +
        Set.indicator {B | B ⊆ X} (Set.indicator {{3}} (fun _ ↦ 3 / 10)) B +
        Set.indicator {B | B ⊆ X} (Set.indicator {{1, 2}} (fun _ ↦ 1 / 10)) B +
        Set.indicator {B | B ⊆ X} (Set.indicator {{1, 3}} (fun _ ↦ 1 / 10)) B +
        Set.indicator {B | B ⊆ X} (Set.indicator {{2, 3}} (fun _ ↦ 1 / 10)) B := by
    intro B
    by_cases hBX : B ⊆ X <;> simp [example2Mass_def, hBX]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_subset_indicator_singleton]

private lemma pair_subset_iff {α : Type*} {a b : α} {X : Set α} :
    ({a, b} : Set α) ⊆ X ↔ a ∈ X ∧ b ∈ X := by
  rw [Set.insert_subset_iff, Set.singleton_subset_iff]

/-- Belief evaluation `example2Frame.b 0 {0, 1} = 1 / 5`. -/
@[simp]
theorem example2Frame_b_zero_one : example2Frame.b 0 {0, 1} = 1 / 5 := by
  classical
  rw [example2Frame_b_eq]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff, pair_subset_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num

/-- Belief evaluation `example2Frame.b 0 {2, 3} = 3 / 5`. -/
@[simp]
theorem example2Frame_b_two_three : example2Frame.b 0 {2, 3} = 3 / 5 := by
  classical
  rw [example2Frame_b_eq]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff, pair_subset_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num

/-- Strict superadditivity of `example2Frame`: the disjoint propositions `{0, 1}` and `{2, 3}`
partition `Fin 4` yet satisfy `b 0 {0, 1} + b 0 {2, 3} < b 0 Set.univ`. -/
theorem example2Frame_strict_superadditive :
    example2Frame.b 0 {0, 1} + example2Frame.b 0 {2, 3} < example2Frame.b 0 Set.univ := by
  rw [example2Frame_b_zero_one, example2Frame_b_two_three, example2Frame.b_univ]
  norm_num

/-- Belief evaluation `example2Frame.b 0 ({1}ᶜ) = 7 / 10`. -/
@[simp]
theorem example2Frame_b_compl_one : example2Frame.b 0 ({1}ᶜ) = 7 / 10 := by
  classical
  rw [example2Frame_b_eq]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff, pair_subset_iff,
    Set.mem_compl_iff, Set.mem_singleton_iff]
  norm_num

/-- Belief evaluation `example2Frame.b 0 ({3}ᶜ) = 1 / 2`. -/
@[simp]
theorem example2Frame_b_compl_three : example2Frame.b 0 ({3}ᶜ) = 1 / 2 := by
  classical
  rw [example2Frame_b_eq]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.singleton_subset_iff, pair_subset_iff,
    Set.mem_compl_iff, Set.mem_singleton_iff]
  norm_num

end BeliefNbhdFrame

end Papers.arxiv_2404_15461
