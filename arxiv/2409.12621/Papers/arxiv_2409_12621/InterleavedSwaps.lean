module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Belk, Collin Bleak, Martyn Quick,
   Rachel Skipper, "The Maximality of $T$ in Thompson's group $V$", arXiv:2409.12621,
   https://arxiv.org/abs/2409.12621, DOI: https://doi.org/10.1007/s00013-025-02136-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Thompson.Swaps
public import Papers.arxiv_2409_12621.ShapingLemma

/-!
# Interleaved Permutations, Interleaved Swaps, and Small-Support Swap Generation over $T$

This module formalizes the $(T, T)$-double-coset separation on elementary cone swaps in Section 1,
the support comparison in Section 2, and the theory of interleaved permutations, interleaved swaps,
and small-support swap generation over $T$ in Section 3 (lines 115–156) of
J. Belk, C. Bleak, M. Quick, and R. Skipper, *The maximality of $T$ in Thompson's group $V$*
(`arXiv:2409.12621`, *Archiv der Mathematik*, 2025, `TMaxInV.tex`):

1. **$(T, T)$-double-coset separation on `coneSwap` (Section 1, lines 70–71)**: $1$, $(00\;01)$,
   and $(00\;10)$ have cyclic break counts $0$, $3$, and $4$, separating their $(T, T)$-double
   cosets in $V$.
2. **Moved-point set versus clopen support on $V$ (Section 2, lines 106–110)**: for finite-order
   elements of $V$ (including all swaps and $3$-cycles), $\{p \in \mathfrak{C} \mid g(p) \neq p\}$
   is clopen, whereas on `dyadicShiftF` in $F$ it is open and dense rather than clopen.
3. **Interleaved permutations and child-swap splitting (Section 3, lines 115–124)**: circular
   non-adjacency of moved leaves
   (`IsInterleavedRepOn`, `IsInterleavedPerm`, `IsInterleavedSwap`), automatic small support,
   bridge to `IsCircularInterleavedAddrSeq`, and $(\alpha\;\beta) = (\alpha 0\;\beta 0)
   (\alpha 1\;\beta 1)$ (`coneSwap_eq_mul_interleaved_smallSupport`).
4. **Transitivity of $T$-conjugation on interleaved swaps (Corollary 3.3,
   lines 134–136)**: leaf-membership rigidity (`mem_leaves_of_isInterleavedRepOn_coneSwap`) and
   $T$-conjugacy of every interleaved swap to $(00\;10)$
   (`exists_thompsonT_conj_coneSwap_eq_00_10`, `exists_thompsonT_conj_of_isInterleavedSwap`).
5. **Generation of $V$ by $T$ and any swap of small support (Lemma 3.4, Remark 3.5,
   lines 138–156)**: $\langle (\alpha\;\beta), T \rangle = V$ for every small-support swap
   (`closure_coneSwap_thompsonT_eq_top`), contrasted with $(0\;1) \in T$
   (`closure_coneSwap_false_true_thompsonT_ne_top`).

## Main declarations

- `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_coneSwap_00_01`,
  `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_coneSwap_00_10`,
  `Papers.arxiv_2409_12621.doset_thompsonT_coneSwap_00_01_ne_coneSwap_00_10`.
- `Papers.arxiv_2409_12621.dense_movedSet_dyadicShiftF`,
  `Papers.arxiv_2409_12621.not_forall_isClopen_movedSet`,
  `Papers.arxiv_2409_12621.isClopen_movedSet_coneSwap`,
  `Papers.arxiv_2409_12621.isClopen_movedSet_coneThreeCycle`.
- `Papers.arxiv_2409_12621.IsInterleavedRepOn`,
  `Papers.arxiv_2409_12621.IsInterleavedPerm`,
  `Papers.arxiv_2409_12621.IsInterleavedPerm.isOfFinOrder`,
  `Papers.arxiv_2409_12621.IsInterleavedPerm.hasSmallSupport`,
  `Papers.arxiv_2409_12621.IsInterleavedSwap`,
  `Papers.arxiv_2409_12621.isCircularInterleavedAddrSeq_of_isInterleavedRepOn`.
- `Papers.arxiv_2409_12621.hasSmallSupport_coneSwap_append_false`,
  `Papers.arxiv_2409_12621.hasSmallSupport_coneSwap_append_true`,
  `Papers.arxiv_2409_12621.isInterleavedPerm_coneSwap_append_false`,
  `Papers.arxiv_2409_12621.isInterleavedPerm_coneSwap_append_true`,
  `Papers.arxiv_2409_12621.coneSwap_eq_mul_interleaved_smallSupport`.
- `Papers.arxiv_2409_12621.mem_leaves_of_isInterleavedRepOn_coneSwap`,
  `Papers.arxiv_2409_12621.exists_thompsonT_conj_coneSwap_eq_00_10`,
  `Papers.arxiv_2409_12621.exists_thompsonT_inv_mul_coneSwap_mul_eq_00_10`,
  `Papers.arxiv_2409_12621.exists_thompsonT_conj_of_isInterleavedSwap`,
  `Papers.arxiv_2409_12621.cyclicBreakCount_eq_four_of_isInterleavedSwap`,
  `Papers.arxiv_2409_12621.not_isInterleavedPerm_coneSwap_00_01`.
- `Papers.arxiv_2409_12621.closure_coneSwap_thompsonT_eq_top`,
  `Papers.arxiv_2409_12621.eq_top_of_thompsonT_le_of_coneSwap_mem`,
  `Papers.arxiv_2409_12621.not_hasSmallSupport_coneSwap_false_true`,
  `Papers.arxiv_2409_12621.closure_coneSwap_false_true_thompsonT_eq`,
  `Papers.arxiv_2409_12621.closure_coneSwap_false_true_thompsonT_ne_top`.

## Source correspondence

- Source file: `TMaxInV.tex` (`arXiv:2409.12621`)
  - Section 1, lines 70–71 ($(T, T)$-double-coset separation of $1$, $(00\;01)$, and $(00\;10)$):
    `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_coneSwap_00_01`,
    `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_coneSwap_00_10`,
    `Papers.arxiv_2409_12621.doset_thompsonT_coneSwap_00_01_ne_coneSwap_00_10`,
    `Papers.arxiv_2409_12621.disjoint_doubleCoset_thompsonT_one_coneSwap_00_01`,
    `Papers.arxiv_2409_12621.disjoint_doubleCoset_thompsonT_one_coneSwap_00_10`,
    `Papers.arxiv_2409_12621.disjoint_doubleCoset_thompsonT_coneSwap_00_01_coneSwap_00_10`.
  - Section 2, lines 106–110 (moved-point support and small support):
    `Papers.arxiv_2409_12621.dense_movedSet_dyadicShiftF`,
    `Papers.arxiv_2409_12621.not_forall_isClopen_movedSet`,
    `Papers.arxiv_2409_12621.isClopen_movedSet_coneSwap`,
    `Papers.arxiv_2409_12621.isClopen_movedSet_coneThreeCycle`.
  - Section 3, line 115 (interleaved representations and permutations):
    `Papers.arxiv_2409_12621.IsInterleavedRepOn`,
    `Papers.arxiv_2409_12621.IsInterleavedPerm`,
    `Papers.arxiv_2409_12621.IsInterleavedPerm.hasSmallSupport`,
    `Papers.arxiv_2409_12621.IsInterleavedSwap`,
    `Papers.arxiv_2409_12621.isCircularInterleavedAddrSeq_of_isInterleavedRepOn`.
  - Section 3, lines 117–124:
    `Papers.arxiv_2409_12621.hasSmallSupport_coneSwap_append_false`,
    `Papers.arxiv_2409_12621.hasSmallSupport_coneSwap_append_true`,
    `Papers.arxiv_2409_12621.isInterleavedPerm_coneSwap_append_false`,
    `Papers.arxiv_2409_12621.isInterleavedPerm_coneSwap_append_true`,
    `Papers.arxiv_2409_12621.coneSwap_eq_mul_interleaved_smallSupport`,
    `Papers.arxiv_2409_12621.exists_mul_isInterleavedSwap_eq_coneSwap`.
  - Section 3, lines 134–136:
    `Papers.arxiv_2409_12621.mem_leaves_of_isInterleavedRepOn_coneSwap`,
    `Papers.arxiv_2409_12621.exists_thompsonT_conj_coneSwap_eq_00_10`,
    `Papers.arxiv_2409_12621.exists_thompsonT_inv_mul_coneSwap_mul_eq_00_10`,
    `Papers.arxiv_2409_12621.exists_thompsonT_conj_of_isInterleavedSwap`.
  - Section 3 (Lemma 3.4 and Remark 3.5), lines 138–156:
    `Papers.arxiv_2409_12621.closure_coneSwap_thompsonT_eq_top`,
    `Papers.arxiv_2409_12621.eq_top_of_thompsonT_le_of_coneSwap_mem`,
    `Papers.arxiv_2409_12621.not_hasSmallSupport_coneSwap_false_true`,
    `Papers.arxiv_2409_12621.closure_coneSwap_false_true_thompsonT_eq`,
    `Papers.arxiv_2409_12621.closure_coneSwap_false_true_thompsonT_ne_top`.

## Formalization Notes

In `TMaxInV.tex` (`arXiv:2409.12621`), Section 2 (lines 106–110)
defines the support of $g \in V$ as the moved-point set $\{p \in \mathfrak{C} \mid p g \neq p\}$
and remarks that this set is always clopen in $\mathfrak{C}$. For infinite-order elements of $V$
(such as `ThompsonGroupV.dyadicShiftF` in $F$), the moved-point set is open and dense rather than
closed (`Papers.arxiv_2409_12621.dense_movedSet_dyadicShiftF`,
`Papers.arxiv_2409_12621.not_isClosed_movedSet_dyadicShiftF`,
`Papers.arxiv_2409_12621.not_forall_isClopen_movedSet`),
whereas its closure (`ThompsonGroupV.clopenSupport`) is always clopen and agrees with
$\{p \in \mathfrak{C} \mid p g \neq p\}$ for every finite-order element of $V$
(`ThompsonGroupV.movedSet_eq_clopenSupport_of_isOfFinOrder`), including all swaps and $3$-cycles
(`Papers.arxiv_2409_12621.isClopen_movedSet_coneSwap`,
`Papers.arxiv_2409_12621.isClopen_movedSet_coneThreeCycle`).
-/

public section

namespace Papers.arxiv_2409_12621

open Set Function Topology ThompsonGroupV PiNat BinaryTree
open scoped BinaryTree Finset


/-! ### 1. Separation of `(T, T)`-double cosets on `coneSwap` -/

/-- The identity element `1` and the elementary cone swap `(00\;01)` lie in distinct
`(thompsonT, thompsonT)`-double cosets of `ThompsonGroupV`. -/
theorem doset_thompsonT_one_ne_coneSwap_00_01 :
    DoubleCoset.mk thompsonT thompsonT (1 : ThompsonGroupV) ≠ DoubleCoset.mk thompsonT thompsonT
      (coneSwap [false, false] [false, true] (PiNat.incomparable_append_false_true [false])) := by
  apply doset_thompsonT_ne_of_cyclicBreakCount_ne
  rw [cyclicBreakCount_one, cyclicBreakCount_coneSwap_00_01]; decide
/-- The identity element `1` and the elementary cone swap `(00\;10)` lie in distinct
`(thompsonT, thompsonT)`-double cosets of `ThompsonGroupV`. -/
theorem doset_thompsonT_one_ne_coneSwap_00_10 :
    DoubleCoset.mk thompsonT thompsonT (1 : ThompsonGroupV) ≠ DoubleCoset.mk thompsonT thompsonT
      (coneSwap [false, false] [true, false]
        (PiNat.incomparable_false_cons_true_cons [false] [false])) := by
  apply doset_thompsonT_ne_of_cyclicBreakCount_ne
  rw [cyclicBreakCount_one, cyclicBreakCount_coneSwap_00_10]; decide
/-- The elementary cone swaps `(00\;01)` and `(00\;10)` lie in distinct `(thompsonT, thompsonT)`
double cosets of `ThompsonGroupV`. -/
theorem doset_thompsonT_coneSwap_00_01_ne_coneSwap_00_10 :
    DoubleCoset.mk thompsonT thompsonT
        (coneSwap [false, false] [false, true] (PiNat.incomparable_append_false_true [false])) ≠
      DoubleCoset.mk thompsonT thompsonT (coneSwap [false, false] [true, false]
        (PiNat.incomparable_false_cons_true_cons [false] [false])) := by
  apply doset_thompsonT_ne_of_cyclicBreakCount_ne
  rw [cyclicBreakCount_coneSwap_00_01, cyclicBreakCount_coneSwap_00_10]; decide

/-- The double cosets `T 1 T` and `T (00\;01) T` are disjoint subsets of `ThompsonGroupV`. -/
theorem disjoint_doubleCoset_thompsonT_one_coneSwap_00_01 :
    Disjoint (DoubleCoset.doubleCoset 1 (thompsonT : Set ThompsonGroupV) thompsonT)
      (DoubleCoset.doubleCoset
        (coneSwap [false, false] [false, true] (PiNat.incomparable_append_false_true [false]))
        (thompsonT : Set ThompsonGroupV) thompsonT) := by
  apply disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne
  rw [cyclicBreakCount_one, cyclicBreakCount_coneSwap_00_01]; decide
/-- The double cosets `T 1 T` and `T (00\;10) T` are disjoint subsets of `ThompsonGroupV`. -/
theorem disjoint_doubleCoset_thompsonT_one_coneSwap_00_10 :
    Disjoint (DoubleCoset.doubleCoset 1 (thompsonT : Set ThompsonGroupV) thompsonT)
      (DoubleCoset.doubleCoset (coneSwap [false, false] [true, false]
        (PiNat.incomparable_false_cons_true_cons [false] [false]))
        (thompsonT : Set ThompsonGroupV) thompsonT) := by
  apply disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne
  rw [cyclicBreakCount_one, cyclicBreakCount_coneSwap_00_10]; decide
/-- The double cosets `T (00\;01) T` and `T (00\;10) T` are disjoint subsets of
`ThompsonGroupV`. -/
theorem disjoint_doubleCoset_thompsonT_coneSwap_00_01_coneSwap_00_10 :
    Disjoint (DoubleCoset.doubleCoset
        (coneSwap [false, false] [false, true] (PiNat.incomparable_append_false_true [false]))
        (thompsonT : Set ThompsonGroupV) thompsonT)
      (DoubleCoset.doubleCoset (coneSwap [false, false] [true, false]
        (PiNat.incomparable_false_cons_true_cons [false] [false]))
        (thompsonT : Set ThompsonGroupV) thompsonT) := by
  apply disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne
  rw [cyclicBreakCount_coneSwap_00_01, cyclicBreakCount_coneSwap_00_10]; decide

/-! ### 2. Moved-point set versus clopen topological support -/

/-- The moved-point set `movedSet dyadicShiftF` is dense in Cantor space `ℕ → Bool`. -/
theorem dense_movedSet_dyadicShiftF : Dense (movedSet dyadicShiftF) := by
  rw [dense_iff_closure_eq, ← clopenSupport_def, clopenSupport_dyadicShiftF]
/-- Not every element of `ThompsonGroupV` has a clopen moved-point set in `ℕ → Bool`. -/
theorem not_forall_isClopen_movedSet : ¬ ∀ g : ThompsonGroupV, IsClopen (movedSet g) :=
  fun h ↦ not_isClopen_movedSet_dyadicShiftF (h dyadicShiftF)
/-- For every elementary cone swap `coneSwap α β hαβ`, its moved-point set is clopen in
`ℕ → Bool`. -/
theorem isClopen_movedSet_coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    IsClopen (movedSet (coneSwap α β hαβ)) :=
  isClopen_movedSet_of_isOfFinOrder (isOfFinOrder_coneSwap α β hαβ)
/-- For every elementary cone $3$-cycle `coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃`, its moved-point set
is clopen in `ℕ → Bool`. -/
theorem isClopen_movedSet_coneThreeCycle (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    IsClopen (movedSet (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)) :=
  isClopen_movedSet_of_isOfFinOrder (isOfFinOrder_coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)

/-! ### 3. Interleaved representations, interleaved permutations, and interleaved swaps -/

/-- A leaf permutation `σ : Equiv.Perm (Fin D.numLeaves)` is an **interleaved representation** on
`D : BinaryTree Unit` if for every leaf index `i` moved by `σ` (`σ i ≠ i`), both its left circular
neighbour `(i + D.numLeaves - 1) mod D.numLeaves` and its right circular neighbour
`(i + 1) mod D.numLeaves` are fixed by `σ`. -/
def IsInterleavedRepOn (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) : Prop :=
  ∀ i : Fin D.numLeaves, σ i ≠ i →
    σ ⟨(i.1 + D.numLeaves - 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ =
      ⟨(i.1 + D.numLeaves - 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ ∧
    σ ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ =
      ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩
theorem isInterleavedRepOn_def (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    IsInterleavedRepOn D σ = ∀ i : Fin D.numLeaves, σ i ≠ i →
      σ ⟨(i.1 + D.numLeaves - 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ =
        ⟨(i.1 + D.numLeaves - 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ ∧
      σ ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ =
        ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ := by rfl
@[grind =] theorem isInterleavedRepOn_iff {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} :
    IsInterleavedRepOn D σ ↔ ∀ i : Fin D.numLeaves, σ i ≠ i →
      σ ⟨(i.1 + D.numLeaves - 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ =
        ⟨(i.1 + D.numLeaves - 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ ∧
      σ ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ =
        ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ := Iff.rfl

/-- Decidability of `ThompsonGroupV.IsInterleavedRepOn`. -/
scoped instance instDecidableIsInterleavedRepOn (D : BinaryTree Unit)
    (σ : Equiv.Perm (Fin D.numLeaves)) : Decidable (IsInterleavedRepOn D σ) :=
  decidable_of_iff _ isInterleavedRepOn_iff.symm

@[simp] theorem isInterleavedRepOn_refl (D : BinaryTree Unit) :
    IsInterleavedRepOn D (Equiv.refl (Fin D.numLeaves)) := fun _ h ↦ False.elim (h rfl)

private lemma perm_inv_eq_self_iff {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ⁻¹ x = x ↔ σ x = x :=
  ⟨fun h ↦ by calc σ x = (σ * σ⁻¹) x := by rw [Equiv.Perm.mul_apply, h]
    _ = x := by simp,
   fun h ↦ by calc σ⁻¹ x = (σ⁻¹ * σ) x := by rw [Equiv.Perm.mul_apply, h]
    _ = x := by simp⟩

/-- Inverting a leaf permutation preserves `IsInterleavedRepOn`. -/
theorem IsInterleavedRepOn.inv {D : BinaryTree Unit} {σ : Equiv.Perm (Fin D.numLeaves)}
    (h : IsInterleavedRepOn D σ) : IsInterleavedRepOn D σ⁻¹ := fun i hi ↦ by
  obtain ⟨hl, hr⟩ := h i (fun hσ ↦ hi ((perm_inv_eq_self_iff σ i).mpr hσ))
  exact ⟨(perm_inv_eq_self_iff σ _).mpr hl, (perm_inv_eq_self_iff σ _).mpr hr⟩
@[simp] theorem isInterleavedRepOn_inv_iff {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} :
    IsInterleavedRepOn D σ⁻¹ ↔ IsInterleavedRepOn D σ :=
  ⟨fun h ↦ inv_inv σ ▸ h.inv, IsInterleavedRepOn.inv⟩

private lemma succ_pred_mod_fin {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (⟨(((i.1 + n - 1) % n) + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
  Fin.ext (by dsimp only; rw [Nat.mod_add_mod, show i.1 + n - 1 + 1 = i.1 + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2])

/-- One-sided circular-successor characterization of `IsInterleavedRepOn`: fixing the right
circular neighbour of every moved leaf automatically fixes the left circular neighbour as well. -/
theorem isInterleavedRepOn_iff_succ_fixed {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} :
    IsInterleavedRepOn D σ ↔ ∀ i : Fin D.numLeaves, σ i ≠ i →
      σ ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ =
        ⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ := by
  refine ⟨fun h i hi ↦ (h i hi).2, fun h i hi ↦ ⟨?_, h i hi⟩⟩
  by_contra hl
  have hsucc := h ⟨(i.1 + D.numLeaves - 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ hl
  rw [succ_pred_mod_fin D.numLeaves_pos i] at hsucc; exact hi hsucc

/-- An element `g : ThompsonGroupV` is an **interleaved permutation** if it admits a symmetric
tree-permutation representation `g = treePerm D σ` satisfying `IsInterleavedRepOn D σ`. -/
def IsInterleavedPerm (g : ThompsonGroupV) : Prop :=
  ∃ (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)),
    IsInterleavedRepOn D σ ∧ treePerm D σ = g
theorem isInterleavedPerm_def (g : ThompsonGroupV) : IsInterleavedPerm g =
    ∃ (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)),
      IsInterleavedRepOn D σ ∧ treePerm D σ = g := by rfl
@[grind =] theorem isInterleavedPerm_iff {g : ThompsonGroupV} : IsInterleavedPerm g ↔
    ∃ (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)),
      IsInterleavedRepOn D σ ∧ treePerm D σ = g := Iff.rfl
@[simp] theorem isInterleavedPerm_one : IsInterleavedPerm 1 :=
  ⟨.nil, Equiv.refl _, isInterleavedRepOn_refl .nil, map_one (treePerm .nil)⟩

/-- The inverse of an interleaved permutation in `ThompsonGroupV` is an interleaved permutation. -/
theorem IsInterleavedPerm.inv {g : ThompsonGroupV} (h : IsInterleavedPerm g) :
    IsInterleavedPerm g⁻¹ := by
  obtain ⟨D, σ, hD, rfl⟩ := h; exact ⟨D, σ⁻¹, hD.inv, map_inv (treePerm D) σ⟩
@[simp] theorem isInterleavedPerm_inv_iff {g : ThompsonGroupV} :
    IsInterleavedPerm g⁻¹ ↔ IsInterleavedPerm g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsInterleavedPerm.inv⟩

/-- Every interleaved permutation in `ThompsonGroupV` has finite order. -/
theorem IsInterleavedPerm.isOfFinOrder {g : ThompsonGroupV} (h : IsInterleavedPerm g) :
    IsOfFinOrder g := by obtain ⟨D, σ, _, rfl⟩ := h; exact isOfFinOrder_treePerm D σ

/-- Every interleaved permutation in `ThompsonGroupV` has small support (`movedSet g ≠ Set.univ`).
-/
theorem IsInterleavedPerm.hasSmallSupport {g : ThompsonGroupV} (h : IsInterleavedPerm g) :
    HasSmallSupport g := by
  obtain ⟨D, σ, hD, rfl⟩ := h; rw [hasSmallSupport_treePerm_iff]
  by_cases hex : ∃ i : Fin D.numLeaves, σ i ≠ i
  · obtain ⟨i, hi⟩ := hex
    exact ⟨⟨(i.1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩, (hD i hi).2⟩
  · push Not at hex; exact ⟨⟨0, D.numLeaves_pos⟩, hex _⟩

/-- Every interleaved permutation in `ThompsonGroupV` has small clopen support. -/
theorem IsInterleavedPerm.hasSmallClopenSupport {g : ThompsonGroupV} (h : IsInterleavedPerm g) :
    HasSmallClopenSupport g :=
  (hasSmallSupport_iff_hasSmallClopenSupport_of_isOfFinOrder h.isOfFinOrder).mp h.hasSmallSupport

/-- An element `g : ThompsonGroupV` is an **interleaved swap** if it is both an elementary cone swap
(`IsConeSwap g`) and an interleaved permutation (`IsInterleavedPerm g`). -/
def IsInterleavedSwap (g : ThompsonGroupV) : Prop := IsConeSwap g ∧ IsInterleavedPerm g
theorem isInterleavedSwap_def (g : ThompsonGroupV) :
    IsInterleavedSwap g = (IsConeSwap g ∧ IsInterleavedPerm g) := by rfl
@[simp, grind =] theorem isInterleavedSwap_iff {g : ThompsonGroupV} :
    IsInterleavedSwap g ↔ IsConeSwap g ∧ IsInterleavedPerm g := Iff.rfl
/-- Projection from `IsInterleavedSwap` to `IsConeSwap`. -/
theorem IsInterleavedSwap.isConeSwap {g : ThompsonGroupV} (h : IsInterleavedSwap g) :
    IsConeSwap g := h.1
/-- Projection from `IsInterleavedSwap` to `IsInterleavedPerm`. -/
theorem IsInterleavedSwap.isInterleavedPerm {g : ThompsonGroupV} (h : IsInterleavedSwap g) :
    IsInterleavedPerm g := h.2
/-- Every interleaved swap has small support. -/
theorem IsInterleavedSwap.hasSmallSupport {g : ThompsonGroupV} (h : IsInterleavedSwap g) :
    HasSmallSupport g := h.2.hasSmallSupport

/-- Any finite sequence `α : Fin k → List Bool` of leaf addresses moved by an interleaved
representation `(D, σ)` is circularly interleaved on `D`. -/
theorem isCircularInterleavedAddrSeq_of_isInterleavedRepOn {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} (hD : IsInterleavedRepOn D σ) {k : ℕ}
    {α : Fin k → List Bool}
    (hmov : ∀ r : Fin k, ∃ i : Fin D.numLeaves, σ i ≠ i ∧ D.leafAddr i = α r) :
    IsCircularInterleavedAddrSeq D α := by
  rw [isCircularInterleavedAddrSeq_iff]
  refine ⟨fun r ↦ let ⟨i, _, hi⟩ := hmov r; hi ▸ D.leafAddr_mem_leaves i, fun r p hp ↦ ?_⟩
  obtain ⟨i, hσi, hi⟩ := hmov r
  obtain rfl : p = i := D.leafAddr_injective (hp.trans hi.symm)
  obtain ⟨hl, hr⟩ := hD p hσi
  refine ⟨fun s heq ↦ ?_, fun s heq ↦ ?_⟩
  · obtain ⟨q, hσq, hq⟩ := hmov s
    exact hσq (D.leafAddr_injective (heq.trans hq.symm) ▸ hr)
  · obtain ⟨q, hσq, hq⟩ := hmov s
    exact hσq (D.leafAddr_injective (heq.trans hq.symm) ▸ hl)

/-! ### 4. Child-swap factorization into interleaved swaps of small support -/

private lemma not_toLex_between_append_false_true (u : List Bool) (z : ℕ → Bool)
    (h₀ : toLex (PiNat.prependWord (u ++ [false]) (fun _ ↦ true)) < toLex z)
    (h₁ : toLex z < toLex (PiNat.prependWord (u ++ [true]) (fun _ ↦ false))) : False := by
  let x₀ : ℕ → Bool := PiNat.prependWord (u ++ [false]) (fun _ ↦ true)
  let x₁ : ℕ → Bool := PiNat.prependWord (u ++ [true]) (fun _ ↦ false)
  change Pi.Lex (· < ·) (· < ·) x₀ z at h₀
  change Pi.Lex (· < ·) (· < ·) z x₁ at h₁
  have hx_eq : ∀ j < u.length, x₀ j = x₁ j := fun j hj ↦ by
    dsimp only [x₀, x₁]
    rw [PiNat.prependWord_apply_of_lt (by simp; omega),
      PiNat.prependWord_apply_of_lt (by simp; omega),
      List.getElem_append_left hj, List.getElem_append_left hj]
  have hx₀_ge : ∀ j, u.length + 1 ≤ j → x₀ j = true := fun j hj ↦
    PiNat.prependWord_apply_of_le (by simp; omega)
  have hx₁_ge : ∀ j, u.length + 1 ≤ j → x₁ j = false := fun j hj ↦
    PiNat.prependWord_apply_of_le (by simp; omega)
  obtain ⟨k₁, heq₁, hlt₁⟩ := h₀
  obtain ⟨k₂, heq₂, hlt₂⟩ := h₁
  have hk₁_le : k₁ ≤ u.length := by
    by_contra hgt
    have ht : x₀ k₁ = true := hx₀_ge k₁ (by omega)
    rw [ht] at hlt₁; revert hlt₁; cases z k₁ <;> decide
  have hk₂_le : k₂ ≤ u.length := by
    by_contra hgt
    have hf : x₁ k₂ = false := hx₁_ge k₂ (by omega)
    rw [hf] at hlt₂; revert hlt₂; cases z k₂ <;> decide
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hz : z k₁ = x₀ k₁ := (heq₂ k₁ hlt).trans (hx_eq k₁ (by omega)).symm
    rw [hz] at hlt₁; exact lt_irrefl _ hlt₁
  · rcases eq_or_lt_of_le hk₁_le with rfl | hk_lt
    · have h₀u : x₀ u.length = false := by
        dsimp only [x₀]; rw [PiNat.prependWord_apply_of_lt (by simp)]; simp
      have h₁u : x₁ u.length = true := by
        dsimp only [x₁]; rw [PiNat.prependWord_apply_of_lt (by simp)]; simp
      rw [h₀u] at hlt₁; rw [h₁u] at hlt₂
      revert hlt₁ hlt₂; cases z u.length <;> decide
    · rw [hx_eq k₁ hk_lt] at hlt₁; exact lt_asymm hlt₁ hlt₂
  · have hz : x₁ k₂ = z k₂ := (hx_eq k₂ (by omega)).symm.trans (heq₁ k₂ hgt)
    rw [hz] at hlt₂; exact lt_irrefl _ hlt₂

private lemma succ_eq_of_append_false_true_prefix {D : BinaryTree Unit}
    {p q : Fin D.numLeaves} {u : List Bool}
    (hp : u ++ [false] <+: D.leafAddr p) (hq : u ++ [true] <+: D.leafAddr q)
    (hp0 : PiNat.prependWord (u ++ [false]) (fun _ ↦ true) ∈ PiNat.wordCylinder (D.leafAddr p))
    (hq0 : PiNat.prependWord (u ++ [true]) (fun _ ↦ false) ∈ PiNat.wordCylinder (D.leafAddr q)) :
    q.1 = p.1 + 1 := by
  obtain ⟨s₀, hs₀⟩ := hp; obtain ⟨s₁, hs₁⟩ := hq
  have hpq : p < q := D.addrLt_leafAddr_iff.mp
    (PiNat.addrLt_iff.mpr ⟨u, s₀, s₁, by simp [← hs₀], by simp [← hs₁]⟩)
  rcases eq_or_lt_of_le (show p.1 + 1 ≤ q.1 from hpq) with heq | hlt
  · exact heq.symm
  · let r : Fin D.numLeaves := ⟨p.1 + 1, lt_trans hlt q.2⟩
    let z : ℕ → Bool := PiNat.prependWord (D.leafAddr r) (fun _ ↦ false)
    have hzr : z ∈ PiNat.wordCylinder (D.leafAddr r) := PiNat.prependWord_mem_wordCylinder _ _
    exact False.elim (not_toLex_between_append_false_true u z
      (PiNat.addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (D.addrLt_leafAddr_iff.mpr (Nat.lt_succ_self p.1)) _ hp0 _ hzr)
      (PiNat.addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (D.addrLt_leafAddr_iff.mpr hlt) _ hzr _ hq0))

private lemma isInterleavedRepOn_swap_of_succ_mod_ne {D : BinaryTree Unit} (hN : 2 ≤ D.numLeaves)
    {i j : Fin D.numLeaves} (hij : i ≠ j)
    (hi_succ : (i.1 + 1) % D.numLeaves ≠ j.1) (hj_succ : (j.1 + 1) % D.numLeaves ≠ i.1) :
    IsInterleavedRepOn D (Equiv.swap i j) := by
  rw [isInterleavedRepOn_iff_succ_fixed]
  have hself : ∀ x : Fin D.numLeaves, (x.1 + 1) % D.numLeaves ≠ x.1 := fun x hx ↦ by
    rcases eq_or_lt_of_le (show x.1 + 1 ≤ D.numLeaves by have := x.2; omega) with hlast | hlt
    · rw [hlast, Nat.mod_self] at hx; omega
    · rw [Nat.mod_eq_of_lt hlt] at hx; omega
  intro m hm
  have hm_cases : m = i ∨ m = j := by
    by_contra hnot; push Not at hnot
    exact hm (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
  rcases hm_cases with rfl | rfl
  · exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hself m (congrArg Fin.val h)) (fun h ↦ hi_succ (congrArg Fin.val h))
  · exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hj_succ (congrArg Fin.val h)) (fun h ↦ hself m (congrArg Fin.val h))

private lemma succ_mod_inj {n : ℕ} {x y : Fin n} (h : (x.1 + 1) % n = (y.1 + 1) % n) : x = y := by
  apply Fin.ext
  rcases eq_or_lt_of_le (show x.1 + 1 ≤ n by have := x.2; omega) with hx | hx <;>
    rcases eq_or_lt_of_le (show y.1 + 1 ≤ n by have := y.2; omega) with hy | hy
  · omega
  · rw [hx, Nat.mod_self, Nat.mod_eq_of_lt hy] at h; omega
  · rw [hy, Nat.mod_self, Nat.mod_eq_of_lt hx] at h; omega
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; omega

private lemma append_singleton_incomparable_of_ne {u : List Bool} {b₁ b₂ : Bool}
    (hne : u ++ [b₁] ≠ u ++ [b₂]) : PiNat.Incomparable (u ++ [b₁]) (u ++ [b₂]) := by
  rw [PiNat.incomparable_append_left]
  cases b₁ <;> cases b₂ <;> simp_all

private lemma isInterleavedPerm_coneSwap_append_bool {α β : List Bool}
    (hαβ : PiNat.Incomparable α β) (b : Bool) :
    IsInterleavedPerm
      (coneSwap (α ++ [b]) (β ++ [b]) (PiNat.incomparable_append_of_incomparable hαβ)) := by
  let S : Finset (List Bool) := {α ++ [false], α ++ [true], β ++ [false], β ++ [true]}
  have hmem_iff (u : List Bool) :
      u ∈ (S : Set (List Bool)) ↔ (∃ c, u = α ++ [c]) ∨ ∃ c, u = β ++ [c] := by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Bool.exists_bool]; tauto
  have hS : (S : Set (List Bool)).Pairwise PiNat.Incomparable := fun u hu v hv huv ↦ by
    rcases (hmem_iff u).mp hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases (hmem_iff v).mp hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact append_singleton_incomparable_of_ne huv
    · exact PiNat.incomparable_append_of_incomparable hαβ
    · exact (PiNat.incomparable_append_of_incomparable hαβ).symm
    · exact append_singleton_incomparable_of_ne huv
  obtain ⟨D, hD_mem⟩ := BinaryTree.exists_tree_of_pairwise_incomparable hS
  obtain ⟨p₀, hp₀⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (hD_mem (α ++ [false]) (by simp [S]))
  obtain ⟨p₁, hp₁⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (hD_mem (α ++ [true]) (by simp [S]))
  obtain ⟨q₀, hq₀⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (hD_mem (β ++ [false]) (by simp [S]))
  obtain ⟨q₁, hq₁⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (hD_mem (β ++ [true]) (by simp [S]))
  have hp_adj : p₁.1 = p₀.1 + 1 := succ_eq_of_append_false_true_prefix (by rw [hp₀]) (by rw [hp₁])
    (by rw [hp₀]; exact PiNat.prependWord_mem_wordCylinder _ _)
    (by rw [hp₁]; exact PiNat.prependWord_mem_wordCylinder _ _)
  have hq_adj : q₁.1 = q₀.1 + 1 := succ_eq_of_append_false_true_prefix (by rw [hq₀]) (by rw [hq₁])
    (by rw [hq₀]; exact PiNat.prependWord_mem_wordCylinder _ _)
    (by rw [hq₁]; exact PiNat.prependWord_mem_wordCylinder _ _)
  have hN2 : 2 ≤ D.numLeaves := by have := p₁.2; omega
  have hne_idx {x y : Fin D.numLeaves} {c₁ c₂ : Bool}
      (hx : D.leafAddr x = α ++ [c₁]) (hy : D.leafAddr y = β ++ [c₂]) : x ≠ y := fun h ↦
    (PiNat.incomparable_append_of_incomparable (u' := [c₁]) (v' := [c₂]) hαβ).ne
      (hx.symm.trans ((congrArg D.leafAddr h).trans hy))
  have hp₀_q₀ := hne_idx hp₀ hq₀; have hp₁_q₁ := hne_idx hp₁ hq₁
  have hp₁_q₀ := hne_idx hp₁ hq₀; have hq₁_p₀ := (hne_idx hp₀ hq₁).symm
  have hp₀_mod : (p₀.1 + 1) % D.numLeaves = p₁.1 := by rw [← hp_adj, Nat.mod_eq_of_lt p₁.2]
  have hq₀_mod : (q₀.1 + 1) % D.numLeaves = q₁.1 := by rw [← hq_adj, Nat.mod_eq_of_lt q₁.2]
  cases b
  · refine ⟨D, Equiv.swap p₀ q₀, isInterleavedRepOn_swap_of_succ_mod_ne hN2 hp₀_q₀
      (hp₀_mod ▸ Fin.val_ne_iff.mpr hp₁_q₀) (hq₀_mod ▸ Fin.val_ne_iff.mpr hq₁_p₀), ?_⟩
    rw [treePerm_swap D hp₀_q₀]; simp only [hp₀, hq₀]
  · refine ⟨D, Equiv.swap p₁ q₁, isInterleavedRepOn_swap_of_succ_mod_ne hN2 hp₁_q₁
      (fun hmod ↦ hp₁_q₀ (succ_mod_inj (hmod.trans hq₀_mod.symm)))
      (fun hmod ↦ hq₁_p₀ (succ_mod_inj (hmod.trans hp₀_mod.symm))), ?_⟩
    rw [treePerm_swap D hp₁_q₁]; simp only [hp₁, hq₁]

/-- For any prefix-incomparable addresses `α` and `β`, the left child swap `(α0\;β0)` is an
interleaved permutation. -/
theorem isInterleavedPerm_coneSwap_append_false {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    IsInterleavedPerm
      (coneSwap (α ++ [false]) (β ++ [false]) (PiNat.incomparable_append_of_incomparable hαβ)) :=
  isInterleavedPerm_coneSwap_append_bool hαβ false
/-- For any prefix-incomparable addresses `α` and `β`, the right child swap `(α1\;β1)` is an
interleaved permutation. -/
theorem isInterleavedPerm_coneSwap_append_true {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    IsInterleavedPerm
      (coneSwap (α ++ [true]) (β ++ [true]) (PiNat.incomparable_append_of_incomparable hαβ)) :=
  isInterleavedPerm_coneSwap_append_bool hαβ true
/-- For any prefix-incomparable addresses `α` and `β`, the left child swap `(α0\;β0)` has small
support. -/
theorem hasSmallSupport_coneSwap_append_false {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    HasSmallSupport
      (coneSwap (α ++ [false]) (β ++ [false]) (PiNat.incomparable_append_of_incomparable hαβ)) :=
  (isInterleavedPerm_coneSwap_append_false hαβ).hasSmallSupport
/-- For any prefix-incomparable addresses `α` and `β`, the right child swap `(α1\;β1)` has small
support. -/
theorem hasSmallSupport_coneSwap_append_true {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    HasSmallSupport
      (coneSwap (α ++ [true]) (β ++ [true]) (PiNat.incomparable_append_of_incomparable hαβ)) :=
  (isInterleavedPerm_coneSwap_append_true hαβ).hasSmallSupport
/-- For any prefix-incomparable addresses `α` and `β`, the left child swap `(α0\;β0)` is an
interleaved swap. -/
theorem isInterleavedSwap_coneSwap_append_false {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    IsInterleavedSwap
      (coneSwap (α ++ [false]) (β ++ [false]) (PiNat.incomparable_append_of_incomparable hαβ)) :=
  ⟨isConeSwap_coneSwap _ _ _, isInterleavedPerm_coneSwap_append_false hαβ⟩
/-- For any prefix-incomparable addresses `α` and `β`, the right child swap `(α1\;β1)` is an
interleaved swap. -/
theorem isInterleavedSwap_coneSwap_append_true {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    IsInterleavedSwap
      (coneSwap (α ++ [true]) (β ++ [true]) (PiNat.incomparable_append_of_incomparable hαβ)) :=
  ⟨isConeSwap_coneSwap _ _ _, isInterleavedPerm_coneSwap_append_true hαβ⟩

/-- Every elementary cone swap `(α\;β)` factors as `(α0\;β0) * (α1\;β1)`, where both child swaps
are interleaved swaps of small support. -/
theorem coneSwap_eq_mul_interleaved_smallSupport {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    coneSwap α β hαβ =
        coneSwap (α ++ [false]) (β ++ [false]) (PiNat.incomparable_append_of_incomparable hαβ) *
          coneSwap (α ++ [true]) (β ++ [true]) (PiNat.incomparable_append_of_incomparable hαβ) ∧
      IsInterleavedSwap
        (coneSwap (α ++ [false]) (β ++ [false]) (PiNat.incomparable_append_of_incomparable hαβ)) ∧
      HasSmallSupport
        (coneSwap (α ++ [false]) (β ++ [false]) (PiNat.incomparable_append_of_incomparable hαβ)) ∧
      IsInterleavedSwap
        (coneSwap (α ++ [true]) (β ++ [true]) (PiNat.incomparable_append_of_incomparable hαβ)) ∧
      HasSmallSupport
        (coneSwap (α ++ [true]) (β ++ [true]) (PiNat.incomparable_append_of_incomparable hαβ)) :=
  ⟨coneSwap_eq_mul_append_bool α β hαβ,
    isInterleavedSwap_coneSwap_append_false hαβ, hasSmallSupport_coneSwap_append_false hαβ,
    isInterleavedSwap_coneSwap_append_true hαβ, hasSmallSupport_coneSwap_append_true hαβ⟩

/-- Existential form of child-swap splitting: every elementary cone swap is a product of two
interleaved swaps of small support. -/
theorem exists_mul_isInterleavedSwap_eq_coneSwap {α β : List Bool} (hαβ : PiNat.Incomparable α β) :
    ∃ s₀ s₁ : ThompsonGroupV, IsInterleavedSwap s₀ ∧ HasSmallSupport s₀ ∧
      IsInterleavedSwap s₁ ∧ HasSmallSupport s₁ ∧ coneSwap α β hαβ = s₀ * s₁ := by
  obtain ⟨heq, hs₀, hsm₀, hs₁, hsm₁⟩ := coneSwap_eq_mul_interleaved_smallSupport hαβ
  exact ⟨_, _, hs₀, hsm₀, hs₁, hsm₁, heq⟩

/-! ### 5. Leaf-membership rigidity and $T$-conjugacy of interleaved swaps -/

private lemma eq_of_forall_prependWord_eq {a b : List Bool}
    (h : ∀ w : ℕ → Bool, PiNat.prependWord a w = PiNat.prependWord b w) : a = b := by
  have hcyl : PiNat.wordCylinder a = PiNat.wordCylinder b := by
    rw [← PiNat.range_prependWord, ← PiNat.range_prependWord]
    exact congrArg Set.range (funext h)
  exact (PiNat.wordCylinder_subset_wordCylinder_iff.mp hcyl.symm.subset).eq_of_length_le
    (PiNat.wordCylinder_subset_wordCylinder_iff.mp hcyl.subset).length_le

private lemma prefix_of_both_prefix_of_length_le {u v w : List Bool}
    (hu : u <+: w) (hv : v <+: w) (hlen : u.length ≤ v.length) : u <+: v := by
  induction u generalizing v w with
  | nil => exact List.nil_prefix
  | cons a u₁ ih =>
    rcases v with _ | ⟨_, v₁⟩; · simp at hlen
    rcases w with _ | ⟨_, w₁⟩; · simp at hu
    obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
    obtain ⟨rfl, hv'⟩ := List.cons_prefix_cons.mp hv
    exact List.cons_prefix_cons.mpr ⟨rfl, ih hu' hv' (by simpa using hlen)⟩

private lemma left_mem_leaves_of_isInterleavedRepOn_coneSwap {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} {α β : List Bool} {hαβ : PiNat.Incomparable α β}
    (hD : IsInterleavedRepOn D σ) (heq : treePerm D σ = coneSwap α β hαβ) :
    α ∈ D.leaves := by
  let z₀ : ℕ → Bool := fun _ ↦ false
  let xα : ℕ → Bool := PiNat.prependWord α z₀
  let i : Fin D.numLeaves := D.leafIdx xα
  have hσi : σ i ≠ i := fun hfix ↦ by
    have h1 : treePerm D σ • xα = xα := by
      conv_lhs => arg 2; rw [← D.prependWord_leafAddr_leafTail xα]
      change treePerm D σ • PiNat.prependWord (D.leafAddr i) (D.leafTail xα) = xα
      rw [treePerm_smul_prependWord, hfix]; exact D.prependWord_leafAddr_leafTail xα
    have h2 : treePerm D σ • xα = PiNat.prependWord β z₀ :=
      heq ▸ coneSwap_smul_prependWord_left α β hαβ z₀
    have hxβ : xα ∈ PiNat.wordCylinder β := by
      rw [h1.symm.trans h2]; exact PiNat.prependWord_mem_wordCylinder β z₀
    exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hαβ)
      (PiNat.prependWord_mem_wordCylinder α z₀) hxβ
  have hsub_i : PiNat.wordCylinder (D.leafAddr i) ⊆
      PiNat.wordCylinder α ∪ PiNat.wordCylinder β := fun y hy ↦ by
    have hmov : y ∈ movedSet (treePerm D σ) := by
      rw [movedSet_treePerm]; exact Set.mem_biUnion hσi hy
    rwa [heq, movedSet_coneSwap] at hmov
  have hcomp_i : ¬ PiNat.Incomparable (D.leafAddr i) α := fun hinc ↦
    Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hinc)
      (D.mem_wordCylinder_leafAddr_leafIdx xα) (PiNat.prependWord_mem_wordCylinder α z₀)
  rw [PiNat.incomparable_iff, not_and_or, not_not, not_not] at hcomp_i
  rcases hcomp_i with ⟨w, hw⟩ | hα_pre
  · set u := D.leafAddr i; set v := D.leafAddr (σ i)
    rcases w with _ | ⟨c, w₀⟩
    · simp only [List.append_nil] at hw; exact hw ▸ D.leafAddr_mem_leaves i
    · exfalso
      have hv_β : v ++ c :: w₀ = β := eq_of_forall_prependWord_eq fun t ↦ by
        have harg : PiNat.prependWord (D.leafAddr i) (PiNat.prependWord (c :: w₀) t) =
            PiNat.prependWord α t := by rw [← PiNat.prependWord_append, hw]
        rw [PiNat.prependWord_append, ← treePerm_smul_prependWord D σ i, heq, harg,
          coneSwap_smul_prependWord_left]
      have hβ_sub : PiNat.wordCylinder (u ++ [!c]) ⊆ PiNat.wordCylinder β := fun y hy ↦ by
        rcases hsub_i ((List.prefix_append u [!c]).wordCylinder_subset hy) with hy_α | hy_β
        · have hinc : PiNat.Incomparable (u ++ [!c]) α := by
            rw [← hw, PiNat.incomparable_append_left]; cases c <;> simp
          exact False.elim (Set.disjoint_left.mp
            (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hinc) hy hy_α)
        · exact hy_β
      have hβ_pre : β <+: u ++ [!c] := PiNat.wordCylinder_subset_wordCylinder_iff.mp hβ_sub
      have hβ_eq : β = u ++ [!c] := by
        by_cases hlen : β.length ≤ u.length
        · exact False.elim (hαβ.2 ((prefix_of_both_prefix_of_length_le hβ_pre
            (List.prefix_append u [!c]) hlen).trans ⟨c :: w₀, hw⟩))
        · exact hβ_pre.eq_of_length_le (by simp; omega)
      have hv_α : v ++ [!c] = α := eq_of_forall_prependWord_eq fun t ↦ by
        have harg : PiNat.prependWord (D.leafAddr i) (PiNat.prependWord [!c] t) =
            PiNat.prependWord β t := by rw [← PiNat.prependWord_append, ← hβ_eq]
        rw [PiNat.prependWord_append, ← treePerm_smul_prependWord D σ i, heq, harg,
          coneSwap_smul_prependWord_right]
      have hlen₁ : (v ++ c :: w₀).length = (u ++ [!c]).length := by rw [hv_β, hβ_eq]
      have hlen₂ : (v ++ [!c]).length = (u ++ c :: w₀).length := by rw [hv_α, hw]
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen₁ hlen₂
      have hw₀_nil : w₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw₀_nil
      have hbit : [c] = [!c] := (List.append_inj (hv_β.trans hβ_eq) (by omega)).2
      cases c <;> simp at hbit
  · by_cases hα_eq : α = D.leafAddr i
    · exact hα_eq ▸ D.leafAddr_mem_leaves i
    · exfalso
      have hchild : ∀ (b : Bool) (t : ℕ → Bool),
          let r := D.leafIdx (PiNat.prependWord (α ++ [b]) t)
          α ++ [b] <+: D.leafAddr r ∧ σ r ≠ r := fun b t ↦ by
        set y := PiNat.prependWord (α ++ [b]) t; set r := D.leafIdx y
        have hcomp : ¬ PiNat.Incomparable (α ++ [b]) (D.leafAddr r) := fun hinc ↦
          Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hinc)
            (PiNat.prependWord_mem_wordCylinder _ _) (D.mem_wordCylinder_leafAddr_leafIdx y)
        rw [PiNat.incomparable_iff, not_and_or, not_not, not_not] at hcomp
        have hpre : α ++ [b] <+: D.leafAddr r := hcomp.elim id fun h2 ↦ by
          by_cases hlen : (D.leafAddr r).length ≤ α.length
          · have hr_α := prefix_of_both_prefix_of_length_le h2 (List.prefix_append α [b]) hlen
            have hr_i : r = i := by
              by_contra hne; exact (D.incomparable_leafAddr_of_ne hne).1 (hr_α.trans hα_pre)
            rw [hr_i] at hr_α
            exact False.elim (hα_eq (hα_pre.eq_of_length_le hr_α.length_le))
          · rw [h2.eq_of_length_le (by simp; omega)]
        refine ⟨hpre, fun hfix ↦ ?_⟩
        have hy_mov : PiNat.prependWord (D.leafAddr r) z₀ ∈ movedSet (treePerm D σ) := by
          rw [heq, movedSet_coneSwap]
          exact Or.inl (((List.prefix_append α [b]).trans hpre).wordCylinder_subset
            (PiNat.prependWord_mem_wordCylinder _ _))
        rw [mem_movedSet_iff] at hy_mov
        exact hy_mov (by rw [treePerm_smul_prependWord, hfix])
      let x₀ := PiNat.prependWord (α ++ [false]) (fun _ ↦ true)
      let x₁ := PiNat.prependWord (α ++ [true]) (fun _ ↦ false)
      obtain ⟨hp_pre, hσp⟩ := hchild false (fun _ ↦ true)
      obtain ⟨hq_pre, hσq⟩ := hchild true (fun _ ↦ false)
      have hpq_adj : (D.leafIdx x₁).1 = (D.leafIdx x₀).1 + 1 :=
        succ_eq_of_append_false_true_prefix hp_pre hq_pre
          (D.mem_wordCylinder_leafAddr_leafIdx x₀) (D.mem_wordCylinder_leafAddr_leafIdx x₁)
      have hq_succ : (⟨((D.leafIdx x₀).1 + 1) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩ :
          Fin D.numLeaves) = D.leafIdx x₁ :=
        Fin.ext (by dsimp; rw [← hpq_adj, Nat.mod_eq_of_lt (D.leafIdx x₁).2])
      have hfix_q := (hD (D.leafIdx x₀) hσp).2
      rw [hq_succ] at hfix_q; exact hσq hfix_q

/-- **Leaf-membership rigidity of interleaved swap representations**: in any interleaved tree
representation `treePerm D σ = coneSwap α β hαβ`, both swapped addresses `α` and `β` appear
directly as leaf addresses of `D`. -/
theorem mem_leaves_of_isInterleavedRepOn_coneSwap {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} {α β : List Bool} {hαβ : PiNat.Incomparable α β}
    (hD : IsInterleavedRepOn D σ) (heq : treePerm D σ = coneSwap α β hαβ) :
    α ∈ D.leaves ∧ β ∈ D.leaves :=
  ⟨left_mem_leaves_of_isInterleavedRepOn_coneSwap hD heq,
    left_mem_leaves_of_isInterleavedRepOn_coneSwap hD (heq.trans (coneSwap_comm α β hαβ))⟩

private lemma exists_thompsonT_conj_coneSwap_eq_00_10_of_addrLt {α β : List Bool}
    (hord : PiNat.AddrLt α β)
    (hint : IsInterleavedPerm (coneSwap α β hord.incomparable)) :
    ∃ g ∈ thompsonT,
      g * coneSwap α β hord.incomparable * g⁻¹ =
        coneSwap [false, false] [true, false]
          (PiNat.incomparable_false_cons_true_cons [false] [false]) := by
  obtain ⟨D, σ, hD, heq⟩ := hint
  obtain ⟨hα_mem, hβ_mem⟩ := mem_leaves_of_isInterleavedRepOn_coneSwap hD heq
  obtain ⟨p, hp⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp hα_mem
  obtain ⟨q, hq⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp hβ_mem
  have hσ_ne : ∀ r : Fin D.numLeaves,
      D.leafAddr r = α ∨ D.leafAddr r = β → σ r ≠ r := fun r hr hfix ↦ by
    have hmem : PiNat.prependWord (D.leafAddr r) (fun _ ↦ false) ∈ movedSet (treePerm D σ) := by
      rw [heq, movedSet_coneSwap]
      exact hr.elim (fun h ↦ Or.inl (h ▸ PiNat.prependWord_mem_wordCylinder _ _))
        (fun h ↦ Or.inr (h ▸ PiNat.prependWord_mem_wordCylinder _ _))
    rw [mem_movedSet_iff] at hmem; exact hmem (by rw [treePerm_smul_prependWord, hfix])
  let ξ : Fin 2 → List Bool := ![α, β]
  have hξ_ord : IsOrderedAddrSeq ξ := isOrderedAddrSeq_two_iff.mpr hord
  have hξ_int : IsCircularInterleavedAddrSeq D ξ :=
    isCircularInterleavedAddrSeq_of_isInterleavedRepOn hD fun r ↦ by
      fin_cases r
      · exact ⟨p, hσ_ne p (Or.inl hp), hp⟩
      · exact ⟨q, hσ_ne q (Or.inr hq), hq⟩
  obtain ⟨g, hgT, hsmul⟩ := exists_thompsonT_smul_prependWord_of_circularInterleaved
    hξ_ord hξ_int isOrderedAddrSeq_shapingCounterBeta
    isCircularInterleavedAddrSeq_shapingCounterBeta
  exact ⟨g, hgT, conj_coneSwap_of_smul_prependWord hord.incomparable
    (fun w ↦ by simpa [ξ] using hsmul 0 w) (fun w ↦ by simpa [ξ] using hsmul 1 w)⟩

/-- Every elementary cone swap `coneSwap α β hαβ` that is an interleaved permutation is conjugate
by an element `g ∈ thompsonT` (`g * s * g⁻¹`) to the standard interleaved swap `(00\;10)`. -/
theorem exists_thompsonT_conj_coneSwap_eq_00_10 {α β : List Bool}
    (hαβ : PiNat.Incomparable α β) (hint : IsInterleavedPerm (coneSwap α β hαβ)) :
    ∃ g ∈ thompsonT, g * coneSwap α β hαβ * g⁻¹ = coneSwap [false, false] [true, false]
      (PiNat.incomparable_false_cons_true_cons [false] [false]) := by
  rcases PiNat.incomparable_iff_addrLt_or_addrLt.mp hαβ with hlt | hgt
  · exact exists_thompsonT_conj_coneSwap_eq_00_10_of_addrLt hlt hint
  · rw [coneSwap_comm α β hαβ] at hint ⊢
    exact exists_thompsonT_conj_coneSwap_eq_00_10_of_addrLt hgt hint

/-- Right-conjugation form (`g⁻¹ * s * g`) of `exists_thompsonT_conj_coneSwap_eq_00_10`: every
interleaved cone swap `coneSwap α β hαβ` satisfies `g⁻¹ * coneSwap α β hαβ * g = (00\;10)` for some
`g ∈ thompsonT`. -/
theorem exists_thompsonT_inv_mul_coneSwap_mul_eq_00_10 {α β : List Bool}
    (hαβ : PiNat.Incomparable α β) (hint : IsInterleavedPerm (coneSwap α β hαβ)) :
    ∃ g ∈ thompsonT, g⁻¹ * coneSwap α β hαβ * g = coneSwap [false, false] [true, false]
      (PiNat.incomparable_false_cons_true_cons [false] [false]) := by
  obtain ⟨g, hgT, hconj⟩ := exists_thompsonT_conj_coneSwap_eq_00_10 hαβ hint
  exact ⟨g⁻¹, thompsonT.inv_mem hgT, by simpa using hconj⟩

/-- **Transitivity of $T$-conjugation on interleaved swaps**: any two interleaved swaps `s₁` and
`s₂` in `ThompsonGroupV` are conjugate via an element of `thompsonT`. -/
theorem exists_thompsonT_conj_of_isInterleavedSwap {s₁ s₂ : ThompsonGroupV}
    (hs₁ : IsInterleavedSwap s₁) (hs₂ : IsInterleavedSwap s₂) :
    ∃ g ∈ thompsonT, g * s₁ * g⁻¹ = s₂ := by
  obtain ⟨α₁, β₁, h₁, rfl⟩ := isConeSwap_iff.mp hs₁.1
  obtain ⟨α₂, β₂, h₂, rfl⟩ := isConeSwap_iff.mp hs₂.1
  obtain ⟨g₁, hg₁, hc₁⟩ := exists_thompsonT_conj_coneSwap_eq_00_10 h₁ hs₁.2
  obtain ⟨g₂, hg₂, hc₂⟩ := exists_thompsonT_conj_coneSwap_eq_00_10 h₂ hs₂.2
  refine ⟨g₂⁻¹ * g₁, thompsonT.mul_mem (thompsonT.inv_mem hg₂) hg₁, ?_⟩
  have hstep : (g₂⁻¹ * g₁) * coneSwap α₁ β₁ h₁ * (g₂⁻¹ * g₁)⁻¹ =
      g₂⁻¹ * (g₁ * coneSwap α₁ β₁ h₁ * g₁⁻¹) * g₂ := by group
  rw [hstep, hc₁, ← hc₂]; group

/-- The standard small-support swap `(00\;10)` is an interleaved swap. -/
theorem isInterleavedSwap_coneSwap_00_10 : IsInterleavedSwap
    (coneSwap [false, false] [true, false]
      (PiNat.incomparable_false_cons_true_cons [false] [false])) :=
  isInterleavedSwap_coneSwap_append_false (PiNat.incomparable_false_cons_true_cons [] [])
/-- Every interleaved swap in `ThompsonGroupV` has cyclic adjacency break count equal to `4`. -/
theorem cyclicBreakCount_eq_four_of_isInterleavedSwap {s : ThompsonGroupV}
    (hs : IsInterleavedSwap s) : cyclicBreakCount s = 4 := by
  obtain ⟨α, β, hαβ, rfl⟩ := isConeSwap_iff.mp hs.1
  obtain ⟨g, hgT, hconj⟩ := exists_thompsonT_conj_coneSwap_eq_00_10 hαβ hs.2
  have hcnt := congrArg cyclicBreakCount hconj
  rwa [cyclicBreakCount_mul_left_right_of_mem_thompsonT hgT (thompsonT.inv_mem hgT),
    cyclicBreakCount_coneSwap_00_10] at hcnt
/-- The root cone swap `(0\;1)` is not an interleaved permutation. -/
theorem not_isInterleavedPerm_coneSwap_false_true : ¬ IsInterleavedPerm
    (coneSwap [false] [true] (PiNat.incomparable_false_cons_true_cons [] [])) := fun hint ↦ by
  have h4 := cyclicBreakCount_eq_four_of_isInterleavedSwap ⟨isConeSwap_coneSwap _ _ _, hint⟩
  have h0 := mem_thompsonT_iff_cyclicBreakCount_eq_zero.mp coneSwap_false_true_mem_thompsonT
  omega
/-- The adjacent-cone swap `(00\;01)` (which has small support and cyclic break count `3`) is not
an interleaved permutation. -/
theorem not_isInterleavedPerm_coneSwap_00_01 : ¬ IsInterleavedPerm
    (coneSwap [false, false] [false, true]
      (PiNat.incomparable_append_false_true [false])) := fun hint ↦ by
  have h4 := cyclicBreakCount_eq_four_of_isInterleavedSwap ⟨isConeSwap_coneSwap _ _ _, hint⟩
  rw [cyclicBreakCount_coneSwap_00_01] at h4; omega

/-! ### 6. Generation of $V$ by $T$ and any swap of small support -/

private lemma eq_top_of_thompsonT_le_of_isInterleavedSwap_mem {H : Subgroup ThompsonGroupV}
    (hT : thompsonT ≤ H) {s₀ : ThompsonGroupV} (hs₀_mem : s₀ ∈ H)
    (hs₀ : IsInterleavedSwap s₀) : H = ⊤ := by
  have hall_int : ∀ s : ThompsonGroupV, IsInterleavedSwap s → s ∈ H := fun s hs ↦ by
    obtain ⟨g, hgT, rfl⟩ := exists_thompsonT_conj_of_isInterleavedSwap hs₀ hs
    exact H.mul_mem (H.mul_mem (hT hgT) hs₀_mem) (H.inv_mem (hT hgT))
  have hall_swap : {g : ThompsonGroupV | IsConeSwap g} ⊆ (H : Set ThompsonGroupV) := fun g hg ↦ by
    obtain ⟨ξ, ζ, hξζ, rfl⟩ := isConeSwap_iff.mp hg
    obtain ⟨heq, hs₁, _, hs₂, _⟩ := coneSwap_eq_mul_interleaved_smallSupport hξζ
    rw [heq]; exact H.mul_mem (hall_int _ hs₁) (hall_int _ hs₂)
  exact eq_top_iff.mpr (closure_setOf_isConeSwap_eq_top ▸ (Subgroup.closure_le H).mpr hall_swap)

private lemma add_mod_of_lt_of_le {a n d : ℕ} (ha : a < n) (hd : d ≤ n) :
    (a + d) % n = if a + d < n then a + d else a + d - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show a + d = (a + d - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def succModPerm {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun x := ⟨(x.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun y := ⟨(y.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv x := Fin.ext (by dsimp only; rw [Nat.mod_add_mod,
    show x.1 + 1 + (n - 1) = x.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2])
  right_inv y := Fin.ext (by dsimp only; rw [Nat.mod_add_mod,
    show y.1 + (n - 1) + 1 = y.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.2])

private lemma treePerm_succModPerm_mem_thompsonT (D : BinaryTree Unit) :
    treePerm D (succModPerm D.numLeaves_pos) ∈ thompsonT := by
  rw [treePerm_def, mkTreePair_mem_thompsonT_iff, isCyclicEquiv_iff]; exact ⟨1, fun _ ↦ rfl⟩

private lemma exists_isInterleavedSwap_mem_of_succ_mod_eq {D : BinaryTree Unit}
    (h4 : 4 ≤ D.numLeaves) {i j : Fin D.numLeaves} (hj_mod : (i.1 + 1) % D.numLeaves = j.1)
    {α β : List Bool} (hαβ : PiNat.Incomparable α β)
    (hi : D.leafAddr i = α) (hj : D.leafAddr j = β) :
    ∃ s₀ ∈ Subgroup.closure (insert (coneSwap α β hαβ) (thompsonT : Set ThompsonGroupV)),
      IsInterleavedSwap s₀ := by
  let H := Subgroup.closure (insert (coneSwap α β hαβ) (thompsonT : Set ThompsonGroupV))
  have hs_mem : coneSwap α β hαβ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hT_le : thompsonT ≤ H := fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
  let k : Fin D.numLeaves := ⟨(i.1 + 2) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩
  let γ : List Bool := D.leafAddr k
  have hik : i ≠ k := fun h ↦ by
    have hv : i.1 = (i.1 + 2) % D.numLeaves := congrArg Fin.val h
    rw [add_mod_of_lt_of_le i.2 (by omega)] at hv; split_ifs at hv <;> omega
  have hjk : j ≠ k := fun h ↦ by
    have hv : (i.1 + 1) % D.numLeaves = (i.1 + 2) % D.numLeaves :=
      hj_mod.trans (congrArg Fin.val h)
    rw [add_mod_of_lt_of_le i.2 (by omega), add_mod_of_lt_of_le i.2 (by omega)] at hv
    split_ifs at hv <;> omega
  have hk_succ_ne_i : (k.1 + 1) % D.numLeaves ≠ i.1 := by
    have hk1 : (k.1 + 1) % D.numLeaves = (i.1 + 3) % D.numLeaves := by
      change ((i.1 + 2) % D.numLeaves + 1) % D.numLeaves = (i.1 + 3) % D.numLeaves
      rw [Nat.mod_add_mod]
    rw [hk1, add_mod_of_lt_of_le i.2 (by omega)]; split_ifs <;> omega
  let t : ThompsonGroupV := treePerm D (succModPerm D.numLeaves_pos)
  have ht_mem : t ∈ H := hT_le (treePerm_succModPerm_mem_thompsonT D)
  have hρ_i : succModPerm D.numLeaves_pos i = j := Fin.ext hj_mod
  have hρ_j : succModPerm D.numLeaves_pos j = k := Fin.ext (by
    change (j.1 + 1) % D.numLeaves = (i.1 + 2) % D.numLeaves; rw [← hj_mod, Nat.mod_add_mod])
  have ht_α : ∀ w : ℕ → Bool, t • PiNat.prependWord α w = PiNat.prependWord β w := fun w ↦ by
    rw [← hi, treePerm_smul_prependWord, hρ_i, hj]
  have ht_β : ∀ w : ℕ → Bool, t • PiNat.prependWord β w = PiNat.prependWord γ w := fun w ↦ by
    rw [← hj, treePerm_smul_prependWord, hρ_j]
  have hβγ : PiNat.Incomparable β γ := incomparable_of_smul_prependWord hαβ ht_α ht_β
  have hs_βγ_mem : coneSwap β γ hβγ ∈ H := by
    rw [← conj_coneSwap_of_smul_prependWord hαβ ht_α ht_β]
    exact H.mul_mem (H.mul_mem ht_mem hs_mem) (H.inv_mem ht_mem)
  have hαγ_raw : PiNat.Incomparable α γ := hi ▸ D.incomparable_leafAddr_of_ne hik
  have hs_βγ_α : ∀ w : ℕ → Bool,
      coneSwap β γ hβγ • PiNat.prependWord α w = PiNat.prependWord α w := fun w ↦
    coneSwap_smul_of_notMem _ _ _ fun hmem ↦ hmem.elim
      (Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hαβ)
        (PiNat.prependWord_mem_wordCylinder α w))
      (Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hαγ_raw)
        (PiNat.prependWord_mem_wordCylinder α w))
  have hs_βγ_β := coneSwap_smul_prependWord_left β γ hβγ
  have hαγ : PiNat.Incomparable α γ := incomparable_of_smul_prependWord hαβ hs_βγ_α hs_βγ_β
  have hs_αγ_mem : coneSwap α γ hαγ ∈ H := by
    rw [← conj_coneSwap_of_smul_prependWord hαβ hs_βγ_α hs_βγ_β]
    exact H.mul_mem (H.mul_mem hs_βγ_mem hs_mem) (H.inv_mem hs_βγ_mem)
  refine ⟨coneSwap α γ hαγ, hs_αγ_mem, isConeSwap_coneSwap _ _ _, D, Equiv.swap i k,
    isInterleavedRepOn_swap_of_succ_mod_ne (by omega) hik
      (by rw [hj_mod]; exact Fin.val_ne_iff.mpr hjk) hk_succ_ne_i, ?_⟩
  rw [treePerm_swap D hik]; simp only [hi, γ]

private lemma leafAddr_mem_leaves_splitLeaf_of_ne {D : BinaryTree Unit}
    {m k : Fin D.numLeaves} (hmk : m ≠ k) : D.leafAddr m ∈ (D.splitLeaf k).leaves := by
  rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hmk) with hlt | hgt
  · let m' : Fin (D.splitLeaf k).numLeaves :=
      ⟨m.1, by rw [D.numLeaves_splitLeaf]; have := m.2; omega⟩
    exact D.leafAddr_splitLeaf_of_lt (k := m') hlt ▸ (D.splitLeaf k).leafAddr_mem_leaves m'
  · let m' : Fin (D.splitLeaf k).numLeaves :=
      ⟨m.1 + 1, by rw [D.numLeaves_splitLeaf]; have := m.2; omega⟩
    exact D.leafAddr_splitLeaf_of_gt (k := m') (show k.1 + 1 < m'.1 by dsimp [m']; omega) ▸
      (D.splitLeaf k).leafAddr_mem_leaves m'

/-- **Generation of $V$ by $T$ and any swap of small support**: if `coneSwap α β hαβ` has small
support, then the subgroup of `ThompsonGroupV` generated by `coneSwap α β hαβ` and `thompsonT` is
the entire group `ThompsonGroupV`. -/
theorem closure_coneSwap_thompsonT_eq_top {α β : List Bool} (hαβ : PiNat.Incomparable α β)
    (hsmall : HasSmallSupport (coneSwap α β hαβ)) :
    Subgroup.closure (insert (coneSwap α β hαβ) (thompsonT : Set ThompsonGroupV)) = ⊤ := by
  have hS : (({α, β} : Finset (List Bool)) : Set (List Bool)).Pairwise PiNat.Incomparable := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact absurd rfl huv | exact hαβ | exact hαβ.symm
  obtain ⟨D₀, hD₀⟩ := BinaryTree.exists_tree_of_pairwise_incomparable hS
  obtain ⟨i₀, hi₀⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp (hD₀ α (by simp))
  obtain ⟨j₀, hj₀⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp (hD₀ β (by simp))
  have hex : ∃ x : ℕ → Bool, x ∉ PiNat.wordCylinder α ∪ PiNat.wordCylinder β := by
    by_contra! hall
    exact ((hasSmallSupport_coneSwap_iff α β hαβ).mp hsmall) (Set.eq_univ_of_forall hall)
  obtain ⟨x, hx⟩ := hex
  let k₀ : Fin D₀.numLeaves := D₀.leafIdx x
  have hi₀_k₀ : i₀ ≠ k₀ := fun h ↦ hx (Or.inl (hi₀ ▸ h ▸ D₀.mem_wordCylinder_leafAddr_leafIdx x))
  have hj₀_k₀ : j₀ ≠ k₀ := fun h ↦ hx (Or.inr (hj₀ ▸ h ▸ D₀.mem_wordCylinder_leafAddr_leafIdx x))
  have hi₀_j₀ : i₀ ≠ j₀ := fun h ↦ hαβ.ne (hi₀.symm.trans ((congrArg D₀.leafAddr h).trans hj₀))
  have hD₀_ge3 : 3 ≤ D₀.numLeaves := by
    have := i₀.2; have := j₀.2; have := k₀.2; have := Fin.val_ne_iff.mpr hi₀_j₀
    have := Fin.val_ne_iff.mpr hi₀_k₀; have := Fin.val_ne_iff.mpr hj₀_k₀; omega
  let D : BinaryTree Unit := D₀.splitLeaf k₀
  have h4 : 4 ≤ D.numLeaves := by rw [D₀.numLeaves_splitLeaf]; omega
  obtain ⟨i, hi⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (hi₀ ▸ leafAddr_mem_leaves_splitLeaf_of_ne hi₀_k₀)
  obtain ⟨j, hj⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (hj₀ ▸ leafAddr_mem_leaves_splitLeaf_of_ne hj₀_k₀)
  have hij : i ≠ j := fun h ↦ hαβ.ne (hi.symm.trans ((congrArg D.leafAddr h).trans hj))
  have hT_le : thompsonT ≤
      Subgroup.closure (insert (coneSwap α β hαβ) (thompsonT : Set ThompsonGroupV)) :=
    fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
  by_cases hi_succ : (i.1 + 1) % D.numLeaves = j.1
  · obtain ⟨s₀, hs₀_mem, hs₀⟩ := exists_isInterleavedSwap_mem_of_succ_mod_eq h4 hi_succ hαβ hi hj
    exact eq_top_of_thompsonT_le_of_isInterleavedSwap_mem hT_le hs₀_mem hs₀
  · by_cases hj_succ : (j.1 + 1) % D.numLeaves = i.1
    · rw [coneSwap_comm α β hαβ]
      have hT_le' : thompsonT ≤
          Subgroup.closure (insert (coneSwap β α hαβ.symm) (thompsonT : Set ThompsonGroupV)) :=
        fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
      obtain ⟨s₀, hs₀_mem, hs₀⟩ :=
        exists_isInterleavedSwap_mem_of_succ_mod_eq h4 hj_succ hαβ.symm hj hi
      exact eq_top_of_thompsonT_le_of_isInterleavedSwap_mem hT_le' hs₀_mem hs₀
    · refine eq_top_of_thompsonT_le_of_isInterleavedSwap_mem hT_le
        (Subgroup.subset_closure (Set.mem_insert _ _)) ⟨isConeSwap_coneSwap _ _ _, D,
          Equiv.swap i j, isInterleavedRepOn_swap_of_succ_mod_ne (by omega) hij hi_succ hj_succ,
          ?_⟩
      rw [treePerm_swap D hij]; exact (by subst hi; subst hj; rfl)

/-- Subgroup containment form of `closure_coneSwap_thompsonT_eq_top`: any subgroup `H` of
`ThompsonGroupV` containing `thompsonT` and a small-support cone swap `coneSwap α β hαβ` equals
`⊤`. -/
theorem eq_top_of_thompsonT_le_of_coneSwap_mem {H : Subgroup ThompsonGroupV}
    (hT : thompsonT ≤ H) {α β : List Bool} (hαβ : PiNat.Incomparable α β)
    (hsmall : HasSmallSupport (coneSwap α β hαβ)) (hs : coneSwap α β hαβ ∈ H) : H = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← closure_coneSwap_thompsonT_eq_top hαβ hsmall, Subgroup.closure_le]
  rintro g (rfl | hgT); · exact hs
  exact hT hgT

/-- The root cone swap `(0\;1)` does not have small support (`movedSet (0\;1) = Set.univ`). -/
theorem not_hasSmallSupport_coneSwap_false_true : ¬ HasSmallSupport
    (coneSwap [false] [true] (PiNat.incomparable_false_cons_true_cons [] [])) := by
  rw [hasSmallSupport_coneSwap_iff, not_not]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  cases hx : x 0
  · exact Or.inl (PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact hx)
  · exact Or.inr (PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact hx)
/-- Because `(0\;1) ∈ thompsonT`, the subgroup generated by `(0\;1)` and `thompsonT` equals
`thompsonT`. -/
theorem closure_coneSwap_false_true_thompsonT_eq : Subgroup.closure
    (insert (coneSwap [false] [true] (PiNat.incomparable_false_cons_true_cons [] []))
      (thompsonT : Set ThompsonGroupV)) = thompsonT := by
  rw [Set.insert_eq_of_mem coneSwap_false_true_mem_thompsonT, thompsonT.closure_eq]
/-- Sharpness of the small-support hypothesis in `closure_coneSwap_thompsonT_eq_top`: adjoining the
full-support root swap `(0\;1)` to `thompsonT` does not generate `ThompsonGroupV`. -/
theorem closure_coneSwap_false_true_thompsonT_ne_top : Subgroup.closure
    (insert (coneSwap [false] [true] (PiNat.incomparable_false_cons_true_cons [] []))
      (thompsonT : Set ThompsonGroupV)) ≠ ⊤ := by
  rw [closure_coneSwap_false_true_thompsonT_eq]; exact thompsonT_ne_top

end Papers.arxiv_2409_12621
