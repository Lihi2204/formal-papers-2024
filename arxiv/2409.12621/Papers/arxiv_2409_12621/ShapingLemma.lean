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

public import PaperLib.GroupTheory.Thompson.PrefixSubst
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Double-Coset Separation and the Interleaved Shaping Lemma in Thompson's Group $V$

This module formalizes the introductory $(T, T)$-double-coset separation in Section 1 and the
combinatorics and shaping theory of ordered, interleaved leaf sequences in Section 3 of J. Belk,
C. Bleak, M. Quick, and R. Skipper,
*The maximality of $T$ in Thompson's group $V$* (`arXiv:2409.12621`, *Archiv der Mathematik*,
2025, `TMaxInV.tex`):

1. **$(T, T)$-double-coset separation in $V$**: `cyclicBreakCount` descends to
   $T \backslash V / T$ (`cyclicBreakCountDoset`), separating $1$, $(00\;01)$, and $(00\;10)$ via
   break counts $0$, $3$, and $4$.
2. **Ordered, linear-interleaved, and circular-interleaved leaf sequences**: horizontal ordering
   (`IsOrderedAddrSeq`), left-to-right versus circular leaf non-adjacency
   (`IsLinearInterleavedAddrSeq`, `IsCircularInterleavedAddrSeq`),
   decidability, pairwise modular equivalence for $2 \le k$, and the bound $2 k \le |L(A)|$.
3. **Endpoint stabilization in $T$ and counterexample to literal left-to-right shaping**: $F$ is
   the stabilizer in $T$ of $0^\infty$, refuting literal left-to-right shaping on $\alpha = (00,
   11)$ and $\beta = (00, 10)$ on the four-leaf complete tree (`fourLeafCompleteTree`).
4. **The repaired Interleaved Shaping Lemma**: caret refinements inside the $k$ circular unselected
   leaf gaps align all gap sizes and produce a cyclic-shift tree pair $(D, R, \tau) \in T$ sending
   each $\alpha_i$ to $\beta_i$ (`exists_thompsonT_treePair_of_circularInterleaved`).

## Main declarations

- `Papers.arxiv_2409_12621.doset_thompsonT_eq_iff_exists_mul`,
  `Papers.arxiv_2409_12621.cyclicBreakCount_eq_of_doset_thompsonT_eq`,
  `Papers.arxiv_2409_12621.cyclicBreakCountDoset`,
  `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_swapZeroZeroZeroOne`,
  `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_swapZeroZeroOneZero`,
  `Papers.arxiv_2409_12621.doset_thompsonT_swapZeroZeroZeroOne_ne_swapZeroZeroOneZero`,
  `Papers.arxiv_2409_12621.disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne`.
- `Papers.arxiv_2409_12621.IsOrderedAddrSeq`,
  `Papers.arxiv_2409_12621.IsOrderedAddrSeq.injective`,
  `Papers.arxiv_2409_12621.isOrderedAddrSeq_iff_succ`.
- `Papers.arxiv_2409_12621.IsLinearInterleavedAddrSeq`,
  `Papers.arxiv_2409_12621.IsCircularInterleavedAddrSeq`,
  `Papers.arxiv_2409_12621.IsCircularInterleavedAddrSeq.isLinearInterleavedAddrSeq`,
  `Papers.arxiv_2409_12621.isCircularInterleavedAddrSeq_iff_pairwise_of_two_le`,
  `Papers.arxiv_2409_12621.two_le_numLeaves_of_isCircularInterleavedAddrSeq`,
  `Papers.arxiv_2409_12621.numLeaves_ge_two_mul_of_isCircularInterleavedAddrSeq`.
- `Papers.arxiv_2409_12621.mem_thompsonF_iff_mem_thompsonT_and_smul_const_false`,
  `Papers.arxiv_2409_12621.fourLeafCompleteTree`,
  `Papers.arxiv_2409_12621.shapingCounterAlpha`,
  `Papers.arxiv_2409_12621.shapingCounterBeta`,
  `Papers.arxiv_2409_12621.not_exists_thompsonT_treePair_shapingCounter`,
  `Papers.arxiv_2409_12621.not_exists_thompsonT_smul_shapingCounter`.
- `Papers.arxiv_2409_12621.exists_thompsonT_refinement_treePair_of_circularInterleaved`,
  `Papers.arxiv_2409_12621.exists_thompsonT_treePair_of_circularInterleaved`,
  `Papers.arxiv_2409_12621.exists_thompsonT_smul_prependWord_of_circularInterleaved`,
  `Papers.arxiv_2409_12621.exists_thompsonT_image_wordCylinder_of_circularInterleaved`.

## Source correspondence

- Source file: `TMaxInV.tex` (`arXiv:2409.12621`)
  - Section 1, lines 70–71 ($F$ as endpoint stabilizer in $T$; separation of $1$, $(00\;01)$, and
    $(00\;10)$ in $T \backslash V / T$):
    `Papers.arxiv_2409_12621.mem_thompsonF_iff_mem_thompsonT_and_smul_const_false`,
    `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_swapZeroZeroZeroOne`,
    `Papers.arxiv_2409_12621.doset_thompsonT_one_ne_swapZeroZeroOneZero`,
    `Papers.arxiv_2409_12621.doset_thompsonT_swapZeroZeroZeroOne_ne_swapZeroZeroOneZero`.
  - Section 3, lines 115 and 126 (ordered and interleaved leaf sequences):
    `Papers.arxiv_2409_12621.IsOrderedAddrSeq`,
    `Papers.arxiv_2409_12621.IsLinearInterleavedAddrSeq`,
    `Papers.arxiv_2409_12621.IsCircularInterleavedAddrSeq`,
    `Papers.arxiv_2409_12621.IsCircularInterleavedAddrSeq.isLinearInterleavedAddrSeq`,
    `Papers.arxiv_2409_12621.isCircularInterleavedAddrSeq_iff_pairwise_of_two_le`,
    `Papers.arxiv_2409_12621.numLeaves_ge_two_mul_of_isCircularInterleavedAddrSeq`.
  - Section 3, lines 130–132 (The Interleaved Shaping Lemma):
    `Papers.arxiv_2409_12621.not_exists_thompsonT_treePair_shapingCounter`,
    `Papers.arxiv_2409_12621.not_exists_thompsonT_smul_shapingCounter`,
    `Papers.arxiv_2409_12621.exists_thompsonT_treePair_of_circularInterleaved`,
    `Papers.arxiv_2409_12621.exists_thompsonT_smul_prependWord_of_circularInterleaved`.

## Formalization Notes

In `TMaxInV.tex` (`arXiv:2409.12621`), Section 3
defines an *interleaved permutation* on line 115 via non-adjacency in the natural **circular**
order on the leaves of a representing tree, whereas line 126 defines an *interleaved sequence*
$(\alpha_i)_{i=1}^n$ of leaves of $A$ via non-adjacency of distinct pairs in the **left-to-right**
order (`Papers.arxiv_2409_12621.IsLinearInterleavedAddrSeq`). Under the literal left-to-right
definition, Lemma 3.2 (lines 130–132) has a boundary discrepancy: on the four-leaf
complete tree $A = B$ (`Papers.arxiv_2409_12621.fourLeafCompleteTree`), $\alpha = (00, 11)$ and
$\beta = (00, 10)$ are both ordered and linearly interleaved, yet no $g \in T$ sends
$00\mathfrak{C} \to 00\mathfrak{C}$ and $11\mathfrak{C} \to 10\mathfrak{C}$
(`Papers.arxiv_2409_12621.not_exists_thompsonT_smul_shapingCounter`,
`Papers.arxiv_2409_12621.not_exists_thompsonT_treePair_shapingCounter`), since fixing $0^\infty$
in $T$ forces $g \in F$ and hence $g(1^\infty) = 1^\infty \neq 101^\infty$ (and for $k = 1$, a
condition on distinct index pairs is vacuous on the one-leaf tree). Strengthening the hypothesis to
circular leaf non-adjacency (`Papers.arxiv_2409_12621.IsCircularInterleavedAddrSeq`), matching
line 115, yields the repaired shaping theorem
(`Papers.arxiv_2409_12621.exists_thompsonT_treePair_of_circularInterleaved`), which applies to
every sequence invoked in Corollary 3.3 and Lemma 3.6.
-/

public section

namespace Papers.arxiv_2409_12621

open Set Function ThompsonGroupV PiNat BinaryTree
open scoped BinaryTree Finset

/-! ### 1. Separation of `(T, T)`-double cosets in `ThompsonGroupV` -/


/-- Two elements `g₁, g₂ : ThompsonGroupV` represent the same `(thompsonT, thompsonT)`-double coset
in `DoubleCoset.Quotient` if and only if `t₁ * g₁ * t₂ = g₂` for some `t₁, t₂ ∈ thompsonT`. -/
theorem doset_thompsonT_eq_iff_exists_mul {g₁ g₂ : ThompsonGroupV} :
    DoubleCoset.mk thompsonT thompsonT g₁ = DoubleCoset.mk thompsonT thompsonT g₂ ↔
      ∃ t₁ ∈ thompsonT, ∃ t₂ ∈ thompsonT, t₁ * g₁ * t₂ = g₂ := by
  rw [DoubleCoset.eq]
  simp only [eq_comm]

/-- Elements of `ThompsonGroupV` lying in the same `(thompsonT, thompsonT)`-double coset have equal
cyclic adjacency break counts. -/
theorem cyclicBreakCount_eq_of_doset_thompsonT_eq {g₁ g₂ : ThompsonGroupV}
    (h : DoubleCoset.mk thompsonT thompsonT g₁ = DoubleCoset.mk thompsonT thompsonT g₂) :
    cyclicBreakCount g₁ = cyclicBreakCount g₂ := by
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := doset_thompsonT_eq_iff_exists_mul.mp h
  exact (cyclicBreakCount_mul_left_right_of_mem_thompsonT ht₁ ht₂).symm

/-- Distinct cyclic adjacency break counts force distinct `(thompsonT, thompsonT)`-double cosets in
`DoubleCoset.Quotient`. -/
theorem doset_thompsonT_ne_of_cyclicBreakCount_ne {g₁ g₂ : ThompsonGroupV}
    (h : cyclicBreakCount g₁ ≠ cyclicBreakCount g₂) :
    DoubleCoset.mk thompsonT thompsonT g₁ ≠ DoubleCoset.mk thompsonT thompsonT g₂ :=
  fun heq ↦ h (cyclicBreakCount_eq_of_doset_thompsonT_eq heq)

/-- The cyclic adjacency break count descended to the double-coset space
`DoubleCoset.Quotient (thompsonT : Set ThompsonGroupV) thompsonT`. -/
noncomputable def cyclicBreakCountDoset :
    DoubleCoset.Quotient (thompsonT : Set ThompsonGroupV) thompsonT → ℕ :=
  Quotient.lift cyclicBreakCount fun _ _ hrel ↦
    cyclicBreakCount_eq_of_doset_thompsonT_eq (DoubleCoset.eq''.mpr hrel)
@[simp, grind =] theorem cyclicBreakCountDoset_mk (g : ThompsonGroupV) :
    cyclicBreakCountDoset (DoubleCoset.mk thompsonT thompsonT g) = cyclicBreakCount g := by rfl
theorem cyclicBreakCountDoset_def : cyclicBreakCountDoset = Quotient.lift cyclicBreakCount
    (fun _ _ hrel ↦ cyclicBreakCount_eq_of_doset_thompsonT_eq (DoubleCoset.eq''.mpr hrel)) := by
  rfl

/-- The identity element `1` and the elementary cone swap `(00\;01)` lie in distinct
`(thompsonT, thompsonT)`-double cosets of `ThompsonGroupV`. -/
theorem doset_thompsonT_one_ne_swapZeroZeroZeroOne :
    DoubleCoset.mk thompsonT thompsonT (1 : ThompsonGroupV) ≠
      DoubleCoset.mk thompsonT thompsonT swapZeroZeroZeroOne :=
  doset_thompsonT_ne_of_cyclicBreakCount_ne (by simp)
/-- The identity element `1` and the elementary cone swap `(00\;10)` lie in distinct
`(thompsonT, thompsonT)`-double cosets of `ThompsonGroupV`. -/
theorem doset_thompsonT_one_ne_swapZeroZeroOneZero :
    DoubleCoset.mk thompsonT thompsonT (1 : ThompsonGroupV) ≠
      DoubleCoset.mk thompsonT thompsonT swapZeroZeroOneZero :=
  doset_thompsonT_ne_of_cyclicBreakCount_ne (by simp)
/-- The elementary cone swaps `(00\;01)` and `(00\;10)` lie in distinct
`(thompsonT, thompsonT)`-double cosets of `ThompsonGroupV`. -/
theorem doset_thompsonT_swapZeroZeroZeroOne_ne_swapZeroZeroOneZero :
    DoubleCoset.mk thompsonT thompsonT swapZeroZeroZeroOne ≠
      DoubleCoset.mk thompsonT thompsonT swapZeroZeroOneZero :=
  doset_thompsonT_ne_of_cyclicBreakCount_ne (by simp)

/-- Every element of the subset `DoubleCoset.doubleCoset g thompsonT thompsonT` has the same cyclic
adjacency break count as `g`. -/
theorem cyclicBreakCount_eq_of_mem_doubleCoset_thompsonT {g h : ThompsonGroupV}
    (hh : h ∈ DoubleCoset.doubleCoset g (thompsonT : Set ThompsonGroupV) thompsonT) :
    cyclicBreakCount h = cyclicBreakCount g := by
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hh
  exact cyclicBreakCount_mul_left_right_of_mem_thompsonT ht₁ ht₂

/-- Distinct cyclic adjacency break counts force set-level disjointness of the double cosets
`T g₁ T` and `T g₂ T` in `ThompsonGroupV`. -/
theorem disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne {g₁ g₂ : ThompsonGroupV}
    (h : cyclicBreakCount g₁ ≠ cyclicBreakCount g₂) :
    Disjoint (DoubleCoset.doubleCoset g₁ (thompsonT : Set ThompsonGroupV) thompsonT)
      (DoubleCoset.doubleCoset g₂ (thompsonT : Set ThompsonGroupV) thompsonT) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    h ((cyclicBreakCount_eq_of_mem_doubleCoset_thompsonT hx₁).symm.trans
      (cyclicBreakCount_eq_of_mem_doubleCoset_thompsonT hx₂))

/-- The double cosets `T 1 T` and `T (00\;01) T` are disjoint subsets of `ThompsonGroupV`. -/
theorem disjoint_doubleCoset_thompsonT_one_swapZeroZeroZeroOne :
    Disjoint (DoubleCoset.doubleCoset 1 (thompsonT : Set ThompsonGroupV) thompsonT)
      (DoubleCoset.doubleCoset swapZeroZeroZeroOne (thompsonT : Set ThompsonGroupV) thompsonT) :=
  disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne (by simp)
/-- The double cosets `T 1 T` and `T (00\;10) T` are disjoint subsets of `ThompsonGroupV`. -/
theorem disjoint_doubleCoset_thompsonT_one_swapZeroZeroOneZero :
    Disjoint (DoubleCoset.doubleCoset 1 (thompsonT : Set ThompsonGroupV) thompsonT)
      (DoubleCoset.doubleCoset swapZeroZeroOneZero (thompsonT : Set ThompsonGroupV) thompsonT) :=
  disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne (by simp)
/-- The double cosets `T (00\;01) T` and `T (00\;10) T` are disjoint subsets of `ThompsonGroupV`. -/
theorem disjoint_doubleCoset_thompsonT_swapZeroZeroZeroOne_swapZeroZeroOneZero :
    Disjoint (DoubleCoset.doubleCoset swapZeroZeroZeroOne
        (thompsonT : Set ThompsonGroupV) thompsonT)
      (DoubleCoset.doubleCoset swapZeroZeroOneZero (thompsonT : Set ThompsonGroupV) thompsonT) :=
  disjoint_doubleCoset_thompsonT_of_cyclicBreakCount_ne (by simp)


/-! ### 2. Ordered, linear-interleaved, and circular-interleaved leaf sequences -/


/-- A finite sequence `α : Fin k → List Bool` of binary addresses is strictly ordered from left to
right if `AddrLt (α i) (α j)` whenever `i < j`. -/
@[expose] def IsOrderedAddrSeq {k : ℕ} (α : Fin k → List Bool) : Prop :=
  ∀ ⦃i j : Fin k⦄, i < j → AddrLt (α i) (α j)
theorem isOrderedAddrSeq_def {k : ℕ} (α : Fin k → List Bool) :
    IsOrderedAddrSeq α = ∀ ⦃i j : Fin k⦄, i < j → AddrLt (α i) (α j) := rfl
@[grind =] theorem isOrderedAddrSeq_iff {k : ℕ} {α : Fin k → List Bool} :
    IsOrderedAddrSeq α ↔ ∀ ⦃i j : Fin k⦄, i < j → AddrLt (α i) (α j) := Iff.rfl

/-- Decidability of `IsOrderedAddrSeq` on finite address tuples. -/
scoped instance instDecidablePredIsOrderedAddrSeq {k : ℕ} :
    DecidablePred (IsOrderedAddrSeq (k := k)) :=
  fun α ↦ decidable_of_iff (∀ i j : Fin k, i < j → AddrLt (α i) (α j))
    ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

/-- Every ordered sequence of binary addresses is injective. -/
theorem IsOrderedAddrSeq.injective {k : ℕ} {α : Fin k → List Bool}
    (hα : IsOrderedAddrSeq α) : Function.Injective α := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim ((hα hlt).ne hij)
  · rfl
  · exact False.elim ((hα hgt).ne hij.symm)

/-- Distinct entries of an ordered sequence of binary addresses are prefix-incomparable. -/
theorem IsOrderedAddrSeq.incomparable_of_ne {k : ℕ} {α : Fin k → List Bool}
    (hα : IsOrderedAddrSeq α) {i j : Fin k} (hij : i ≠ j) : Incomparable (α i) (α j) :=
  (lt_or_gt_of_ne hij).elim (fun h ↦ (hα h).incomparable) (fun h ↦ (hα h).incomparable.symm)

/-- On an ordered sequence of binary addresses, `AddrLt (α i) (α j)` is equivalent to `i < j`. -/
theorem IsOrderedAddrSeq.addrLt_iff {k : ℕ} {α : Fin k → List Bool}
    (hα : IsOrderedAddrSeq α) {i j : Fin k} : AddrLt (α i) (α j) ↔ i < j := by
  refine ⟨fun h ↦ ?_, fun h ↦ hα h⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact False.elim (AddrLt.irrefl _ h)
  · exact False.elim (h.asymm (hα hji))

/-- Any sequence of length `k` with `Subsingleton (Fin k)` (`k = 0` or `k = 1`) is ordered. -/
theorem isOrderedAddrSeq_of_subsingleton {k : ℕ} [Subsingleton (Fin k)]
    (α : Fin k → List Bool) : IsOrderedAddrSeq α :=
  fun _ _ hij ↦ False.elim (hij.ne (Subsingleton.elim _ _))

/-- Precomposing an ordered address sequence with a strictly monotone index map yields an ordered
address sequence. -/
theorem IsOrderedAddrSeq.comp_strictMono {l k : ℕ} {α : Fin k → List Bool}
    (hα : IsOrderedAddrSeq α) {f : Fin l → Fin k} (hf : StrictMono f) :
    IsOrderedAddrSeq (α ∘ f) :=
  fun _ _ hij ↦ hα (hf hij)

private lemma addrLt_of_succ_chain {k : ℕ} {α : Fin k → List Bool}
    (hsucc : ∀ (i : Fin k) (h : i.1 + 1 < k), AddrLt (α i) (α ⟨i.1 + 1, h⟩))
    {a : ℕ} : ∀ (d : ℕ) (hd : a + (d + 1) < k),
      AddrLt (α ⟨a, by omega⟩) (α ⟨a + (d + 1), hd⟩)
  | 0, hd => hsucc ⟨a, by omega⟩ hd
  | d + 1, hd => (addrLt_of_succ_chain hsucc d (by omega)).trans (hsucc ⟨a + (d + 1), by omega⟩ hd)

/-- Successive-step characterization of `IsOrderedAddrSeq`: a sequence `α : Fin k → List Bool`
is ordered if and only if each entry precedes its immediate successor under `PiNat.AddrLt`. -/
theorem isOrderedAddrSeq_iff_succ {k : ℕ} {α : Fin k → List Bool} :
    IsOrderedAddrSeq α ↔ ∀ (i : Fin k) (h : i.1 + 1 < k), AddrLt (α i) (α ⟨i.1 + 1, h⟩) := by
  refine ⟨fun hα i h ↦ hα (show i < ⟨i.1 + 1, h⟩ from Nat.lt_succ_self i.1), fun hsucc i j hij ↦ ?_⟩
  have hlt : i.1 < j.1 := hij
  have hj_eq : j = ⟨i.1 + ((j.1 - i.1 - 1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [show i = ⟨i.1, i.2⟩ from rfl, hj_eq]
  exact addrLt_of_succ_chain hsucc (j.1 - i.1 - 1) (by omega)

/-- Two-element specialization of `IsOrderedAddrSeq`. -/
theorem isOrderedAddrSeq_two_iff {α : Fin 2 → List Bool} :
    IsOrderedAddrSeq α ↔ AddrLt (α 0) (α 1) := by
  rw [isOrderedAddrSeq_iff_succ]
  refine ⟨fun h ↦ h 0 (by decide), fun h ⟨i, hi⟩ hsucc ↦ ?_⟩
  dsimp at hsucc
  obtain rfl : i = 0 := by omega
  exact h



/-- A sequence `α : Fin k → List Bool` is **linearly interleaved** on a planar binary tree `A` if
every `α i` is a leaf address of `A` and, for every pair of distinct indices `i ≠ j`, the
corresponding leaf positions of `A` are not adjacent in the left-to-right order. -/
@[expose] def IsLinearInterleavedAddrSeq (A : BinaryTree Unit) {k : ℕ} (α : Fin k → List Bool) :
    Prop :=
  (∀ i : Fin k, α i ∈ A.leaves) ∧
    ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ (p q : Fin A.numLeaves),
      A.leafAddr p = α i → A.leafAddr q = α j → p.1 + 1 ≠ q.1 ∧ q.1 + 1 ≠ p.1
theorem isLinearInterleavedAddrSeq_def (A : BinaryTree Unit) {k : ℕ} (α : Fin k → List Bool) :
    IsLinearInterleavedAddrSeq A α =
      ((∀ i : Fin k, α i ∈ A.leaves) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ (p q : Fin A.numLeaves),
          A.leafAddr p = α i → A.leafAddr q = α j → p.1 + 1 ≠ q.1 ∧ q.1 + 1 ≠ p.1) := rfl
@[grind =] theorem isLinearInterleavedAddrSeq_iff {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} :
    IsLinearInterleavedAddrSeq A α ↔
      (∀ i : Fin k, α i ∈ A.leaves) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ (p q : Fin A.numLeaves),
          A.leafAddr p = α i → A.leafAddr q = α j → p.1 + 1 ≠ q.1 ∧ q.1 + 1 ≠ p.1 := Iff.rfl

/-- Decidability of `IsLinearInterleavedAddrSeq`. -/
scoped instance instDecidableIsLinearInterleavedAddrSeq (A : BinaryTree Unit) {k : ℕ}
    (α : Fin k → List Bool) : Decidable (IsLinearInterleavedAddrSeq A α) :=
  decidable_of_iff
    ((∀ i : Fin k, α i ∈ A.leaves) ∧
      ∀ i j : Fin k, i ≠ j → ∀ p q : Fin A.numLeaves,
        A.leafAddr p = α i → A.leafAddr q = α j → p.1 + 1 ≠ q.1 ∧ q.1 + 1 ≠ p.1)
    ⟨fun h ↦ ⟨h.1, fun _ _ hij ↦ h.2 _ _ hij⟩, fun h ↦ ⟨h.1, fun _ _ hij ↦ h.2 hij⟩⟩

/-- Computable leaf-index lookup for an address `u` known to belong to `A.leaves`. -/
private def leafIdxOfAddr (A : BinaryTree Unit) (u : List Bool) : Fin A.numLeaves :=
  A.leafIdx (PiNat.prependWord u (fun _ ↦ false))

private lemma leafAddr_leafIdxOfAddr {A : BinaryTree Unit} {u : List Bool} (hu : u ∈ A.leaves) :
    A.leafAddr (leafIdxOfAddr A u) = u := by
  obtain ⟨p, rfl⟩ := mem_leaves_iff_exists_leafAddr.mp hu
  simp [leafIdxOfAddr]

private lemma strictMono_leafIdxOfAddr {A : BinaryTree Unit} {k : ℕ} {α : Fin k → List Bool}
    (hmem : ∀ i, α i ∈ A.leaves) (hord : IsOrderedAddrSeq α) :
    StrictMono fun i ↦ leafIdxOfAddr A (α i) := fun i j hij ↦ by
  rw [← A.addrLt_leafAddr_iff, leafAddr_leafIdxOfAddr (hmem i), leafAddr_leafIdxOfAddr (hmem j)]
  exact hord hij

/-- Index-level characterization of ordered, linearly interleaved sequences on `A`: `α` is ordered
and linearly interleaved on `A` if and only if it arises as `A.leafAddr ∘ p` for a strictly
monotone leaf-index map `p : Fin k → Fin A.numLeaves` whose consecutive indices differ by at least
`2`. -/
theorem isOrderedAddrSeq_and_isLinearInterleavedAddrSeq_iff {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} :
    IsOrderedAddrSeq α ∧ IsLinearInterleavedAddrSeq A α ↔
      ∃ p : Fin k → Fin A.numLeaves,
        (∀ i : Fin k, A.leafAddr (p i) = α i) ∧ StrictMono p ∧
          ∀ ⦃i j : Fin k⦄, i < j → (p i).1 + 2 ≤ (p j).1 := by
  constructor
  · rintro ⟨hord, hmem, hnonadj⟩
    let p : Fin k → Fin A.numLeaves := fun i ↦ leafIdxOfAddr A (α i)
    have hp : ∀ i, A.leafAddr (p i) = α i := fun i ↦ leafAddr_leafIdxOfAddr (hmem i)
    have hmono : StrictMono p := strictMono_leafIdxOfAddr hmem hord
    refine ⟨p, hp, hmono, fun i j hij ↦ ?_⟩
    have hlt : (p i).1 < (p j).1 := hmono hij
    have hne := (hnonadj hij.ne (p i) (p j) (hp i) (hp j)).1
    omega
  · rintro ⟨p, hp, hmono, hgap⟩
    have hord : IsOrderedAddrSeq α := fun i j hij ↦ by
      rw [← hp i, ← hp j, A.addrLt_leafAddr_iff]; exact hmono hij
    refine ⟨hord, fun i ↦ hp i ▸ A.leafAddr_mem_leaves (p i), fun i j hij p' q' hp' hq' ↦ ?_⟩
    obtain rfl : p' = p i := A.leafAddr_injective (hp'.trans (hp i).symm)
    obtain rfl : q' = p j := A.leafAddr_injective (hq'.trans (hp j).symm)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hgap hlt; omega
    · have := hgap hgt; omega

/-- A sequence `α : Fin k → List Bool` is **circularly interleaved** on a planar binary tree `A` if
every `α i` is a leaf address of `A` and, for every selected leaf `p` (`A.leafAddr p = α i`), both
its circular right neighbour `(p + 1) mod A.numLeaves` and its circular left neighbour
`(p + A.numLeaves - 1) mod A.numLeaves` have addresses outside the sequence `α`. -/
@[expose] def IsCircularInterleavedAddrSeq (A : BinaryTree Unit) {k : ℕ} (α : Fin k → List Bool) :
    Prop :=
  (∀ i : Fin k, α i ∈ A.leaves) ∧
    ∀ (i : Fin k) (p : Fin A.numLeaves), A.leafAddr p = α i →
      (∀ j : Fin k, A.leafAddr ⟨(p.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ ≠ α j) ∧
        (∀ j : Fin k,
          A.leafAddr ⟨(p.1 + A.numLeaves - 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ ≠ α j)
theorem isCircularInterleavedAddrSeq_def (A : BinaryTree Unit) {k : ℕ} (α : Fin k → List Bool) :
    IsCircularInterleavedAddrSeq A α = ((∀ i : Fin k, α i ∈ A.leaves) ∧
      ∀ (i : Fin k) (p : Fin A.numLeaves), A.leafAddr p = α i →
        (∀ j : Fin k, A.leafAddr ⟨(p.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ ≠ α j) ∧
          ∀ j : Fin k, A.leafAddr
            ⟨(p.1 + A.numLeaves - 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ ≠ α j) := rfl
@[grind =] theorem isCircularInterleavedAddrSeq_iff {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} :
    IsCircularInterleavedAddrSeq A α ↔ (∀ i : Fin k, α i ∈ A.leaves) ∧
      ∀ (i : Fin k) (p : Fin A.numLeaves), A.leafAddr p = α i →
        (∀ j : Fin k, A.leafAddr ⟨(p.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ ≠ α j) ∧
          ∀ j : Fin k, A.leafAddr
            ⟨(p.1 + A.numLeaves - 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ ≠ α j := Iff.rfl

/-- Decidability of `IsCircularInterleavedAddrSeq`. -/
scoped instance instDecidableIsCircularInterleavedAddrSeq (A : BinaryTree Unit) {k : ℕ}
    (α : Fin k → List Bool) : Decidable (IsCircularInterleavedAddrSeq A α) :=
  decidable_of_iff _ isCircularInterleavedAddrSeq_iff.symm

private lemma mod_pred_eq_iff_mod_succ_eq {N : ℕ} (p q : Fin N) :
    (p.1 + N - 1) % N = q.1 ↔ (q.1 + 1) % N = p.1 := by
  have hp := p.2; have hq := q.2
  rcases Nat.eq_zero_or_pos p.1 with hp0 | hp_pos
  · rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hq) with hq_last | hq_lt
    · simp [hq_last, show N - 1 + 1 = N by omega]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show p.1 + N - 1 = (p.1 - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    rcases eq_or_lt_of_le (show q.1 + 1 ≤ N by omega) with hq_last | hq_lt
    · rw [hq_last, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt hq_lt]; omega

/-- Every circularly interleaved leaf sequence on `A` is linearly interleaved on `A`. -/
theorem IsCircularInterleavedAddrSeq.isLinearInterleavedAddrSeq {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} (h : IsCircularInterleavedAddrSeq A α) :
    IsLinearInterleavedAddrSeq A α := by
  refine ⟨h.1, fun i j _ p q hp hq ↦ ⟨fun hpq ↦ ?_, fun hqp ↦ ?_⟩⟩
  · have hmod : (⟨(p.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ : Fin A.numLeaves) = q :=
      Fin.ext (by dsimp; rw [hpq, Nat.mod_eq_of_lt q.2])
    exact (h.2 i p hp).1 j (by rw [hmod, hq])
  · have hmod : (⟨(q.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ : Fin A.numLeaves) = p :=
      Fin.ext (by dsimp; rw [hqp, Nat.mod_eq_of_lt p.2])
    exact (h.2 j q hq).1 i (by rw [hmod, hp])

/-- When `2 ≤ k`, `IsCircularInterleavedAddrSeq A α` is equivalent to leaf membership together with
pairwise modular non-adjacency across distinct indices `i ≠ j`. -/
theorem isCircularInterleavedAddrSeq_iff_pairwise_of_two_le {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} (hk : 2 ≤ k) :
    IsCircularInterleavedAddrSeq A α ↔
      (∀ i : Fin k, α i ∈ A.leaves) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ (p q : Fin A.numLeaves),
          A.leafAddr p = α i → A.leafAddr q = α j →
            (p.1 + 1) % A.numLeaves ≠ q.1 ∧ (q.1 + 1) % A.numLeaves ≠ p.1 := by
  constructor
  · rintro ⟨hmem, hcirc⟩
    refine ⟨hmem, fun i j _ p q hp hq ↦ ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩⟩
    · have hfin : (⟨(p.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ : Fin A.numLeaves) = q :=
        Fin.ext hmod
      exact (hcirc i p hp).1 j (by rw [hfin, hq])
    · have hfin : (⟨(q.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ : Fin A.numLeaves) = p :=
        Fin.ext hmod
      exact (hcirc j q hq).1 i (by rw [hfin, hp])
  · rintro ⟨hmem, hpair⟩
    have htwo_leaves : 2 ≤ A.numLeaves := by
      let i₀ : Fin k := ⟨0, by omega⟩
      let i₁ : Fin k := ⟨1, by omega⟩
      have hne01 : i₀ ≠ i₁ := fun h ↦ by cases congrArg Fin.val h
      let p₀ := leafIdxOfAddr A (α i₀)
      let p₁ := leafIdxOfAddr A (α i₁)
      have hmod := (hpair hne01 p₀ p₁ (leafAddr_leafIdxOfAddr (hmem i₀))
        (leafAddr_leafIdxOfAddr (hmem i₁))).1
      by_contra hlt2
      have hN1 : A.numLeaves = 1 := by have := A.numLeaves_pos; omega
      have hp₀ : p₀.1 = 0 := by have := p₀.2; omega
      have hp₁ : p₁.1 = 0 := by have := p₁.2; omega
      exact hmod (by rw [hp₀, hp₁, hN1])
    have hstep : ∀ (a b : Fin k) (r s : Fin A.numLeaves),
        A.leafAddr r = α a → A.leafAddr s = α b → (r.1 + 1) % A.numLeaves ≠ s.1 := by
      intro a b r s hr hs hmod_eq
      rcases eq_or_ne a b with rfl | hab
      · obtain rfl : s = r := A.leafAddr_injective (hs.trans hr.symm)
        rcases eq_or_lt_of_le (show s.1 + 1 ≤ A.numLeaves by have := s.2; omega) with hlast | hlt
        · rw [hlast, Nat.mod_self] at hmod_eq; omega
        · rw [Nat.mod_eq_of_lt hlt] at hmod_eq; omega
      · exact (hpair hab r s hr hs).1 hmod_eq
    refine ⟨hmem, fun i p hp ↦ ⟨fun j heq ↦ ?_, fun j heq ↦ ?_⟩⟩
    · let q := leafIdxOfAddr A (α j)
      have hq := leafAddr_leafIdxOfAddr (hmem j)
      exact hstep i j p q hp hq (congrArg Fin.val (A.leafAddr_injective (heq.trans hq.symm)))
    · let q := leafIdxOfAddr A (α j)
      have hq := leafAddr_leafIdxOfAddr (hmem j)
      exact hstep j i q p hq hp ((mod_pred_eq_iff_mod_succ_eq p q).mp
        (congrArg Fin.val (A.leafAddr_injective (heq.trans hq.symm))))

/-- Any nonempty circularly interleaved sequence on `A` forces `2 ≤ A.numLeaves`. -/
theorem two_le_numLeaves_of_isCircularInterleavedAddrSeq {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} (hk : 0 < k) (hint : IsCircularInterleavedAddrSeq A α) :
    2 ≤ A.numLeaves := by
  let i₀ : Fin k := ⟨0, hk⟩
  let p := leafIdxOfAddr A (α i₀)
  have hp : A.leafAddr p = α i₀ := leafAddr_leafIdxOfAddr (hint.1 i₀)
  have hne := (hint.2 i₀ p hp).1 i₀
  by_contra hlt2
  have hN1 : A.numLeaves = 1 := by have := A.numLeaves_pos; omega
  have hp0 : p.1 = 0 := by have := p.2; omega
  have hfin : (⟨(p.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ : Fin A.numLeaves) = p :=
    Fin.ext (by dsimp; rw [hp0, hN1])
  exact hne (by rw [hfin, hp])

/-- Every injective circularly interleaved sequence of `k` leaves on `A` satisfies
`2 * k ≤ A.numLeaves` (each selected leaf `p i` and its circular right neighbour `(p i + 1) mod N`
are pairwise distinct across `Fin k ⊕ Fin k`). -/
theorem numLeaves_ge_two_mul_of_isCircularInterleavedAddrSeq {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} (hα : Function.Injective α)
    (hint : IsCircularInterleavedAddrSeq A α) : 2 * k ≤ A.numLeaves := by
  let p : Fin k → Fin A.numLeaves := fun i ↦ leafIdxOfAddr A (α i)
  have hp : ∀ i, A.leafAddr (p i) = α i := fun i ↦ leafAddr_leafIdxOfAddr (hint.1 i)
  have hp_inj : Function.Injective p := fun i j hij ↦
    hα ((hp i).symm.trans ((congrArg A.leafAddr hij).trans (hp j)))
  let succFin : Fin A.numLeaves → Fin A.numLeaves :=
    fun x ↦ ⟨(x.1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩
  have hsucc_inj : Function.Injective succFin := fun x y hxy ↦ by
    have hv : (x.1 + 1) % A.numLeaves = (y.1 + 1) % A.numLeaves := congrArg Fin.val hxy
    apply Fin.ext
    rcases eq_or_lt_of_le (show x.1 + 1 ≤ A.numLeaves by have := x.2; omega) with hx | hx <;>
      rcases eq_or_lt_of_le (show y.1 + 1 ≤ A.numLeaves by have := y.2; omega) with hy | hy
    · omega
    · rw [hx, Nat.mod_self, Nat.mod_eq_of_lt hy] at hv; omega
    · rw [hy, Nat.mod_self, Nat.mod_eq_of_lt hx] at hv; omega
    · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv; omega
  let f : Fin k ⊕ Fin k → Fin A.numLeaves
    | .inl i => p i
    | .inr i => succFin (p i)
  have hf_inj : Function.Injective f := by
    rintro (i | i) (j | j) heq
    · exact congrArg Sum.inl (hp_inj heq)
    · exact False.elim ((hint.2 j (p j) (hp j)).1 i
        ((congrArg A.leafAddr heq.symm).trans (hp i)))
    · exact False.elim ((hint.2 i (p i) (hp i)).1 j
        ((congrArg A.leafAddr heq).trans (hp j)))
    · exact congrArg Sum.inr (hp_inj (hsucc_inj heq))
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa [Nat.two_mul] using hcard

/-- Restricting or reindexing a circularly interleaved sequence along any map `f : Fin l → Fin k`
yields a circularly interleaved sequence on the same tree `A`. -/
theorem IsCircularInterleavedAddrSeq.comp {A : BinaryTree Unit} {l k : ℕ} {α : Fin k → List Bool}
    (hint : IsCircularInterleavedAddrSeq A α) (f : Fin l → Fin k) :
    IsCircularInterleavedAddrSeq A (α ∘ f) :=
  ⟨fun i ↦ hint.1 (f i), fun i p hp ↦
    ⟨fun j ↦ (hint.2 (f i) p hp).1 (f j), fun j ↦ (hint.2 (f i) p hp).2 (f j)⟩⟩


/-! ### 3. Endpoint stabilizers in $T$ and counterexample to literal left-to-right shaping -/


private lemma prependWord_const_eq_const {u : List Bool} {b : Bool} (hu : ∀ c ∈ u, c = b) :
    PiNat.prependWord u (fun _ ↦ b) = fun _ ↦ b :=
  PiNat.prependWord_eq_self (y := fun _ ↦ b) fun i hi ↦ (hu u[i] (List.getElem_mem hi)).symm

private lemma mkTreePair_smul_const_false (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    mkTreePair D R σ • (fun _ : ℕ ↦ false) =
      PiNat.prependWord (R.leafAddr (σ ⟨0, D.numLeaves_pos⟩)) (fun _ : ℕ ↦ false) := by
  let z : ℕ → Bool := fun _ ↦ false
  have hz_idx : D.leafIdx z = ⟨0, D.numLeaves_pos⟩ :=
    (D.mem_wordCylinder_leafAddr_iff _ _).mp D.const_false_mem_wordCylinder_leafAddr_zero
  have hz_tail : D.leafTail z = z := funext fun n ↦ D.leafTail_apply z n
  conv_lhs => change mkTreePair D R σ • z; rw [← D.prependWord_leafAddr_leafTail z, hz_idx, hz_tail]
  exact mkTreePair_smul_prependWord D R σ _ z

/-- Every element of `thompsonF` fixes the all-`false` sequence `fun _ ↦ false`. -/
theorem smul_const_false_of_mem_thompsonF {g : ThompsonGroupV} (hg : g ∈ thompsonF) :
    g • (fun _ : ℕ ↦ false) = fun _ : ℕ ↦ false := by
  obtain ⟨D, R, σ, hσ, rfl⟩ := mem_thompsonF_iff.mp hg
  have hσ0 : σ ⟨0, D.numLeaves_pos⟩ = ⟨0, R.numLeaves_pos⟩ :=
    Fin.ext (isOrderEquiv_iff.mp hσ ⟨0, D.numLeaves_pos⟩)
  rw [mkTreePair_smul_const_false, hσ0]
  exact prependWord_const_eq_const fun _ hc ↦ R.eq_false_of_mem_leafAddr_zero hc

/-- Every element of `thompsonF` fixes the all-`true` sequence `fun _ ↦ true`. -/
theorem smul_const_true_of_mem_thompsonF {g : ThompsonGroupV} (hg : g ∈ thompsonF) :
    g • (fun _ : ℕ ↦ true) = fun _ : ℕ ↦ true := by
  obtain ⟨D, R, σ, hσ, rfl⟩ := mem_thompsonF_iff.mp hg
  have hN : D.numLeaves = R.numLeaves := by simpa using Fintype.card_congr σ
  let o : ℕ → Bool := fun _ ↦ true
  let lastD : Fin D.numLeaves := ⟨D.numLeaves - 1, Nat.sub_lt D.numLeaves_pos Nat.one_pos⟩
  let lastR : Fin R.numLeaves := ⟨R.numLeaves - 1, Nat.sub_lt R.numLeaves_pos Nat.one_pos⟩
  have ho_idx : D.leafIdx o = lastD :=
    (D.mem_wordCylinder_leafAddr_iff _ _).mp D.const_true_mem_wordCylinder_leafAddr_last
  have ho_tail : D.leafTail o = o := funext fun n ↦ D.leafTail_apply o n
  have hσ_last : σ lastD = lastR := Fin.ext (by
    rw [isOrderEquiv_iff.mp hσ lastD]; dsimp [lastD, lastR]; omega)
  conv_lhs => change mkTreePair D R σ • o; rw [← D.prependWord_leafAddr_leafTail o, ho_idx, ho_tail]
  rw [mkTreePair_smul_prependWord, hσ_last]
  exact prependWord_const_eq_const fun _ hc ↦ R.eq_true_of_mem_leafAddr_last hc

/-- **Stabilizer characterization of $F$ in $T$**: an element `g : ThompsonGroupV` belongs to
`thompsonF` if and only if `g ∈ thompsonT` and `g` fixes `fun _ ↦ false`. -/
theorem mem_thompsonF_iff_mem_thompsonT_and_smul_const_false {g : ThompsonGroupV} :
    g ∈ thompsonF ↔ g ∈ thompsonT ∧ g • (fun _ : ℕ ↦ false) = fun _ : ℕ ↦ false := by
  refine ⟨fun hg ↦ ⟨thompsonF_le_thompsonT hg, smul_const_false_of_mem_thompsonF hg⟩, ?_⟩
  rintro ⟨hgT, hfix⟩
  obtain ⟨D, R, σ, hσ, rfl⟩ := mem_thompsonT_iff.mp hgT
  have hN : D.numLeaves = R.numLeaves := by simpa using Fintype.card_congr σ
  have hz_mem : (fun _ : ℕ ↦ false) ∈ PiNat.wordCylinder (R.leafAddr (σ ⟨0, D.numLeaves_pos⟩)) := by
    rw [← hfix, mkTreePair_smul_const_false]; exact PiNat.prependWord_mem_wordCylinder _ _
  have hσ0 : (σ ⟨0, D.numLeaves_pos⟩ : ℕ) = 0 := by
    have h1 := (R.mem_wordCylinder_leafAddr_iff _ _).mp hz_mem
    have h2 := (R.mem_wordCylinder_leafAddr_iff _ _).mp R.const_false_mem_wordCylinder_leafAddr_zero
    exact congrArg Fin.val (h1.symm.trans h2)
  rw [mkTreePair_mem_thompsonF_iff, isOrderEquiv_iff]
  obtain ⟨s, hs⟩ := isCyclicEquiv_iff.mp hσ
  have hs0 : s % R.numLeaves = 0 := by
    have h := hs ⟨0, D.numLeaves_pos⟩; rw [hσ0, Nat.zero_add] at h; exact h.symm
  intro i
  rw [hs i, Nat.add_mod, hs0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (hN ▸ i.2)]

/-- The four-leaf complete binary tree `(.nil △ .nil) △ (.nil △ .nil)` with leaf addresses
`00, 01, 10, 11`. -/
def fourLeafCompleteTree : BinaryTree Unit := (.nil △ .nil) △ (.nil △ .nil)
theorem fourLeafCompleteTree_def :
    fourLeafCompleteTree = (.nil △ .nil) △ (.nil △ .nil) := by rfl
@[simp, grind =] theorem numLeaves_fourLeafCompleteTree :
    fourLeafCompleteTree.numLeaves = 4 := by rfl
@[simp, grind =] theorem leaves_fourLeafCompleteTree :
    fourLeafCompleteTree.leaves =
      [[false, false], [false, true], [true, false], [true, true]] := by rfl

/-- The two-address sequence `(00, 11)` on `fourLeafCompleteTree`, witnessing that linear
interleaving does not exclude wrap-around circular adjacency between leaf `3` and leaf `0`. -/
def shapingCounterAlpha : Fin 2 → List Bool := ![[false, false], [true, true]]
theorem shapingCounterAlpha_def :
    shapingCounterAlpha = ![[false, false], [true, true]] := by rfl
@[simp, grind =] theorem shapingCounterAlpha_zero :
    shapingCounterAlpha 0 = [false, false] := by rfl
@[simp, grind =] theorem shapingCounterAlpha_one :
    shapingCounterAlpha 1 = [true, true] := by rfl

/-- The two-address sequence `(00, 10)` on `fourLeafCompleteTree`, which is both linearly and
circularly interleaved. -/
def shapingCounterBeta : Fin 2 → List Bool := ![[false, false], [true, false]]
theorem shapingCounterBeta_def :
    shapingCounterBeta = ![[false, false], [true, false]] := by rfl
@[simp, grind =] theorem shapingCounterBeta_zero :
    shapingCounterBeta 0 = [false, false] := by rfl
@[simp, grind =] theorem shapingCounterBeta_one :
    shapingCounterBeta 1 = [true, false] := by rfl

/-- `shapingCounterAlpha = (00, 11)` is strictly ordered left to right. -/
theorem isOrderedAddrSeq_shapingCounterAlpha : IsOrderedAddrSeq shapingCounterAlpha := by
  decide
/-- `shapingCounterAlpha = (00, 11)` is linearly interleaved on `fourLeafCompleteTree`. -/
theorem isLinearInterleavedAddrSeq_shapingCounterAlpha :
    IsLinearInterleavedAddrSeq fourLeafCompleteTree shapingCounterAlpha := by decide
/-- `shapingCounterAlpha = (00, 11)` is **not** circularly interleaved on `fourLeafCompleteTree`
(leaf `3` (`11`) and leaf `0` (`00`) are circular neighbours). -/
theorem not_isCircularInterleavedAddrSeq_shapingCounterAlpha :
    ¬ IsCircularInterleavedAddrSeq fourLeafCompleteTree shapingCounterAlpha := by decide
/-- `shapingCounterBeta = (00, 10)` is strictly ordered left to right. -/
theorem isOrderedAddrSeq_shapingCounterBeta : IsOrderedAddrSeq shapingCounterBeta := by
  decide
/-- `shapingCounterBeta = (00, 10)` is circularly interleaved on `fourLeafCompleteTree`. -/
theorem isCircularInterleavedAddrSeq_shapingCounterBeta :
    IsCircularInterleavedAddrSeq fourLeafCompleteTree shapingCounterBeta := by decide
/-- `shapingCounterBeta = (00, 10)` is linearly interleaved on `fourLeafCompleteTree`. -/
theorem isLinearInterleavedAddrSeq_shapingCounterBeta :
    IsLinearInterleavedAddrSeq fourLeafCompleteTree shapingCounterBeta :=
  isCircularInterleavedAddrSeq_shapingCounterBeta.isLinearInterleavedAddrSeq

/-- **Tree-independent refutation of literal left-to-right shaping**: no element `g ∈ thompsonT`
can act as prefix substitution sending `(00) w ↦ (00) w` and `(11) w ↦ (10) w` for all Cantor
tails `w : ℕ → Bool`. -/
theorem not_exists_thompsonT_smul_shapingCounter :
    ¬ ∃ g ∈ thompsonT, ∀ (i : Fin 2) (w : ℕ → Bool),
      g • PiNat.prependWord (shapingCounterAlpha i) w =
        PiNat.prependWord (shapingCounterBeta i) w := by
  rintro ⟨g, hgT, hsmul⟩
  have hfix0 : g • (fun _ : ℕ ↦ false) = fun _ : ℕ ↦ false := by
    have h0 := hsmul 0 (fun _ : ℕ ↦ false)
    have hconst : PiNat.prependWord [false, false] (fun _ : ℕ ↦ false) = fun _ : ℕ ↦ false :=
      prependWord_const_eq_const (by simp)
    simpa [hconst] using h0
  have hgF : g ∈ thompsonF :=
    mem_thompsonF_iff_mem_thompsonT_and_smul_const_false.mpr ⟨hgT, hfix0⟩
  have hfix1 : g • (fun _ : ℕ ↦ true) = fun _ : ℕ ↦ true := smul_const_true_of_mem_thompsonF hgF
  have h1 := hsmul 1 (fun _ : ℕ ↦ true)
  have hconst1 : PiNat.prependWord [true, true] (fun _ : ℕ ↦ true) = fun _ : ℕ ↦ true :=
    prependWord_const_eq_const (by simp)
  rw [shapingCounterAlpha_one, shapingCounterBeta_one, hconst1, hfix1] at h1
  have hbit := congrFun h1 1
  rw [PiNat.prependWord_apply_of_lt (by decide)] at hbit
  exact Bool.noConfusion hbit

/-- **Tree-pair refutation of literal left-to-right shaping**: although `shapingCounterAlpha` and
`shapingCounterBeta` are both ordered and linearly interleaved on `fourLeafCompleteTree`, there is
no tree pair `(D, R, τ)` representing an element of `thompsonT` that contains `shapingCounterAlpha`
among the leaves of `D`, `shapingCounterBeta` among the leaves of `R`, and sends each
`shapingCounterAlpha i` to `shapingCounterBeta i`. -/
theorem not_exists_thompsonT_treePair_shapingCounter :
    ¬ ∃ (D R : BinaryTree Unit) (τ : Fin D.numLeaves ≃ Fin R.numLeaves),
      mkTreePair D R τ ∈ thompsonT ∧
        ∀ i : Fin 2, ∃ (p : Fin D.numLeaves) (q : Fin R.numLeaves),
          D.leafAddr p = shapingCounterAlpha i ∧
            R.leafAddr q = shapingCounterBeta i ∧ τ p = q := by
  rintro ⟨D, R, τ, hT, hmap⟩
  refine not_exists_thompsonT_smul_shapingCounter ⟨mkTreePair D R τ, hT, fun i w ↦ ?_⟩
  obtain ⟨p, q, hp, hq, hτ⟩ := hmap i
  rw [← hp, mkTreePair_smul_prependWord, hτ, hq]

/-! ### 4. The repaired Interleaved Shaping Lemma for circularly interleaved sequences -/

private def circGap {k M : ℕ} (N : ℕ) (p : Fin k → Fin M) (r : Fin k) : ℕ :=
  if hr : r.1 + 1 < k then (p ⟨r.1 + 1, hr⟩).1 - (p r).1 - 1
  else (N - 1 - (p r).1) + (p ⟨0, r.pos⟩).1

private lemma strictMono_le_max {k N : ℕ} {p : Fin k → Fin N} (hp : StrictMono p)
    {r : Fin k} (hr : ¬ r.1 + 1 < k) (j : Fin k) : (p j).1 ≤ (p r).1 :=
  hp.monotone (Fin.le_def.mpr (by have := j.2; have := r.2; omega))

private lemma strictMono_zero_le {k N : ℕ} {p : Fin k → Fin N} (hp : StrictMono p)
    (j : Fin k) : (p ⟨0, j.pos⟩).1 ≤ (p j).1 :=
  hp.monotone (Fin.le_def.mpr (Nat.zero_le _))

private lemma circGap_pos_of_isCircularInterleaved {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} {p : Fin k → Fin A.numLeaves}
    (hp : ∀ i, A.leafAddr (p i) = α i) (hmono : StrictMono p)
    (hint : IsCircularInterleavedAddrSeq A α) (r : Fin k) :
    1 ≤ circGap A.numLeaves p r := by
  dsimp [circGap]; split_ifs with hr
  · have hlt : (p r).1 < (p ⟨r.1 + 1, hr⟩).1 := hmono (Nat.lt_succ_self r.1)
    have hne : r ≠ ⟨r.1 + 1, hr⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have := (hint.isLinearInterleavedAddrSeq.2 hne _ _ (hp r) (hp ⟨r.1 + 1, hr⟩)).1; omega
  · by_contra hzero
    have hpr_lt := (p r).2
    have hfin : (⟨((p r).1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩ :
        Fin A.numLeaves) = p ⟨0, r.pos⟩ := Fin.ext (by
      dsimp; rw [show (p r).1 + 1 = A.numLeaves by omega, Nat.mod_self]; omega)
    exact (hint.2 r (p r) (hp r)).1 ⟨0, r.pos⟩ (by rw [hfin, hp ⟨0, r.pos⟩])

private lemma mod_succ_ne_of_circGap_pos {k N : ℕ} {p : Fin k → Fin N}
    (hmono : StrictMono p) (hpos : ∀ r : Fin k, 1 ≤ circGap N p r) (i j : Fin k) :
    ((p i).1 + 1) % N ≠ (p j).1 := by
  have hgap := hpos i; dsimp [circGap] at hgap
  by_cases hi : i.1 + 1 < k
  · rw [dite_eq_left hi] at hgap
    have := (p ⟨i.1 + 1, hi⟩).2
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases le_or_gt j i with hji | hij
    · have := hmono.monotone hji; change (p j).1 ≤ (p i).1 at this; omega
    · have := hmono.monotone (show (⟨i.1 + 1, hi⟩ : Fin k) ≤ j from Fin.le_def.mpr hij)
      change (p ⟨i.1 + 1, hi⟩).1 ≤ (p j).1 at this; omega
  · rw [dite_eq_right hi] at hgap
    have := (p i).2; have := strictMono_le_max hmono hi j; have := strictMono_zero_le hmono j
    rcases eq_or_lt_of_le (show (p i).1 + 1 ≤ N by omega) with hlast | hlt
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt hlt]; omega

private lemma isCircularInterleaved_of_circGap_pos {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} {p : Fin k → Fin A.numLeaves}
    (hp : ∀ i, A.leafAddr (p i) = α i) (hmono : StrictMono p)
    (hpos : ∀ r : Fin k, 1 ≤ circGap A.numLeaves p r) :
    IsCircularInterleavedAddrSeq A α := by
  refine ⟨fun i ↦ hp i ▸ A.leafAddr_mem_leaves (p i), fun i q hq ↦ ?_⟩
  obtain rfl : q = p i := A.leafAddr_injective (hq.trans (hp i).symm)
  exact ⟨fun j heq ↦ mod_succ_ne_of_circGap_pos hmono hpos i j
      (congrArg Fin.val (A.leafAddr_injective (heq.trans (hp j).symm))),
    fun j heq ↦ mod_succ_ne_of_circGap_pos hmono hpos j i
      ((mod_pred_eq_iff_mod_succ_eq (p i) (p j)).mp
        (congrArg Fin.val (A.leafAddr_injective (heq.trans (hp j).symm))))⟩
private lemma exists_splitLeaf_inc_circGap {A : BinaryTree Unit} {k : ℕ}
    {α : Fin k → List Bool} {p : Fin k → Fin A.numLeaves}
    (hp : ∀ i, A.leafAddr (p i) = α i) (hmono : StrictMono p)
    (hint : IsCircularInterleavedAddrSeq A α) (r₀ : Fin k) :
    ∃ (u : Fin A.numLeaves) (p' : Fin k → Fin (A.splitLeaf u).numLeaves),
      (∀ i : Fin k, (A.splitLeaf u).leafAddr (p' i) = α i) ∧
      StrictMono p' ∧
      IsCircularInterleavedAddrSeq (A.splitLeaf u) α ∧
      circGap (A.splitLeaf u).numLeaves p' r₀ = circGap A.numLeaves p r₀ + 1 ∧
      ∀ s : Fin k, s ≠ r₀ →
        circGap (A.splitLeaf u).numLeaves p' s = circGap A.numLeaves p s := by
  let u : Fin A.numLeaves := ⟨((p r₀).1 + 1) % A.numLeaves, Nat.mod_lt _ A.numLeaves_pos⟩
  have hu_ne : ∀ i : Fin k, p i ≠ u := fun i hiu ↦
    (hint.2 r₀ (p r₀) (hp r₀)).1 i ((congrArg A.leafAddr hiu.symm).trans (hp i))
  let p' : Fin k → Fin (A.splitLeaf u).numLeaves := fun i ↦
    ⟨if (p i).1 < u.1 then (p i).1 else (p i).1 + 1, by
      rw [A.numLeaves_splitLeaf]; have := (p i).2; split_ifs <;> omega⟩
  have hp' : ∀ i : Fin k, (A.splitLeaf u).leafAddr (p' i) = α i := fun i ↦ by
    have hne_val : (p i).1 ≠ u.1 := Fin.val_ne_iff.mpr (hu_ne i)
    by_cases hlt : (p i).1 < u.1
    · rw [A.leafAddr_splitLeaf_of_lt (show (p' i).1 < u.1 by simp [p', hlt])]
      simpa [p', hlt] using hp i
    · have hgt : u.1 + 1 < (p' i).1 := by dsimp [p']; rw [ite_eq_right hlt]; omega
      rw [A.leafAddr_splitLeaf_of_gt hgt]
      simpa [p', hlt] using hp i
  have hmono' : StrictMono p' := fun i j hij ↦ by
    have hlt : (p i).1 < (p j).1 := hmono hij
    change (p' i).1 < (p' j).1; dsimp [p']; split_ifs <;> omega
  have hgap_formula : ∀ s : Fin k,
      circGap (A.splitLeaf u).numLeaves p' s =
        if s = r₀ then circGap A.numLeaves p s + 1 else circGap A.numLeaves p s := by
    intro s
    have hN_split := A.numLeaves_splitLeaf u
    by_cases hr₀ : r₀.1 + 1 < k
    · have hpr₀_lt : (p r₀).1 < (p ⟨r₀.1 + 1, hr₀⟩).1 := hmono (Nat.lt_succ_self r₀.1)
      have hpr₀1_lt := (p ⟨r₀.1 + 1, hr₀⟩).2
      have hu_val : u.1 = (p r₀).1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hu_lt_next : u.1 < (p ⟨r₀.1 + 1, hr₀⟩).1 := by
        have hne : (p ⟨r₀.1 + 1, hr₀⟩).1 ≠ u.1 := Fin.val_ne_iff.mpr (hu_ne ⟨r₀.1 + 1, hr₀⟩)
        omega
      have hp'_le : ∀ j : Fin k, j ≤ r₀ → (p' j).1 = (p j).1 := fun j hj ↦ by
        have : (p j).1 ≤ (p r₀).1 := hmono.monotone hj
        dsimp [p']; rw [ite_eq_left (by omega)]
      have hp'_gt : ∀ j : Fin k, r₀ < j → (p' j).1 = (p j).1 + 1 := fun j hj ↦ by
        have hj' : (⟨r₀.1 + 1, hr₀⟩ : Fin k) ≤ j := Fin.le_def.mpr hj
        have : (p ⟨r₀.1 + 1, hr₀⟩).1 ≤ (p j).1 := hmono.monotone hj'
        dsimp [p']; rw [ite_eq_right (by omega)]
      by_cases hs : s.1 + 1 < k
      · dsimp [circGap]; rw [dite_eq_left hs, dite_eq_left hs]
        rcases lt_trichotomy s r₀ with hsr₀ | rfl | hr₀s
        · have hs1_le : (⟨s.1 + 1, hs⟩ : Fin k) ≤ r₀ := Fin.le_def.mpr hsr₀
          rw [ite_eq_right hsr₀.ne, hp'_le s hsr₀.le, hp'_le ⟨s.1 + 1, hs⟩ hs1_le]
        · rw [ite_eq_left rfl, hp'_le s le_rfl,
            hp'_gt ⟨s.1 + 1, hs⟩ (show s < ⟨s.1 + 1, hs⟩ from Nat.lt_succ_self s.1)]
          omega
        · have hs1_gt : r₀ < (⟨s.1 + 1, hs⟩ : Fin k) :=
            lt_trans hr₀s (Nat.lt_succ_self s.1)
          rw [ite_eq_right hr₀s.ne', hp'_gt s hr₀s, hp'_gt ⟨s.1 + 1, hs⟩ hs1_gt]; omega
      · have hs_ne : s ≠ r₀ := fun h ↦ hs (h ▸ hr₀)
        have hr₀_lt_s : r₀ < s := Fin.lt_def.mpr (by have := s.2; omega)
        have h0_le_r₀ : (⟨0, s.pos⟩ : Fin k) ≤ r₀ := Fin.le_def.mpr (Nat.zero_le _)
        dsimp [circGap]; rw [dite_eq_right hs, dite_eq_right hs, ite_eq_right hs_ne,
          hp'_gt s hr₀_lt_s, hp'_le ⟨0, s.pos⟩ h0_le_r₀]
        have := (p s).2; omega
    · have hpr₀_lt := (p r₀).2
      have hδ : ∃ δ ≤ 1, (∀ j : Fin k, (p' j).1 = (p j).1 + δ) ∧
          (δ = 1 → (p r₀).1 + 1 = A.numLeaves) := by
        rcases eq_or_lt_of_le (show (p r₀).1 + 1 ≤ A.numLeaves by omega) with hlast | hlt_N
        · have hu_val : u.1 = 0 := by dsimp [u]; rw [hlast, Nat.mod_self]
          have hne : (p ⟨0, r₀.pos⟩).1 ≠ u.1 := Fin.val_ne_iff.mpr (hu_ne ⟨0, r₀.pos⟩)
          refine ⟨1, le_rfl, fun j ↦ ?_, fun _ ↦ hlast⟩
          have := strictMono_zero_le hmono j; dsimp [p']; rw [ite_eq_right (by omega)]
        · have hu_val : u.1 = (p r₀).1 + 1 := Nat.mod_eq_of_lt hlt_N
          refine ⟨0, Nat.zero_le 1, fun j ↦ ?_, by simp⟩
          have := strictMono_le_max hmono hr₀ j; dsimp [p']; rw [ite_eq_left (by omega)]
      obtain ⟨δ, hδ_le, hp'_all, hδ_last⟩ := hδ
      by_cases hs : s.1 + 1 < k
      · have hs_ne : s ≠ r₀ := fun h ↦ hr₀ (h ▸ hs)
        dsimp [circGap]; rw [dite_eq_left hs, dite_eq_left hs, ite_eq_right hs_ne,
          hp'_all s, hp'_all ⟨s.1 + 1, hs⟩]; omega
      · obtain rfl : s = r₀ := Fin.ext (by have := s.2; have := r₀.2; omega)
        dsimp [circGap]; rw [dite_eq_right hr₀, dite_eq_right hr₀, ite_eq_left rfl,
          hp'_all s, hp'_all ⟨0, s.pos⟩]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hδ_le with rfl | rfl
        · omega
        · have := hδ_last rfl; omega
  have hpos' : ∀ s : Fin k, 1 ≤ circGap (A.splitLeaf u).numLeaves p' s := fun s ↦ by
    have hpos_s := circGap_pos_of_isCircularInterleaved hp hmono hint s
    rw [hgap_formula s]; split_ifs <;> omega
  exact ⟨u, p', hp', hmono', isCircularInterleaved_of_circGap_pos hp' hmono' hpos',
    by rw [hgap_formula r₀, ite_eq_left rfl], fun s hs ↦ by rw [hgap_formula s, ite_eq_right hs]⟩

private lemma exists_refinement_with_circGap {k : ℕ} (target : Fin k → ℕ) {α : Fin k → List Bool} :
    ∀ (deficit : ℕ) (A : BinaryTree Unit) (p : Fin k → Fin A.numLeaves),
      (∀ i : Fin k, A.leafAddr (p i) = α i) →
      StrictMono p →
      IsCircularInterleavedAddrSeq A α →
      (∀ r : Fin k, circGap A.numLeaves p r ≤ target r) →
      ∑ r : Fin k, (target r - circGap A.numLeaves p r) = deficit →
      ∃ (D : BinaryTree Unit) (p' : Fin k → Fin D.numLeaves),
        BinaryTree.IsRefinement A D ∧
        (∀ i : Fin k, D.leafAddr (p' i) = α i) ∧
        StrictMono p' ∧
        ∀ r : Fin k, circGap D.numLeaves p' r = target r
  | 0, A, p, hp, hmono, _, hle, hsum => by
    refine ⟨A, p, BinaryTree.IsRefinement.refl A, hp, hmono, fun r ↦ ?_⟩
    have hzero := Finset.sum_eq_zero_iff.mp hsum r (Finset.mem_univ r)
    have := hle r; omega
  | n + 1, A, p, hp, hmono, hint, hle, hsum => by
    have hex : ∃ r₀ ∈ (Finset.univ : Finset (Fin k)),
        0 < target r₀ - circGap A.numLeaves p r₀ := by
      by_contra! hall
      have h0 := Finset.sum_eq_zero fun r hr ↦ Nat.eq_zero_of_le_zero (hall r hr)
      omega
    obtain ⟨r₀, _, hr₀_pos⟩ := hex
    obtain ⟨u, p₁, hp₁, hmono₁, hint₁, hgap_r₀, hgap_ne⟩ :=
      exists_splitLeaf_inc_circGap hp hmono hint r₀
    have hle₁ : ∀ r : Fin k, circGap (A.splitLeaf u).numLeaves p₁ r ≤ target r := fun r ↦ by
      rcases eq_or_ne r r₀ with rfl | hne <;> [rw [hgap_r₀]; rw [hgap_ne r hne]] <;>
        [omega; exact hle r]
    have hsum₁ : ∑ r : Fin k, (target r - circGap (A.splitLeaf u).numLeaves p₁ r) = n := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at hsum ⊢
      have herase := Finset.sum_congr (s₁ := Finset.univ.erase r₀) rfl fun r hr ↦
        congrArg (target r - ·) (hgap_ne r (Finset.ne_of_mem_erase hr))
      rw [herase, hgap_r₀]; omega
    obtain ⟨D, p', href, hp', hmono', htarget⟩ :=
      exists_refinement_with_circGap target n (A.splitLeaf u) p₁ hp₁ hmono₁ hint₁ hle₁ hsum₁
    exact ⟨D, p', (A.isRefinement_splitLeaf u).trans href, hp', hmono', htarget⟩

private lemma offset_eq_of_circGap_eq {k N M : ℕ} (hk : 0 < k) {p : Fin k → Fin N}
    {q : Fin k → Fin M} (hp : StrictMono p) (hq : StrictMono q)
    (hgap : ∀ r : Fin k, circGap N p r = circGap M q r) :
    ∀ (m : ℕ) (hm : m < k),
      (p ⟨m, hm⟩).1 + (q ⟨0, hk⟩).1 = (q ⟨m, hm⟩).1 + (p ⟨0, hk⟩).1
  | 0, _ => Nat.add_comm _ _
  | m + 1, hm => by
    have ih := offset_eq_of_circGap_eq hk hp hq hgap m (Nat.lt_of_succ_lt hm)
    have hlt_p : (p ⟨m, Nat.lt_of_succ_lt hm⟩).1 < (p ⟨m + 1, hm⟩).1 := hp (Nat.lt_succ_self m)
    have hlt_q : (q ⟨m, Nat.lt_of_succ_lt hm⟩).1 < (q ⟨m + 1, hm⟩).1 := hq (Nat.lt_succ_self m)
    have hgm := hgap ⟨m, Nat.lt_of_succ_lt hm⟩
    dsimp [circGap] at hgm; rw [dite_eq_left hm, dite_eq_left hm] at hgm; omega

private def rotFin {N : ℕ} (hN : 0 < N) (s : ℕ) : Fin N ≃ Fin N where
  toFun i := ⟨(i.1 + s) % N, Nat.mod_lt _ hN⟩
  invFun j := ⟨(j.1 + (N - s % N)) % N, Nat.mod_lt _ hN⟩
  left_inv i := Fin.ext <| by
    have hsum : s + (N - s % N) = N + N * (s / N) := by
      have := Nat.div_add_mod s N; have := Nat.mod_lt s hN; omega
    dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc, hsum, ← Nat.add_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv j := Fin.ext <| by
    have hsum : N - s % N + s = N + N * (s / N) := by
      have := Nat.div_add_mod s N; have := Nat.mod_lt s hN; omega
    dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc, hsum, ← Nat.add_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private def cyclicShiftEquiv {N M : ℕ} (hNM : N = M) (hN : 0 < N) (shift : ℕ) : Fin N ≃ Fin M :=
  (rotFin hN shift).trans (finCongr hNM)

private lemma isCyclicEquiv_cyclicShiftEquiv {N M : ℕ} (hNM : N = M) (hN : 0 < N) (shift : ℕ) :
    IsCyclicEquiv (cyclicShiftEquiv hNM hN shift) := by
  subst hNM; exact isCyclicEquiv_iff.mpr ⟨shift, fun _ ↦ rfl⟩

private lemma exists_strictMono_leafAddr {A : BinaryTree Unit} {k : ℕ} {α : Fin k → List Bool}
    (hord : IsOrderedAddrSeq α) (hmem : ∀ i : Fin k, α i ∈ A.leaves) :
    ∃ p : Fin k → Fin A.numLeaves, (∀ i : Fin k, A.leafAddr (p i) = α i) ∧ StrictMono p := by
  let p : Fin k → Fin A.numLeaves := fun i ↦ A.leafIdx (PiNat.prependWord (α i) (fun _ ↦ false))
  have hp : ∀ i : Fin k, A.leafAddr (p i) = α i := fun i ↦ by
    obtain ⟨q, hq⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp (hmem i); simp [p, ← hq]
  exact ⟨p, hp, fun i j hij ↦ by rw [← A.addrLt_leafAddr_iff, hp i, hp j]; exact hord hij⟩

/-- **Refinement form of the Interleaved Shaping Lemma**: given ordered, circularly interleaved
$k$-tuples `α` on `A` and `β` on `B`, there exist tree refinements `D` of `A` and `R` of `B` and a
leaf bijection `τ : Fin D.numLeaves ≃ Fin R.numLeaves` such that `mkTreePair D R τ ∈ thompsonT` and
every `α i` (still a leaf of `D`) is mapped by `τ` to `β i` (still a leaf of `R`). -/
theorem exists_thompsonT_refinement_treePair_of_circularInterleaved {k : ℕ}
    {A B : BinaryTree Unit} {α β : Fin k → List Bool} (hα_ord : IsOrderedAddrSeq α)
    (hα_int : IsCircularInterleavedAddrSeq A α) (hβ_ord : IsOrderedAddrSeq β)
    (hβ_int : IsCircularInterleavedAddrSeq B β) :
    ∃ (D R : BinaryTree Unit) (τ : Fin D.numLeaves ≃ Fin R.numLeaves),
      BinaryTree.IsRefinement A D ∧
        BinaryTree.IsRefinement B R ∧
        mkTreePair D R τ ∈ thompsonT ∧
        ∀ i : Fin k, ∃ (p : Fin D.numLeaves) (q : Fin R.numLeaves),
          D.leafAddr p = α i ∧ R.leafAddr q = β i ∧ τ p = q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨A.supTree B, A.supTree B, Equiv.refl _, A.isRefinement_supTree_left B,
      A.isRefinement_supTree_right B, mkTreePair_mem_thompsonT_iff.mpr (isCyclicEquiv_refl _),
      fun i ↦ i.elim0⟩
  · obtain ⟨p₀, hp₀, hp₀_mono⟩ := exists_strictMono_leafAddr hα_ord hα_int.1
    obtain ⟨q₀, hq₀, hq₀_mono⟩ := exists_strictMono_leafAddr hβ_ord hβ_int.1
    let target : Fin k → ℕ :=
      fun r ↦ max (circGap A.numLeaves p₀ r) (circGap B.numLeaves q₀ r)
    obtain ⟨D, p, hAD, hp, hp_mono, hp_gap⟩ :=
      exists_refinement_with_circGap target _ A p₀ hp₀ hp₀_mono hα_int
        (fun r ↦ le_max_left _ _) rfl
    obtain ⟨R, q, hBR, hq, hq_mono, hq_gap⟩ :=
      exists_refinement_with_circGap target _ B q₀ hq₀ hq₀_mono hβ_int
        (fun r ↦ le_max_right _ _) rfl
    have hgap_eq : ∀ r : Fin k, circGap D.numLeaves p r = circGap R.numLeaves q r :=
      fun r ↦ (hp_gap r).trans (hq_gap r).symm
    have hoff : ∀ i : Fin k, (p i).1 + (q ⟨0, hk⟩).1 = (q i).1 + (p ⟨0, hk⟩).1 :=
      fun ⟨m, hm⟩ ↦ offset_eq_of_circGap_eq hk hp_mono hq_mono hgap_eq m hm
    let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hlast_not : ¬ lastIdx.1 + 1 < k := by dsimp [lastIdx]; omega
    have hwrap := hgap_eq lastIdx
    dsimp [circGap] at hwrap; rw [dite_eq_right hlast_not, dite_eq_right hlast_not] at hwrap
    have hNR : D.numLeaves = R.numLeaves := by
      have := hoff lastIdx; have := (p lastIdx).2; have := (q lastIdx).2
      have := strictMono_zero_le hp_mono lastIdx; have := strictMono_zero_le hq_mono lastIdx
      change (D.numLeaves - 1 - (p lastIdx).1) + (p ⟨0, hk⟩).1 =
        (R.numLeaves - 1 - (q lastIdx).1) + (q ⟨0, hk⟩).1 at hwrap
      omega
    let shift : ℕ := D.numLeaves - (p ⟨0, hk⟩).1 + (q ⟨0, hk⟩).1
    let τ : Fin D.numLeaves ≃ Fin R.numLeaves := cyclicShiftEquiv hNR D.numLeaves_pos shift
    refine ⟨D, R, τ, hAD, hBR,
      mkTreePair_mem_thompsonT_iff.mpr (isCyclicEquiv_cyclicShiftEquiv hNR D.numLeaves_pos shift),
      fun i ↦ ⟨p i, q i, hp i, hq i, ?_⟩⟩
    apply Fin.ext; dsimp [τ, cyclicShiftEquiv, rotFin]
    have hsum_i : (p i).1 + shift = (q i).1 + D.numLeaves := by
      have := hoff i; have := (p ⟨0, hk⟩).2; dsimp [shift]; omega
    rw [hsum_i, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (q i).2; omega)]

/-- **The Interleaved Shaping Lemma**: for any ordered, circularly interleaved sequences
`α : Fin k → List Bool` on `A` and `β : Fin k → List Bool` on `B`, there exist planar binary trees
`D` and `R` and a leaf bijection `τ : Fin D.numLeaves ≃ Fin R.numLeaves` representing an element
`mkTreePair D R τ ∈ thompsonT` such that every `α i` is a leaf address of `D`, every `β i` is a
leaf address of `R`, and `τ` sends the leaf of `α i` to the leaf of `β i`. -/
theorem exists_thompsonT_treePair_of_circularInterleaved {k : ℕ} {A B : BinaryTree Unit}
    {α β : Fin k → List Bool} (hα_ord : IsOrderedAddrSeq α)
    (hα_int : IsCircularInterleavedAddrSeq A α) (hβ_ord : IsOrderedAddrSeq β)
    (hβ_int : IsCircularInterleavedAddrSeq B β) :
    ∃ (D R : BinaryTree Unit) (τ : Fin D.numLeaves ≃ Fin R.numLeaves),
      mkTreePair D R τ ∈ thompsonT ∧
        ∀ i : Fin k, ∃ (p : Fin D.numLeaves) (q : Fin R.numLeaves),
          D.leafAddr p = α i ∧ R.leafAddr q = β i ∧ τ p = q := by
  obtain ⟨D, R, τ, _, _, hT, hmap⟩ :=
    exists_thompsonT_refinement_treePair_of_circularInterleaved hα_ord hα_int hβ_ord hβ_int
  exact ⟨D, R, τ, hT, hmap⟩

/-- **Cantor-action form of the Interleaved Shaping Lemma**: for any ordered, circularly
interleaved sequences `α` on `A` and `β` on `B`, there exists `g ∈ thompsonT` acting as the prefix
substitution `g • PiNat.prependWord (α i) w = PiNat.prependWord (β i) w` for every `i : Fin k` and
every tail `w : ℕ → Bool`. -/
theorem exists_thompsonT_smul_prependWord_of_circularInterleaved {k : ℕ}
    {A B : BinaryTree Unit} {α β : Fin k → List Bool}
    (hα_ord : IsOrderedAddrSeq α) (hα_int : IsCircularInterleavedAddrSeq A α)
    (hβ_ord : IsOrderedAddrSeq β) (hβ_int : IsCircularInterleavedAddrSeq B β) :
    ∃ g ∈ thompsonT, ∀ (i : Fin k) (w : ℕ → Bool),
      g • PiNat.prependWord (α i) w = PiNat.prependWord (β i) w := by
  obtain ⟨D, R, τ, hT, hmap⟩ :=
    exists_thompsonT_treePair_of_circularInterleaved hα_ord hα_int hβ_ord hβ_int
  refine ⟨mkTreePair D R τ, hT, fun i w ↦ ?_⟩
  obtain ⟨p, q, hp, hq, hτ⟩ := hmap i
  rw [← hp, mkTreePair_smul_prependWord, hτ, hq]

/-- **Cone-image form of the Interleaved Shaping Lemma**: for any ordered, circularly interleaved
sequences `α` on `A` and `β` on `B`, there exists `g ∈ thompsonT` mapping each Cantor cone
`PiNat.wordCylinder (α i)` onto `PiNat.wordCylinder (β i)` while acting by prefix substitution on
each cone. -/
theorem exists_thompsonT_image_wordCylinder_of_circularInterleaved {k : ℕ}
    {A B : BinaryTree Unit} {α β : Fin k → List Bool}
    (hα_ord : IsOrderedAddrSeq α) (hα_int : IsCircularInterleavedAddrSeq A α)
    (hβ_ord : IsOrderedAddrSeq β) (hβ_int : IsCircularInterleavedAddrSeq B β) :
    ∃ g ∈ thompsonT, ∀ i : Fin k,
      (g : (ℕ → Bool) ≃ₜ (ℕ → Bool)) '' PiNat.wordCylinder (α i) =
        PiNat.wordCylinder (β i) := by
  obtain ⟨D, R, τ, hT, hmap⟩ :=
    exists_thompsonT_treePair_of_circularInterleaved hα_ord hα_int hβ_ord hβ_int
  refine ⟨mkTreePair D R τ, hT, fun i ↦ ?_⟩
  obtain ⟨p, q, hp, hq, hτ⟩ := hmap i
  rw [coe_mkTreePair, ← hp, image_treePairHomeomorph_wordCylinder, hτ, hq]

end Papers.arxiv_2409_12621
