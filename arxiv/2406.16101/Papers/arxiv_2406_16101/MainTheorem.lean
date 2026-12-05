module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zejun Huang and Zhenhua Lyu, "Extremal
   digraphs containing at most $t$ paths of length 2 with the same endpoints", arXiv:2406.16101
   (v1), https://arxiv.org/abs/2406.16101v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2406.16101/README.md.
-/

public import Papers.arxiv_2406_16101.CrucialLemma
public import Papers.arxiv_2406_16101.LowerBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Number and Structural Characterization for Parallel Two-Path-Free Digraphs

This module completes the formalization of Zejun Huang and Zhenhua Lyu, *Extremal digraphs
containing at most $t$ paths of length 2 with the same endpoints* (`arXiv:2406.16101v1`), combining
the constructive lower-bound families of `Papers.arxiv_2406_16101.LowerBound` with the structural
bootstrap analysis of `Papers.arxiv_2406_16101.CrucialLemma` to establish the exact extremal
structural lemma and the main Turán theorem for `Digraph.multiTwoPath (t + 1)` ($P_{t+1, 2}$):

1. **Exact extremal structural lemma for $D \in \mathrm{EX}(n, P_{t+1, 2})$**:
   Combining `arcCount_of_isStrictFreeExtremal` with `phiBound_le_extremalNumber_of_mainThreshold`
   upgrades `phiBound (Fintype.card V) t ≤ D.arcCount` to hold automatically for every strict-free
   extremal digraph `(multiTwoPath (t + 1)).IsStrictFreeExtremal D` with `2 ≤ t`,
   `mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree`, yielding
   `complementOutMax D v ≤ t` for all maximum-outdegree vertices `v`, exact maximum degree
   `maxTotalDegree D = (Fintype.card V + t + 1) / 2` (and real-ceiling form
   `(maxTotalDegree D : ℤ) = ⌈((Fintype.card V : ℝ) + t) / 2⌉`), and minimum reciprocity
   `≤ t + 1` among maximum-outdegree vertices (both via an explicit minimizing vertex and as a
   nonemptiness-guarded `sInf` bound).
2. **Sharp upper bound `extremalNumber n (multiTwoPath (t + 1)) ≤ turanBoundG n t` and main Turán
   theorem**:
   Using converse invariance `(multiTwoPath k).IsStrictFreeExtremal D.reverse ↔
   (multiTwoPath k).IsStrictFreeExtremal D` to reduce to `D.maxInDegree ≤ D.maxOutDegree`, cutting
   arcs across `outNeighborFinset D v` and its complement establishes `D.arcCount ≤ turanBoundG n t`
   and hence determines `extremalNumber n (multiTwoPath (t + 1))`:
   - in the odd-parity regime `Odd ⌊((n : ℝ) - t) / 2⌋` (`Odd ((n - t) / 2)`),
     `extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t` (with explicit extremal witnesses
     `lowerFamilyD2 n t` and `lowerFamilyD3 n t`);
   - in the even-parity regime `Even ⌊((n : ℝ) - t) / 2⌋` (`Even ((n - t) / 2)`),
     `extremalNumber n (multiTwoPath (t + 1)) ∈ {turanBoundG n t - 1, turanBoundG n t}`.
3. **Intended-domain joint non-vacuity and threshold evaluations**:
   At the exact minimum threshold `(t, n) = (2, 121)` for `t = 2`, we evaluate
   `extremalNumber 121 (multiTwoPath 3) = 3901`, prove that `lowerFamilyD3 121 2` is strict-free
   extremal, and exhibit a `121`-vertex extremal digraph `D : Digraph (Fin 121)` jointly inhabiting
   every hypothesis and conclusion of the crucial structural lemma (`D.arcCount = 3901`,
   `maxTotalDegree D = 62`, `complementOutMax ≤ 2`, minimum `reciprocityCount ≤ 3`); at
   `(t, n) = (2, 122)`, we deduce `extremalNumber 122 (multiTwoPath 3) = 3964 ∨
   extremalNumber 122 (multiTwoPath 3) = 3965`.

## Main declarations

- `Papers.arxiv_2406_16101.phiBound_le_arcCount_of_isStrictFreeExtremal`
- `Papers.arxiv_2406_16101.complementOutMax_le_of_isStrictFreeExtremal`,
  `Papers.arxiv_2406_16101.maxTotalDegree_eq_of_isStrictFreeExtremal`,
  `Papers.arxiv_2406_16101.maxTotalDegree_eq_intCeil_of_isStrictFreeExtremal`,
  `Papers.arxiv_2406_16101.exists_reciprocityCount_le_of_isStrictFreeExtremal`,
  `Papers.arxiv_2406_16101.sInf_reciprocityCount_maxTotalDegree_le`,
  `Papers.arxiv_2406_16101.crucial_lemma`, `Papers.arxiv_2406_16101.crucial_lemma_real`
- `Papers.arxiv_2406_16101.isStrictFreeExtremal_multiTwoPath_reverse_iff`,
  `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_le_turanBoundG`,
  `Papers.arxiv_2406_16101.arcCount_le_turanBoundG`,
  `Papers.arxiv_2406_16101.containsCopy_multiTwoPath_succ_of_turanBoundG_lt_arcCount`
- `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_odd`,
  `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_odd_floor`,
  `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_even`,
  `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_even_floor`,
  `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ`
- `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD2`,
  `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD3`,
  `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD1_of_conjecture`
- `Papers.arxiv_2406_16101.extremalNumber_121_multiTwoPath_three`,
  `Papers.arxiv_2406_16101.exists_extremal_fin_121_witness`,
  `Papers.arxiv_2406_16101.extremalNumber_122_multiTwoPath_three_mem`

## Source correspondence

- `pk20240623.tex` (`arXiv:2406.16101v1`):
  - Section 1, Theorem 2 (`\label{th1}`, lines 120–126) and Section 2, Proof of Theorem 2
    (lines 580–589):
    `Papers.arxiv_2406_16101.isStrictFreeExtremal_multiTwoPath_reverse_iff`,
    `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_le_turanBoundG`,
    `Papers.arxiv_2406_16101.arcCount_le_turanBoundG`,
    `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_odd`,
    `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_odd_floor`,
    `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_even`,
    `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_even_floor`,
    `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ`,
    `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD2`,
    `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD3`.
  - Section 2, Lemma 6 (`\label{le12}`, lines 276–284):
    `Papers.arxiv_2406_16101.phiBound_le_arcCount_of_isStrictFreeExtremal`,
    `Papers.arxiv_2406_16101.complementOutMax_le_of_isStrictFreeExtremal`,
    `Papers.arxiv_2406_16101.maxTotalDegree_eq_of_isStrictFreeExtremal`,
    `Papers.arxiv_2406_16101.maxTotalDegree_eq_intCeil_of_isStrictFreeExtremal`,
    `Papers.arxiv_2406_16101.exists_reciprocityCount_le_of_isStrictFreeExtremal`,
    `Papers.arxiv_2406_16101.sInf_reciprocityCount_maxTotalDegree_le`,
    `Papers.arxiv_2406_16101.crucial_lemma`, `Papers.arxiv_2406_16101.crucial_lemma_real`.
  - Section 2, concluding Remark (line 591): `Digraph.EvenParityTwoPathTuranConjecture`,
    `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD1_of_conjecture`.
-/

@[expose] public section

open Digraph Finset

namespace Papers.arxiv_2406_16101

/-! ### Section 1: Real Ceiling/Floor Helpers and Exact Extremal Crucial Lemma -/

section ArithmeticBridge

private lemma intCeil_add_div_two_real (n t : ℕ) :
    ⌈((n : ℝ) + t) / 2⌉ = (((n + t + 1) / 2 : ℕ) : ℤ) := by
  have hlo : 2 * (((n + t + 1) / 2 : ℕ) : ℤ) - 2 < (n : ℤ) + t := by omega
  have hhi : (n : ℤ) + t ≤ 2 * (((n + t + 1) / 2 : ℕ) : ℤ) := by omega
  refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
  · have hlo' : (2 : ℝ) * ((n + t + 1) / 2 : ℕ) - 2 < (n : ℝ) + t := by exact_mod_cast hlo
    rw [Int.cast_natCast]; linarith
  · have hhi' : (n : ℝ) + t ≤ (2 : ℝ) * ((n + t + 1) / 2 : ℕ) := by exact_mod_cast hhi
    rw [Int.cast_natCast]; linarith

private lemma intFloor_sub_div_two_real {n t : ℕ} (htn : t ≤ n) :
    ⌊((n : ℝ) - t) / 2⌋ = (((n - t) / 2 : ℕ) : ℤ) := by
  have hlo : 2 * (((n - t) / 2 : ℕ) : ℤ) ≤ (n : ℤ) - t := by omega
  have hhi : (n : ℤ) - t < 2 * (((n - t) / 2 : ℕ) : ℤ) + 2 := by omega
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · have hlo' : (2 : ℝ) * ((n - t) / 2 : ℕ) ≤ (n : ℝ) - t := by exact_mod_cast hlo
    rw [Int.cast_natCast]; linarith
  · have hhi' : (n : ℝ) - t < (2 : ℝ) * ((n - t) / 2 : ℕ) + 2 := by exact_mod_cast hhi
    rw [Int.cast_natCast]; linarith

private lemma odd_floor_sub_div_two_real_iff {n t : ℕ} (htn : t ≤ n) :
    Odd ⌊((n : ℝ) - t) / 2⌋ ↔ Odd ((n - t) / 2) := by
  rw [intFloor_sub_div_two_real htn, Int.odd_natCast]

private lemma even_floor_sub_div_two_real_iff {n t : ℕ} (htn : t ≤ n) :
    Even ⌊((n : ℝ) - t) / 2⌋ ↔ Even ((n - t) / 2) := by
  rw [intFloor_sub_div_two_real htn, Int.even_natCast]

private lemma exists_arc_multiTwoPath_succ (t : ℕ) :
    ∃ x y : Bool ⊕ Fin (t + 1), (multiTwoPath (t + 1)).Adj x y :=
  ⟨.inl false, .inr 0, (multiTwoPath_adj (t + 1) _ _).mpr (.inl ⟨rfl, 0, rfl⟩)⟩

end ArithmeticBridge

section CrucialLemmaExtremal

variable {V : Type*} [Fintype V]

/-- Every strict `multiTwoPath (t + 1)`-free extremal digraph `D` on `V` satisfying `2 ≤ t` and
`mainThreshold (Fintype.card V) t` has at least `phiBound (Fintype.card V) t` directed arcs. -/
theorem phiBound_le_arcCount_of_isStrictFreeExtremal {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D) :
    phiBound (Fintype.card V) t ≤ D.arcCount := by
  rw [arcCount_of_isStrictFreeExtremal hD]
  exact phiBound_le_extremalNumber_of_mainThreshold ht hth

/-- In a strict `multiTwoPath (t + 1)`-free extremal digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree`, every vertex `v` of
outdegree `maxTotalDegree D` has `reciprocityCount D v ≤ 2 * t`. -/
theorem reciprocityCount_le_two_mul_of_isStrictFreeExtremal {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    reciprocityCount D v ≤ 2 * t :=
  reciprocityCount_le_two_mul_of_phiBound_le ht hth hD.isLoopless hD.isFree
    (phiBound_le_arcCount_of_isStrictFreeExtremal ht hth hD) hdeg hv

/-- In a strict `multiTwoPath (t + 1)`-free extremal digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree`, every vertex `v` of
outdegree `maxTotalDegree D` satisfies `complementOutMax D v ≤ t`. -/
theorem complementOutMax_le_of_isStrictFreeExtremal {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) {v : V} (hv : D.outDegree v = maxTotalDegree D) :
    complementOutMax D v ≤ t :=
  complementOutMax_le_of_phiBound_le ht hth hD.isLoopless hD.isFree
    (phiBound_le_arcCount_of_isStrictFreeExtremal ht hth hD) hdeg hv

/-- In a strict `multiTwoPath (t + 1)`-free extremal digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree`, the maximum degree
`maxTotalDegree D` equals `(Fintype.card V + t + 1) / 2`. -/
theorem maxTotalDegree_eq_of_isStrictFreeExtremal {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    maxTotalDegree D = (Fintype.card V + t + 1) / 2 :=
  maxTotalDegree_eq_of_phiBound_le ht hth hD.isLoopless hD.isFree
    (phiBound_le_arcCount_of_isStrictFreeExtremal ht hth hD) hdeg

/-- Rational-ceiling form of `maxTotalDegree_eq_of_isStrictFreeExtremal`:
`maxTotalDegree D = ⌈((Fintype.card V : ℚ) + t) / 2⌉₊`. -/
theorem maxTotalDegree_eq_natCeil_of_isStrictFreeExtremal {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    maxTotalDegree D = ⌈((Fintype.card V : ℚ) + t) / 2⌉₊ :=
  maxTotalDegree_eq_natCeil_of_phiBound_le ht hth hD.isLoopless hD.isFree
    (phiBound_le_arcCount_of_isStrictFreeExtremal ht hth hD) hdeg

/-- Real-ceiling form of `maxTotalDegree_eq_of_isStrictFreeExtremal`:
`(maxTotalDegree D : ℤ) = ⌈((Fintype.card V : ℝ) + t) / 2⌉`. -/
theorem maxTotalDegree_eq_intCeil_of_isStrictFreeExtremal {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    (maxTotalDegree D : ℤ) = ⌈((Fintype.card V : ℝ) + t) / 2⌉ := by
  rw [maxTotalDegree_eq_of_isStrictFreeExtremal ht hth hD hdeg, intCeil_add_div_two_real]

/-- In a strict `multiTwoPath (t + 1)`-free extremal digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree`, there exists a vertex `v`
of outdegree `maxTotalDegree D` that minimizes `reciprocityCount D` among all vertices of outdegree
`maxTotalDegree D` and satisfies `reciprocityCount D v ≤ t + 1`. -/
theorem exists_reciprocityCount_le_of_isStrictFreeExtremal
    {D : Digraph V} {t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    ∃ v : V, D.outDegree v = maxTotalDegree D ∧
      (∀ u : V, D.outDegree u = maxTotalDegree D →
        reciprocityCount D v ≤ reciprocityCount D u) ∧
      reciprocityCount D v ≤ t + 1 :=
  (crucial_of_phiBound_le ht hth hD.isLoopless hD.isFree
    (phiBound_le_arcCount_of_isStrictFreeExtremal ht hth hD) hdeg).2.2

/-- Guarded infimum bound on `reciprocityCount D` across maximum-outdegree vertices: in a strict
`multiTwoPath (t + 1)`-free extremal digraph `D` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree`, the set
`{u : V | D.outDegree u = maxTotalDegree D}` is nonempty and the minimum of `reciprocityCount D`
on that set is at most `t + 1`. -/
theorem sInf_reciprocityCount_maxTotalDegree_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    {u : V | D.outDegree u = maxTotalDegree D}.Nonempty ∧
      sInf (reciprocityCount D '' {u : V | D.outDegree u = maxTotalDegree D}) ≤ t + 1 := by
  obtain ⟨v, hv, _, hv_le⟩ :=
    exists_reciprocityCount_le_of_isStrictFreeExtremal ht hth hD hdeg
  have hmem : reciprocityCount D v ∈
      reciprocityCount D '' {u : V | D.outDegree u = maxTotalDegree D} := ⟨v, hv, rfl⟩
  exact ⟨⟨v, hv⟩, (Nat.sInf_le hmem).trans hv_le⟩

/-- Combined structural characterization of strict `multiTwoPath (t + 1)`-free extremal digraphs `D`
satisfying `2 ≤ t`, `mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree`:
1. every vertex `v` with `D.outDegree v = maxTotalDegree D` has `complementOutMax D v ≤ t`;
2. `maxTotalDegree D = (Fintype.card V + t + 1) / 2`;
3. some vertex `v` of outdegree `maxTotalDegree D` minimizes `reciprocityCount D` among all
   maximum-outdegree vertices and satisfies `reciprocityCount D v ≤ t + 1`. -/
theorem crucial_lemma {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    (∀ v : V, D.outDegree v = maxTotalDegree D → complementOutMax D v ≤ t) ∧
      maxTotalDegree D = (Fintype.card V + t + 1) / 2 ∧
      ∃ v : V, D.outDegree v = maxTotalDegree D ∧
        (∀ u : V, D.outDegree u = maxTotalDegree D →
          reciprocityCount D v ≤ reciprocityCount D u) ∧
        reciprocityCount D v ≤ t + 1 :=
  crucial_of_phiBound_le ht hth hD.isLoopless hD.isFree
    (phiBound_le_arcCount_of_isStrictFreeExtremal ht hth hD) hdeg

/-- Real-threshold and real-ceiling formulation of `crucial_lemma` for strict
`multiTwoPath (t + 1)`-free extremal digraphs `D` with `2 ≤ t`,
`max (t^3 + 4 t^2 + 3 t + 4) (17 t^2 / 2 + 30 t + 27) ≤ |V|`, and
`D.maxInDegree ≤ D.maxOutDegree`. -/
theorem crucial_lemma_real {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hn : max ((t : ℝ) ^ 3 + 4 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 4)
      (17 * (t : ℝ) ^ 2 / 2 + 30 * (t : ℝ) + 27) ≤ (Fintype.card V : ℝ))
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    (∀ v : V, D.outDegree v = maxTotalDegree D → complementOutMax D v ≤ t) ∧
      (maxTotalDegree D : ℤ) = ⌈((Fintype.card V : ℝ) + t) / 2⌉ ∧
      ∃ v : V, D.outDegree v = maxTotalDegree D ∧
        (∀ u : V, D.outDegree u = maxTotalDegree D →
          reciprocityCount D v ≤ reciprocityCount D u) ∧
        reciprocityCount D v ≤ t + 1 := by
  have hth : mainThreshold (Fintype.card V) t := mainThreshold_iff_real.mpr hn
  obtain ⟨h1, _, h3⟩ := crucial_lemma ht hth hD hdeg
  exact ⟨h1, maxTotalDegree_eq_intCeil_of_isStrictFreeExtremal ht hth hD hdeg, h3⟩

end CrucialLemmaExtremal

/-! ### Section 2: Converse Reduction, Upper Bound, and Main Turán Theorem -/

section UpperBoundAndMainTheorem

/-- Reversing all arcs of a finite digraph `D` preserves and reflects strict
`multiTwoPath k`-free extremality. -/
@[simp] theorem isStrictFreeExtremal_multiTwoPath_reverse_iff {V : Type*} [Fintype V]
    {D : Digraph V} {k : ℕ} :
    (multiTwoPath k).IsStrictFreeExtremal D.reverse ↔
      (multiTwoPath k).IsStrictFreeExtremal D := by
  rw [← (multiTwoPathReverseIso k).isStrictFreeExtremal_iff_left, isStrictFreeExtremal_reverse_iff]

/-- Every strict `multiTwoPath (t + 1)`-free extremal digraph `D` on `V` satisfying `2 ≤ t`,
`mainThreshold (Fintype.card V) t`, and `D.maxInDegree ≤ D.maxOutDegree` has at most
`turanBoundG (Fintype.card V) t` directed arcs. -/
theorem arcCount_le_turanBoundG_of_isStrictFreeExtremal_of_ge {V : Type*} [Fintype V]
    {D : Digraph V} {t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold (Fintype.card V) t)
    (hD : (multiTwoPath (t + 1)).IsStrictFreeExtremal D)
    (hdeg : D.maxInDegree ≤ D.maxOutDegree) :
    D.arcCount ≤ turanBoundG (Fintype.card V) t := by
  classical
  let n := Fintype.card V
  have hn6 : t + 6 ≤ n := add_six_le_of_mainThreshold hth
  obtain ⟨_, hΔ, v, hv, _, hτ⟩ := crucial_lemma ht hth hD hdeg
  have hsplit := arcCount_eq_arcCountBetween_outNeighborFinset_add_compl D v
  have hV₁ := arcCountBetween_outNeighborFinset_univ_le hD.isLoopless hD.isFree v
  have hV₂ := arcCountBetween_univ_right_le_card_mul_maxTotalDegree D
    (Finset.univ \ outNeighborFinset D v)
  rw [card_outNeighborFinset_compl, hv] at hV₂
  have ht_mul : t * (n - 1) + (t + 1) = t * n + 1 := by
    have ht1 : t * (n - 1) + t = t * n := by
      calc t * (n - 1) + t = t * (n - 1) + t * 1 := by rw [mul_one]
        _ = t * (n - 1 + 1) := (mul_add _ _ _).symm
        _ = t * n := by congr 1; omega
    omega
  have hg := turanBoundG_eq_of_le (n := n) (t := t) (by omega)
  rw [← hΔ, mul_comm] at hg
  dsimp only [n] at *
  omega

/-- Sharp upper bound on the strict-digraph Turán number of `multiTwoPath (t + 1)`: for `2 ≤ t` and
`mainThreshold n t`, `extremalNumber n (multiTwoPath (t + 1)) ≤ turanBoundG n t`. -/
theorem extremalNumber_multiTwoPath_succ_le_turanBoundG {n t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold n t) :
    extremalNumber n (multiTwoPath (t + 1)) ≤ turanBoundG n t := by
  obtain ⟨D, hD⟩ := exists_isStrictFreeExtremal_of_arc (V := Fin n) (exists_arc_multiTwoPath_succ t)
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hth' : mainThreshold (Fintype.card (Fin n)) t := hcard.symm ▸ hth
  by_cases hdeg : D.maxInDegree ≤ D.maxOutDegree
  · have hle := arcCount_le_turanBoundG_of_isStrictFreeExtremal_of_ge ht hth' hD hdeg
    rwa [arcCount_of_isStrictFreeExtremal hD, hcard] at hle
  · have hDrev : (multiTwoPath (t + 1)).IsStrictFreeExtremal D.reverse :=
      isStrictFreeExtremal_multiTwoPath_reverse_iff.mpr hD
    have hdeg_rev : D.reverse.maxInDegree ≤ D.reverse.maxOutDegree := by
      rw [maxInDegree_reverse, maxOutDegree_reverse]; omega
    have hle := arcCount_le_turanBoundG_of_isStrictFreeExtremal_of_ge ht hth' hDrev hdeg_rev
    rwa [arcCount_of_isStrictFreeExtremal hDrev, hcard] at hle

/-- Every finite loopless `multiTwoPath (t + 1)`-free digraph `D` on `V` satisfying `2 ≤ t` and
`mainThreshold (Fintype.card V) t` has at most `turanBoundG (Fintype.card V) t` directed arcs. -/
theorem arcCount_le_turanBoundG {V : Type*} [Fintype V] {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold (Fintype.card V) t) (hloop : D.IsLoopless)
    (hfree : (multiTwoPath (t + 1)).IsFree D) :
    D.arcCount ≤ turanBoundG (Fintype.card V) t :=
  (arcCount_le_extremalNumber hloop hfree).trans
    (extremalNumber_multiTwoPath_succ_le_turanBoundG ht hth)

/-- Any finite loopless digraph `D` on `V` satisfying `2 ≤ t`, `mainThreshold (Fintype.card V) t`,
and `turanBoundG (Fintype.card V) t < D.arcCount` contains a copy of `multiTwoPath (t + 1)`. -/
theorem containsCopy_multiTwoPath_succ_of_turanBoundG_lt_arcCount {V : Type*} [Fintype V]
    {D : Digraph V} {t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold (Fintype.card V) t)
    (hloop : D.IsLoopless) (hlt : turanBoundG (Fintype.card V) t < D.arcCount) :
    (multiTwoPath (t + 1)).ContainsCopy D :=
  containsCopy_of_extremalNumber_lt_arcCount hloop
    ((extremalNumber_multiTwoPath_succ_le_turanBoundG ht hth).trans_lt hlt)

/-- Two-sided sandwich for `extremalNumber n (multiTwoPath (t + 1))` under `2 ≤ t` and
`mainThreshold n t`:
`phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1)) ≤ turanBoundG n t`. -/
theorem phiBound_le_and_extremalNumber_le_turanBoundG {n t : ℕ} (ht : 2 ≤ t)
    (hth : mainThreshold n t) :
    phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1)) ∧
      extremalNumber n (multiTwoPath (t + 1)) ≤ turanBoundG n t :=
  ⟨phiBound_le_extremalNumber_of_mainThreshold ht hth,
    extremalNumber_multiTwoPath_succ_le_turanBoundG ht hth⟩

/-- Exact strict-digraph Turán number of `multiTwoPath (t + 1)` in the odd-parity regime under
`mainThreshold n t`: when `2 ≤ t` and `Odd ((n - t) / 2)`,
`extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t`. -/
theorem extremalNumber_multiTwoPath_succ_of_odd {n t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold n t)
    (hodd : Odd ((n - t) / 2)) :
    extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t := by
  refine le_antisymm (extremalNumber_multiTwoPath_succ_le_turanBoundG ht hth) ?_
  simpa only [phiBound_of_odd hodd] using phiBound_le_extremalNumber_of_mainThreshold ht hth

/-- Real-threshold and integer-floor formulation of `extremalNumber_multiTwoPath_succ_of_odd`:
for `2 ≤ t`, `max (t^3 + 4 t^2 + 3 t + 4) (17 t^2 / 2 + 30 t + 27) ≤ n`, and
`Odd ⌊((n : ℝ) - t) / 2⌋`, `extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t`. -/
theorem extremalNumber_multiTwoPath_succ_of_odd_floor {n t : ℕ} (ht : 2 ≤ t)
    (hn : max ((t : ℝ) ^ 3 + 4 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 4)
      (17 * (t : ℝ) ^ 2 / 2 + 30 * (t : ℝ) + 27) ≤ (n : ℝ))
    (hodd : Odd ⌊((n : ℝ) - t) / 2⌋) :
    extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t := by
  have hth : mainThreshold n t := mainThreshold_iff_real.mpr hn
  have htn : t ≤ n := by have := add_six_le_of_mainThreshold hth; omega
  exact extremalNumber_multiTwoPath_succ_of_odd ht hth
    ((odd_floor_sub_div_two_real_iff htn).mp hodd)

/-- Two-value determination of `extremalNumber n (multiTwoPath (t + 1))` in the even-parity regime
under `mainThreshold n t`: when `2 ≤ t` and `Even ((n - t) / 2)`,
`extremalNumber n (multiTwoPath (t + 1)) ∈ {turanBoundG n t - 1, turanBoundG n t}`. -/
theorem extremalNumber_multiTwoPath_succ_of_even {n t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold n t)
    (heven : Even ((n - t) / 2)) :
    extremalNumber n (multiTwoPath (t + 1)) ∈
      ({turanBoundG n t - 1, turanBoundG n t} : Set ℕ) := by
  have hlo : turanBoundG n t - 1 ≤ extremalNumber n (multiTwoPath (t + 1)) := by
    simpa only [phiBound_of_even heven] using phiBound_le_extremalNumber_of_mainThreshold ht hth
  have hhi := extremalNumber_multiTwoPath_succ_le_turanBoundG ht hth
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Real-threshold and integer-floor formulation of `extremalNumber_multiTwoPath_succ_of_even`:
for `2 ≤ t`, `max (t^3 + 4 t^2 + 3 t + 4) (17 t^2 / 2 + 30 t + 27) ≤ n`, and
`Even ⌊((n : ℝ) - t) / 2⌋`,
`extremalNumber n (multiTwoPath (t + 1)) ∈ {turanBoundG n t - 1, turanBoundG n t}`. -/
theorem extremalNumber_multiTwoPath_succ_of_even_floor {n t : ℕ} (ht : 2 ≤ t)
    (hn : max ((t : ℝ) ^ 3 + 4 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 4)
      (17 * (t : ℝ) ^ 2 / 2 + 30 * (t : ℝ) + 27) ≤ (n : ℝ))
    (heven : Even ⌊((n : ℝ) - t) / 2⌋) :
    extremalNumber n (multiTwoPath (t + 1)) ∈
      ({turanBoundG n t - 1, turanBoundG n t} : Set ℕ) := by
  have hth : mainThreshold n t := mainThreshold_iff_real.mpr hn
  have htn : t ≤ n := by have := add_six_le_of_mainThreshold hth; omega
  exact extremalNumber_multiTwoPath_succ_of_even ht hth
    ((even_floor_sub_div_two_real_iff htn).mp heven)

/-- Main Turán theorem for parallel `2`-paths `multiTwoPath (t + 1)`: for integers `t ≥ 2` and
`n ≥ max (t^3 + 4 t^2 + 3 t + 4) (17 t^2 / 2 + 30 t + 27)`,
- if `⌊((n : ℝ) - t) / 2⌋` is odd, then `extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t`;
- if `⌊((n : ℝ) - t) / 2⌋` is even, then
  `extremalNumber n (multiTwoPath (t + 1)) ∈ {turanBoundG n t - 1, turanBoundG n t}`. -/
theorem extremalNumber_multiTwoPath_succ {n t : ℕ} (ht : 2 ≤ t)
    (hn : max ((t : ℝ) ^ 3 + 4 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 4)
      (17 * (t : ℝ) ^ 2 / 2 + 30 * (t : ℝ) + 27) ≤ (n : ℝ)) :
    (Odd ⌊((n : ℝ) - t) / 2⌋ →
      extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t) ∧
    (Even ⌊((n : ℝ) - t) / 2⌋ →
      extremalNumber n (multiTwoPath (t + 1)) ∈
        ({turanBoundG n t - 1, turanBoundG n t} : Set ℕ)) :=
  ⟨extremalNumber_multiTwoPath_succ_of_odd_floor ht hn,
    extremalNumber_multiTwoPath_succ_of_even_floor ht hn⟩

/-- In the odd-parity subcase `((n - t) / 2) % 2 = 1` and `((n - t - 1) / 2) % 2 = 0` under
`2 ≤ t` and `mainThreshold n t`, the explicit construction `lowerFamilyD2 n t` is strict
`multiTwoPath (t + 1)`-free extremal. -/
theorem isStrictFreeExtremal_lowerFamilyD2 {n t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold n t)
    (hq1 : ((n - t) / 2) % 2 = 1) (hq2 : ((n - t - 1) / 2) % 2 = 0) :
    (multiTwoPath (t + 1)).IsStrictFreeExtremal (lowerFamilyD2 n t) := by
  have hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n := quad_le_of_mainThreshold hth
  have hn3 : 3 * t + 2 ≤ n := by nlinarith
  have htu : t ≤ (n - t - 1) / 2 := by omega
  have hcard : Fintype.card (D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t) = n := by
    rw [card_d2Vertex ht]; omega
  rw [isStrictFreeExtremal_iff, hcard,
    extremalNumber_multiTwoPath_succ_of_odd ht hth (Nat.odd_iff.mpr hq1)]
  exact ⟨isLoopless_lowerFamilyD2 n t, isFree_multiTwoPath_lowerFamilyD2 ht htu,
    arcCount_lowerFamilyD2 ht hq1 hq2 htu⟩

/-- In the odd-parity subcase `((n - t) / 2) % 2 = 1` and `((n - t - 1) / 2) % 2 = 1` under
`2 ≤ t` and `mainThreshold n t`, the explicit construction `lowerFamilyD3 n t` is strict
`multiTwoPath (t + 1)`-free extremal. -/
theorem isStrictFreeExtremal_lowerFamilyD3 {n t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold n t)
    (hq1 : ((n - t) / 2) % 2 = 1) (hq2 : ((n - t - 1) / 2) % 2 = 1) :
    (multiTwoPath (t + 1)).IsStrictFreeExtremal (lowerFamilyD3 n t) := by
  have hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n := quad_le_of_mainThreshold hth
  have hn3 : 3 * t + 2 ≤ n := by nlinarith
  have htu : t ≤ (n - t) / 2 := by omega
  have hcard : Fintype.card (D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t) = n := by
    rw [card_d3Vertex (by omega)]; omega
  rw [isStrictFreeExtremal_iff, hcard,
    extremalNumber_multiTwoPath_succ_of_odd ht hth (Nat.odd_iff.mpr hq1)]
  exact ⟨isLoopless_lowerFamilyD3 n t, isFree_multiTwoPath_lowerFamilyD3 ht htu,
    arcCount_lowerFamilyD3 ht hq1 hq2 htu⟩

/-- Conditional on `EvenParityTwoPathTuranConjecture`, for every `2 ≤ t`, `mainThreshold n t`, and
`Even ((n - t) / 2)`, the explicit construction `lowerFamilyD1 n t` is strict
`multiTwoPath (t + 1)`-free extremal. -/
theorem isStrictFreeExtremal_lowerFamilyD1_of_conjecture (hconj : EvenParityTwoPathTuranConjecture)
    {n t : ℕ} (ht : 2 ≤ t) (hth : mainThreshold n t) (heven : Even ((n - t) / 2)) :
    (multiTwoPath (t + 1)).IsStrictFreeExtremal (lowerFamilyD1 n t) := by
  have hq : 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n := quad_le_of_mainThreshold hth
  have hn3 : 3 * t + 2 ≤ n := by nlinarith
  have htu : t ≤ (n - t - 1) / 2 := by omega
  have hcard : Fintype.card (D1Vertex ((n - t) / 2) ((n - t - 1) / 2) t) = n := by
    rw [card_d1Vertex]; omega
  rw [isStrictFreeExtremal_iff, hcard,
    evenParityTwoPathTuranConjecture_iff_turanBoundG.mp hconj n t ht hth heven]
  exact ⟨isLoopless_lowerFamilyD1 n t, isFree_multiTwoPath_lowerFamilyD1 ht htu,
    arcCount_lowerFamilyD1 (by omega) (by omega) htu⟩

end UpperBoundAndMainTheorem

/-! ### Section 3: Concrete Threshold Evaluations and Joint Non-Vacuity Witnesses -/

section ConcreteEvaluationsAndWitnesses

/-- `n = 121` satisfies `mainThreshold 121 2` (attaining `2 * 121 = 17 * 2^2 + 60 * 2 + 54 = 242`
with equality). -/
theorem mainThreshold_121_two : mainThreshold 121 2 := by
  rw [mainThreshold_iff]; decide

/-- `n = 120` fails `mainThreshold 120 2`, witnessing sharpness of the threshold order `121` at
`t = 2`. -/
theorem not_mainThreshold_120_two : ¬ mainThreshold 120 2 := by
  rw [mainThreshold_iff]; decide

/-- At `(n, t) = (121, 2)`, `turanBoundG 121 2 = 3901`. -/
theorem turanBoundG_121_two : turanBoundG 121 2 = 3901 := by
  rw [turanBoundG_def]

/-- Exact evaluation at the minimum `t = 2` threshold order `n = 121`:
`extremalNumber 121 (multiTwoPath 3) = 3901`. -/
theorem extremalNumber_121_multiTwoPath_three :
    extremalNumber 121 (multiTwoPath 3) = 3901 := by
  have hodd : Odd ((121 - 2) / 2) := ⟨29, by decide⟩
  rw [extremalNumber_multiTwoPath_succ_of_odd (t := 2) (by decide) mainThreshold_121_two hodd,
    turanBoundG_121_two]

/-- The explicit `121`-vertex construction `lowerFamilyD3 121 2` is strict `multiTwoPath 3`-free
extremal. -/
theorem isStrictFreeExtremal_lowerFamilyD3_121_two :
    (multiTwoPath 3).IsStrictFreeExtremal (lowerFamilyD3 121 2) :=
  isStrictFreeExtremal_lowerFamilyD3 (n := 121) (t := 2) (by decide) mainThreshold_121_two
    (by decide) (by decide)

/-- Intended-domain joint non-vacuity witness on `Fin 121` at `t = 2`: there exists a strict
`multiTwoPath 3`-free extremal digraph `D : Digraph (Fin 121)` with
`D.maxInDegree ≤ D.maxOutDegree`, `D.arcCount = 3901`, `maxTotalDegree D = 62`,
`complementOutMax D v ≤ 2` for every vertex `v` of outdegree `62`, and a vertex `v` of outdegree
`62` with `reciprocityCount D v ≤ 3`. -/
theorem exists_extremal_fin_121_witness :
    ∃ D : Digraph (Fin 121),
      (multiTwoPath 3).IsStrictFreeExtremal D ∧
      D.maxInDegree ≤ D.maxOutDegree ∧
      D.arcCount = 3901 ∧
      maxTotalDegree D = 62 ∧
      (∀ v, D.outDegree v = 62 → complementOutMax D v ≤ 2) ∧
      ∃ v, D.outDegree v = 62 ∧ reciprocityCount D v ≤ 3 := by
  obtain ⟨D₀, hD₀⟩ := exists_isStrictFreeExtremal_of_arc (V := Fin 121)
    (exists_arc_multiTwoPath_succ 2)
  have hex : ∃ D : Digraph (Fin 121),
      (multiTwoPath 3).IsStrictFreeExtremal D ∧ D.maxInDegree ≤ D.maxOutDegree := by
    by_cases hdeg : D₀.maxInDegree ≤ D₀.maxOutDegree
    · exact ⟨D₀, hD₀, hdeg⟩
    · refine ⟨D₀.reverse, isStrictFreeExtremal_multiTwoPath_reverse_iff.mpr hD₀, ?_⟩
      rw [maxInDegree_reverse, maxOutDegree_reverse]; omega
  obtain ⟨D, hD, hdeg⟩ := hex
  have hcard : Fintype.card (Fin 121) = 121 := Fintype.card_fin 121
  have hth : mainThreshold (Fintype.card (Fin 121)) 2 := hcard.symm ▸ mainThreshold_121_two
  obtain ⟨hcomp, hΔ, v, hv, _, hτ⟩ := crucial_lemma (t := 2) (by decide) hth hD hdeg
  have hΔ62 : maxTotalDegree D = 62 := by
    rw [hΔ, hcard]
  have harc : D.arcCount = 3901 := by
    rw [arcCount_of_isStrictFreeExtremal hD, hcard, extremalNumber_121_multiTwoPath_three]
  refine ⟨D, hD, hdeg, harc, hΔ62, ?_, v, hΔ62 ▸ hv, hτ⟩
  intro u hu
  exact hcomp u (hΔ62.symm ▸ hu)

/-- `n = 122` satisfies `mainThreshold 122 2`. -/
theorem mainThreshold_122_two : mainThreshold 122 2 := by
  rw [mainThreshold_iff]; decide

/-- At `(n, t) = (122, 2)`, `turanBoundG 122 2 = 3965`. -/
theorem turanBoundG_122_two : turanBoundG 122 2 = 3965 := by
  rw [turanBoundG_def]

/-- Two-value evaluation at the smallest even-parity threshold order `(n, t) = (122, 2)` for
`t = 2`: `extremalNumber 122 (multiTwoPath 3)` equals either `3964` or `3965`. -/
theorem extremalNumber_122_multiTwoPath_three_mem :
    extremalNumber 122 (multiTwoPath 3) = 3964 ∨
      extremalNumber 122 (multiTwoPath 3) = 3965 := by
  have heven : Even ((122 - 2) / 2) := ⟨30, by decide⟩
  have hmem := extremalNumber_multiTwoPath_succ_of_even (n := 122) (t := 2) (by decide)
    mainThreshold_122_two heven
  rw [turanBoundG_122_two] at hmem
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

end ConcreteEvaluationsAndWitnesses

end Papers.arxiv_2406_16101
