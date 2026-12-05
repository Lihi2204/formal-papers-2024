module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03068.Plateau4x4

/-!
# Phase-Split Cardinality Sequences and Aligned Level-2 Bridges

This module defines the phase-split subpattern cardinality sequences `termA`, `termB`, and `termC`
(`a_{i,j}(n)`, `b_{i,j}(n)`, and `c_{i,j}(n)`) for the 2-dimensional paperfolding supertile limit
`infT`, together with their period-2 phase invariance, level-2 `patternsQijT` sum decompositions,
and the aligned even-dimension cardinality bridge from `patternsQijT` to `patternsPijT` in Lean
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.03068».termA`, `Papers.«arxiv-2409.03068».termB`,
  `Papers.«arxiv-2409.03068».termC`
* `Papers.«arxiv-2409.03068».card_patternsInfT_eq_sum_termA`,
  `Papers.«arxiv-2409.03068».patternComplexity_eq_sum_termA`
* `Papers.«arxiv-2409.03068».termA_eq_sum_patternsQijT`,
  `Papers.«arxiv-2409.03068».termB_eq_sum_patternsQijT`,
  `Papers.«arxiv-2409.03068».termC_eq_sum_patternsQijT`
* `Papers.«arxiv-2409.03068».card_patternsQijT_odd_two_mul`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_one_one_two_mul`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_one_three_two_mul`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_three_one_two_mul`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_three_three_two_mul`

## Source correspondence

* Section 4 (`\label{sec:extensions}`), equation `\label{eq:defabc}` (`arXiv:2409.03068v1`).
* Section 5 (`\label{sec:recursions}`), aligned `Q`-to-`P` step used in
  `\label{eq:reca110}`--`\label{eq:recc223}`.
-/

public section

namespace Papers.arxiv_2409_03068

/-- Cardinality `a_{i,j}(n) := |P_{i,j}(T, n × n)|` of the level-1 `(i, j)` phase-split set of
`n × n` square subpatterns in `infT`. -/
noncomputable def termA (i j n : ℕ) : ℕ :=
  (patternsPijT i j n n).card

/-- Cardinality `b_{i,j}(n) := |P_{i,j}(T, n × (n + 1))|` of the level-1 `(i, j)` phase-split set
of `n × (n + 1)` rectangular subpatterns in `infT`. -/
noncomputable def termB (i j n : ℕ) : ℕ :=
  (patternsPijT i j n (n + 1)).card

/-- Cardinality `c_{i,j}(n) := |P_{i,j}(T, (n + 1) × n)|` of the level-1 `(i, j)` phase-split set
of `(n + 1) × n` rectangular subpatterns in `infT`. -/
noncomputable def termC (i j n : ℕ) : ℕ :=
  (patternsPijT i j (n + 1) n).card

/-- Unfolding lemma for `termA`. -/
theorem termA_def (i j n : ℕ) : termA i j n = (patternsPijT i j n n).card := by rfl

/-- Unfolding lemma for `termB`. -/
theorem termB_def (i j n : ℕ) : termB i j n = (patternsPijT i j n (n + 1)).card := by rfl

/-- Unfolding lemma for `termC`. -/
theorem termC_def (i j n : ℕ) : termC i j n = (patternsPijT i j (n + 1) n).card := by rfl

@[simp]
theorem termA_add_two_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (s t n : ℕ) :
    termA (i + 2 * s) (j + 2 * t) n = termA i j n := by
  rw [termA_def, termA_def, patternsPijT_add_two_mul hi hj]

@[simp]
theorem termB_add_two_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (s t n : ℕ) :
    termB (i + 2 * s) (j + 2 * t) n = termB i j n := by
  rw [termB_def, termB_def, patternsPijT_add_two_mul hi hj]

@[simp]
theorem termC_add_two_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (s t n : ℕ) :
    termC (i + 2 * s) (j + 2 * t) n = termC i j n := by
  rw [termC_def, termC_def, patternsPijT_add_two_mul hi hj]

/-- For every `n ≥ 1`, the number of `n × n` square subpatterns in `infT` is the sum of the four
phase-split counts `termA i j n` for `i, j ∈ {1, 2}`. -/
theorem card_patternsInfT_eq_sum_termA {n : ℕ} (hn : 1 ≤ n) :
    (patternsInfT n n).card =
      termA 1 1 n + termA 1 2 n + termA 2 1 n + termA 2 2 n := by
  simp only [termA_def]
  exact card_patternsInfT_eq_sum_patternsPijT hn hn

/-- For every `n ≥ 3`, the square pattern complexity `A_n` of the coded paperfolding grid `infS`
equals `termA 1 1 n + termA 1 2 n + termA 2 1 n + termA 2 2 n`. -/
theorem patternComplexity_eq_sum_termA {n : ℕ} (hn : 3 ≤ n) :
    patternComplexity n =
      termA 1 1 n + termA 1 2 n + termA 2 1 n + termA 2 2 n := by
  rw [patternComplexity_eq_card_patternsInfT hn]
  exact card_patternsInfT_eq_sum_termA (by omega)

/-- Decomposition of `termA i j n` into four level-2 `patternsQijT` counts for `i, j ∈ {1, 2}` and
`n ≥ 2`. -/
theorem termA_eq_sum_patternsQijT {i j n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ)) (hn : 2 ≤ n) :
    termA i j n =
      (patternsQijT i j n n).card + (patternsQijT i (j + 2) n n).card +
        (patternsQijT (i + 2) j n n).card + (patternsQijT (i + 2) (j + 2) n n).card := by
  rw [termA_def]
  exact card_patternsPijT_eq_sum_patternsQijT hi hj hn hn

/-- Decomposition of `termB i j n` into four level-2 `patternsQijT` counts for `i, j ∈ {1, 2}` and
`n ≥ 2`. -/
theorem termB_eq_sum_patternsQijT {i j n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ)) (hn : 2 ≤ n) :
    termB i j n =
      (patternsQijT i j n (n + 1)).card + (patternsQijT i (j + 2) n (n + 1)).card +
        (patternsQijT (i + 2) j n (n + 1)).card +
        (patternsQijT (i + 2) (j + 2) n (n + 1)).card := by
  rw [termB_def]
  exact card_patternsPijT_eq_sum_patternsQijT hi hj hn (by omega)

/-- Decomposition of `termC i j n` into four level-2 `patternsQijT` counts for `i, j ∈ {1, 2}` and
`n ≥ 2`. -/
theorem termC_eq_sum_patternsQijT {i j n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ)) (hn : 2 ≤ n) :
    termC i j n =
      (patternsQijT i j (n + 1) n).card + (patternsQijT i (j + 2) (n + 1) n).card +
        (patternsQijT (i + 2) j (n + 1) n).card +
        (patternsQijT (i + 2) (j + 2) (n + 1) n).card := by
  rw [termC_def]
  exact card_patternsPijT_eq_sum_patternsQijT hi hj (by omega) hn

private theorem card_image_muSubst_zero_zero {i₁ j₁ m n m' n' : ℕ}
    (hm' : m' = m) (hn' : n' = n) (hr : 0 + 2 * m ≤ 2 * m') (hc : 0 + 2 * n ≤ 2 * n') :
    ((patternsPijT i₁ j₁ m' n').image fun y ↦
      (muSubst y).subpattern 0 0 (2 * m) (2 * n) hr hc).card =
      (patternsPijT i₁ j₁ m n).card := by
  subst hm'; subst hn'
  have hfun : (fun y : Pattern LetterA m' n' ↦
      (muSubst y).subpattern 0 0 (2 * m') (2 * n') hr hc) = muSubst := by
    funext y
    exact Pattern.subpattern_self (muSubst y) hr hc
  rw [hfun]
  exact Finset.card_image_of_injective _ muSubst_injective

/-- At aligned odd level-2 phases `(2 * i₁ + 1, 2 * j₁ + 1)` and even dimensions
`(2 * m) × (2 * n)` (`m, n ≥ 1`), `patternsQijT` is in bijection via `muSubst` with
`patternsPijT (i₁ + 1) (j₁ + 1) m n`. -/
theorem card_patternsQijT_odd_two_mul (i₁ j₁ : ℕ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT (2 * i₁ + 1) (2 * j₁ + 1) (2 * m) (2 * n)).card =
      (patternsPijT (i₁ + 1) (j₁ + 1) m n).card := by
  have himg := patternsQijT_eq_image_patternsPijT i₁ j₁ (i₀ := 0) (j₀ := 0)
    (m := 2 * m) (n := 2 * n) (by decide) (by decide) (by omega) (by omega)
  simp only [Nat.add_zero] at himg
  rw [himg]
  exact card_image_muSubst_zero_zero (by omega) (by omega) _ _

/-- Cardinality identity `|Q_{1,1}(T, (2m) × (2n))| = |P_{1,1}(T, m × n)|` for `m, n ≥ 1`. -/
theorem card_patternsQijT_one_one_two_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT 1 1 (2 * m) (2 * n)).card = (patternsPijT 1 1 m n).card :=
  card_patternsQijT_odd_two_mul 0 0 hm hn

/-- Cardinality identity `|Q_{1,3}(T, (2m) × (2n))| = |P_{1,2}(T, m × n)|` for `m, n ≥ 1`. -/
theorem card_patternsQijT_one_three_two_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT 1 3 (2 * m) (2 * n)).card = (patternsPijT 1 2 m n).card :=
  card_patternsQijT_odd_two_mul 0 1 hm hn

/-- Cardinality identity `|Q_{3,1}(T, (2m) × (2n))| = |P_{2,1}(T, m × n)|` for `m, n ≥ 1`. -/
theorem card_patternsQijT_three_one_two_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT 3 1 (2 * m) (2 * n)).card = (patternsPijT 2 1 m n).card :=
  card_patternsQijT_odd_two_mul 1 0 hm hn

/-- Cardinality identity `|Q_{3,3}(T, (2m) × (2n))| = |P_{2,2}(T, m × n)|` for `m, n ≥ 1`. -/
theorem card_patternsQijT_three_three_two_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT 3 3 (2 * m) (2 * n)).card = (patternsPijT 2 2 m n).card :=
  card_patternsQijT_odd_two_mul 1 1 hm hn

end Papers.arxiv_2409_03068
