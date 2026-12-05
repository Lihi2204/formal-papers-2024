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

public import Papers.arxiv_2409_03068.Patterns
import Mathlib.Tactic.FinCases

/-!
# Level-1 and Level-2 Phase Decompositions of Paperfolding Patterns

This module formalizes the level-1 and level-2 phase decompositions of subpatterns in `infT` and
`infS`, equality of `n × n` pattern counts in `infT` and `infS` for `n ≥ 3`, and pairwise
disjointness of the level-2 `Q_{i,j}` sets in Lean under standard Lean axioms:

1. Level-1 phase-split pattern sets `patternsPijT` and `patternsPijS`, pairwise disjointness of
   `patternsPijT` for `m, n ≥ 1` and of `patternsPijS` for `m, n ≥ 3`, sharpness counterexamples
   at `1 × 1` and `2 × 2`, coding equivalence between `muSubst` and `phiSubst`, and
   `card_patternsInfT_eq_card_patternsInfS`.
2. Level-2 phase-split pattern sets `patternsQijT`, their one-step `patternsPijT` representation,
   disjoint union decomposition `patternsPijT_eq_biUnion_patternsQijT`, pairwise disjointness for
   `m, n ≥ 2`, and the `1 × 1` non-disjointness counterexample.

## Main declarations

* `Papers.«arxiv-2409.03068».patternsPijT`, `Papers.«arxiv-2409.03068».patternsPijS`,
  `Papers.«arxiv-2409.03068».pairwiseDisjoint_patternsPijT`,
  `Papers.«arxiv-2409.03068».pairwiseDisjoint_patternsPijS`,
  `Papers.«arxiv-2409.03068».card_patternsInfT_eq_card_patternsInfS`,
  `Papers.«arxiv-2409.03068».patternComplexity_eq_card_patternsInfT`
* `Papers.«arxiv-2409.03068».patternsQijT`,
  `Papers.«arxiv-2409.03068».patternsPijT_eq_biUnion_patternsQijT`,
  `Papers.«arxiv-2409.03068».pairwiseDisjoint_patternsQijT`,
  `Papers.«arxiv-2409.03068».card_patternsPijT_eq_sum_patternsQijT`

## Source correspondence

* Section 3 (`\label{sec:patterns}`, `arXiv:2409.03068v1`): equation `\label{eq:defofPijT}`,
  Lemma 3.4 (`\label{lemma:disjointPijT}`), Example 3.5 (`\label{ex:disjointPijS}`), Lemma 3.6
  (`\label{lemma:disjointPijS}`), Lemma 3.7 (`\label{lemma:muequalsphi}`), Theorem 3.8
  (`\label{thm:PTequalsPS}`), equation `\label{eq:defofQijT}`, and Lemma 3.9
  (`\label{lemma:disjointQij}`).
-/

@[expose] public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Level-1 Phase-Split Sets `patternsPijT` and `patternsPijS` -/

/-- Level-1 phase-split `Finset` `P_{i,j}(T, m × n)` of `m × n` subpatterns over `LetterA`
extracted at 1-based phase `(i, j)` inside `muSubst x` for `x ∈ patternsInfT m n`. -/
@[irreducible] noncomputable def patternsPijT (i j m n : ℕ) : Finset (Pattern LetterA m n) :=
  (patternsInfT m n).image fun x ↦
    (muSubst x).subpattern (min ((i - 1) % 2) m) (min ((j - 1) % 2) n) m n (by omega) (by omega)

/-- Level-1 phase-split `Finset` `P_{i,j}(S, m × n)` of `m × n` subpatterns over `LetterB`
extracted at 1-based phase `(i, j)` inside `phiSubst x` for `x ∈ patternsInfT m n`. -/
@[irreducible] noncomputable def patternsPijS (i j m n : ℕ) : Finset (Pattern LetterB m n) :=
  (patternsInfT m n).image fun x ↦
    (phiSubst x).subpattern (min ((i - 1) % 2) m) (min ((j - 1) % 2) n) m n (by omega) (by omega)

private theorem subpattern_congr_offset {α : Type*} {R C m n r₁ c₁ r₂ c₂ : ℕ}
    (X : Pattern α R C) (hr₁ : r₁ + m ≤ R) (hc₁ : c₁ + n ≤ C)
    (hr₂ : r₂ + m ≤ R) (hc₂ : c₂ + n ≤ C) (hr : r₁ = r₂) (hc : c₁ = c₂) :
    X.subpattern r₁ c₁ m n hr₁ hc₁ = X.subpattern r₂ c₂ m n hr₂ hc₂ := by
  subst hr; subst hc; rfl

/-- Membership in `patternsPijT` for `1 ≤ m` and `1 ≤ n` via 0-based phase `((i - 1) % 2)`. -/
theorem mem_patternsPijT_iff {i j m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p : Pattern LetterA m n} :
    p ∈ patternsPijT i j m n ↔
      ∃ x ∈ patternsInfT m n,
        (muSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega) = p := by
  unfold patternsPijT; simp only [Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [subpattern_congr_offset (muSubst x) _ _ _ _
    (Nat.min_eq_left (by omega)) (Nat.min_eq_left (by omega))]

/-- Membership in `patternsPijS` for `1 ≤ m` and `1 ≤ n` via 0-based phase `((i - 1) % 2)`. -/
theorem mem_patternsPijS_iff {i j m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p : Pattern LetterB m n} :
    p ∈ patternsPijS i j m n ↔
      ∃ x ∈ patternsInfT m n,
        (phiSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega) = p := by
  unfold patternsPijS; simp only [Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [subpattern_congr_offset (phiSubst x) _ _ _ _
    (Nat.min_eq_left (by omega)) (Nat.min_eq_left (by omega))]

/-- Exact 1-indexed source formula for `patternsPijT i j m n` when `i, j ∈ {1, 2}` and
`1 ≤ m, 1 ≤ n`. -/
theorem patternsPijT_eq_image_subpattern1 {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    patternsPijT i j m n =
      (patternsInfT m n).image fun x ↦
        (muSubst x).subpattern1 i j m n
          (by simp at hi; omega) (by simp at hj; omega)
          (by simp at hi; omega) (by simp at hj; omega) := by
  have hi_eq : (i - 1) % 2 = i - 1 := by simp at hi; omega
  have hj_eq : (j - 1) % 2 = j - 1 := by simp at hj; omega
  ext p; rw [mem_patternsPijT_iff hm hn, Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Pattern.subpattern1_def,
    subpattern_congr_offset (muSubst x) (by omega) (by omega) (by omega) (by omega) hi_eq hj_eq]

/-- Exact 1-indexed source formula for `patternsPijS i j m n` when `i, j ∈ {1, 2}` and
`1 ≤ m, 1 ≤ n`. -/
theorem patternsPijS_eq_image_subpattern1 {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    patternsPijS i j m n =
      (patternsInfT m n).image fun x ↦
        (phiSubst x).subpattern1 i j m n
          (by simp at hi; omega) (by simp at hj; omega)
          (by simp at hi; omega) (by simp at hj; omega) := by
  have hi_eq : (i - 1) % 2 = i - 1 := by simp at hi; omega
  have hj_eq : (j - 1) % 2 = j - 1 := by simp at hj; omega
  ext p; rw [mem_patternsPijS_iff hm hn, Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Pattern.subpattern1_def,
    subpattern_congr_offset (phiSubst x) (by omega) (by omega) (by omega) (by omega) hi_eq hj_eq]

/-- Period-2 invariance of `patternsPijT` in its phase indices for `1 ≤ i` and `1 ≤ j`. -/
@[simp]
theorem patternsPijT_add_two_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (s t m n : ℕ) :
    patternsPijT (i + 2 * s) (j + 2 * t) m n = patternsPijT i j m n := by
  have hi_eq : min ((i + 2 * s - 1) % 2) m = min ((i - 1) % 2) m := by
    have : (i + 2 * s - 1) % 2 = (i - 1) % 2 := by omega
    rw [this]
  have hj_eq : min ((j + 2 * t - 1) % 2) n = min ((j - 1) % 2) n := by
    have : (j + 2 * t - 1) % 2 = (j - 1) % 2 := by omega
    rw [this]
  unfold patternsPijT; ext p; simp only [Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [subpattern_congr_offset (muSubst x) (by omega) (by omega) (by omega) (by omega) hi_eq hj_eq]

/-- Period-2 invariance of `patternsPijS` in its phase indices for `1 ≤ i` and `1 ≤ j`. -/
@[simp]
theorem patternsPijS_add_two_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (s t m n : ℕ) :
    patternsPijS (i + 2 * s) (j + 2 * t) m n = patternsPijS i j m n := by
  have hi_eq : min ((i + 2 * s - 1) % 2) m = min ((i - 1) % 2) m := by
    have : (i + 2 * s - 1) % 2 = (i - 1) % 2 := by omega
    rw [this]
  have hj_eq : min ((j + 2 * t - 1) % 2) n = min ((j - 1) % 2) n := by
    have : (j + 2 * t - 1) % 2 = (j - 1) % 2 := by omega
    rw [this]
  unfold patternsPijS; ext p; simp only [Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [subpattern_congr_offset (phiSubst x) (by omega) (by omega) (by omega) (by omega) hi_eq hj_eq]

private theorem expandBlock_window_depends_on_prefix {α β : Type*}
    (σ : α → Pattern β 2 2) {R₁ C₁ R₂ C₂ i₀ j₀ m n m₀ n₀ : ℕ}
    (X : Pattern α R₁ C₁) (Y : Pattern α R₂ C₂)
    (hr₁ : i₀ + m ≤ 2 * R₁) (hc₁ : j₀ + n ≤ 2 * C₁)
    (hr₂ : i₀ + m ≤ 2 * R₂) (hc₂ : j₀ + n ≤ 2 * C₂)
    (hm₀ : (i₀ + m + 1) / 2 ≤ m₀) (hn₀ : (j₀ + n + 1) / 2 ≤ n₀)
    (hm₀_R₁ : m₀ ≤ R₁) (hn₀_C₁ : n₀ ≤ C₁) (hm₀_R₂ : m₀ ≤ R₂) (hn₀_C₂ : n₀ ≤ C₂)
    (hXY : X.subpattern 0 0 m₀ n₀ (by omega) (by omega) =
      Y.subpattern 0 0 m₀ n₀ (by omega) (by omega)) :
    (expandBlock σ X).subpattern i₀ j₀ m n hr₁ hc₁ =
      (expandBlock σ Y).subpattern i₀ j₀ m n hr₂ hc₂ := by
  ext r c; simp only [Pattern.subpattern_apply, expandBlock_apply]
  have hcell := congr_fun₂ (congr_arg Pattern.entry hXY)
    ⟨(i₀ + r.1) / 2, by have := r.2; omega⟩ ⟨(j₀ + c.1) / 2, by have := c.2; omega⟩
  simp only [Pattern.subpattern_apply, Nat.zero_add] at hcell
  rw [hcell]

private theorem image_subpattern_eq_of_mem_patternsInfT {β : Type*} [DecidableEq β]
    {m n m' n' m₀ n₀ : ℕ}
    (f : ∀ {R C : ℕ}, m₀ ≤ R → n₀ ≤ C → Pattern LetterA R C → Pattern β m n)
    (hm₀_m : m₀ ≤ m) (hn₀_n : n₀ ≤ n) (hm' : m₀ ≤ m') (hn' : n₀ ≤ n')
    (hf : ∀ {R₁ C₁ R₂ C₂ : ℕ} (X : Pattern LetterA R₁ C₁) (Y : Pattern LetterA R₂ C₂)
      (hR₁ : m₀ ≤ R₁) (hC₁ : n₀ ≤ C₁) (hR₂ : m₀ ≤ R₂) (hC₂ : n₀ ≤ C₂),
      X.subpattern 0 0 m₀ n₀ (by omega) (by omega) =
        Y.subpattern 0 0 m₀ n₀ (by omega) (by omega) → f hR₁ hC₁ X = f hR₂ hC₂ Y) :
    (patternsInfT m n).image (f hm₀_m hn₀_n) = (patternsInfT m' n').image (f hm' hn') := by
  ext p; simp only [Finset.mem_image]; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := exists_mem_patternsInfT_subpattern (m := m') (n := n')
      (r₀ := 0) (c₀ := 0) (Nat.le_trans (Nat.zero_add m₀).le hm')
      (Nat.le_trans (Nat.zero_add n₀).le hn')
      (subpattern_mem_patternsInfT hx 0 0 (by omega) (by omega))
    exact ⟨z, hz, (hf x z hm₀_m hn₀_n hm' hn' hzx.symm).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := exists_mem_patternsInfT_subpattern (m := m) (n := n)
      (r₀ := 0) (c₀ := 0) (Nat.le_trans (Nat.zero_add m₀).le hm₀_m)
      (Nat.le_trans (Nat.zero_add n₀).le hn₀_n)
      (subpattern_mem_patternsInfT hz 0 0 (by omega) (by omega))
    exact ⟨x, hx, (hf z x hm' hn' hm₀_m hn₀_n hxz.symm).symm⟩

/-- Smaller-parent characterization of `patternsPijT`: any parent dimensions `m', n'` satisfying
`((i - 1) % 2 + m + 1) / 2 ≤ m'` and `((j - 1) % 2 + n + 1) / 2 ≤ n'` generate the exact same
phase set `patternsPijT i j m n`. -/
theorem patternsPijT_eq_image_of_le {i j m n m' n' : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hm' : ((i - 1) % 2 + m + 1) / 2 ≤ m') (hn' : ((j - 1) % 2 + n + 1) / 2 ≤ n') :
    patternsPijT i j m n =
      (patternsInfT m' n').image fun x ↦
        (muSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega) := by
  have heq : patternsPijT i j m n =
      (patternsInfT m n).image fun x ↦
        (muSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega) := by
    ext p; rw [mem_patternsPijT_iff hm hn, Finset.mem_image]
  rw [heq]
  exact image_subpattern_eq_of_mem_patternsInfT
    (f := fun {R C} (hR : ((i - 1) % 2 + m + 1) / 2 ≤ R)
      (hC : ((j - 1) % 2 + n + 1) / 2 ≤ C) (x : Pattern LetterA R C) ↦
      (muSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega))
    (by omega) (by omega) hm' hn'
    fun X Y hR₁ hC₁ hR₂ hC₂ hXY ↦
      expandBlock_window_depends_on_prefix mu X Y (by omega) (by omega) (by omega) (by omega)
        (le_refl _) (le_refl _) hR₁ hC₁ hR₂ hC₂ hXY

/-- Smaller-parent characterization of `patternsPijS`: any parent dimensions `m', n'` satisfying
`((i - 1) % 2 + m + 1) / 2 ≤ m'` and `((j - 1) % 2 + n + 1) / 2 ≤ n'` generate the exact same
phase set `patternsPijS i j m n`. -/
theorem patternsPijS_eq_image_of_le {i j m n m' n' : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hm' : ((i - 1) % 2 + m + 1) / 2 ≤ m') (hn' : ((j - 1) % 2 + n + 1) / 2 ≤ n') :
    patternsPijS i j m n =
      (patternsInfT m' n').image fun x ↦
        (phiSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega) := by
  have heq : patternsPijS i j m n =
      (patternsInfT m n).image fun x ↦
        (phiSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega) := by
    ext p; rw [mem_patternsPijS_iff hm hn, Finset.mem_image]
  rw [heq]
  exact image_subpattern_eq_of_mem_patternsInfT
    (f := fun {R C} (hR : ((i - 1) % 2 + m + 1) / 2 ≤ R)
      (hC : ((j - 1) % 2 + n + 1) / 2 ≤ C) (x : Pattern LetterA R C) ↦
      (phiSubst x).subpattern ((i - 1) % 2) ((j - 1) % 2) m n (by omega) (by omega))
    (by omega) (by omega) hm' hn'
    fun X Y hR₁ hC₁ hR₂ hC₂ hXY ↦
      expandBlock_window_depends_on_prefix phi X Y (by omega) (by omega) (by omega) (by omega)
        (le_refl _) (le_refl _) hR₁ hC₁ hR₂ hC₂ hXY

/-- Every phase-split set `patternsPijT i j m n` is nonempty. -/
theorem patternsPijT_nonempty (i j m n : ℕ) : (patternsPijT i j m n).Nonempty := by
  unfold patternsPijT; exact (patternsInfT_nonempty m n).image _

/-- Every phase-split set `patternsPijS i j m n` is nonempty. -/
theorem patternsPijS_nonempty (i j m n : ℕ) : (patternsPijS i j m n).Nonempty := by
  unfold patternsPijS; exact (patternsInfT_nonempty m n).image _

private theorem infBlockSubst_window_split {β : Type*} (σ : LetterA → Pattern β 2 2)
    (r₀ : ℕ) (c₀ : NegInt) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc₀ : c₀.1 + (n : ℤ) ≤ 0) :
    ∃ x ∈ patternsInfT m n,
      (expandBlock σ x).subpattern (r₀ % 2) (c₀.1 % 2).toNat m n (by omega) (by omega) =
      (infBlockSubst σ infT).subpattern r₀ c₀ m n hc₀ := by
  let m₀ := (r₀ % 2 + m + 1) / 2
  let n₀ := ((c₀.1 % 2).toNat + n + 1) / 2
  let c₁ : NegInt := ⟨c₀.1 / 2, by have := c₀.2; omega⟩
  have hm₀_m : m₀ ≤ m := by dsimp [m₀]; omega
  have hn₀_n : n₀ ≤ n := by dsimp [n₀]; omega
  have hc₁ : c₁.1 + (n₀ : ℤ) ≤ 0 := by dsimp [c₁, n₀]; omega
  let y := infT.subpattern (r₀ / 2) c₁ m₀ n₀ hc₁
  obtain ⟨x, hx, hxy⟩ := exists_mem_patternsInfT_subpattern (m := m) (n := n)
    (r₀ := 0) (c₀ := 0) (Nat.le_trans (Nat.zero_add m₀).le hm₀_m)
    (Nat.le_trans (Nat.zero_add n₀).le hn₀_n)
    (mem_patternsInfT_iff.mpr (subpattern_mem_patternsInf infT (r₀ / 2) c₁ m₀ n₀ hc₁))
  refine ⟨x, hx, ?_⟩
  have hpref := expandBlock_window_depends_on_prefix σ x y (i₀ := r₀ % 2)
    (j₀ := (c₀.1 % 2).toNat) (m := m) (n := n) (m₀ := m₀) (n₀ := n₀)
    (by omega) (by omega) (by dsimp [m₀]; omega) (by dsimp [n₀]; omega)
    (le_refl m₀) (le_refl n₀) hm₀_m hn₀_n (le_refl m₀) (le_refl n₀)
    (by dsimp [y]; rw [hxy, Pattern.subpattern_self])
  rw [hpref]
  ext r c; simp only [Pattern.subpattern_apply, expandBlock_apply, InfPattern.subpattern_apply,
    infBlockSubst_apply, y]
  have hr_eq : r₀ / 2 + (r₀ % 2 + r.1) / 2 = (r₀ + r.1) / 2 := by omega
  have hc_div : (⟨c₁.1 + ((((c₀.1 % 2).toNat + c.1) / 2 : ℕ) : ℤ),
        by have := c₁.2; have := c.2; omega⟩ : NegInt) =
      ⟨(c₀.1 + (c.1 : ℤ)) / 2, by have := c₀.2; have := c.2; omega⟩ :=
    Subtype.ext (by dsimp [c₁]; omega)
  have hr_mod : (⟨(r₀ % 2 + r.1) % 2, by omega⟩ : Fin 2) = ⟨(r₀ + r.1) % 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_mod : (⟨((c₀.1 % 2).toNat + c.1) % 2, by omega⟩ : Fin 2) =
      ⟨((c₀.1 + (c.1 : ℤ)) % 2).toNat, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hr_eq, hc_div, hr_mod, hc_mod]

private theorem infPattern_two_mul_subpattern {β : Type*} (X : InfPattern β)
    (r₁ i₀ : ℕ) (c₁ : NegInt) (j₀ m n : ℕ) (hi₀ : i₀ < 2) (hj₀ : j₀ < 2) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc₁ : c₁.1 + (n : ℤ) ≤ 0) :
    (X.subpattern (2 * r₁) ⟨2 * c₁.1, by have := c₁.2; omega⟩ (2 * m) (2 * n)
      (by dsimp; omega)).subpattern i₀ j₀ m n (by omega) (by omega) ∈ patternsInf X m n := by
  have hc_new : 2 * c₁.1 + (j₀ : ℤ) + (n : ℤ) ≤ 0 := by omega
  have hsub : (X.subpattern (2 * r₁) ⟨2 * c₁.1, by have := c₁.2; omega⟩ (2 * m) (2 * n)
      (by dsimp; omega)).subpattern i₀ j₀ m n (by omega) (by omega) =
      X.subpattern (2 * r₁ + i₀) ⟨2 * c₁.1 + (j₀ : ℤ), by have := c₁.2; omega⟩ m n hc_new := by
    ext r c; simp only [Pattern.subpattern_apply, InfPattern.subpattern_apply]
    rw [show 2 * r₁ + (i₀ + r.1) = 2 * r₁ + i₀ + r.1 by omega,
      (Subtype.ext (by dsimp only; omega) :
        (⟨2 * c₁.1 + ((j₀ + c.1 : ℕ) : ℤ), _⟩ : NegInt) = ⟨2 * c₁.1 + (j₀ : ℤ) + (c.1 : ℤ), _⟩)]
  rw [hsub]; exact subpattern_mem_patternsInf X _ _ m n hc_new

/-- For `1 ≤ m` and `1 ≤ n`, `patternsInfT m n` equals the union of the four phase sets
`patternsPijT i j m n` for `(i, j) ∈ {1, 2} × {1, 2}`. -/
theorem patternsInfT_eq_biUnion_patternsPijT {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    patternsInfT m n =
      (({1, 2} ×ˢ {1, 2} : Finset (ℕ × ℕ))).biUnion fun p ↦ patternsPijT p.1 p.2 m n := by
  ext y; rw [Finset.mem_biUnion]; constructor
  · intro hy; obtain ⟨r₀, c₀, hc₀, rfl⟩ := mem_patternsInfT_iff.mp hy
    obtain ⟨x, hx, hsub⟩ := infBlockSubst_window_split mu r₀ c₀ m n hm hn hc₀
    rw [infBlockSubst_mu_infT] at hsub
    refine ⟨(r₀ % 2 + 1, (c₀.1 % 2).toNat + 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [mem_patternsPijT_iff hm hn]
      exact ⟨x, hx, (subpattern_congr_offset (muSubst x)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hsub⟩
  · rintro ⟨⟨i, j⟩, _, hy⟩; rw [mem_patternsPijT_iff hm hn] at hy
    obtain ⟨x, hx, rfl⟩ := hy; obtain ⟨r₁, c₁, hc₁, rfl⟩ := mem_patternsInfT_iff.mp hx
    change (expandBlock mu (infT.subpattern r₁ c₁ m n hc₁)).subpattern _ _ m n _ _ ∈ _
    rw [← infBlockSubst_subpattern_two_mul mu infT r₁ c₁ m n hc₁, infBlockSubst_mu_infT,
      mem_patternsInfT_iff]
    exact infPattern_two_mul_subpattern infT r₁ _ c₁ _ m n (by omega) (by omega) hm hn hc₁

/-- Pairwise disjointness of the four phase-split sets `patternsPijT i j m n` for `1 ≤ m` and
`1 ≤ n` over `{1, 2} × {1, 2}`. -/
theorem pairwiseDisjoint_patternsPijT {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (({1, 2} ×ˢ {1, 2} : Set (ℕ × ℕ))).PairwiseDisjoint
      (fun p ↦ patternsPijT p.1 p.2 m n) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  change Disjoint (patternsPijT i₁ j₁ m n) (patternsPijT i₂ j₂ m n); rw [Finset.disjoint_left]
  intro p hp₁ hp₂; rw [mem_patternsPijT_iff hm hn] at hp₁ hp₂
  obtain ⟨x, _, hx⟩ := hp₁; obtain ⟨y, _, hy⟩ := hp₂
  have h00 := congr_fun₂ (congr_arg Pattern.entry (hx.trans hy.symm)) ⟨0, hm⟩ ⟨0, hn⟩
  simp only [Pattern.subpattern_apply, expandBlock_apply, Nat.add_zero] at h00
  obtain ⟨hei, hej⟩ := eq_and_eq_of_mu_apply_eq h00
  have hi_val := congr_arg Fin.val hei; have hj_val := congr_arg Fin.val hej
  dsimp only at hi_val hj_val; exact hne (Prod.ext (by omega) (by omega))

/-- Cardinality decomposition of `patternsInfT m n` as the sum of the four phase-split set
cardinalities for `1 ≤ m` and `1 ≤ n`. -/
theorem card_patternsInfT_eq_sum_patternsPijT {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsInfT m n).card =
      (patternsPijT 1 1 m n).card + (patternsPijT 1 2 m n).card +
        (patternsPijT 2 1 m n).card + (patternsPijT 2 2 m n).card := by
  have hdisj : (({1, 2} ×ˢ {1, 2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ patternsPijT p.1 p.2 m n) := by
    simpa [Finset.coe_product] using pairwiseDisjoint_patternsPijT hm hn
  rw [patternsInfT_eq_biUnion_patternsPijT hm hn, Finset.card_biUnion hdisj,
    (by decide : ({1, 2} ×ˢ {1, 2} : Finset (ℕ × ℕ)) = {(1, 1), (1, 2), (2, 1), (2, 2)})]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, OfNat.one_ne_ofNat,
    and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  omega

/-- For `1 ≤ m` and `1 ≤ n`, `patternsInfS m n` equals the union of the four coded phase sets
`patternsPijS i j m n` for `(i, j) ∈ {1, 2} × {1, 2}`. -/
theorem patternsInfS_eq_biUnion_patternsPijS {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    patternsInfS m n =
      (({1, 2} ×ˢ {1, 2} : Finset (ℕ × ℕ))).biUnion fun p ↦ patternsPijS p.1 p.2 m n := by
  ext y; rw [Finset.mem_biUnion]; constructor
  · intro hy; obtain ⟨r₀, c₀, hc₀, rfl⟩ := mem_patternsInfS_iff.mp hy
    obtain ⟨x, hx, hsub⟩ := infBlockSubst_window_split phi r₀ c₀ m n hm hn hc₀
    rw [← infS_eq_infBlockSubst] at hsub
    refine ⟨(r₀ % 2 + 1, (c₀.1 % 2).toNat + 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [mem_patternsPijS_iff hm hn]
      exact ⟨x, hx, (subpattern_congr_offset (phiSubst x)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hsub⟩
  · rintro ⟨⟨i, j⟩, _, hy⟩; rw [mem_patternsPijS_iff hm hn] at hy
    obtain ⟨x, hx, rfl⟩ := hy; obtain ⟨r₁, c₁, hc₁, rfl⟩ := mem_patternsInfT_iff.mp hx
    change (expandBlock phi (infT.subpattern r₁ c₁ m n hc₁)).subpattern _ _ m n _ _ ∈ _
    rw [← infBlockSubst_subpattern_two_mul phi infT r₁ c₁ m n hc₁, ← infS_eq_infBlockSubst,
      mem_patternsInfS_iff]
    exact infPattern_two_mul_subpattern infS r₁ _ c₁ _ m n (by omega) (by omega) hm hn hc₁

private def encodeB3x3 (p : Pattern LetterB 3 3) : ℕ :=
  (p 0 0).toFin4.1 + 4 * ((p 0 1).toFin4.1 + 4 * ((p 0 2).toFin4.1 +
  4 * ((p 1 0).toFin4.1 + 4 * ((p 1 1).toFin4.1 + 4 * ((p 1 2).toFin4.1 +
  4 * ((p 2 0).toFin4.1 + 4 * ((p 2 1).toFin4.1 + 4 * (p 2 2).toFin4.1)))))))

private def encodeB3x3Window (i₀ j₀ k : ℕ) : ℕ :=
  let a00 := LetterA.ofFin16 ⟨k % 16, by omega⟩
  let a01 := LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩
  let a10 := LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩
  let a11 := LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩
  let f := fun r c : ℕ ↦
    let a := if r / 2 = 0 then (if c / 2 = 0 then a00 else a01)
      else (if c / 2 = 0 then a10 else a11)
    (phi a ⟨r % 2, by omega⟩ ⟨c % 2, by omega⟩).toFin4.1
  f i₀ j₀ + 4 * (f i₀ (j₀ + 1) + 4 * (f i₀ (j₀ + 2) +
  4 * (f (i₀ + 1) j₀ + 4 * (f (i₀ + 1) (j₀ + 1) + 4 * (f (i₀ + 1) (j₀ + 2) +
  4 * (f (i₀ + 2) j₀ + 4 * (f (i₀ + 2) (j₀ + 1) + 4 * f (i₀ + 2) (j₀ + 2))))))))

private theorem encodeB3x3Window_cell {i₀ j₀ k : ℕ} (hi : i₀ + 3 ≤ 4) (hj : j₀ + 3 ≤ 4)
    (r c : Fin 3) :
    (phi (if (i₀ + r.1) / 2 = 0 then
        (if (j₀ + c.1) / 2 = 0 then LetterA.ofFin16 ⟨k % 16, by omega⟩
         else LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩)
      else
        (if (j₀ + c.1) / 2 = 0 then LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩
         else LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩))
      ⟨(i₀ + r.1) % 2, by omega⟩ ⟨(j₀ + c.1) % 2, by omega⟩).toFin4.1 =
      (((phiSubst (decodeA2x2 k)).subpattern i₀ j₀ 3 3 hi hj) r c).toFin4.1 := by
  simp only [Pattern.subpattern_apply, expandBlock_apply]
  have hr2 : (i₀ + r.1) / 2 = 0 ∨ (i₀ + r.1) / 2 = 1 := by have := r.2; omega
  have hc2 : (j₀ + c.1) / 2 = 0 ∨ (j₀ + c.1) / 2 = 1 := by have := c.2; omega
  rcases hr2 with hr0 | hr1 <;> rcases hc2 with hc0 | hc1
  · simp [hr0, hc0]
  · simp [hr0, hc1]
  · simp [hr1, hc0]
  · simp [hr1, hc1]

private theorem encodeB3x3Window_eq (i₀ j₀ : ℕ) (hi : i₀ + 3 ≤ 4) (hj : j₀ + 3 ≤ 4) (k : ℕ) :
    encodeB3x3Window i₀ j₀ k =
      encodeB3x3 ((phiSubst (decodeA2x2 k)).subpattern i₀ j₀ 3 3 hi hj) := by
  dsimp only [encodeB3x3Window, encodeB3x3]
  have c00 := encodeB3x3Window_cell (k := k) hi hj 0 0
  have c01 := encodeB3x3Window_cell (k := k) hi hj 0 1
  have c02 := encodeB3x3Window_cell (k := k) hi hj 0 2
  have c10 := encodeB3x3Window_cell (k := k) hi hj 1 0
  have c11 := encodeB3x3Window_cell (k := k) hi hj 1 1
  have c12 := encodeB3x3Window_cell (k := k) hi hj 1 2
  have c20 := encodeB3x3Window_cell (k := k) hi hj 2 0
  have c21 := encodeB3x3Window_cell (k := k) hi hj 2 1
  have c22 := encodeB3x3Window_cell (k := k) hi hj 2 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at
    *
  rw [c00, c01, c02, c10, c11, c12, c20, c21, c22]

private def pijS3x3Codes (i₀ j₀ : ℕ) : List ℕ :=
  codesT5.map (encodeB3x3Window i₀ j₀)

private theorem mem_patternsPijS_three_imp_mem (i j : ℕ) (p : Pattern LetterB 3 3)
    (hp : p ∈ patternsPijS i j 3 3) :
    encodeB3x3 p ∈ pijS3x3Codes ((i - 1) % 2) ((j - 1) % 2) := by
  have heq := patternsPijS_eq_image_of_le (i := i) (j := j) (m := 3) (n := 3)
    (m' := 2) (n' := 2) (by decide) (by decide) (by omega) (by omega)
  rw [heq, Finset.mem_image] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  rw [mem_patternsInfT_two_two_iff_encode_mem_codesT5] at hx
  rw [pijS3x3Codes, List.mem_map]
  exact ⟨encodeA2x2 x, hx, by
    rw [encodeB3x3Window_eq _ _ (by omega) (by omega), decodeA2x2_encodeA2x2]⟩

private def listsDisjoint (l₁ l₂ : List ℕ) : Bool :=
  l₁.all fun x ↦ !(x ∈ l₂)

private theorem listsDisjoint_false {l₁ l₂ : List ℕ} (hd : listsDisjoint l₁ l₂ = true)
    {x : ℕ} (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) : False := by
  have hmem := List.all_eq_true.mp hd x hx₁
  simp [hx₂] at hmem

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

private def checkPijS3x3Disj : Bool :=
  listsDisjoint (pijS3x3Codes 0 0) (pijS3x3Codes 0 1) &&
  listsDisjoint (pijS3x3Codes 0 0) (pijS3x3Codes 1 0) &&
  listsDisjoint (pijS3x3Codes 0 0) (pijS3x3Codes 1 1) &&
  listsDisjoint (pijS3x3Codes 0 1) (pijS3x3Codes 1 0) &&
  listsDisjoint (pijS3x3Codes 0 1) (pijS3x3Codes 1 1) &&
  listsDisjoint (pijS3x3Codes 1 0) (pijS3x3Codes 1 1)

private theorem checkPijS3x3Disj_true : checkPijS3x3Disj = true := by decide

private theorem pijS3x3_disj_aux {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < 2) (hb₁ : b₁ < 2)
    (ha₂ : a₂ < 2) (hb₂ : b₂ < 2) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) {k : ℕ}
    (hk₁ : k ∈ pijS3x3Codes a₁ b₁) (hk₂ : k ∈ pijS3x3Codes a₂ b₂) : False := by
  have hc := checkPijS3x3Disj_true
  change _ = true at hc
  have h01 := bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hc))))
  have h02 := bool_and_right (bool_and_left (bool_and_left (bool_and_left (bool_and_left hc))))
  have h03 := bool_and_right (bool_and_left (bool_and_left (bool_and_left hc)))
  have h12 := bool_and_right (bool_and_left (bool_and_left hc))
  have h13 := bool_and_right (bool_and_left hc)
  have h23 := bool_and_right hc
  rcases (by omega : a₁ = 0 ∨ a₁ = 1) with rfl | rfl <;>
    rcases (by omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
    rcases (by omega : a₂ = 0 ∨ a₂ = 1) with rfl | rfl <;>
    rcases (by omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
  · omega
  · exact listsDisjoint_false h01 hk₁ hk₂
  · exact listsDisjoint_false h02 hk₁ hk₂
  · exact listsDisjoint_false h03 hk₁ hk₂
  · exact listsDisjoint_false h01 hk₂ hk₁
  · omega
  · exact listsDisjoint_false h12 hk₁ hk₂
  · exact listsDisjoint_false h13 hk₁ hk₂
  · exact listsDisjoint_false h02 hk₂ hk₁
  · exact listsDisjoint_false h12 hk₂ hk₁
  · omega
  · exact listsDisjoint_false h23 hk₁ hk₂
  · exact listsDisjoint_false h03 hk₂ hk₁
  · exact listsDisjoint_false h13 hk₂ hk₁
  · exact listsDisjoint_false h23 hk₂ hk₁
  · omega

/-- Pairwise disjointness of the four coded phase sets `patternsPijS i j 3 3` at base size
`3 × 3`. -/
theorem pairwiseDisjoint_patternsPijS_three :
    (({1, 2} ×ˢ {1, 2} : Set (ℕ × ℕ))).PairwiseDisjoint
      (fun p ↦ patternsPijS p.1 p.2 3 3) := by
  intro u hu v hv huv
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  change Disjoint (patternsPijS u.1 u.2 3 3) (patternsPijS v.1 v.2 3 3); rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact pijS3x3_disj_aux (by omega) (by omega) (by omega) (by omega)
    (by by_contra h; push Not at h; exact huv (Prod.ext (by omega) (by omega)))
    (mem_patternsPijS_three_imp_mem u.1 u.2 p hp₁)
    (mem_patternsPijS_three_imp_mem v.1 v.2 p hp₂)

/-- Non-disjointness of `patternsPijS` at size `1 × 1`: `patternsPijS 1 2 1 1` and
`patternsPijS 2 1 1 1` share `.b3`. -/
theorem not_disjoint_patternsPijS_one :
    ¬ Disjoint (patternsPijS 1 2 1 1) (patternsPijS 2 1 1 1) := by
  rw [Finset.not_disjoint_iff]
  have hN : tileT 0 ∈ patternsInfT 1 1 :=
    patternsOf_tileT_subset_patternsInfT 0 1 1 (self_mem_patternsOf (tileT 0))
  refine ⟨Pattern.singleton .b3, ?_, ?_⟩ <;>
  · rw [mem_patternsPijS_iff (by decide) (by decide)]
    exact ⟨tileT 0, hN, Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl⟩

private theorem mem_patternsInfT_two_two_of_encode {x : Pattern LetterA 2 2}
    (hx : encodeA2x2 x ∈ codesT5) : x ∈ patternsInfT 2 2 :=
  mem_patternsInfT_two_two_iff_encode_mem_codesT5.mpr hx

/-- Non-disjointness of `patternsPijS` at size `2 × 2`: `patternsPijS 1 1 2 2` and
`patternsPijS 1 2 2 2` share a common `2 × 2` coded pattern. -/
theorem not_disjoint_patternsPijS_two :
    ¬ Disjoint (patternsPijS 1 1 2 2) (patternsPijS 1 2 2 2) := by
  rw [Finset.not_disjoint_iff]
  refine ⟨Pattern.mk2x2 .b0 .b1 .b1 .b1, ?_, ?_⟩
  · rw [mem_patternsPijS_iff (by decide) (by decide)]
    refine ⟨decodeA2x2 9793, mem_patternsInfT_two_two_of_encode (by decide),
      Pattern.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> decide⟩
  · rw [mem_patternsPijS_iff (by decide) (by decide)]
    refine ⟨decodeA2x2 34171, mem_patternsInfT_two_two_of_encode (by decide),
      Pattern.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> decide⟩

private theorem subpattern_topLeft_mem_patternsPijT {i j m n m' n' : ℕ}
    (hm' : 1 ≤ m') (hn' : 1 ≤ n') (hmm : m' ≤ m) (hnn : n' ≤ n)
    {p : Pattern LetterA m n} (hp : p ∈ patternsPijT i j m n) :
    p.subpattern 0 0 m' n' (by omega) (by omega) ∈ patternsPijT i j m' n' := by
  rw [mem_patternsPijT_iff (by omega) (by omega)] at hp; obtain ⟨x, hx, rfl⟩ := hp
  rw [mem_patternsPijT_iff hm' hn']
  refine ⟨x.subpattern 0 0 m' n' (by omega) (by omega),
    subpattern_mem_patternsInfT hx 0 0 (by omega) (by omega), ?_⟩
  rw [Pattern.subpattern_subpattern]
  ext r c; simp only [Pattern.subpattern_apply, expandBlock_apply, Nat.add_zero, Nat.zero_add]

private theorem subpattern_topLeft_mem_patternsPijS {i j m n m' n' : ℕ}
    (hm' : 1 ≤ m') (hn' : 1 ≤ n') (hmm : m' ≤ m) (hnn : n' ≤ n)
    {p : Pattern LetterB m n} (hp : p ∈ patternsPijS i j m n) :
    p.subpattern 0 0 m' n' (by omega) (by omega) ∈ patternsPijS i j m' n' := by
  rw [mem_patternsPijS_iff (by omega) (by omega)] at hp; obtain ⟨x, hx, rfl⟩ := hp
  rw [mem_patternsPijS_iff hm' hn']
  refine ⟨x.subpattern 0 0 m' n' (by omega) (by omega),
    subpattern_mem_patternsInfT hx 0 0 (by omega) (by omega), ?_⟩
  rw [Pattern.subpattern_subpattern]
  ext r c; simp only [Pattern.subpattern_apply, expandBlock_apply, Nat.add_zero, Nat.zero_add]

/-- Pairwise disjointness of the four coded phase sets `patternsPijS i j m n` over
`{1, 2} × {1, 2}` for all `m ≥ 3` and `n ≥ 3`. -/
theorem pairwiseDisjoint_patternsPijS {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (({1, 2} ×ˢ {1, 2} : Set (ℕ × ℕ))).PairwiseDisjoint
      (fun p ↦ patternsPijS p.1 p.2 m n) := by
  intro u hu v hv huv
  have hdisj3 : Disjoint (patternsPijS u.1 u.2 3 3) (patternsPijS v.1 v.2 3 3) :=
    pairwiseDisjoint_patternsPijS_three hu hv huv
  change Disjoint (patternsPijS u.1 u.2 m n) (patternsPijS v.1 v.2 m n)
  rw [Finset.disjoint_left] at hdisj3 ⊢
  intro p hp₁ hp₂
  exact hdisj3 (subpattern_topLeft_mem_patternsPijS (by decide) (by decide) hm hn hp₁)
    (subpattern_topLeft_mem_patternsPijS (by decide) (by decide) hm hn hp₂)

/-- Cardinality decomposition of `patternsInfS m n` as the sum of the four coded phase-split set
cardinalities whenever `m ≥ 3` and `n ≥ 3`. -/
theorem card_patternsInfS_eq_sum_patternsPijS {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (patternsInfS m n).card =
      (patternsPijS 1 1 m n).card + (patternsPijS 1 2 m n).card +
        (patternsPijS 2 1 m n).card + (patternsPijS 2 2 m n).card := by
  have hdisj : (({1, 2} ×ˢ {1, 2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ patternsPijS p.1 p.2 m n) := by
    simpa [Finset.coe_product] using pairwiseDisjoint_patternsPijS hm hn
  rw [patternsInfS_eq_biUnion_patternsPijS (by omega) (by omega), Finset.card_biUnion hdisj,
    (by decide : ({1, 2} ×ˢ {1, 2} : Finset (ℕ × ℕ)) = {(1, 1), (1, 2), (2, 1), (2, 2)})]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, OfNat.one_ne_ofNat,
    and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  omega

/-- Auxiliary general equivalence: at any 0-based phase `(i₀, j₀)` with `i₀ + m ≤ 2 * R` and
`j₀ + n ≤ 2 * C`, two `R × C` patterns over `LetterA` yield equal `m × n` `muSubst` windows if
and only if they yield equal `m × n` `phiSubst` windows. -/
theorem muSubst_subpattern_eq_iff_phiSubst_subpattern_eq {R C i₀ j₀ m n : ℕ}
    (hr : i₀ + m ≤ 2 * R) (hc : j₀ + n ≤ 2 * C) (x y : Pattern LetterA R C) :
    (muSubst x).subpattern i₀ j₀ m n hr hc = (muSubst y).subpattern i₀ j₀ m n hr hc ↔
      (phiSubst x).subpattern i₀ j₀ m n hr hc = (phiSubst y).subpattern i₀ j₀ m n hr hc := by
  simp only [Pattern.ext_iff, Pattern.subpattern_apply, expandBlock_apply]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ mu_apply_eq_iff_phi_apply_eq _ _ _ _

/-- For `1 ≤ m`, `1 ≤ n`, `i, j ∈ {1, 2}`, and `x, y : Pattern LetterA m n`, the 1-indexed windows
`(muSubst x)[i, j, m × n]` and `(muSubst y)[i, j, m × n]` agree if and only if
`(phiSubst x)[i, j, m × n]` and `(phiSubst y)[i, j, m × n]` agree. -/
theorem muSubst_subpattern1_eq_iff_phiSubst_subpattern1_eq {m n i j : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (x y : Pattern LetterA m n) :
    (muSubst x).subpattern1 i j m n
        (by simp at hi; omega) (by simp at hj; omega)
        (by simp at hi; omega) (by simp at hj; omega) =
      (muSubst y).subpattern1 i j m n
        (by simp at hi; omega) (by simp at hj; omega)
        (by simp at hi; omega) (by simp at hj; omega) ↔
    (phiSubst x).subpattern1 i j m n
        (by simp at hi; omega) (by simp at hj; omega)
        (by simp at hi; omega) (by simp at hj; omega) =
      (phiSubst y).subpattern1 i j m n
        (by simp at hi; omega) (by simp at hj; omega)
        (by simp at hi; omega) (by simp at hj; omega) := by
  simp only [Pattern.subpattern1_def]
  exact muSubst_subpattern_eq_iff_phiSubst_subpattern_eq
    (by simp at hi; omega) (by simp at hj; omega) x y

/-- Every coded phase-split set `patternsPijS i j m n` is the bijective `letterAToB` entrywise
image of `patternsPijT i j m n`, hence has the exact same cardinality. -/
theorem card_patternsPijT_eq_card_patternsPijS (i j m n : ℕ) :
    (patternsPijT i j m n).card = (patternsPijS i j m n).card := by
  let mapAB : Pattern LetterA m n → Pattern LetterB m n :=
    fun p ↦ ⟨fun r c ↦ letterAToB (p r c)⟩
  have hcomp : ∀ x : Pattern LetterA m n,
      mapAB ((muSubst x).subpattern (min ((i - 1) % 2) m) (min ((j - 1) % 2) n) m n
        (by omega) (by omega)) =
      (phiSubst x).subpattern (min ((i - 1) % 2) m) (min ((j - 1) % 2) n) m n
        (by omega) (by omega) := fun x ↦ by
    ext r c; simp only [mapAB, Pattern.subpattern_apply, expandBlock_apply, letterAToB_mu_apply]
  have himg : patternsPijS i j m n = (patternsPijT i j m n).image mapAB := by
    unfold patternsPijS patternsPijT; rw [Finset.image_image]
    ext q; simp only [Finset.mem_image, Function.comp_apply, hcomp]
  rw [himg]; symm
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hp_eq ↦ ?_
  rw [Finset.mem_coe] at hp₁ hp₂; unfold patternsPijT at hp₁ hp₂
  rw [Finset.mem_image] at hp₁ hp₂
  obtain ⟨x₁, _, rfl⟩ := hp₁; obtain ⟨x₂, _, rfl⟩ := hp₂
  rw [hcomp x₁, hcomp x₂] at hp_eq
  exact (muSubst_subpattern_eq_iff_phiSubst_subpattern_eq _ _ x₁ x₂).mpr hp_eq

/-- For every `n ≥ 3`, the number of `n × n` subpatterns in `infT` equals the number of `n × n`
subpatterns in `infS`. -/
theorem card_patternsInfT_eq_card_patternsInfS {n : ℕ} (hn : 3 ≤ n) :
    (patternsInfT n n).card = (patternsInfS n n).card := by
  rw [card_patternsInfT_eq_sum_patternsPijT (by omega) (by omega),
    card_patternsInfS_eq_sum_patternsPijS hn hn,
    card_patternsPijT_eq_card_patternsPijS 1 1 n n,
    card_patternsPijT_eq_card_patternsPijS 1 2 n n,
    card_patternsPijT_eq_card_patternsPijS 2 1 n n,
    card_patternsPijT_eq_card_patternsPijS 2 2 n n]

/-- For every `n ≥ 3`, `patternComplexity n` equals `(patternsInfT n n).card`. -/
theorem patternComplexity_eq_card_patternsInfT {n : ℕ} (hn : 3 ≤ n) :
    patternComplexity n = (patternsInfT n n).card := by
  rw [patternComplexity_def, card_patternsInfT_eq_card_patternsInfS hn]

/-! ### 2. Level-2 Phase-Split Sets `patternsQijT` -/

/-- Level-2 phase-split `Finset` `Q_{i,j}(T, m × n)` of `m × n` subpatterns over `LetterA`
extracted at 1-based phase `(i, j)` inside `mu2Subst x` for `x ∈ patternsInfT m n`. -/
@[irreducible] noncomputable def patternsQijT (i j m n : ℕ) : Finset (Pattern LetterA m n) :=
  (patternsInfT m n).image fun x ↦
    (mu2Subst x).subpattern (min ((i - 1) % 4) (3 * m)) (min ((j - 1) % 4) (3 * n)) m n
      (by omega) (by omega)

/-- Membership in `patternsQijT` for `1 ≤ m` and `1 ≤ n` via 0-based phase `((i - 1) % 4)`. -/
theorem mem_patternsQijT_iff {i j m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p : Pattern LetterA m n} :
    p ∈ patternsQijT i j m n ↔
      ∃ x ∈ patternsInfT m n,
        (mu2Subst x).subpattern ((i - 1) % 4) ((j - 1) % 4) m n (by omega) (by omega) = p := by
  unfold patternsQijT; simp only [Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [subpattern_congr_offset (mu2Subst x) _ _ _ _
    (Nat.min_eq_left (by omega)) (Nat.min_eq_left (by omega))]

/-- Exact 1-indexed source formula for `patternsQijT i j m n` when `i, j ∈ {1, 2, 3, 4}` and
`1 ≤ m, 1 ≤ n`. -/
theorem patternsQijT_eq_image_subpattern1 {i j m n : ℕ}
    (hi : i ∈ ({1, 2, 3, 4} : Finset ℕ)) (hj : j ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    patternsQijT i j m n =
      (patternsInfT m n).image fun x ↦
        (mu2Subst x).subpattern1 i j m n
          (by simp at hi; omega) (by simp at hj; omega)
          (by simp at hi; omega) (by simp at hj; omega) := by
  have hi_eq : (i - 1) % 4 = i - 1 := by simp at hi; omega
  have hj_eq : (j - 1) % 4 = j - 1 := by simp at hj; omega
  ext p; rw [mem_patternsQijT_iff hm hn, Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Pattern.subpattern1_def,
    subpattern_congr_offset (mu2Subst x) (by omega) (by omega) (by omega) (by omega) hi_eq hj_eq]

/-- Period-4 invariance of `patternsQijT` in its phase indices for `1 ≤ i` and `1 ≤ j`. -/
@[simp]
theorem patternsQijT_add_four_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (s t m n : ℕ) :
    patternsQijT (i + 4 * s) (j + 4 * t) m n = patternsQijT i j m n := by
  have hi_eq : min ((i + 4 * s - 1) % 4) (3 * m) = min ((i - 1) % 4) (3 * m) := by
    have : (i + 4 * s - 1) % 4 = (i - 1) % 4 := by omega
    rw [this]
  have hj_eq : min ((j + 4 * t - 1) % 4) (3 * n) = min ((j - 1) % 4) (3 * n) := by
    have : (j + 4 * t - 1) % 4 = (j - 1) % 4 := by omega
    rw [this]
  unfold patternsQijT; ext p; simp only [Finset.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [subpattern_congr_offset (mu2Subst x) (by omega) (by omega) (by omega) (by omega) hi_eq hj_eq]

/-- Every level-2 phase-split set `patternsQijT i j m n` is nonempty. -/
theorem patternsQijT_nonempty (i j m n : ℕ) : (patternsQijT i j m n).Nonempty := by
  unfold patternsQijT; exact (patternsInfT_nonempty m n).image _

private theorem mu2Subst_window_depends_on_prefix {R₁ C₁ R₂ C₂ i₀ j₀ m n m₀ n₀ : ℕ}
    (X : Pattern LetterA R₁ C₁) (Y : Pattern LetterA R₂ C₂)
    (hr₁ : i₀ + m ≤ 4 * R₁) (hc₁ : j₀ + n ≤ 4 * C₁)
    (hr₂ : i₀ + m ≤ 4 * R₂) (hc₂ : j₀ + n ≤ 4 * C₂)
    (hm₀ : (i₀ + m + 3) / 4 ≤ m₀) (hn₀ : (j₀ + n + 3) / 4 ≤ n₀)
    (hm₀_R₁ : m₀ ≤ R₁) (hn₀_C₁ : n₀ ≤ C₁) (hm₀_R₂ : m₀ ≤ R₂) (hn₀_C₂ : n₀ ≤ C₂)
    (hXY : X.subpattern 0 0 m₀ n₀ (by omega) (by omega) =
      Y.subpattern 0 0 m₀ n₀ (by omega) (by omega)) :
    (mu2Subst X).subpattern i₀ j₀ m n hr₁ hc₁ =
      (mu2Subst Y).subpattern i₀ j₀ m n hr₂ hc₂ := by
  ext r c; simp only [Pattern.subpattern_apply, mu2Subst_apply]
  have hcell := congr_fun₂ (congr_arg Pattern.entry hXY)
    ⟨(i₀ + r.1) / 4, by have := r.2; omega⟩ ⟨(j₀ + c.1) / 4, by have := c.2; omega⟩
  simp only [Pattern.subpattern_apply, Nat.zero_add] at hcell
  rw [hcell]

/-- Smaller-parent characterization of `patternsQijT`: any parent dimensions `m', n'` satisfying
`((i - 1) % 4 + m + 3) / 4 ≤ m'` and `((j - 1) % 4 + n + 3) / 4 ≤ n'` generate the exact same
level-2 phase set `patternsQijT i j m n`. -/
theorem patternsQijT_eq_image_of_le {i j m n m' n' : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hm' : ((i - 1) % 4 + m + 3) / 4 ≤ m') (hn' : ((j - 1) % 4 + n + 3) / 4 ≤ n') :
    patternsQijT i j m n =
      (patternsInfT m' n').image fun x ↦
        (mu2Subst x).subpattern ((i - 1) % 4) ((j - 1) % 4) m n (by omega) (by omega) := by
  have heq : patternsQijT i j m n =
      (patternsInfT m n).image fun x ↦
        (mu2Subst x).subpattern ((i - 1) % 4) ((j - 1) % 4) m n (by omega) (by omega) := by
    ext p; rw [mem_patternsQijT_iff hm hn, Finset.mem_image]
  rw [heq]
  exact image_subpattern_eq_of_mem_patternsInfT
    (f := fun {R C} (hR : ((i - 1) % 4 + m + 3) / 4 ≤ R)
      (hC : ((j - 1) % 4 + n + 3) / 4 ≤ C) (x : Pattern LetterA R C) ↦
      (mu2Subst x).subpattern ((i - 1) % 4) ((j - 1) % 4) m n (by omega) (by omega))
    (by omega) (by omega) hm' hn'
    fun X Y hR₁ hC₁ hR₂ hC₂ hXY ↦
      mu2Subst_window_depends_on_prefix X Y (by omega) (by omega) (by omega) (by omega)
        (le_refl _) (le_refl _) hR₁ hC₁ hR₂ hC₂ hXY

/-- Cellwise agreement between two applications of `mu` and the `4 × 4` block `mu2`. -/
theorem mu_mu_eq_mu2 (a : LetterA) (r c : Fin 4) :
    mu (mu a ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩)
      ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ = mu2 a r c := by
  fin_cases r <;> fin_cases c <;> cases a <;> decide

private theorem muSubst_muSubst_entry_match {m n m₁ n₁ i₁ j₁ i₀ j₀ : ℕ}
    (x : Pattern LetterA m₁ n₁)
    (hi₀ : i₀ < 2) (hj₀ : j₀ < 2) (r : Fin m) (c : Fin n)
    (hrm : (i₀ + m + 1) / 2 = m₁) (hcn : (j₀ + n + 1) / 2 = n₁) :
    mu (mu (x ⟨(i₁ % 2 + (i₀ + r.1) / 2) / 2, by have := r.2; omega⟩
        ⟨(j₁ % 2 + (j₀ + c.1) / 2) / 2, by have := c.2; omega⟩)
      ⟨(i₁ % 2 + (i₀ + r.1) / 2) % 2, by omega⟩
      ⟨(j₁ % 2 + (j₀ + c.1) / 2) % 2, by omega⟩)
      ⟨(i₀ + r.1) % 2, by omega⟩ ⟨(j₀ + c.1) % 2, by omega⟩ =
    mu2 (x ⟨((2 * i₁ + i₀) % 4 + r.1) / 4, by have := r.2; omega⟩
        ⟨((2 * j₁ + j₀) % 4 + c.1) / 4, by have := c.2; omega⟩)
      ⟨((2 * i₁ + i₀) % 4 + r.1) % 4, by omega⟩
      ⟨((2 * j₁ + j₀) % 4 + c.1) % 4, by omega⟩ := by
  have hr_q : (i₁ % 2 + (i₀ + r.1) / 2) / 2 = ((2 * i₁ + i₀) % 4 + r.1) / 4 := by omega
  have hc_q : (j₁ % 2 + (j₀ + c.1) / 2) / 2 = ((2 * j₁ + j₀) % 4 + c.1) / 4 := by omega
  have hr_m1 : (i₁ % 2 + (i₀ + r.1) / 2) % 2 = ((2 * i₁ + i₀) % 4 + r.1) % 4 / 2 := by omega
  have hc_m1 : (j₁ % 2 + (j₀ + c.1) / 2) % 2 = ((2 * j₁ + j₀) % 4 + c.1) % 4 / 2 := by omega
  have hr_m2 : (i₀ + r.1) % 2 = ((2 * i₁ + i₀) % 4 + r.1) % 4 % 2 := by omega
  have hc_m2 : (j₀ + c.1) % 2 = ((2 * j₁ + j₀) % 4 + c.1) % 4 % 2 := by omega
  rw [show (⟨(i₁ % 2 + (i₀ + r.1) / 2) / 2, by have := r.2; omega⟩ : Fin m₁) =
      ⟨((2 * i₁ + i₀) % 4 + r.1) / 4, by have := r.2; omega⟩ from Fin.ext hr_q,
    show (⟨(j₁ % 2 + (j₀ + c.1) / 2) / 2, by have := c.2; omega⟩ : Fin n₁) =
      ⟨((2 * j₁ + j₀) % 4 + c.1) / 4, by have := c.2; omega⟩ from Fin.ext hc_q,
    show (⟨(i₁ % 2 + (i₀ + r.1) / 2) % 2, by omega⟩ : Fin 2) =
      ⟨(((2 * i₁ + i₀) % 4 + r.1) % 4) / 2, by omega⟩ from Fin.ext hr_m1,
    show (⟨(j₁ % 2 + (j₀ + c.1) / 2) % 2, by omega⟩ : Fin 2) =
      ⟨(((2 * j₁ + j₀) % 4 + c.1) % 4) / 2, by omega⟩ from Fin.ext hc_m1,
    show (⟨(i₀ + r.1) % 2, by omega⟩ : Fin 2) =
      ⟨(((2 * i₁ + i₀) % 4 + r.1) % 4) % 2, by omega⟩ from Fin.ext hr_m2,
    show (⟨(j₀ + c.1) % 2, by omega⟩ : Fin 2) =
      ⟨(((2 * j₁ + j₀) % 4 + c.1) % 4) % 2, by omega⟩ from Fin.ext hc_m2]
  exact mu_mu_eq_mu2 _
    ⟨((2 * i₁ + i₀) % 4 + r.1) % 4, by omega⟩
    ⟨((2 * j₁ + j₀) % 4 + c.1) % 4, by omega⟩

/-- One-step `P`-to-`Q` representation: for any `i₁, j₁ : ℕ`, `i₀, j₀ < 2`, and `1 ≤ m, n`,
each level-2 phase set `patternsQijT (2 * i₁ + i₀ + 1) (2 * j₁ + j₀ + 1) m n` is the `muSubst`
window image of `patternsPijT (i₁ + 1) (j₁ + 1)` at dimensions
`((i₀ + m + 1) / 2) × ((j₀ + n + 1) / 2)`. -/
theorem patternsQijT_eq_image_patternsPijT (i₁ j₁ : ℕ) {i₀ j₀ m n : ℕ}
    (hi₀ : i₀ < 2) (hj₀ : j₀ < 2) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    patternsQijT (2 * i₁ + i₀ + 1) (2 * j₁ + j₀ + 1) m n =
      (patternsPijT (i₁ + 1) (j₁ + 1) ((i₀ + m + 1) / 2) ((j₀ + n + 1) / 2)).image fun y ↦
        (muSubst y).subpattern i₀ j₀ m n (by omega) (by omega) := by
  let m₁ := (i₀ + m + 1) / 2; let n₁ := (j₀ + n + 1) / 2
  have hm₁ : 1 ≤ m₁ := by dsimp [m₁]; omega
  have hn₁ : 1 ≤ n₁ := by dsimp [n₁]; omega
  rw [patternsQijT_eq_image_of_le hm hn (m' := m₁) (n' := n₁)
      (by dsimp [m₁]; omega) (by dsimp [n₁]; omega),
    patternsPijT_eq_image_of_le hm₁ hn₁ (m' := m₁) (n' := n₁)
      (by omega) (by omega), Finset.image_image]
  ext p; simp only [Finset.mem_image, Function.comp_apply, Nat.add_sub_cancel]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hrel : ((muSubst ((muSubst x).subpattern (i₁ % 2) (j₁ % 2) m₁ n₁
      (by omega) (by omega))).subpattern i₀ j₀ m n (by omega) (by omega)) =
      (mu2Subst x).subpattern ((2 * i₁ + i₀) % 4)
        ((2 * j₁ + j₀) % 4) m n (by omega) (by omega) := by
    ext r c
    simp only [Pattern.subpattern_apply, expandBlock_apply, mu2Subst_apply]
    exact muSubst_muSubst_entry_match x hi₀ hj₀ r c rfl rfl
  rw [hrel]

/-- For `1 ≤ m`, `1 ≤ n`, and `i, j ∈ {1, 2}`, `patternsPijT i j m n` equals the union of the
four level-2 phase sets `patternsQijT (i + k) (j + l) m n` over `(k, l) ∈ {0, 2} × {0, 2}`. -/
theorem patternsPijT_eq_biUnion_patternsQijT {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    patternsPijT i j m n =
      (({0, 2} ×ˢ {0, 2} : Finset (ℕ × ℕ))).biUnion fun p ↦
        patternsQijT (i + p.1) (j + p.2) m n := by
  have hi_le : i = 1 ∨ i = 2 := by simpa using hi
  have hj_le : j = 1 ∨ j = 2 := by simpa using hj
  rw [patternsPijT_eq_image_of_le hm hn (m' := m) (n' := n) (by omega) (by omega),
    patternsInfT_eq_biUnion_patternsPijT hm hn, Finset.biUnion_image]
  ext y; simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]; constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hy⟩
    refine ⟨2 * (a - 1), 2 * (b - 1), ⟨by omega, by omega⟩, ?_⟩
    rw [show i + 2 * (a - 1) = 2 * (a - 1) + (i - 1) + 1 by omega,
      show j + 2 * (b - 1) = 2 * (b - 1) + (j - 1) + 1 by omega,
      patternsQijT_eq_image_patternsPijT (a - 1) (b - 1) (by omega) (by omega) hm hn,
      show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
    rw [Finset.mem_image] at hy ⊢; obtain ⟨x, hx, rfl⟩ := hy
    have hm_sub : ((i - 1) + m + 1) / 2 ≤ m := by omega
    have hn_sub : ((j - 1) + n + 1) / 2 ≤ n := by omega
    have hm1 : 1 ≤ ((i - 1) + m + 1) / 2 := by omega
    have hn1 : 1 ≤ ((j - 1) + n + 1) / 2 := by omega
    let x' := x.subpattern 0 0 (((i - 1) + m + 1) / 2) (((j - 1) + n + 1) / 2)
      (Nat.le_trans (Nat.zero_add _).le hm_sub) (Nat.le_trans (Nat.zero_add _).le hn_sub)
    refine ⟨x', subpattern_topLeft_mem_patternsPijT hm1 hn1 hm_sub hn_sub hx, ?_⟩
    have hi_mod : (i - 1) % 2 = i - 1 := by omega
    have hj_mod : (j - 1) % 2 = j - 1 := by omega
    rw [subpattern_congr_offset (muSubst x) (by omega) (by omega) (by omega) (by omega)
      hi_mod hj_mod]
    symm; refine expandBlock_window_depends_on_prefix mu x x' _ _ _ _ (le_refl _) (le_refl _)
      hm_sub hn_sub (le_refl _) (le_refl _) ?_
    dsimp [x']; rw [Pattern.subpattern_subpattern]
  · rintro ⟨k, l, ⟨hk, hl⟩, hy⟩
    refine ⟨k / 2 + 1, l / 2 + 1, ⟨by omega, by omega⟩, ?_⟩
    rw [show i + k = 2 * (k / 2) + (i - 1) + 1 by omega,
      show j + l = 2 * (l / 2) + (j - 1) + 1 by omega,
      patternsQijT_eq_image_patternsPijT (k / 2) (l / 2) (by omega) (by omega) hm hn] at hy
    rw [Finset.mem_image] at hy ⊢; obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_patternsPijT_iff (by omega) (by omega)] at hz; obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨w, hw, hwu⟩ := exists_mem_patternsInfT_subpattern (m := m) (n := n)
      (r₀ := 0) (c₀ := 0) (by omega) (by omega) hu
    let k₀ := (k / 2 + 1 - 1) % 2; let l₀ := (l / 2 + 1 - 1) % 2
    let x₀ := (muSubst w).subpattern k₀ l₀ m n (by omega) (by omega)
    let y₀ := (muSubst u).subpattern k₀ l₀ (((i - 1) + m + 1) / 2) (((j - 1) + n + 1) / 2)
      (by omega) (by omega)
    refine ⟨x₀, (mem_patternsPijT_iff hm hn).mpr ⟨w, hw, rfl⟩, ?_⟩
    have hm_sub : ((i - 1) + m + 1) / 2 ≤ m := by omega
    have hn_sub : ((j - 1) + n + 1) / 2 ≤ n := by omega
    have hi_mod : (i - 1) % 2 = i - 1 := by omega
    have hj_mod : (j - 1) % 2 = j - 1 := by omega
    rw [subpattern_congr_offset (muSubst x₀) (by omega) (by omega) (by omega) (by omega)
      hi_mod hj_mod]
    symm; refine expandBlock_window_depends_on_prefix mu y₀ x₀ _ _ _ _ (le_refl _) (le_refl _)
      (le_refl _) (le_refl _) hm_sub hn_sub ?_
    dsimp [x₀, y₀]; rw [Pattern.subpattern_subpattern, Pattern.subpattern_subpattern]
    have hwu' := expandBlock_window_depends_on_prefix mu u w (i₀ := k₀) (j₀ := l₀)
      (m := ((i - 1) + m + 1) / 2) (n := ((j - 1) + n + 1) / 2)
      (by omega) (by omega) (by omega) (by omega)
      (m₀ := ((i - 1) + m + 1) / 2) (n₀ := ((j - 1) + n + 1) / 2)
      (by omega) (by omega) (le_refl _) (le_refl _) (by omega) (by omega)
      (by rw [Pattern.subpattern_self, hwu])
    ext r c
    have hcell := congr_fun₂ (congr_arg Pattern.entry hwu') r c
    simpa only [Pattern.subpattern_apply, Nat.add_zero] using hcell

private def qijT2x2Codes (i₀ j₀ : ℕ) : List ℕ :=
  codesT5.map fun k ↦
    let a00 := LetterA.ofFin16 ⟨k % 16, by omega⟩
    let a01 := LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩
    let a10 := LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩
    let a11 := LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩
    let f := fun r c : ℕ ↦
      let a := if r / 4 = 0 then (if c / 4 = 0 then a00 else a01)
        else (if c / 4 = 0 then a10 else a11)
      (mu2 a ⟨r % 4, by omega⟩ ⟨c % 4, by omega⟩).toFin16.1
    f i₀ j₀ + 16 * (f i₀ (j₀ + 1) + 16 * (f (i₀ + 1) j₀ + 16 * f (i₀ + 1) (j₀ + 1)))

private theorem encodeA2x2_mu2_cell {i₀ j₀ k : ℕ} (hi : i₀ + 2 ≤ 8) (hj : j₀ + 2 ≤ 8)
    (r c : Fin 2) :
    (mu2 (if (i₀ + r.1) / 4 = 0 then
        (if (j₀ + c.1) / 4 = 0 then LetterA.ofFin16 ⟨k % 16, by omega⟩
         else LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩)
      else
        (if (j₀ + c.1) / 4 = 0 then LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩
         else LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩))
      ⟨(i₀ + r.1) % 4, by omega⟩ ⟨(j₀ + c.1) % 4, by omega⟩).toFin16.1 =
      (((mu2Subst (decodeA2x2 k)).subpattern i₀ j₀ 2 2 hi hj) r c).toFin16.1 := by
  simp only [Pattern.subpattern_apply, mu2Subst_apply]
  have hr2 : (i₀ + r.1) / 4 = 0 ∨ (i₀ + r.1) / 4 = 1 := by have := r.2; omega
  have hc2 : (j₀ + c.1) / 4 = 0 ∨ (j₀ + c.1) / 4 = 1 := by have := c.2; omega
  rcases hr2 with hr0 | hr1 <;> rcases hc2 with hc0 | hc1
  · simp [hr0, hc0]
  · simp [hr0, hc1]
  · simp [hr1, hc0]
  · simp [hr1, hc1]

private theorem encodeA2x2_mu2Subst_subpattern_eq (i₀ j₀ : ℕ) (hi : i₀ + 2 ≤ 8)
    (hj : j₀ + 2 ≤ 8) (k : ℕ) :
    encodeA2x2 ((mu2Subst (decodeA2x2 k)).subpattern i₀ j₀ 2 2 hi hj) =
      let a00 := LetterA.ofFin16 ⟨k % 16, by omega⟩
      let a01 := LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩
      let a10 := LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩
      let a11 := LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩
      let f := fun r c : ℕ ↦
        let a := if r / 4 = 0 then (if c / 4 = 0 then a00 else a01)
          else (if c / 4 = 0 then a10 else a11)
        (mu2 a ⟨r % 4, by omega⟩ ⟨c % 4, by omega⟩).toFin16.1
      f i₀ j₀ + 16 * (f i₀ (j₀ + 1) + 16 * (f (i₀ + 1) j₀ + 16 * f (i₀ + 1) (j₀ + 1))) := by
  rw [encodeA2x2_def]
  have c00 := encodeA2x2_mu2_cell (k := k) hi hj 0 0
  have c01 := encodeA2x2_mu2_cell (k := k) hi hj 0 1
  have c10 := encodeA2x2_mu2_cell (k := k) hi hj 1 0
  have c11 := encodeA2x2_mu2_cell (k := k) hi hj 1 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at *
  rw [← c00, ← c01, ← c10, ← c11]

private theorem mem_patternsQijT_two_imp_mem (i j : ℕ) (p : Pattern LetterA 2 2)
    (hp : p ∈ patternsQijT i j 2 2) :
    encodeA2x2 p ∈ qijT2x2Codes ((i - 1) % 4) ((j - 1) % 4) := by
  have heq := patternsQijT_eq_image_of_le (i := i) (j := j) (m := 2) (n := 2)
    (m' := 2) (n' := 2) (by decide) (by decide) (by omega) (by omega)
  rw [heq, Finset.mem_image] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  rw [mem_patternsInfT_two_two_iff_encode_mem_codesT5] at hx
  rw [qijT2x2Codes, List.mem_map]
  refine ⟨encodeA2x2 x, hx, ?_⟩
  rw [← encodeA2x2_mu2Subst_subpattern_eq ((i - 1) % 4) ((j - 1) % 4) (by omega) (by omega),
    decodeA2x2_encodeA2x2]

private def checkQ2x2Quad (i₀ j₀ : ℕ) : Bool :=
  listsDisjoint (qijT2x2Codes i₀ j₀) (qijT2x2Codes i₀ (j₀ + 2)) &&
  listsDisjoint (qijT2x2Codes i₀ j₀) (qijT2x2Codes (i₀ + 2) j₀) &&
  listsDisjoint (qijT2x2Codes i₀ j₀) (qijT2x2Codes (i₀ + 2) (j₀ + 2)) &&
  listsDisjoint (qijT2x2Codes i₀ (j₀ + 2)) (qijT2x2Codes (i₀ + 2) j₀) &&
  listsDisjoint (qijT2x2Codes i₀ (j₀ + 2)) (qijT2x2Codes (i₀ + 2) (j₀ + 2)) &&
  listsDisjoint (qijT2x2Codes (i₀ + 2) j₀) (qijT2x2Codes (i₀ + 2) (j₀ + 2))

private theorem qijT2x2_disj_all :
    (checkQ2x2Quad 0 0 && checkQ2x2Quad 0 1 && checkQ2x2Quad 1 0 && checkQ2x2Quad 1 1) = true := by
  decide

private theorem qijT2x2_disj_aux {i₀ j₀ a₁ b₁ a₂ b₂ : ℕ}
    (hi₀ : i₀ < 2) (hj₀ : j₀ < 2) (ha₁ : a₁ = 0 ∨ a₁ = 2) (hb₁ : b₁ = 0 ∨ b₁ = 2)
    (ha₂ : a₂ = 0 ∨ a₂ = 2) (hb₂ : b₂ = 0 ∨ b₂ = 2) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) {k : ℕ}
    (hk₁ : k ∈ qijT2x2Codes (i₀ + a₁) (j₀ + b₁))
    (hk₂ : k ∈ qijT2x2Codes (i₀ + a₂) (j₀ + b₂)) : False := by
  have hall := qijT2x2_disj_all
  change _ = true at hall
  have hc : checkQ2x2Quad i₀ j₀ = true := by
    rcases (by omega : i₀ = 0 ∨ i₀ = 1) with rfl | rfl <;>
      rcases (by omega : j₀ = 0 ∨ j₀ = 1) with rfl | rfl
    · exact bool_and_left (bool_and_left (bool_and_left hall))
    · exact bool_and_right (bool_and_left (bool_and_left hall))
    · exact bool_and_right (bool_and_left hall)
    · exact bool_and_right hall
  change _ = true at hc
  have h01 := bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hc))))
  have h02 := bool_and_right (bool_and_left (bool_and_left (bool_and_left (bool_and_left hc))))
  have h03 := bool_and_right (bool_and_left (bool_and_left (bool_and_left hc)))
  have h12 := bool_and_right (bool_and_left (bool_and_left hc))
  have h13 := bool_and_right (bool_and_left hc)
  have h23 := bool_and_right hc
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
    rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
  · omega
  · exact listsDisjoint_false h01 hk₁ hk₂
  · exact listsDisjoint_false h02 hk₁ hk₂
  · exact listsDisjoint_false h03 hk₁ hk₂
  · exact listsDisjoint_false h01 hk₂ hk₁
  · omega
  · exact listsDisjoint_false h12 hk₁ hk₂
  · exact listsDisjoint_false h13 hk₁ hk₂
  · exact listsDisjoint_false h02 hk₂ hk₁
  · exact listsDisjoint_false h12 hk₂ hk₁
  · omega
  · exact listsDisjoint_false h23 hk₁ hk₂
  · exact listsDisjoint_false h03 hk₂ hk₁
  · exact listsDisjoint_false h13 hk₂ hk₁
  · exact listsDisjoint_false h23 hk₂ hk₁
  · omega

private theorem pairwiseDisjoint_patternsQijT_two {i j : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ)) :
    (({0, 2} ×ˢ {0, 2} : Set (ℕ × ℕ))).PairwiseDisjoint
      (fun p ↦ patternsQijT (i + p.1) (j + p.2) 2 2) := by
  intro u hu v hv huv
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  change Disjoint (patternsQijT (i + u.1) (j + u.2) 2 2) (patternsQijT (i + v.1) (j + v.2) 2 2)
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  have hb₁ := mem_patternsQijT_two_imp_mem (i + u.1) (j + u.2) p hp₁
  have hb₂ := mem_patternsQijT_two_imp_mem (i + v.1) (j + v.2) p hp₂
  have hi_le : i = 1 ∨ i = 2 := by simpa using hi
  have hj_le : j = 1 ∨ j = 2 := by simpa using hj
  have hi_bnd : 1 ≤ i ∧ i ≤ 2 := by rcases hi_le with rfl | rfl <;> omega
  have hj_bnd : 1 ≤ j ∧ j ≤ 2 := by rcases hj_le with rfl | rfl <;> omega
  rw [show (i + u.1 - 1) % 4 = (i - 1) + u.1 by omega,
    show (j + u.2 - 1) % 4 = (j - 1) + u.2 by omega] at hb₁
  rw [show (i + v.1 - 1) % 4 = (i - 1) + v.1 by omega,
    show (j + v.2 - 1) % 4 = (j - 1) + v.2 by omega] at hb₂
  exact qijT2x2_disj_aux (by omega) (by omega) hu.1 hu.2 hv.1 hv.2
    (by by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)) hb₁ hb₂

private theorem subpattern_topLeft_mem_patternsQijT {i j m n m' n' : ℕ}
    (hm' : 1 ≤ m') (hn' : 1 ≤ n') (hmm : m' ≤ m) (hnn : n' ≤ n)
    {p : Pattern LetterA m n} (hp : p ∈ patternsQijT i j m n) :
    p.subpattern 0 0 m' n' (by omega) (by omega) ∈ patternsQijT i j m' n' := by
  rw [mem_patternsQijT_iff (by omega) (by omega)] at hp; obtain ⟨x, hx, rfl⟩ := hp
  rw [mem_patternsQijT_iff hm' hn']
  refine ⟨x.subpattern 0 0 m' n' (by omega) (by omega),
    subpattern_mem_patternsInfT hx 0 0 (by omega) (by omega), ?_⟩
  rw [Pattern.subpattern_subpattern]
  ext r c; simp only [Pattern.subpattern_apply, mu2Subst_apply, Nat.add_zero, Nat.zero_add]

/-- Pairwise disjointness of the four level-2 phase sets `patternsQijT (i + k) (j + l) m n`
over `(k, l) ∈ {0, 2} × {0, 2}` for every `(i, j) ∈ {1, 2} × {1, 2}` and all `m ≥ 2, n ≥ 2`. -/
theorem pairwiseDisjoint_patternsQijT {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (({0, 2} ×ˢ {0, 2} : Set (ℕ × ℕ))).PairwiseDisjoint
      (fun p ↦ patternsQijT (i + p.1) (j + p.2) m n) := by
  intro u hu v hv huv
  have hdisj2 : Disjoint (patternsQijT (i + u.1) (j + u.2) 2 2)
      (patternsQijT (i + v.1) (j + v.2) 2 2) :=
    pairwiseDisjoint_patternsQijT_two hi hj hu hv huv
  change Disjoint (patternsQijT (i + u.1) (j + u.2) m n)
    (patternsQijT (i + v.1) (j + v.2) m n)
  rw [Finset.disjoint_left] at hdisj2 ⊢
  intro p hp₁ hp₂
  exact hdisj2 (subpattern_topLeft_mem_patternsQijT (by decide) (by decide) hm hn hp₁)
    (subpattern_topLeft_mem_patternsQijT (by decide) (by decide) hm hn hp₂)

/-- Cardinality decomposition of `patternsPijT i j m n` as the sum of its four level-2 phase-set
cardinalities `patternsQijT (i + k) (j + l) m n` for `i, j ∈ {1, 2}` and `m ≥ 2, n ≥ 2`. -/
theorem card_patternsPijT_eq_sum_patternsQijT {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (patternsPijT i j m n).card =
      (patternsQijT i j m n).card + (patternsQijT i (j + 2) m n).card +
        (patternsQijT (i + 2) j m n).card + (patternsQijT (i + 2) (j + 2) m n).card := by
  have hdisj : (({0, 2} ×ˢ {0, 2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ patternsQijT (i + p.1) (j + p.2) m n) := by
    simpa [Finset.coe_product] using pairwiseDisjoint_patternsQijT hi hj hm hn
  rw [patternsPijT_eq_biUnion_patternsQijT hi hj (by omega) (by omega),
    Finset.card_biUnion hdisj,
    (by decide : ({0, 2} ×ˢ {0, 2} : Finset (ℕ × ℕ)) = {(0, 0), (0, 2), (2, 0), (2, 2)})]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, OfNat.zero_ne_ofNat,
    OfNat.ofNat_ne_zero, and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, Nat.add_zero]
  omega

/-- Non-disjointness of level-2 phase sets at size `1 × 1`: `patternsQijT 1 1 1 1` and
`patternsQijT 1 3 1 1` share `.I`. -/
theorem not_disjoint_patternsQijT_one :
    ¬ Disjoint (patternsQijT 1 1 1 1) (patternsQijT 1 3 1 1) := by
  rw [Finset.not_disjoint_iff]
  have hN : Pattern.singleton .N ∈ patternsInfT 1 1 :=
    patternsOf_tileT_subset_patternsInfT 0 1 1 (self_mem_patternsOf (tileT 0))
  refine ⟨Pattern.singleton .I, ?_, ?_⟩
  · rw [mem_patternsQijT_iff (by decide) (by decide)]
    exact ⟨Pattern.singleton .N, hN, Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl⟩
  · rw [mem_patternsQijT_iff (by decide) (by decide)]
    exact ⟨Pattern.singleton .N, hN, Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl⟩


end Papers.arxiv_2409_03068
