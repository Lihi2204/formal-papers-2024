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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2409_03068.Prerequisites
import Mathlib.Tactic.FinCases

/-!
# Finite and Infinite Subpattern Sets and Two-by-Two Plateau Enumeration

This module formalizes rectangular subpattern sets of finite and infinite 2-dimensional
paperfolding grids, nested supertile inclusions, plateau stabilization, four-sided extendability in
`patternsInfT`, and the computable `2 × 2` pattern plateau in Lean under standard Lean axioms:

1. Finite subpattern sets `patternsOf`, infinite subpattern sets `patternsInf`, finite subpattern
   `Finset`s `patternsInfT` and `patternsInfS`, and the square pattern complexity function
   `patternComplexity`.
2. Nested supertile inclusion `tileT_mem_patternsOf_succ`, plateau stabilization
   `patternsOf_tileT_eq_of_plateau`, interior supertile recurrence
   `tileT_add_three_interior_subpattern`, and four-sided extendability
   `exists_mem_patternsInfT_subpattern`.
3. Computable `2 × 2` window expansion `step2x2` and `pt2x2`, proving
   `patternsOf (tileT 5) 2 2 = patternsOf (tileT 6) 2 2 = patternsInfT 2 2` with cardinality `76`,
   and exposing `codesT4`, `codesT5`, `list2x2InfT`, and `list2x2TileT4`.

## Main declarations

* `Papers.«arxiv-2409.03068».patternsOf`, `Papers.«arxiv-2409.03068».patternsInf`,
  `Papers.«arxiv-2409.03068».patternsInfT`, `Papers.«arxiv-2409.03068».patternsInfS`,
  `Papers.«arxiv-2409.03068».patternComplexity`
* `Papers.«arxiv-2409.03068».tileT_mem_patternsOf_succ`,
  `Papers.«arxiv-2409.03068».patternsOf_tileT_eq_of_plateau`,
  `Papers.«arxiv-2409.03068».patternsOf_tileT_eq_patternsInfT_of_plateau`,
  `Papers.«arxiv-2409.03068».exists_mem_patternsInfT_subpattern`
* `Papers.«arxiv-2409.03068».step2x2`, `Papers.«arxiv-2409.03068».pt2x2`,
  `Papers.«arxiv-2409.03068».encodeA2x2`, `Papers.«arxiv-2409.03068».decodeA2x2`,
  `Papers.«arxiv-2409.03068».codesT4`, `Papers.«arxiv-2409.03068».codesT5`,
  `Papers.«arxiv-2409.03068».card_patternsInfT_two_two`

## Source correspondence

* Section 3 (`\label{sec:patterns}`, `arXiv:2409.03068v1`): equation `\label{def:An}`,
  Lemma 3.1 (`\label{lemma:inclusion}`), Lemma 3.2 (`\label{lemma:uniqueplateau}`), and the
  `2 × 2` enumeration part of Example 3.3 (`\label{ex:patterncount}`).
-/

@[expose] public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Finite and Infinite Pattern Sets and Complexity -/

/-- Equational bridge `tileT n = supertile n .N`. -/
theorem tileT_eq_supertile (n : ℕ) : tileT n = supertile n .N := rfl

/-- Recursive block-substitution formula for `tileT (n + 1)` in terms of `muSubst (tileT n)`. -/
theorem tileT_succ (n : ℕ) :
    tileT (n + 1) =
      (muSubst (tileT n)).castTo
        ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)
        ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm) := rfl

/-- Equational bridge `infS = infBlockSubst phi infT`. -/
theorem infS_eq_infBlockSubst : infS = infBlockSubst phi infT := rfl

/-- Equational bridge expressing `mu2Subst` as two applications of `muSubst`. -/
theorem mu2Subst_eq_muSubst {m n : ℕ} (X : Pattern LetterA m n) :
    mu2Subst X =
      (muSubst (muSubst X)).castTo (Nat.mul_assoc 2 2 m).symm (Nat.mul_assoc 2 2 n).symm := rfl

/-- The `Finset` of all `m × n` rectangular subpatterns occurring in a finite `R × C` pattern
`X`. Returns `∅` when `R < m` or `C < n`. -/
def patternsOf {α : Type*} [DecidableEq α] {R C : ℕ} (X : Pattern α R C) (m n : ℕ) :
    Finset (Pattern α m n) :=
  if h : m ≤ R ∧ n ≤ C then
    (Finset.univ : Finset (Fin (R + 1 - m))).biUnion fun r ↦
      (Finset.univ : Finset (Fin (C + 1 - n))).image fun c ↦
        X.subpattern r.1 c.1 m n (by have := r.2; omega) (by have := c.2; omega)
  else
    ∅

/-- Characterization of membership in `patternsOf X m n` via 0-based `Pattern.subpattern`. -/
theorem mem_patternsOf_iff {α : Type*} [DecidableEq α] {R C m n : ℕ}
    {X : Pattern α R C} {Y : Pattern α m n} :
    Y ∈ patternsOf X m n ↔
      ∃ (r₀ c₀ : ℕ) (hr : r₀ + m ≤ R) (hc : c₀ + n ≤ C),
        X.subpattern r₀ c₀ m n hr hc = Y := by
  unfold patternsOf; split_ifs with h
  · simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    exact ⟨fun ⟨r, c, hrc⟩ ↦ ⟨r.1, c.1, by have := r.2; omega, by have := c.2; omega, hrc⟩,
      fun ⟨r₀, c₀, hr, hc, hrc⟩ ↦ ⟨⟨r₀, by omega⟩, ⟨c₀, by omega⟩, hrc⟩⟩
  · simp only [Finset.notMem_empty, false_iff]; rintro ⟨r₀, c₀, hr, hc, -⟩; omega

/-- Characterization of membership in `patternsOf X m n` via 1-based `Pattern.subpattern1`. -/
theorem mem_patternsOf_iff_subpattern1 {α : Type*} [DecidableEq α] {R C m n : ℕ}
    {X : Pattern α R C} {Y : Pattern α m n} :
    Y ∈ patternsOf X m n ↔
      ∃ (r c : ℕ) (hr1 : 1 ≤ r) (hc1 : 1 ≤ c) (hr : r + m ≤ R + 1) (hc : c + n ≤ C + 1),
        X.subpattern1 r c m n hr1 hc1 hr hc = Y := by
  rw [mem_patternsOf_iff]; constructor
  · rintro ⟨r₀, c₀, hr, hc, hY⟩
    exact ⟨r₀ + 1, c₀ + 1, by omega, by omega, by omega, by omega,
      by rw [Pattern.subpattern1_def]; exact hY⟩
  · rintro ⟨r, c, hr1, hc1, hr, hc, hY⟩
    rw [Pattern.subpattern1_def] at hY; exact ⟨r - 1, c - 1, by omega, by omega, hY⟩

/-- Every valid subpattern of `X` belongs to `patternsOf X m n`. -/
theorem subpattern_mem_patternsOf {α : Type*} [DecidableEq α] {R C : ℕ}
    (X : Pattern α R C) (r₀ c₀ m n : ℕ) (hr : r₀ + m ≤ R) (hc : c₀ + n ≤ C) :
    X.subpattern r₀ c₀ m n hr hc ∈ patternsOf X m n :=
  mem_patternsOf_iff.mpr ⟨r₀, c₀, hr, hc, rfl⟩

/-- Every finite pattern `X` belongs to its full-size pattern set `patternsOf X R C`. -/
theorem self_mem_patternsOf {α : Type*} [DecidableEq α] {R C : ℕ} (X : Pattern α R C) :
    X ∈ patternsOf X R C := by
  have h := subpattern_mem_patternsOf X 0 0 R C (by omega) (by omega)
  rwa [Pattern.subpattern_self] at h

/-- Casting the ambient dimensions of `X` leaves `patternsOf` unchanged. -/
@[simp]
theorem patternsOf_cast {α : Type*} [DecidableEq α] {R R' C C' : ℕ}
    (hR : R = R') (hC : C = C') (X : Pattern α R C) (m n : ℕ) :
    patternsOf (Pattern.cast hR hC X) m n = patternsOf X m n := by
  subst hR; subst hC; rfl

/-- Transitivity of subpattern occurrence: if `Y ∈ patternsOf X M N`, then every `m × n`
subpattern of `Y` also occurs in `X`. -/
theorem patternsOf_subpattern_subset {α : Type*} [DecidableEq α] {R C M N m n : ℕ}
    {X : Pattern α R C} {Y : Pattern α M N} (hY : Y ∈ patternsOf X M N) :
    patternsOf Y m n ⊆ patternsOf X m n := by
  obtain ⟨r₀, c₀, hr₀, hc₀, rfl⟩ := mem_patternsOf_iff.mp hY
  intro Z hZ; obtain ⟨r₁, c₁, hr₁, hc₁, rfl⟩ := mem_patternsOf_iff.mp hZ
  rw [Pattern.subpattern_subpattern]
  exact subpattern_mem_patternsOf X (r₀ + r₁) (c₀ + c₁) m n (by omega) (by omega)

/-- The full-size `R × C` subpattern set of `X` is the singleton `{X}`. -/
@[simp]
theorem patternsOf_self_eq_singleton {α : Type*} [DecidableEq α] {R C : ℕ} (X : Pattern α R C) :
    patternsOf X R C = {X} := by
  ext Y; rw [mem_patternsOf_iff, Finset.mem_singleton]; constructor
  · rintro ⟨r₀, c₀, hr, hc, hY⟩
    obtain ⟨rfl, rfl⟩ : r₀ = 0 ∧ c₀ = 0 := ⟨by omega, by omega⟩
    exact hY.symm.trans (Pattern.subpattern_self X hr hc)
  · rintro rfl; exact ⟨0, 0, by omega, by omega, Pattern.subpattern_self Y⟩

/-- The set of all `m × n` finite rectangular subpatterns occurring in an infinite grid
`X : InfPattern α`. -/
def patternsInf {α : Type*} (X : InfPattern α) (m n : ℕ) : Set (Pattern α m n) :=
  {p | ∃ (r₀ : ℕ) (c₀ : NegInt) (hc : c₀.1 + (n : ℤ) ≤ 0), X.subpattern r₀ c₀ m n hc = p}

/-- Membership in `patternsInf X m n` holds iff the pattern occurs at some `(r₀, c₀)` in `X`. -/
@[simp]
theorem mem_patternsInf_iff {α : Type*} {X : InfPattern α} {m n : ℕ} {p : Pattern α m n} :
    p ∈ patternsInf X m n ↔
      ∃ (r₀ : ℕ) (c₀ : NegInt) (hc : c₀.1 + (n : ℤ) ≤ 0), X.subpattern r₀ c₀ m n hc = p :=
  Iff.rfl

/-- Every valid window of an infinite grid `X` belongs to `patternsInf X m n`. -/
theorem subpattern_mem_patternsInf {α : Type*} (X : InfPattern α) (r₀ : ℕ) (c₀ : NegInt)
    (m n : ℕ) (hc : c₀.1 + (n : ℤ) ≤ 0) :
    X.subpattern r₀ c₀ m n hc ∈ patternsInf X m n := ⟨r₀, c₀, hc, rfl⟩

/-- The `Finset` of all `m × n` subpatterns occurring in the infinite supertile grid `infT`. -/
@[irreducible] noncomputable def patternsInfT (m n : ℕ) : Finset (Pattern LetterA m n) := by
  classical exact Finset.univ.filter (· ∈ patternsInf infT m n)

/-- The `Finset` of all `m × n` subpatterns occurring in the infinite coded grid `infS`. -/
@[irreducible] noncomputable def patternsInfS (m n : ℕ) : Finset (Pattern LetterB m n) := by
  classical exact Finset.univ.filter (· ∈ patternsInf infS m n)

/-- Membership in `patternsInfT m n` agrees with `patternsInf infT m n`. -/
@[simp]
theorem mem_patternsInfT_iff {m n : ℕ} {p : Pattern LetterA m n} :
    p ∈ patternsInfT m n ↔ p ∈ patternsInf infT m n := by
  unfold patternsInfT; classical simp

/-- Membership in `patternsInfS m n` agrees with `patternsInf infS m n`. -/
@[simp]
theorem mem_patternsInfS_iff {m n : ℕ} {p : Pattern LetterB m n} :
    p ∈ patternsInfS m n ↔ p ∈ patternsInf infS m n := by
  unfold patternsInfS; classical simp

/-- Bridge between `patternsInfT` and finite supertiles `tileT k`: an `m × n` pattern occurs in
`infT` if and only if it occurs in `tileT k` for some `k : ℕ`. -/
theorem mem_patternsInfT_iff_exists_tileT {m n : ℕ} (p : Pattern LetterA m n) :
    p ∈ patternsInfT m n ↔ ∃ k, p ∈ patternsOf (tileT k) m n := by
  rw [mem_patternsInfT_iff, mem_patternsInf_iff]; constructor
  · rintro ⟨r₀, c₀, hc, rfl⟩
    obtain ⟨k, c₁, hr₁, hc₁, hsub⟩ := exists_tileT_subpattern_eq_infT_subpattern r₀ c₀ m n hc
    exact ⟨k, mem_patternsOf_iff.mpr ⟨r₀, c₁, hr₁, hc₁, hsub⟩⟩
  · rintro ⟨k, hp⟩; obtain ⟨r₀, c₀, hr, hc, rfl⟩ := mem_patternsOf_iff.mp hp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, ⟨-1, by omega⟩, by dsimp; omega, Pattern.ext fun _ j ↦ Fin.elim0 j⟩
    · have hc_lt : c₀ < 2 ^ k := by omega
      rw [tileT_subpattern_eq_infT_subpattern k r₀ c₀ m n hr hc hc_lt]
      exact ⟨r₀, ⟨(c₀ : ℤ) - 2 ^ k, sub_two_pow_lt_zero hc_lt⟩, _, rfl⟩

/-- Every subpattern of `tileT k` belongs to `patternsInfT`. -/
theorem patternsOf_tileT_subset_patternsInfT (k m n : ℕ) :
    patternsOf (tileT k) m n ⊆ patternsInfT m n :=
  fun p hp ↦ (mem_patternsInfT_iff_exists_tileT p).mpr ⟨k, hp⟩

/-- Bridge between `patternsInfS` and finite coded patterns `tileS k`: an `m × n` pattern occurs
in `infS` if and only if it occurs in `tileS k` for some `k ≥ 1`. -/
theorem mem_patternsInfS_iff_exists_tileS {m n : ℕ} (p : Pattern LetterB m n) :
    p ∈ patternsInfS m n ↔ ∃ k ≥ 1, p ∈ patternsOf (tileS k) m n := by
  rw [mem_patternsInfS_iff, mem_patternsInf_iff]; constructor
  · rintro ⟨r₀, c₀, hc, rfl⟩
    obtain ⟨k, c₁, hk, hr₁, hc₁, hsub⟩ := exists_tileS_subpattern_eq_infS_subpattern r₀ c₀ m n hc
    exact ⟨k, hk, mem_patternsOf_iff.mpr ⟨r₀, c₁, hr₁, hc₁, hsub⟩⟩
  · rintro ⟨k, hk, hp⟩; obtain ⟨r₀, c₀, hr, hc, rfl⟩ := mem_patternsOf_iff.mp hp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, ⟨-1, by omega⟩, by dsimp; omega, Pattern.ext fun _ j ↦ Fin.elim0 j⟩
    · have hc_lt : c₀ < 2 ^ k := by omega
      rw [tileS_subpattern_eq_infS_subpattern hk r₀ c₀ m n hr hc hc_lt]
      exact ⟨r₀, ⟨(c₀ : ℤ) - 2 ^ k, sub_two_pow_lt_zero hc_lt⟩, _, rfl⟩

/-- Every subpattern of `tileS k` (for `1 ≤ k`) belongs to `patternsInfS`. -/
theorem patternsOf_tileS_subset_patternsInfS {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    patternsOf (tileS k) m n ⊆ patternsInfS m n :=
  fun p hp ↦ (mem_patternsInfS_iff_exists_tileS p).mpr ⟨k, hk, hp⟩

/-- Taking a subpattern of a pattern in `patternsInfT` stays in `patternsInfT`. -/
theorem subpattern_mem_patternsInfT {M N m n : ℕ} {X : Pattern LetterA M N}
    (hX : X ∈ patternsInfT M N) (r₀ c₀ : ℕ) (hr : r₀ + m ≤ M) (hc : c₀ + n ≤ N) :
    X.subpattern r₀ c₀ m n hr hc ∈ patternsInfT m n := by
  obtain ⟨k, hk⟩ := (mem_patternsInfT_iff_exists_tileT X).mp hX
  exact (mem_patternsInfT_iff_exists_tileT _).mpr
    ⟨k, patternsOf_subpattern_subset hk (subpattern_mem_patternsOf X r₀ c₀ m n hr hc)⟩

/-- Taking a subpattern of a pattern in `patternsInfS` stays in `patternsInfS`. -/
theorem subpattern_mem_patternsInfS {M N m n : ℕ} {X : Pattern LetterB M N}
    (hX : X ∈ patternsInfS M N) (r₀ c₀ : ℕ) (hr : r₀ + m ≤ M) (hc : c₀ + n ≤ N) :
    X.subpattern r₀ c₀ m n hr hc ∈ patternsInfS m n := by
  obtain ⟨k, hk1, hk⟩ := (mem_patternsInfS_iff_exists_tileS X).mp hX
  exact (mem_patternsInfS_iff_exists_tileS _).mpr
    ⟨k, hk1, patternsOf_subpattern_subset hk (subpattern_mem_patternsOf X r₀ c₀ m n hr hc)⟩

/-- Every `patternsInfT m n` is nonempty. -/
theorem patternsInfT_nonempty (m n : ℕ) : (patternsInfT m n).Nonempty := by
  let c₀ : NegInt := ⟨-((n : ℤ) + 1), by omega⟩
  exact ⟨infT.subpattern 0 c₀ m n (by dsimp [c₀]; omega),
    mem_patternsInfT_iff.mpr (subpattern_mem_patternsInf infT 0 c₀ m n _)⟩

/-- Square pattern complexity `A_n := |P(S, n × n)|` counting distinct `n × n` subpatterns in the
infinite coded paperfolding grid `infS`. -/
noncomputable def patternComplexity (n : ℕ) : ℕ := (patternsInfS n n).card

/-- Unfolding lemma for `patternComplexity`. -/
theorem patternComplexity_def (n : ℕ) : patternComplexity n = (patternsInfS n n).card := rfl

/-- `patternComplexity n` equals `(patternsInf infS n n).ncard`. -/
theorem patternComplexity_eq_ncard (n : ℕ) :
    patternComplexity n = (patternsInf infS n n).ncard := by
  have hset : (patternsInfS n n : Set (Pattern LetterB n n)) = patternsInf infS n n := by
    ext p; simp
  rw [patternComplexity_def, ← hset, Set.ncard_coe_finset]

/-! ### 2. Nested Supertile Inclusion, Plateau Stabilization, and Four-Sided Extendability -/

/-- Every supertile `tileT n` occurs as the top-right `2^n × 2^n` subpattern of `tileT (n + 1)`. -/
theorem tileT_mem_patternsOf_succ (n : ℕ) :
    tileT n ∈ patternsOf (tileT (n + 1)) (2 ^ n) (2 ^ n) :=
  mem_patternsOf_iff.mpr ⟨0, 2 ^ n, by rw [Nat.pow_succ]; omega,
    by rw [Nat.pow_succ]; omega, tileT_succ_topRight n⟩

/-- Subpattern sets of `tileT` are nested from `k` to `k + 1`. -/
theorem patternsOf_tileT_succ_subset (k m n : ℕ) :
    patternsOf (tileT k) m n ⊆ patternsOf (tileT (k + 1)) m n :=
  patternsOf_subpattern_subset (tileT_mem_patternsOf_succ k)

/-- Monotonicity of `patternsOf (tileT k) m n` in the supertile order `k`. -/
theorem patternsOf_tileT_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m n : ℕ) :
    patternsOf (tileT k₁) m n ⊆ patternsOf (tileT k₂) m n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact ih.trans (patternsOf_tileT_succ_subset (k₁ + d) m n)

/-- If `b ∈ patternsOf X M N`, then every `m × n` subpattern of `expandBlock σ b` also occurs in
`expandBlock σ X`. -/
theorem patternsOf_expandBlock_subset_of_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : α → Pattern β 2 2) {R C M N m n : ℕ} {X : Pattern α R C} {b : Pattern α M N}
    (hb : b ∈ patternsOf X M N) :
    patternsOf (expandBlock σ b) m n ⊆ patternsOf (expandBlock σ X) m n := by
  obtain ⟨r₀, c₀, hr₀, hc₀, rfl⟩ := mem_patternsOf_iff.mp hb
  refine patternsOf_subpattern_subset (M := 2 * M) (N := 2 * N) ?_
  rw [← expandBlock_subpattern_two_mul σ X r₀ c₀ M N hr₀ hc₀]
  exact subpattern_mem_patternsOf (expandBlock σ X) (2 * r₀) (2 * c₀) (2 * M) (2 * N)
    (by omega) (by omega)

/-- Window lifting lemma for `2 × 2` block expansion: when `1 ≤ m ≤ R` and `1 ≤ n ≤ C`, every
`m × n` subpattern of `expandBlock σ X` already occurs inside `expandBlock σ b` for some `m × n`
subpattern `b` of `X`. -/
theorem exists_mem_patternsOf_expandBlock {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : α → Pattern β 2 2) {R C m n : ℕ} (hm1 : 1 ≤ m) (hmR : m ≤ R)
    (hn1 : 1 ≤ n) (hnC : n ≤ C) {X : Pattern α R C} {a : Pattern β m n}
    (ha : a ∈ patternsOf (expandBlock σ X) m n) :
    ∃ b ∈ patternsOf X m n, a ∈ patternsOf (expandBlock σ b) m n := by
  obtain ⟨r₀, c₀, hr₀, hc₀, rfl⟩ := mem_patternsOf_iff.mp ha
  let r₁ := min (r₀ / 2) (R - m)
  let c₁ := min (c₀ / 2) (C - n)
  refine ⟨X.subpattern r₁ c₁ m n (by omega) (by omega),
    subpattern_mem_patternsOf X r₁ c₁ m n (by omega) (by omega), ?_⟩
  rw [← expandBlock_subpattern_two_mul σ X r₁ c₁ m n (by omega) (by omega)]
  refine mem_patternsOf_iff.mpr ⟨r₀ - 2 * r₁, c₀ - 2 * c₁, by omega, by omega, ?_⟩
  rw [Pattern.subpattern_subpattern]
  ext i j; simp only [Pattern.subpattern_apply]; congr 1 <;> exact Fin.ext (by dsimp only; omega)

/-- Exact characterization of `patternsOf (expandBlock σ X) m n` as the union of `m × n`
subpatterns of `expandBlock σ b` over `b ∈ patternsOf X m n` whenever `1 ≤ m ≤ R` and
`1 ≤ n ≤ C`. -/
theorem patternsOf_expandBlock_eq_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : α → Pattern β 2 2) {R C m n : ℕ} (hm1 : 1 ≤ m) (hmR : m ≤ R)
    (hn1 : 1 ≤ n) (hnC : n ≤ C) (X : Pattern α R C) :
    patternsOf (expandBlock σ X) m n =
      (patternsOf X m n).biUnion fun b ↦ patternsOf (expandBlock σ b) m n := by
  ext a; rw [Finset.mem_biUnion]
  exact ⟨exists_mem_patternsOf_expandBlock σ hm1 hmR hn1 hnC,
    fun ⟨_, hb, ha⟩ ↦ patternsOf_expandBlock_subset_of_mem σ hb ha⟩

/-- One-step `biUnion` recursion for `patternsOf (tileT (k + 1)) m m'` when `1 ≤ m ≤ 2^k` and
`1 ≤ m' ≤ 2^k`. -/
theorem patternsOf_tileT_succ_eq_biUnion {m m' k : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ k)
    (hm'1 : 1 ≤ m') (hm' : m' ≤ 2 ^ k) :
    patternsOf (tileT (k + 1)) m m' =
      (patternsOf (tileT k) m m').biUnion fun b ↦ patternsOf (muSubst b) m m' := by
  conv_lhs => rw [tileT_succ k, patternsOf_cast]
  exact patternsOf_expandBlock_eq_biUnion mu hm1 hm hm'1 hm' (tileT k)

private theorem patternsOf_tileT_succ_eq_of_eq {m m' k : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ k)
    (hm'1 : 1 ≤ m') (hm' : m' ≤ 2 ^ k)
    (hplat : patternsOf (tileT k) m m' = patternsOf (tileT (k + 1)) m m') :
    patternsOf (tileT (k + 1)) m m' = patternsOf (tileT (k + 2)) m m' := by
  have hm_succ : m ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hm'_succ : m' ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  calc
    patternsOf (tileT (k + 1)) m m' =
        (patternsOf (tileT k) m m').biUnion fun b ↦ patternsOf (muSubst b) m m' :=
      patternsOf_tileT_succ_eq_biUnion hm1 hm hm'1 hm'
    _ = (patternsOf (tileT (k + 1)) m m').biUnion fun b ↦ patternsOf (muSubst b) m m' := by
      rw [hplat]
    _ = patternsOf (tileT (k + 2)) m m' :=
      (patternsOf_tileT_succ_eq_biUnion hm1 hm_succ hm'1 hm'_succ).symm

/-- Plateau stabilization for square subpatterns of `tileT`: if `1 ≤ m ≤ 2^n` and
`patternsOf (tileT n) m m = patternsOf (tileT (n + 1)) m m`, then the equality persists for
`tileT (n + k)` for every `k : ℕ`. -/
theorem patternsOf_tileT_eq_of_plateau {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 2 ^ n)
    (hplat : patternsOf (tileT n) m m = patternsOf (tileT (n + 1)) m m) (k : ℕ) :
    patternsOf (tileT n) m m = patternsOf (tileT (n + k)) m m := by
  induction k with
  | zero => rfl
  | succ d ih =>
    rcases d with _ | d
    · exact hplat
    · have hstep : patternsOf (tileT (n + d)) m m = patternsOf (tileT (n + d + 1)) m m := by
        have hd : patternsOf (tileT n) m m = patternsOf (tileT (n + d)) m m := by
          rcases d with _ | d'
          · rfl
          · exact Finset.Subset.antisymm (patternsOf_tileT_mono (by omega) m m)
              (ih ▸ patternsOf_tileT_mono (by omega) m m)
        exact hd.symm.trans ih
      have hm_nd : m ≤ 2 ^ (n + d) :=
        Nat.le_trans hmn (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n d))
      exact ih.trans (patternsOf_tileT_succ_eq_of_eq hm hm_nd hm hm_nd hstep)

/-- Plateau stabilization to the infinite limit `patternsInfT`: if `1 ≤ m ≤ 2^n` and
`patternsOf (tileT n) m m = patternsOf (tileT (n + 1)) m m`, then
`patternsOf (tileT n) m m = patternsInfT m m`. -/
theorem patternsOf_tileT_eq_patternsInfT_of_plateau {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 2 ^ n)
    (hplat : patternsOf (tileT n) m m = patternsOf (tileT (n + 1)) m m) :
    patternsOf (tileT n) m m = patternsInfT m m := by
  refine Finset.Subset.antisymm (patternsOf_tileT_subset_patternsInfT n m m) fun p hp ↦ ?_
  obtain ⟨k, hk⟩ := (mem_patternsInfT_iff_exists_tileT p).mp hp
  rcases le_or_gt k n with hkn | hnk
  · exact patternsOf_tileT_mono hkn m m hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hnk)
    rwa [patternsOf_tileT_eq_of_plateau hm hmn hplat d]

/-- Interior `.N` witness inside `tileT 3` at 0-based row `4` and column `3`. -/
theorem tileT_three_four_three : tileT 3 ⟨4, by decide⟩ ⟨3, by decide⟩ = .N := by decide

/-- Interior recurrence of `tileT k` inside `tileT (k + 3)` at `(4 * 2^k, 3 * 2^k)`, leaving at
least `3 * 2^k` rows and columns of margin on all four sides. -/
theorem tileT_add_three_interior_subpattern (k : ℕ) :
    (tileT (k + 3)).subpattern (4 * 2 ^ k) (3 * 2 ^ k) (2 ^ k) (2 ^ k)
      (by rw [Nat.pow_add]; omega) (by rw [Nat.pow_add]; omega) = tileT k := by
  induction k with
  | zero => ext i j; fin_cases i; fin_cases j; exact tileT_three_four_three
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add]; omega
    have hpow4 : 2 ^ (k + 1 + 3) = 16 * 2 ^ k := by rw [Nat.pow_add]; omega
    ext i j
    have hi_lt : i.1 < 2 * 2 ^ k := by have := i.2; omega
    have hj_lt : j.1 < 2 * 2 ^ k := by have := j.2; omega
    have hsub := expandBlock_subpattern_two_mul mu (tileT (k + 3))
      (4 * 2 ^ k) (3 * 2 ^ k) (2 ^ k) (2 ^ k) (by omega) (by omega) (by omega) (by omega)
    rw [ih] at hsub
    have hcell := congr_fun₂ (congr_arg Pattern.entry hsub) ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
    simp only [Pattern.subpattern_apply] at hcell ⊢
    have hadd : k + 1 + 3 = (k + 3) + 1 := by omega
    have hT_lhs : tileT (k + 1 + 3)
        ⟨4 * 2 ^ (k + 1) + i.1, by omega⟩ ⟨3 * 2 ^ (k + 1) + j.1, by omega⟩ =
      expandBlock mu (tileT (k + 3))
        ⟨2 * (4 * 2 ^ k) + i.1, by omega⟩ ⟨2 * (3 * 2 ^ k) + j.1, by omega⟩ := by
      cases hadd; rw [tileT_succ (k + 3), Pattern.cast_apply]
      congr 1 <;> exact Fin.ext (by simp only [Fin.val_cast]; omega)
    have hT_rhs : tileT (k + 1) i j = expandBlock mu (tileT k) ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ := by
      rw [tileT_succ k, Pattern.cast_apply]; rfl
    rw [hT_lhs, hT_rhs]; exact hcell

private theorem le_two_pow_self (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => have := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega

/-- Four-sided extendability in `patternsInfT`: any `m' × n'` pattern `y ∈ patternsInfT m' n'`
can be extended on all four sides to an `m × n` pattern `x ∈ patternsInfT m n` containing `y` at
any prescribed offset `(r₀, c₀)` with `r₀ + m' ≤ m` and `c₀ + n' ≤ n`. -/
theorem exists_mem_patternsInfT_subpattern {m' n' m n r₀ c₀ : ℕ}
    (hr : r₀ + m' ≤ m) (hc : c₀ + n' ≤ n) {y : Pattern LetterA m' n'}
    (hy : y ∈ patternsInfT m' n') :
    ∃ x ∈ patternsInfT m n, x.subpattern r₀ c₀ m' n' hr hc = y := by
  obtain ⟨k₀, hk₀⟩ := (mem_patternsInfT_iff_exists_tileT y).mp hy
  let k := max k₀ (m + n)
  have hmn_pow : m + n ≤ 2 ^ k := by
    have hk_le : m + n ≤ k := Nat.le_max_right k₀ (m + n)
    exact Nat.le_trans hk_le (le_two_pow_self k)
  obtain ⟨ry, cy, hry, hcy, rfl⟩ :=
    mem_patternsOf_iff.mp (patternsOf_tileT_mono (Nat.le_max_left k₀ (m + n)) m' n' hk₀)
  change ry + m' ≤ 2 ^ k at hry
  change cy + n' ≤ 2 ^ k at hcy
  have hpow3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add]; omega
  refine ⟨(tileT (k + 3)).subpattern (4 * 2 ^ k + ry - r₀) (3 * 2 ^ k + cy - c₀) m n
    (by omega) (by omega), patternsOf_tileT_subset_patternsInfT (k + 3) m n
      (subpattern_mem_patternsOf _ _ _ m n _ _), ?_⟩
  rw [Pattern.subpattern_subpattern, ← tileT_add_three_interior_subpattern k,
    Pattern.subpattern_subpattern]
  ext i j; simp only [Pattern.subpattern_apply]; congr 1 <;> exact Fin.ext (by dsimp only; omega)

/-! ### 3. Computable `2 × 2` Window Expansion `pt2x2` and Initial Plateau Counts -/

/-- One-step computable `2 × 2` window expansion operator sending a `Finset` of `2 × 2` patterns
over `LetterA` to all `2 × 2` subpatterns occurring inside their `4 × 4` `muSubst` images. -/
def step2x2 (S : Finset (Pattern LetterA 2 2)) : Finset (Pattern LetterA 2 2) :=
  S.biUnion fun x ↦ patternsOf (muSubst x) 2 2

/-- At order `1`, `patternsOf (tileT 1) 2 2` is the singleton `{tileT 1}`. -/
theorem patternsOf_tileT_one_two_two : patternsOf (tileT 1) 2 2 = {tileT 1} :=
  patternsOf_self_eq_singleton (tileT 1)

/-- For every `k ≥ 1`, the `2 × 2` subpatterns of `tileT (k + 1)` are obtained by applying
`step2x2` to `patternsOf (tileT k) 2 2`. -/
theorem patternsOf_tileT_succ_two_two {k : ℕ} (hk : 1 ≤ k) :
    patternsOf (tileT (k + 1)) 2 2 = step2x2 (patternsOf (tileT k) 2 2) := by
  have h2k : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  exact patternsOf_tileT_succ_eq_biUnion (by decide) h2k (by decide) h2k

/-- Computable `Finset` of all `2 × 2` subpatterns of `infT`, obtained by iterating `step2x2`
four times from `{tileT 1}`. -/
def pt2x2 : Finset (Pattern LetterA 2 2) := (step2x2^[4]) {tileT 1}

/-- `patternsOf (tileT 5) 2 2` equals the computable `Finset` `pt2x2`. -/
theorem patternsOf_tileT_five_two_eq_pt2x2 : patternsOf (tileT 5) 2 2 = pt2x2 := by
  rw [patternsOf_tileT_succ_two_two (k := 4) (by decide),
    patternsOf_tileT_succ_two_two (k := 3) (by decide),
    patternsOf_tileT_succ_two_two (k := 2) (by decide),
    patternsOf_tileT_succ_two_two (k := 1) (by decide), patternsOf_tileT_one_two_two]; rfl

/-- Encodes a `2 × 2` pattern over `LetterA` into a natural number `< 65536`. -/
def encodeA2x2 (p : Pattern LetterA 2 2) : ℕ :=
  (p 0 0).toFin16.1 +
    16 * ((p 0 1).toFin16.1 + 16 * ((p 1 0).toFin16.1 + 16 * (p 1 1).toFin16.1))

/-- Decodes a natural number back into a `2 × 2` pattern over `LetterA`. -/
def decodeA2x2 (k : ℕ) : Pattern LetterA 2 2 :=
  Pattern.mk2x2 (LetterA.ofFin16 ⟨k % 16, by omega⟩) (LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩)
    (LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩) (LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩)

/-- Entry `(0, 0)` of `decodeA2x2 k`. -/
@[simp]
theorem decodeA2x2_zero_zero (k : ℕ) :
    (decodeA2x2 k).entry 0 0 = LetterA.ofFin16 ⟨k % 16, by omega⟩ := by
  simp [decodeA2x2]

/-- Entry `(0, 1)` of `decodeA2x2 k`. -/
@[simp]
theorem decodeA2x2_zero_one (k : ℕ) :
    (decodeA2x2 k).entry 0 1 = LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩ := by
  simp [decodeA2x2]

/-- Entry `(1, 0)` of `decodeA2x2 k`. -/
@[simp]
theorem decodeA2x2_one_zero (k : ℕ) :
    (decodeA2x2 k).entry 1 0 = LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩ := by
  simp [decodeA2x2]

/-- Entry `(1, 1)` of `decodeA2x2 k`. -/
@[simp]
theorem decodeA2x2_one_one (k : ℕ) :
    (decodeA2x2 k).entry 1 1 = LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩ := by
  simp [decodeA2x2]

/-- Entrywise expansion of `decodeA2x2 k` at arbitrary `r, c : Fin 2`. -/
theorem decodeA2x2_apply (k : ℕ) (r c : Fin 2) :
    (decodeA2x2 k).entry r c =
      if r = 0 then (if c = 0 then LetterA.ofFin16 ⟨k % 16, by omega⟩
        else LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩)
      else (if c = 0 then LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩
        else LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩) := by
  fin_cases r <;> fin_cases c <;> simp

/-- Unfolding lemma for `encodeA2x2`. -/
theorem encodeA2x2_def (p : Pattern LetterA 2 2) :
    encodeA2x2 p =
      (p 0 0).toFin16.1 +
        16 * ((p 0 1).toFin16.1 + 16 * ((p 1 0).toFin16.1 + 16 * (p 1 1).toFin16.1)) := rfl

/-- `decodeA2x2` is left inverse to `encodeA2x2`. -/
theorem decodeA2x2_encodeA2x2 (p : Pattern LetterA 2 2) :
    decodeA2x2 (encodeA2x2 p) = p := by
  have h00 := (p 0 0).toFin16.2; have h01 := (p 0 1).toFin16.2
  have h10 := (p 1 0).toFin16.2; have h11 := (p 1 1).toFin16.2
  ext i j; fin_cases i <;> fin_cases j
  · change LetterA.ofFin16 ⟨encodeA2x2 p % 16, _⟩ = p 0 0
    rw [Fin.ext (by dsimp [encodeA2x2]; omega :
      (⟨encodeA2x2 p % 16, by omega⟩ : Fin 16).1 = (p 0 0).toFin16.1)]
    exact LetterA.equivFin16.left_inv (p 0 0)
  · change LetterA.ofFin16 ⟨(encodeA2x2 p / 16) % 16, _⟩ = p 0 1
    rw [Fin.ext (by dsimp [encodeA2x2]; omega :
      (⟨(encodeA2x2 p / 16) % 16, by omega⟩ : Fin 16).1 = (p 0 1).toFin16.1)]
    exact LetterA.equivFin16.left_inv (p 0 1)
  · change LetterA.ofFin16 ⟨(encodeA2x2 p / 256) % 16, _⟩ = p 1 0
    rw [Fin.ext (by dsimp [encodeA2x2]; omega :
      (⟨(encodeA2x2 p / 256) % 16, by omega⟩ : Fin 16).1 = (p 1 0).toFin16.1)]
    exact LetterA.equivFin16.left_inv (p 1 0)
  · change LetterA.ofFin16 ⟨(encodeA2x2 p / 4096) % 16, _⟩ = p 1 1
    rw [Fin.ext (by dsimp [encodeA2x2]; omega :
      (⟨(encodeA2x2 p / 4096) % 16, by omega⟩ : Fin 16).1 = (p 1 1).toFin16.1)]
    exact LetterA.equivFin16.left_inv (p 1 1)

/-- `encodeA2x2` is left inverse to `decodeA2x2` on `k < 65536`. -/
theorem encodeA2x2_decodeA2x2 {k : ℕ} (hk : k < 65536) :
    encodeA2x2 (decodeA2x2 k) = k := by
  dsimp only [encodeA2x2, decodeA2x2]
  simp only [Pattern.mk2x2_zero_zero, Pattern.mk2x2_zero_one, Pattern.mk2x2_one_zero,
    Pattern.mk2x2_one_one]
  have e0 : (LetterA.ofFin16 ⟨k % 16, by omega⟩).toFin16 = ⟨k % 16, by omega⟩ :=
    LetterA.equivFin16.right_inv _
  have e1 : (LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩).toFin16 = ⟨(k / 16) % 16, by omega⟩ :=
    LetterA.equivFin16.right_inv _
  have e2 : (LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩).toFin16 = ⟨(k / 256) % 16, by omega⟩ :=
    LetterA.equivFin16.right_inv _
  have e3 : (LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩).toFin16 =
      ⟨(k / 4096) % 16, by omega⟩ := LetterA.equivFin16.right_inv _
  rw [e0, e1, e2, e3]; dsimp only; omega

private theorem encodeA2x2_injective : Function.Injective encodeA2x2 :=
  Function.LeftInverse.injective decodeA2x2_encodeA2x2

private def maskOfCodes : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| maskOfCodes xs

private theorem testBit_one_shiftLeft (x i : ℕ) : (1 <<< x).testBit i = (x == i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; by_cases h : x = i <;> simp [h]

private theorem testBit_maskOfCodes (l : List ℕ) (i : ℕ) :
    (maskOfCodes l).testBit i = l.any (fun x ↦ x == i) := by
  induction l with
  | nil => simp [maskOfCodes]
  | cons x xs ih => rw [maskOfCodes, Nat.testBit_or, testBit_one_shiftLeft, ih, List.any_cons]

private theorem mem_iff_testBit_maskOfCodes {l : List ℕ} {i : ℕ} :
    i ∈ l ↔ (maskOfCodes l).testBit i = true := by
  rw [testBit_maskOfCodes, List.any_eq_true]; simp only [beq_iff_eq]
  exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨x, hx, hxi⟩ ↦ hxi ▸ hx⟩

private def stepChildrenCodes (k : ℕ) : List ℕ :=
  let X := muSubst (decodeA2x2 k)
  [ encodeA2x2 (X.subpattern 0 0 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 0 1 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 0 2 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 1 0 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 1 1 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 1 2 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 2 0 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 2 1 2 2 (by decide) (by decide)),
    encodeA2x2 (X.subpattern 2 2 2 2 (by decide) (by decide)) ]

private theorem mem_stepChildrenCodes_iff (k : ℕ) (p : Pattern LetterA 2 2) :
    encodeA2x2 p ∈ stepChildrenCodes k ↔ p ∈ patternsOf (muSubst (decodeA2x2 k)) 2 2 := by
  rw [mem_patternsOf_iff]; dsimp only [stepChildrenCodes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, encodeA2x2_injective.eq_iff]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · exact ⟨0, 0, by decide, by decide, h.symm⟩
    · exact ⟨0, 1, by decide, by decide, h.symm⟩
    · exact ⟨0, 2, by decide, by decide, h.symm⟩
    · exact ⟨1, 0, by decide, by decide, h.symm⟩
    · exact ⟨1, 1, by decide, by decide, h.symm⟩
    · exact ⟨1, 2, by decide, by decide, h.symm⟩
    · exact ⟨2, 0, by decide, by decide, h.symm⟩
    · exact ⟨2, 1, by decide, by decide, h.symm⟩
    · exact ⟨2, 2, by decide, by decide, h.symm⟩
  · rintro ⟨r₀, c₀, hr, hc, rfl⟩
    have hr3 : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 := by omega
    have hc3 : c₀ = 0 ∨ c₀ = 1 ∨ c₀ = 2 := by omega
    rcases hr3 with rfl | rfl | rfl <;> rcases hc3 with rfl | rfl | rfl <;> simp

private def stepMaskOfCodes : List ℕ → ℕ
  | [] => 0
  | x :: xs => maskOfCodes (stepChildrenCodes x) ||| stepMaskOfCodes xs

private theorem testBit_stepMaskOfCodes (l : List ℕ) (i : ℕ) :
    (stepMaskOfCodes l).testBit i =
      l.any (fun x ↦ (maskOfCodes (stepChildrenCodes x)).testBit i) := by
  induction l with
  | nil => simp [stepMaskOfCodes]
  | cons x xs ih => rw [stepMaskOfCodes, Nat.testBit_or, ih, List.any_cons]

private def isStrictlySortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlySortedNat (y :: rest)

private theorem pairwise_lt_of_isStrictlySortedNat :
    ∀ {l : List ℕ}, isStrictlySortedNat l = true → List.Pairwise (· < ·) l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h ↦ nomatch h) List.Pairwise.nil
  | x :: y :: rest, h => by
    simp only [isStrictlySortedNat, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictlySortedNat h.2
    exact List.Pairwise.cons (fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h.1
      · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hz')) ih

private theorem nodup_of_isStrictlySortedNat {l : List ℕ} (h : isStrictlySortedNat l = true) :
    l.Nodup := (pairwise_lt_of_isStrictlySortedNat h).imp Nat.ne_of_lt

private def codesT1 : List ℕ := [encodeA2x2 (tileT 1)]
private def codesT2 : List ℕ := [11864, 16201, 18879, 40178, 49097, 49112, 51502, 62085, 64412]
private def codesT3 : List ℕ :=
  [1531, 7267, 7282, 9793, 11864, 14145, 16201, 16216, 16806, 16823, 18862, 18879, 22702, 22719,
   25349, 27164, 29189, 31516, 34154, 36338, 38123, 38138, 40163, 40178, 42704, 44745, 44760,
   47056, 49097, 49112, 51502, 51519, 53311, 55334, 58245, 60301, 62085, 62100, 62356, 64141, 64412]

/-- Encoded codes of all `71` distinct `2 × 2` patterns in `tileT 4`. -/
def codesT4 : List ℕ :=
  [1514, 1531, 3427, 3442, 3571, 5227, 5242, 7267, 7282, 9793, 9808, 11849, 11864, 14145, 14160,
   16201, 16216, 16806, 16823, 18862, 18879, 20646, 20663, 20671, 22694, 22702, 22719, 25108,
   25349, 25364, 27164, 27405, 29189, 29204, 29460, 31245, 31516, 34154, 34171, 36194, 36323,
   36338, 38123, 38138, 40163, 40178, 42689, 42704, 44745, 44760, 47041, 47056, 49097, 49112,
   49446, 49463, 51502, 51519, 53294, 53311, 55334, 55351, 58245, 58260, 60060, 60301, 62085,
   62100, 62356, 64141, 64412]

/-- Encoded codes of all `76` distinct `2 × 2` patterns in `infT` (`pt2x2`). -/
def codesT5 : List ℕ :=
  [1514, 1531, 3427, 3442, 3554, 3571, 5227, 5242, 7267, 7282, 9793, 9808, 11849, 11864, 14145,
   14160, 16201, 16216, 16806, 16823, 18862, 18879, 20646, 20654, 20663, 20671, 22694, 22702,
   22711, 22719, 25108, 25349, 25364, 27164, 27405, 29189, 29204, 29460, 31245, 31516, 34154,
   34171, 36194, 36211, 36323, 36338, 38123, 38138, 40163, 40178, 42689, 42704, 44745, 44760,
   47041, 47056, 49097, 49112, 49446, 49463, 51502, 51519, 53294, 53311, 55334, 55351, 58004,
   58245, 58260, 60060, 60301, 62085, 62100, 62356, 64141, 64412]

private theorem nodup_map_decodeA2x2 {l : List ℕ} (hsort : isStrictlySortedNat l = true)
    (hbnd : l.all (fun k ↦ decide (k < 65536)) = true) : (l.map decodeA2x2).Nodup := by
  rw [List.nodup_map_iff_inj_on (nodup_of_isStrictlySortedNat hsort)]
  intro x hx y hy hxy
  have hx_lt : x < 65536 := by simpa using List.all_eq_true.mp hbnd x hx
  have hy_lt : y < 65536 := by simpa using List.all_eq_true.mp hbnd y hy
  rw [← encodeA2x2_decodeA2x2 hx_lt, hxy, encodeA2x2_decodeA2x2 hy_lt]

private def finsetOfCodes (l : List ℕ) (hsort : isStrictlySortedNat l = true)
    (hbnd : l.all (fun k ↦ decide (k < 65536)) = true) : Finset (Pattern LetterA 2 2) :=
  ⟨(l.map decodeA2x2 : Multiset (Pattern LetterA 2 2)), nodup_map_decodeA2x2 hsort hbnd⟩

private theorem mem_finsetOfCodes_iff {l : List ℕ} {hsort : isStrictlySortedNat l = true}
    {hbnd : l.all (fun k ↦ decide (k < 65536)) = true} {p : Pattern LetterA 2 2} :
    p ∈ finsetOfCodes l hsort hbnd ↔ encodeA2x2 p ∈ l := by
  change p ∈ l.map decodeA2x2 ↔ encodeA2x2 p ∈ l; rw [List.mem_map]; constructor
  · rintro ⟨k, hk, rfl⟩
    rwa [encodeA2x2_decodeA2x2 (by simpa using List.all_eq_true.mp hbnd k hk)]
  · exact fun hp ↦ ⟨encodeA2x2 p, hp, decodeA2x2_encodeA2x2 p⟩

private theorem card_finsetOfCodes (l : List ℕ) (hsort : isStrictlySortedNat l = true)
    (hbnd : l.all (fun k ↦ decide (k < 65536)) = true) :
    (finsetOfCodes l hsort hbnd).card = l.length := by
  change Multiset.card (l.map decodeA2x2 : Multiset (Pattern LetterA 2 2)) = l.length; simp

private theorem step2x2_finsetOfCodes_eq
    {l₁ l₂ : List ℕ} (hs₁ : isStrictlySortedNat l₁ = true)
    (hb₁ : l₁.all (fun k ↦ decide (k < 65536)) = true)
    (hs₂ : isStrictlySortedNat l₂ = true)
    (hb₂ : l₂.all (fun k ↦ decide (k < 65536)) = true)
    (hmask : stepMaskOfCodes l₁ = maskOfCodes l₂) :
    step2x2 (finsetOfCodes l₁ hs₁ hb₁) = finsetOfCodes l₂ hs₂ hb₂ := by
  ext p; rw [step2x2, Finset.mem_biUnion, mem_finsetOfCodes_iff, mem_iff_testBit_maskOfCodes,
    ← hmask, testBit_stepMaskOfCodes, List.any_eq_true]; constructor
  · rintro ⟨x, hx, hp⟩; rw [mem_finsetOfCodes_iff] at hx
    refine ⟨encodeA2x2 x, hx, ?_⟩
    rwa [← mem_iff_testBit_maskOfCodes, mem_stepChildrenCodes_iff, decodeA2x2_encodeA2x2]
  · rintro ⟨k, hk, hbit⟩
    rw [← mem_iff_testBit_maskOfCodes, mem_stepChildrenCodes_iff] at hbit
    refine ⟨decodeA2x2 k, ?_, hbit⟩
    rwa [mem_finsetOfCodes_iff, encodeA2x2_decodeA2x2 (by simpa using List.all_eq_true.mp hb₁ k hk)]

private theorem codesT1_sorted : isStrictlySortedNat codesT1 = true := by decide
private theorem codesT1_bnd : codesT1.all (fun k ↦ decide (k < 65536)) = true := by decide
private theorem codesT2_sorted : isStrictlySortedNat codesT2 = true := by decide
private theorem codesT2_bnd : codesT2.all (fun k ↦ decide (k < 65536)) = true := by decide
private theorem codesT3_sorted : isStrictlySortedNat codesT3 = true := by decide
private theorem codesT3_bnd : codesT3.all (fun k ↦ decide (k < 65536)) = true := by decide
private theorem codesT4_sorted : isStrictlySortedNat codesT4 = true := by decide
private theorem codesT4_bnd : codesT4.all (fun k ↦ decide (k < 65536)) = true := by decide
private theorem codesT5_sorted : isStrictlySortedNat codesT5 = true := by decide
private theorem codesT5_bnd : codesT5.all (fun k ↦ decide (k < 65536)) = true := by decide

private theorem stepMask_T1_T2 : stepMaskOfCodes codesT1 = maskOfCodes codesT2 := by decide
private theorem stepMask_T2_T3 : stepMaskOfCodes codesT2 = maskOfCodes codesT3 := by decide
private theorem stepMask_T3_T4 : stepMaskOfCodes codesT3 = maskOfCodes codesT4 := by decide
private theorem stepMask_T4_T5 : stepMaskOfCodes codesT4 = maskOfCodes codesT5 := by decide
private theorem stepMask_T5_T5 : stepMaskOfCodes codesT5 = maskOfCodes codesT5 := by decide

private theorem finsetOfCodes_codesT1 :
    finsetOfCodes codesT1 codesT1_sorted codesT1_bnd = {tileT 1} := by
  ext p; rw [mem_finsetOfCodes_iff, Finset.mem_singleton]
  simp [codesT1, encodeA2x2_injective.eq_iff]

private theorem pt2x2_eq_finsetOfCodes_codesT5 :
    pt2x2 = finsetOfCodes codesT5 codesT5_sorted codesT5_bnd := by
  change step2x2 (step2x2 (step2x2 (step2x2 {tileT 1}))) = _
  rw [← finsetOfCodes_codesT1,
    step2x2_finsetOfCodes_eq codesT1_sorted codesT1_bnd codesT2_sorted codesT2_bnd stepMask_T1_T2,
    step2x2_finsetOfCodes_eq codesT2_sorted codesT2_bnd codesT3_sorted codesT3_bnd stepMask_T2_T3,
    step2x2_finsetOfCodes_eq codesT3_sorted codesT3_bnd codesT4_sorted codesT4_bnd stepMask_T3_T4,
    step2x2_finsetOfCodes_eq codesT4_sorted codesT4_bnd codesT5_sorted codesT5_bnd stepMask_T4_T5]

private theorem patternsOf_tileT_four_two_eq_finsetOfCodes :
    patternsOf (tileT 4) 2 2 = finsetOfCodes codesT4 codesT4_sorted codesT4_bnd := by
  rw [patternsOf_tileT_succ_two_two (k := 3) (by decide),
    patternsOf_tileT_succ_two_two (k := 2) (by decide),
    patternsOf_tileT_succ_two_two (k := 1) (by decide),
    patternsOf_tileT_one_two_two, ← finsetOfCodes_codesT1,
    step2x2_finsetOfCodes_eq codesT1_sorted codesT1_bnd codesT2_sorted codesT2_bnd stepMask_T1_T2,
    step2x2_finsetOfCodes_eq codesT2_sorted codesT2_bnd codesT3_sorted codesT3_bnd stepMask_T2_T3,
    step2x2_finsetOfCodes_eq codesT3_sorted codesT3_bnd codesT4_sorted codesT4_bnd stepMask_T3_T4]

/-- `pt2x2` is a fixed point of `step2x2`. -/
theorem step2x2_pt2x2 : step2x2 pt2x2 = pt2x2 := by
  rw [pt2x2_eq_finsetOfCodes_codesT5]
  exact step2x2_finsetOfCodes_eq codesT5_sorted codesT5_bnd codesT5_sorted codesT5_bnd
    stepMask_T5_T5

/-- `pt2x2` has cardinality `76`. -/
theorem card_pt2x2 : pt2x2.card = 76 := by
  rw [pt2x2_eq_finsetOfCodes_codesT5, card_finsetOfCodes]; decide

/-- Plateau equality `P(T_5, 2 × 2) = P(T_6, 2 × 2)`. -/
theorem patternsOf_tileT_five_two_eq_six :
    patternsOf (tileT 5) 2 2 = patternsOf (tileT 6) 2 2 := by
  rw [patternsOf_tileT_succ_two_two (k := 5) (by decide),
    patternsOf_tileT_five_two_eq_pt2x2, step2x2_pt2x2]

/-- Stabilization equality `P(T_5, 2 × 2) = P(T, 2 × 2)`. -/
theorem patternsOf_tileT_five_two_eq_infT : patternsOf (tileT 5) 2 2 = patternsInfT 2 2 :=
  patternsOf_tileT_eq_patternsInfT_of_plateau (by decide) (by decide)
    patternsOf_tileT_five_two_eq_six

/-- The `Finset` `patternsInfT 2 2` of all `2 × 2` subpatterns of `infT` equals `pt2x2`. -/
theorem patternsInfT_two_two_eq_pt2x2 : patternsInfT 2 2 = pt2x2 :=
  patternsOf_tileT_five_two_eq_infT.symm.trans patternsOf_tileT_five_two_eq_pt2x2

/-- There are `76` distinct `2 × 2` subpatterns in `tileT 5`. -/
theorem card_patternsOf_tileT_five_two_two : (patternsOf (tileT 5) 2 2).card = 76 := by
  rw [patternsOf_tileT_five_two_eq_pt2x2, card_pt2x2]

/-- There are `76` distinct `2 × 2` subpatterns in the infinite supertile grid `infT`. -/
theorem card_patternsInfT_two_two : (patternsInfT 2 2).card = 76 := by
  rw [patternsInfT_two_two_eq_pt2x2, card_pt2x2]

/-- Membership in `patternsInfT 2 2` via `codesT5`. -/
theorem mem_patternsInfT_two_two_iff_encode_mem_codesT5 {p : Pattern LetterA 2 2} :
    p ∈ patternsInfT 2 2 ↔ encodeA2x2 p ∈ codesT5 := by
  rw [patternsInfT_two_two_eq_pt2x2, pt2x2_eq_finsetOfCodes_codesT5, mem_finsetOfCodes_iff]

/-- Membership in `patternsOf (tileT 4) 2 2` via `codesT4`. -/
theorem mem_patternsOf_tileT_four_two_iff_encode_mem_codesT4 {p : Pattern LetterA 2 2} :
    p ∈ patternsOf (tileT 4) 2 2 ↔ encodeA2x2 p ∈ codesT4 := by
  rw [patternsOf_tileT_four_two_eq_finsetOfCodes, mem_finsetOfCodes_iff]

/-- Explicit list of all `76` distinct `2 × 2` patterns in `infT`, exposed for downstream
enumerative proofs. -/
def list2x2InfT : List (Pattern LetterA 2 2) := codesT5.map decodeA2x2

/-- Membership in `patternsInfT 2 2` via `list2x2InfT`. -/
theorem mem_patternsInfT_two_two_iff_mem_list2x2 {p : Pattern LetterA 2 2} :
    p ∈ patternsInfT 2 2 ↔ p ∈ list2x2InfT := by
  rw [mem_patternsInfT_two_two_iff_encode_mem_codesT5, list2x2InfT, List.mem_map]
  constructor
  · exact fun hp ↦ ⟨encodeA2x2 p, hp, decodeA2x2_encodeA2x2 p⟩
  · rintro ⟨k, hk, rfl⟩
    rw [encodeA2x2_decodeA2x2 (by simpa using List.all_eq_true.mp codesT5_bnd k hk)]
    exact hk

/-- Explicit list of all `71` distinct `2 × 2` patterns in `tileT 4`. -/
def list2x2TileT4 : List (Pattern LetterA 2 2) := codesT4.map decodeA2x2

/-- Every `p : Pattern LetterA 2 2` belongs to `patternsOf (tileT 4) 2 2` iff
`p ∈ list2x2TileT4`. -/
theorem mem_patternsOf_tileT_four_two_iff_mem_list2x2 {p : Pattern LetterA 2 2} :
    p ∈ patternsOf (tileT 4) 2 2 ↔ p ∈ list2x2TileT4 := by
  rw [mem_patternsOf_tileT_four_two_iff_encode_mem_codesT4, list2x2TileT4, List.mem_map]
  constructor
  · exact fun hp ↦ ⟨encodeA2x2 p, hp, decodeA2x2_encodeA2x2 p⟩
  · rintro ⟨k, hk, rfl⟩
    rw [encodeA2x2_decodeA2x2 (by simpa using List.all_eq_true.mp codesT4_bnd k hk)]
    exact hk

/-- Every `2 × 2` code in `codesT5` is strictly below `65536`. -/
theorem codesT5_all_lt : ∀ k ∈ codesT5, k < 65536 := fun k hk ↦ by
  simpa using List.all_eq_true.mp codesT5_bnd k hk

/-- Every `2 × 2` code in `codesT4` is strictly below `65536`. -/
theorem codesT4_all_lt : ∀ k ∈ codesT4, k < 65536 := fun k hk ↦ by
  simpa using List.all_eq_true.mp codesT4_bnd k hk

/-- Every `2 × 2` code in `codesT4` belongs to `codesT5`. -/
theorem codesT4_subset_codesT5 : ∀ k ∈ codesT4, k ∈ codesT5 := fun k hk ↦ by
  simpa using List.all_eq_true.mp (by decide : codesT4.all (fun k ↦ decide (k ∈ codesT5)) = true)
    k hk

end Papers.arxiv_2409_03068
