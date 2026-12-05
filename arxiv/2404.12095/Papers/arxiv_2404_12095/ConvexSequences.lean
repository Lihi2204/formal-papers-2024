module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami (Angshuman R.
   Goswami), István Szalkai, "Convex Sequence and Convex Polygon", arXiv:2404.12095 (v1),
   https://arxiv.org/abs/2404.12095v1. Original paper copyright (c) 2024 the authors, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import TauCeti.Analysis.Convex.Sequence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convex and Concave Real Sequences

This module formalizes infinite and finite sequentially convex and concave real sequences,
contiguous convex and concave sub-sequences on `Fin n`, discrete consecutive-slope inequalities,
hypothesis-sharpness witnesses, and unimodality around a minimizer from Goswami and Szalkai,
*Convex Sequence and Convex Polygon* (`arXiv:2404.12095v1`).

## Main declarations

- `Papers.arxiv_2404_12095.IsConvexRealSeq`, `Papers.arxiv_2404_12095.IsConcaveRealSeq`,
  `Papers.arxiv_2404_12095.IsStrictConvexRealSeq`,
  `Papers.arxiv_2404_12095.IsStrictConcaveRealSeq`:
  convexity, concavity, and strict counterparts for infinite sequences `ℕ → ℝ`, together with
  first-difference monotonicity characterizations and the equivalence
  `Papers.arxiv_2404_12095.isConvexRealSeq_iff_isConvexSeq` with `TauCeti.IsConvexSeq`.
- `Papers.arxiv_2404_12095.IsConvexFinSeq`, `Papers.arxiv_2404_12095.IsConcaveFinSeq`,
  `Papers.arxiv_2404_12095.IsStrictConvexFinSeq`,
  `Papers.arxiv_2404_12095.IsStrictConcaveFinSeq`,
  `Papers.arxiv_2404_12095.IsConvexFinSubseq`, `Papers.arxiv_2404_12095.IsConcaveFinSubseq`:
  convexity and concavity for finite sequences `Fin n → ℝ` and contiguous index sub-intervals,
  first-difference monotonicity characterizations, and the equivalence
  `Papers.arxiv_2404_12095.isConvexFinSeq_iff_isConvexSeq` with `TauCeti.IsConvexSeq`.
- `Papers.arxiv_2404_12095.slope_le_of_strictMono_isConcaveRealSeq`,
  `Papers.arxiv_2404_12095.slope_le_of_strictMono_isConcaveFinSeq`,
  `Papers.arxiv_2404_12095.slope_lt_of_strictMono_isStrictConcaveFinSeq`,
  `Papers.arxiv_2404_12095.slope_lt_of_strictMono_isConcaveFinSeq_isStrictConvexFinSeq`:
  monotone consecutive discrete slopes for strictly increasing concave `x` and nondecreasing
  convex `y`, together with strict finite variants.
- `Papers.arxiv_2404_12095.exists_strictAnti_isConcaveRealSeq_not_slope_le`,
  `Papers.arxiv_2404_12095.exists_strictMono_isConcaveRealSeq_antitone_not_slope_le`:
  explicit witnesses showing that neither positivity of `x (i + 1) - x i` nor nonnegativity of
  `y (i + 1) - y i` can be omitted in the discrete slope inequality.
- `Papers.arxiv_2404_12095.slope_le_of_strictMono_isConvexRealSeq`,
  `Papers.arxiv_2404_12095.slope_le_of_strictMono_isConvexFinSeq`,
  `Papers.arxiv_2404_12095.slope_lt_of_strictMono_isStrictConvexFinSeq`,
  `Papers.arxiv_2404_12095.slope_lt_of_strictMono_isConvexFinSeq_isStrictConvexFinSeq`:
  monotone consecutive discrete slopes for strictly increasing convex `x` and nonincreasing
  convex `y`, together with strict finite variants.
- `Papers.arxiv_2404_12095.IsConvexFinSeq.exists_prefix_le_or_le_suffix`,
  `Papers.arxiv_2404_12095.IsConvexFinSeq.antitoneOn_Iic_and_monotoneOn_Ici_of_isMin`,
  `Papers.arxiv_2404_12095.slope_le_of_isMin_finSubseq`:
  prefix/suffix comparison witness, unimodality around any global minimizer of a finite convex
  sequence, and consecutive discrete slope monotonicity across convex-then-concave `x` split at
  the minimizer of `y`.

## Source correspondence

Formalizes sequence definitions and Section 2 sequence propositions of `arXiv:2404.12095v1`:
- Introduction (`main.tex` lines 124–128): `IsConvexRealSeq`, `IsConcaveRealSeq`,
  `isConvexRealSeq_iff_forall_one_le`, `isConvexRealSeq_iff_monotone_sub`,
  `isConcaveRealSeq_iff_antitone_sub`.
- Introduction and Section 2 (`main.tex` lines 140–145, 290–318,  subsequence
  hypotheses): `IsConvexFinSeq`, `IsConcaveFinSeq`, `IsConvexFinSubseq`, `IsConcaveFinSubseq`.
- ,  (`main.tex` lines 278–284):
  `slope_le_of_strictMono_isConcaveRealSeq`, `slope_le_of_strictMono_isConcaveRealSeq_of_one_le`,
  `slope_le_of_strictMono_isConcaveFinSeq`.
- Sharpness remark after  (`main.tex` line 285):
  `exists_strictAnti_isConcaveRealSeq_not_slope_le`,
  `exists_strictMono_isConcaveRealSeq_antitone_not_slope_le`.
-  (`main.tex` line 286): `slope_le_of_strictMono_isConvexRealSeq`,
  `slope_le_of_strictMono_isConvexRealSeq_of_one_le`, `slope_le_of_strictMono_isConvexFinSeq`.
- ,  (`main.tex` lines 300–313):
  `IsConvexFinSeq.exists_prefix_le_or_le_suffix`,
  `IsConvexFinSeq.antitoneOn_Iic_and_monotoneOn_Ici_of_isMin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12095

/-! ### Infinite convex and concave real sequences -/

/-- An infinite real sequence `u : ℕ → ℝ` is sequentially convex if
`2 * u (i + 1) ≤ u i + u (i + 2)` for every `i : ℕ`. -/
def IsConvexRealSeq (u : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 2 * u (i + 1) ≤ u i + u (i + 2)

theorem isConvexRealSeq_def (u : ℕ → ℝ) :
    IsConvexRealSeq u ↔ ∀ i : ℕ, 2 * u (i + 1) ≤ u i + u (i + 2) := Iff.rfl

/-- An infinite real sequence `u : ℕ → ℝ` is sequentially concave if
`u i + u (i + 2) ≤ 2 * u (i + 1)` for every `i : ℕ`. -/
def IsConcaveRealSeq (u : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, u i + u (i + 2) ≤ 2 * u (i + 1)

theorem isConcaveRealSeq_def (u : ℕ → ℝ) :
    IsConcaveRealSeq u ↔ ∀ i : ℕ, u i + u (i + 2) ≤ 2 * u (i + 1) := Iff.rfl

/-- An infinite real sequence `u : ℕ → ℝ` is strictly sequentially convex if
`2 * u (i + 1) < u i + u (i + 2)` for every `i : ℕ`. -/
def IsStrictConvexRealSeq (u : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 2 * u (i + 1) < u i + u (i + 2)

theorem isStrictConvexRealSeq_def (u : ℕ → ℝ) :
    IsStrictConvexRealSeq u ↔ ∀ i : ℕ, 2 * u (i + 1) < u i + u (i + 2) := Iff.rfl

/-- An infinite real sequence `u : ℕ → ℝ` is strictly sequentially concave if
`u i + u (i + 2) < 2 * u (i + 1)` for every `i : ℕ`. -/
def IsStrictConcaveRealSeq (u : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, u i + u (i + 2) < 2 * u (i + 1)

theorem isStrictConcaveRealSeq_def (u : ℕ → ℝ) :
    IsStrictConcaveRealSeq u ↔ ∀ i : ℕ, u i + u (i + 2) < 2 * u (i + 1) := Iff.rfl

/-- Every strictly convex infinite real sequence is convex. -/
theorem IsStrictConvexRealSeq.isConvexRealSeq {u : ℕ → ℝ} (hu : IsStrictConvexRealSeq u) :
    IsConvexRealSeq u :=
  fun i ↦ (hu i).le

/-- Every strictly concave infinite real sequence is concave. -/
theorem IsStrictConcaveRealSeq.isConcaveRealSeq {u : ℕ → ℝ} (hu : IsStrictConcaveRealSeq u) :
    IsConcaveRealSeq u :=
  fun i ↦ (hu i).le

@[simp, grind =]
theorem isConvexRealSeq_neg_iff {u : ℕ → ℝ} :
    IsConvexRealSeq (-u) ↔ IsConcaveRealSeq u := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    simp only [Pi.neg_apply] at hi
    linarith
  · have hi := h i
    simp only [Pi.neg_apply]
    linarith

@[simp, grind =]
theorem isConcaveRealSeq_neg_iff {u : ℕ → ℝ} :
    IsConcaveRealSeq (-u) ↔ IsConvexRealSeq u := by
  rw [← isConvexRealSeq_neg_iff, neg_neg]

@[simp, grind =]
theorem isStrictConvexRealSeq_neg_iff {u : ℕ → ℝ} :
    IsStrictConvexRealSeq (-u) ↔ IsStrictConcaveRealSeq u := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    simp only [Pi.neg_apply] at hi
    linarith
  · have hi := h i
    simp only [Pi.neg_apply]
    linarith

@[simp, grind =]
theorem isStrictConcaveRealSeq_neg_iff {u : ℕ → ℝ} :
    IsStrictConcaveRealSeq (-u) ↔ IsStrictConvexRealSeq u := by
  rw [← isStrictConvexRealSeq_neg_iff, neg_neg]

/-- Sequential convexity of `u : ℕ → ℝ` is equivalent to the centered three-term inequality
`2 * u i ≤ u (i - 1) + u (i + 1)` for all `i ≥ 1`. -/
theorem isConvexRealSeq_iff_forall_one_le {u : ℕ → ℝ} :
    IsConvexRealSeq u ↔ ∀ i : ℕ, 1 ≤ i → 2 * u i ≤ u (i - 1) + u (i + 1) := by
  refine ⟨fun hu i hi ↦ ?_, fun hu i ↦ ?_⟩
  · have h := hu (i - 1)
    have h1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
    have h2 : i - 1 + 2 = i + 1 := by omega
    rwa [h1, h2] at h
  · simpa using hu (i + 1) (Nat.le_add_left 1 i)

/-- Sequential concavity of `u : ℕ → ℝ` is equivalent to the centered three-term inequality
`u (i - 1) + u (i + 1) ≤ 2 * u i` for all `i ≥ 1`. -/
theorem isConcaveRealSeq_iff_forall_one_le {u : ℕ → ℝ} :
    IsConcaveRealSeq u ↔ ∀ i : ℕ, 1 ≤ i → u (i - 1) + u (i + 1) ≤ 2 * u i := by
  refine ⟨fun hu i hi ↦ ?_, fun hu i ↦ ?_⟩
  · have h := hu (i - 1)
    have h1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
    have h2 : i - 1 + 2 = i + 1 := by omega
    rwa [h1, h2] at h
  · simpa using hu (i + 1) (Nat.le_add_left 1 i)

/-- An infinite real sequence `u` is convex if and only if its forward first differences
`i ↦ u (i + 1) - u i` are nondecreasing. -/
theorem isConvexRealSeq_iff_monotone_sub {u : ℕ → ℝ} :
    IsConvexRealSeq u ↔ Monotone fun i : ℕ ↦ u (i + 1) - u i := by
  refine ⟨fun hu ↦ monotone_nat_of_le_succ fun i ↦ ?_, fun hm i ↦ ?_⟩
  · have hi := hu i
    linarith
  · have hi := hm (Nat.le_succ i)
    dsimp only at hi
    linarith

/-- An infinite real sequence `u` is concave if and only if its forward first differences
`i ↦ u (i + 1) - u i` are nonincreasing. -/
theorem isConcaveRealSeq_iff_antitone_sub {u : ℕ → ℝ} :
    IsConcaveRealSeq u ↔ Antitone fun i : ℕ ↦ u (i + 1) - u i := by
  refine ⟨fun hu ↦ antitone_nat_of_succ_le fun i ↦ ?_, fun hm i ↦ ?_⟩
  · have hi := hu i
    linarith
  · have hi := hm (Nat.le_succ i)
    dsimp only at hi
    linarith

/-- An infinite real sequence `u` is strictly convex if and only if its forward first differences
`i ↦ u (i + 1) - u i` are strictly increasing. -/
theorem isStrictConvexRealSeq_iff_strictMono_sub {u : ℕ → ℝ} :
    IsStrictConvexRealSeq u ↔ StrictMono fun i : ℕ ↦ u (i + 1) - u i := by
  refine ⟨fun hu ↦ strictMono_nat_of_lt_succ fun i ↦ ?_, fun hm i ↦ ?_⟩
  · have hi := hu i
    linarith
  · have hi := hm (Nat.lt_succ_self i)
    dsimp only at hi
    linarith

/-- An infinite real sequence `u` is strictly concave if and only if its forward first differences
`i ↦ u (i + 1) - u i` are strictly decreasing. -/
theorem isStrictConcaveRealSeq_iff_strictAnti_sub {u : ℕ → ℝ} :
    IsStrictConcaveRealSeq u ↔ StrictAnti fun i : ℕ ↦ u (i + 1) - u i := by
  refine ⟨fun hu ↦ strictAnti_nat_of_succ_lt fun i ↦ ?_, fun hm i ↦ ?_⟩
  · have hi := hu i
    linarith
  · have hi := hm (Nat.lt_succ_self i)
    dsimp only at hi
    linarith

/-- An infinite real sequence `u : ℕ → ℝ` is sequentially convex if and only if its coercion
`i ↦ (u i : WithTop ℝ)` is a convex height sequence in the sense of `TauCeti.IsConvexSeq`. -/
theorem isConvexRealSeq_iff_isConvexSeq (u : ℕ → ℝ) :
    IsConvexRealSeq u ↔ TauCeti.IsConvexSeq (fun i ↦ (u i : WithTop ℝ)) := by
  rw [isConvexRealSeq_def, TauCeti.isConvexSeq_iff_two_mul_le]
  refine ⟨fun hu ↦ ⟨⟨fun _ _ _ _ _ _ ↦ WithTop.coe_ne_top⟩, fun n _ _ ↦ ?_⟩,
    fun ⟨_, hu⟩ i ↦ ?_⟩
  · simpa only [WithTop.untop₀_coe] using hu n
  · simpa only [WithTop.untop₀_coe] using hu i WithTop.coe_ne_top WithTop.coe_ne_top

/-! ### Finite convex and concave real sequences and contiguous sub-sequences -/

/-- A finite real sequence `u : Fin n → ℝ` is sequentially convex if
`2 * u ⟨i + 1, _⟩ ≤ u ⟨i, _⟩ + u ⟨i + 2, hi⟩` for every `i` with `i + 2 < n`. -/
def IsConvexFinSeq {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < n), 2 * u ⟨i + 1, by omega⟩ ≤ u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩

theorem isConvexFinSeq_def {n : ℕ} (u : Fin n → ℝ) :
    IsConvexFinSeq u ↔
      ∀ (i : ℕ) (hi : i + 2 < n), 2 * u ⟨i + 1, by omega⟩ ≤ u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩ :=
  Iff.rfl

/-- A finite real sequence `u : Fin n → ℝ` is sequentially concave if
`u ⟨i, _⟩ + u ⟨i + 2, hi⟩ ≤ 2 * u ⟨i + 1, _⟩` for every `i` with `i + 2 < n`. -/
def IsConcaveFinSeq {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < n), u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩ ≤ 2 * u ⟨i + 1, by omega⟩

theorem isConcaveFinSeq_def {n : ℕ} (u : Fin n → ℝ) :
    IsConcaveFinSeq u ↔
      ∀ (i : ℕ) (hi : i + 2 < n), u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩ ≤ 2 * u ⟨i + 1, by omega⟩ :=
  Iff.rfl

/-- A finite real sequence `u : Fin n → ℝ` is strictly sequentially convex if
`2 * u ⟨i + 1, _⟩ < u ⟨i, _⟩ + u ⟨i + 2, hi⟩` for every `i` with `i + 2 < n`. -/
def IsStrictConvexFinSeq {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < n), 2 * u ⟨i + 1, by omega⟩ < u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩

theorem isStrictConvexFinSeq_def {n : ℕ} (u : Fin n → ℝ) :
    IsStrictConvexFinSeq u ↔
      ∀ (i : ℕ) (hi : i + 2 < n), 2 * u ⟨i + 1, by omega⟩ < u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩ :=
  Iff.rfl

/-- A finite real sequence `u : Fin n → ℝ` is strictly sequentially concave if
`u ⟨i, _⟩ + u ⟨i + 2, hi⟩ < 2 * u ⟨i + 1, _⟩` for every `i` with `i + 2 < n`. -/
def IsStrictConcaveFinSeq {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < n), u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩ < 2 * u ⟨i + 1, by omega⟩

theorem isStrictConcaveFinSeq_def {n : ℕ} (u : Fin n → ℝ) :
    IsStrictConcaveFinSeq u ↔
      ∀ (i : ℕ) (hi : i + 2 < n), u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩ < 2 * u ⟨i + 1, by omega⟩ :=
  Iff.rfl

/-- A finite real sequence `u : Fin n → ℝ` is sequentially convex on the contiguous index
interval `[a, b]` (`a b : Fin n`) if `2 * u ⟨i + 1, _⟩ ≤ u ⟨i, _⟩ + u ⟨i + 2, _⟩` for every
`i : ℕ` with `(a : ℕ) ≤ i` and `i + 2 ≤ (b : ℕ)`. -/
def IsConvexFinSubseq {n : ℕ} (u : Fin n → ℝ) (a b : Fin n) : Prop :=
  ∀ (i : ℕ) (hi : (a : ℕ) ≤ i ∧ i + 2 ≤ (b : ℕ)),
    2 * u ⟨i + 1, by omega⟩ ≤ u ⟨i, by omega⟩ + u ⟨i + 2, by omega⟩

theorem isConvexFinSubseq_def {n : ℕ} (u : Fin n → ℝ) (a b : Fin n) :
    IsConvexFinSubseq u a b ↔
      ∀ (i : ℕ) (hi : (a : ℕ) ≤ i ∧ i + 2 ≤ (b : ℕ)),
        2 * u ⟨i + 1, by omega⟩ ≤ u ⟨i, by omega⟩ + u ⟨i + 2, by omega⟩ :=
  Iff.rfl

/-- A finite real sequence `u : Fin n → ℝ` is sequentially concave on the contiguous index
interval `[a, b]` (`a b : Fin n`) if `u ⟨i, _⟩ + u ⟨i + 2, _⟩ ≤ 2 * u ⟨i + 1, _⟩` for every
`i : ℕ` with `(a : ℕ) ≤ i` and `i + 2 ≤ (b : ℕ)`. -/
def IsConcaveFinSubseq {n : ℕ} (u : Fin n → ℝ) (a b : Fin n) : Prop :=
  ∀ (i : ℕ) (hi : (a : ℕ) ≤ i ∧ i + 2 ≤ (b : ℕ)),
    u ⟨i, by omega⟩ + u ⟨i + 2, by omega⟩ ≤ 2 * u ⟨i + 1, by omega⟩

theorem isConcaveFinSubseq_def {n : ℕ} (u : Fin n → ℝ) (a b : Fin n) :
    IsConcaveFinSubseq u a b ↔
      ∀ (i : ℕ) (hi : (a : ℕ) ≤ i ∧ i + 2 ≤ (b : ℕ)),
        u ⟨i, by omega⟩ + u ⟨i + 2, by omega⟩ ≤ 2 * u ⟨i + 1, by omega⟩ :=
  Iff.rfl

/-- Every strictly convex finite real sequence is convex. -/
theorem IsStrictConvexFinSeq.isConvexFinSeq {n : ℕ} {u : Fin n → ℝ}
    (hu : IsStrictConvexFinSeq u) : IsConvexFinSeq u :=
  fun i hi ↦ (hu i hi).le

/-- Every strictly concave finite real sequence is concave. -/
theorem IsStrictConcaveFinSeq.isConcaveFinSeq {n : ℕ} {u : Fin n → ℝ}
    (hu : IsStrictConcaveFinSeq u) : IsConcaveFinSeq u :=
  fun i hi ↦ (hu i hi).le

@[simp, grind =]
theorem isConvexFinSeq_neg_iff {n : ℕ} {u : Fin n → ℝ} :
    IsConvexFinSeq (-u) ↔ IsConcaveFinSeq u := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h' := h i hi
    simp only [Pi.neg_apply] at h'
    linarith
  · have h' := h i hi
    simp only [Pi.neg_apply]
    linarith

@[simp, grind =]
theorem isConcaveFinSeq_neg_iff {n : ℕ} {u : Fin n → ℝ} :
    IsConcaveFinSeq (-u) ↔ IsConvexFinSeq u := by
  rw [← isConvexFinSeq_neg_iff, neg_neg]

@[simp, grind =]
theorem isStrictConvexFinSeq_neg_iff {n : ℕ} {u : Fin n → ℝ} :
    IsStrictConvexFinSeq (-u) ↔ IsStrictConcaveFinSeq u := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h' := h i hi
    simp only [Pi.neg_apply] at h'
    linarith
  · have h' := h i hi
    simp only [Pi.neg_apply]
    linarith

@[simp, grind =]
theorem isStrictConcaveFinSeq_neg_iff {n : ℕ} {u : Fin n → ℝ} :
    IsStrictConcaveFinSeq (-u) ↔ IsStrictConvexFinSeq u := by
  rw [← isStrictConvexFinSeq_neg_iff, neg_neg]

@[simp, grind =]
theorem isConvexFinSubseq_neg_iff {n : ℕ} {u : Fin n → ℝ} {a b : Fin n} :
    IsConvexFinSubseq (-u) a b ↔ IsConcaveFinSubseq u a b := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h' := h i hi
    simp only [Pi.neg_apply] at h'
    linarith
  · have h' := h i hi
    simp only [Pi.neg_apply]
    linarith

@[simp, grind =]
theorem isConcaveFinSubseq_neg_iff {n : ℕ} {u : Fin n → ℝ} {a b : Fin n} :
    IsConcaveFinSubseq (-u) a b ↔ IsConvexFinSubseq u a b := by
  rw [← isConvexFinSubseq_neg_iff, neg_neg]

/-- Restricting a convex infinite real sequence `u : ℕ → ℝ` to `Fin n` yields a convex finite
sequence. -/
theorem IsConvexRealSeq.isConvexFinSeq {u : ℕ → ℝ} (hu : IsConvexRealSeq u) (n : ℕ) :
    IsConvexFinSeq (fun i : Fin n ↦ u i) :=
  fun i _ ↦ hu i

/-- Restricting a concave infinite real sequence `u : ℕ → ℝ` to `Fin n` yields a concave finite
sequence. -/
theorem IsConcaveRealSeq.isConcaveFinSeq {u : ℕ → ℝ} (hu : IsConcaveRealSeq u) (n : ℕ) :
    IsConcaveFinSeq (fun i : Fin n ↦ u i) :=
  fun i _ ↦ hu i

/-- Restricting a strictly convex infinite real sequence `u : ℕ → ℝ` to `Fin n` yields a strictly
convex finite sequence. -/
theorem IsStrictConvexRealSeq.isStrictConvexFinSeq {u : ℕ → ℝ} (hu : IsStrictConvexRealSeq u)
    (n : ℕ) : IsStrictConvexFinSeq (fun i : Fin n ↦ u i) :=
  fun i _ ↦ hu i

/-- Restricting a strictly concave infinite real sequence `u : ℕ → ℝ` to `Fin n` yields a
strictly concave finite sequence. -/
theorem IsStrictConcaveRealSeq.isStrictConcaveFinSeq {u : ℕ → ℝ} (hu : IsStrictConcaveRealSeq u)
    (n : ℕ) : IsStrictConcaveFinSeq (fun i : Fin n ↦ u i) :=
  fun i _ ↦ hu i

/-- Every convex finite sequence is convex on any contiguous index sub-interval `[a, b]`. -/
theorem IsConvexFinSeq.isConvexFinSubseq {n : ℕ} {u : Fin n → ℝ} (hu : IsConvexFinSeq u)
    (a b : Fin n) : IsConvexFinSubseq u a b :=
  fun i hi ↦ hu i (by omega)

/-- Every concave finite sequence is concave on any contiguous index sub-interval `[a, b]`. -/
theorem IsConcaveFinSeq.isConcaveFinSubseq {n : ℕ} {u : Fin n → ℝ} (hu : IsConcaveFinSeq u)
    (a b : Fin n) : IsConcaveFinSubseq u a b :=
  fun i hi ↦ hu i (by omega)

/-- On a nonempty finite domain (`0 < n`), sub-sequence convexity from index `0` to `n - 1`
coincides with convexity of the full finite sequence. -/
theorem isConvexFinSubseq_zero_last_iff {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ} :
    IsConvexFinSubseq u ⟨0, hn⟩ ⟨n - 1, by omega⟩ ↔ IsConvexFinSeq u := by
  refine ⟨fun h i hi ↦ h i ⟨Nat.zero_le i, ?_⟩, fun h i hi ↦ h i ?_⟩
  · change i + 2 ≤ n - 1
    omega
  · have h2 : i + 2 ≤ n - 1 := hi.2
    omega

/-- On a nonempty finite domain (`0 < n`), sub-sequence concavity from index `0` to `n - 1`
coincides with concavity of the full finite sequence. -/
theorem isConcaveFinSubseq_zero_last_iff {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ} :
    IsConcaveFinSubseq u ⟨0, hn⟩ ⟨n - 1, by omega⟩ ↔ IsConcaveFinSeq u := by
  refine ⟨fun h i hi ↦ h i ⟨Nat.zero_le i, ?_⟩, fun h i hi ↦ h i ?_⟩
  · change i + 2 ≤ n - 1
    omega
  · have h2 : i + 2 ≤ n - 1 := hi.2
    omega

/-- Forward first differences of a convex finite sequence are nondecreasing: for `i ≤ j` with
`j + 1 < n`, `u ⟨i + 1, _⟩ - u ⟨i, _⟩ ≤ u ⟨j + 1, hj⟩ - u ⟨j, _⟩`. -/
theorem IsConvexFinSeq.sub_le_sub {n : ℕ} {u : Fin n → ℝ} (hu : IsConvexFinSeq u)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < n) :
    u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ ≤ u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩ := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hik
    · exact le_rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hik) (by omega)
      have h2 := hu j hj
      linarith

/-- A finite sequence `u : Fin n → ℝ` is convex if and only if its consecutive differences are
nondecreasing across valid indices. -/
theorem isConvexFinSeq_iff_sub_le_sub {n : ℕ} {u : Fin n → ℝ} :
    IsConvexFinSeq u ↔ ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (hj : j + 1 < n),
      u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ ≤ u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩ := by
  refine ⟨fun hu _ _ hij hj ↦ hu.sub_le_sub hij hj, fun h i hi ↦ ?_⟩
  have h' := h (Nat.le_succ i) hi
  linarith

/-- Forward first differences of a concave finite sequence are nonincreasing: for `i ≤ j` with
`j + 1 < n`, `u ⟨j + 1, hj⟩ - u ⟨j, _⟩ ≤ u ⟨i + 1, _⟩ - u ⟨i, _⟩`. -/
theorem IsConcaveFinSeq.sub_le_sub {n : ℕ} {u : Fin n → ℝ} (hu : IsConcaveFinSeq u)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < n) :
    u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩ ≤ u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ := by
  have h := (isConvexFinSeq_neg_iff.mpr hu).sub_le_sub hij hj
  simp only [Pi.neg_apply] at h
  linarith

/-- A finite sequence `u : Fin n → ℝ` is concave if and only if its consecutive differences are
nonincreasing across valid indices. -/
theorem isConcaveFinSeq_iff_sub_le_sub {n : ℕ} {u : Fin n → ℝ} :
    IsConcaveFinSeq u ↔ ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (hj : j + 1 < n),
      u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩ ≤ u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ := by
  refine ⟨fun hu _ _ hij hj ↦ hu.sub_le_sub hij hj, fun h i hi ↦ ?_⟩
  have h' := h (Nat.le_succ i) hi
  linarith

/-- Forward first differences of a strictly convex finite sequence are strictly increasing: for
`i < j` with `j + 1 < n`, `u ⟨i + 1, _⟩ - u ⟨i, _⟩ < u ⟨j + 1, hj⟩ - u ⟨j, _⟩`. -/
theorem IsStrictConvexFinSeq.sub_lt_sub {n : ℕ} {u : Fin n → ℝ} (hu : IsStrictConvexFinSeq u)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < n) :
    u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ < u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩ := by
  have hstep := hu i (by omega)
  have hrest := hu.isConvexFinSeq.sub_le_sub (Nat.succ_le_of_lt hij) hj
  linarith

/-- Forward first differences of a strictly concave finite sequence are strictly decreasing: for
`i < j` with `j + 1 < n`, `u ⟨j + 1, hj⟩ - u ⟨j, _⟩ < u ⟨i + 1, _⟩ - u ⟨i, _⟩`. -/
theorem IsStrictConcaveFinSeq.sub_lt_sub {n : ℕ} {u : Fin n → ℝ} (hu : IsStrictConcaveFinSeq u)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < n) :
    u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩ < u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ := by
  have h := (isStrictConvexFinSeq_neg_iff.mpr hu).sub_lt_sub hij hj
  simp only [Pi.neg_apply] at h
  linarith

/-- Forward first differences of a finite sequence convex on `[a, b]` are nondecreasing across
`[a, b]`: for `(a : ℕ) ≤ i`, `i ≤ j`, and `j + 1 ≤ (b : ℕ)`,
`u ⟨i + 1, _⟩ - u ⟨i, _⟩ ≤ u ⟨j + 1, _⟩ - u ⟨j, _⟩`. -/
theorem IsConvexFinSubseq.sub_le_sub {n : ℕ} {u : Fin n → ℝ} {a b : Fin n}
    (hu : IsConvexFinSubseq u a b) {i j : ℕ}
    (hai : (a : ℕ) ≤ i) (hij : i ≤ j) (hjb : j + 1 ≤ (b : ℕ)) :
    u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ ≤ u ⟨j + 1, by omega⟩ - u ⟨j, by omega⟩ := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hik
    · exact le_rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hik) (by omega)
      have h2 := hu j ⟨by omega, hjb⟩
      linarith

/-- Sub-sequence convexity of `u` on `[a, b]` is equivalent to monotonicity of consecutive
differences within `[a, b]`. -/
theorem isConvexFinSubseq_iff_sub_le_sub {n : ℕ} {u : Fin n → ℝ} {a b : Fin n} :
    IsConvexFinSubseq u a b ↔
      ∀ ⦃i j : ℕ⦄, (a : ℕ) ≤ i → (hij : i ≤ j) → (hjb : j + 1 ≤ (b : ℕ)) →
        u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ ≤ u ⟨j + 1, by omega⟩ - u ⟨j, by omega⟩ := by
  refine ⟨fun hu _ _ hai hij hjb ↦ hu.sub_le_sub hai hij hjb, fun h i hi ↦ ?_⟩
  have h' := h hi.1 (Nat.le_succ i) hi.2
  linarith

/-- Forward first differences of a finite sequence concave on `[a, b]` are nonincreasing across
`[a, b]`: for `(a : ℕ) ≤ i`, `i ≤ j`, and `j + 1 ≤ (b : ℕ)`,
`u ⟨j + 1, _⟩ - u ⟨j, _⟩ ≤ u ⟨i + 1, _⟩ - u ⟨i, _⟩`. -/
theorem IsConcaveFinSubseq.sub_le_sub {n : ℕ} {u : Fin n → ℝ} {a b : Fin n}
    (hu : IsConcaveFinSubseq u a b) {i j : ℕ}
    (hai : (a : ℕ) ≤ i) (hij : i ≤ j) (hjb : j + 1 ≤ (b : ℕ)) :
    u ⟨j + 1, by omega⟩ - u ⟨j, by omega⟩ ≤ u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ := by
  have h := (isConvexFinSubseq_neg_iff.mpr hu).sub_le_sub hai hij hjb
  simp only [Pi.neg_apply] at h
  linarith

/-- Sub-sequence concavity of `u` on `[a, b]` is equivalent to antitonicity of consecutive
differences within `[a, b]`. -/
theorem isConcaveFinSubseq_iff_sub_le_sub {n : ℕ} {u : Fin n → ℝ} {a b : Fin n} :
    IsConcaveFinSubseq u a b ↔
      ∀ ⦃i j : ℕ⦄, (a : ℕ) ≤ i → (hij : i ≤ j) → (hjb : j + 1 ≤ (b : ℕ)) →
        u ⟨j + 1, by omega⟩ - u ⟨j, by omega⟩ ≤ u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ := by
  refine ⟨fun hu _ _ hai hij hjb ↦ hu.sub_le_sub hai hij hjb, fun h i hi ↦ ?_⟩
  have h' := h hi.1 (Nat.le_succ i) hi.2
  linarith

/-- A finite real sequence `u : Fin n → ℝ` is sequentially convex if and only if its extension by
`⊤` outside `{0, …, n - 1}` is a convex height sequence in the sense of `TauCeti.IsConvexSeq`. -/
theorem isConvexFinSeq_iff_isConvexSeq {n : ℕ} (u : Fin n → ℝ) :
    IsConvexFinSeq u ↔
      TauCeti.IsConvexSeq (fun i ↦ if h : i < n then (u ⟨i, h⟩ : WithTop ℝ) else ⊤) := by
  rw [isConvexFinSeq_def, TauCeti.isConvexSeq_iff_two_mul_le]
  have hdom :
      {i : ℕ | (if h : i < n then (u ⟨i, h⟩ : WithTop ℝ) else ⊤) ≠ ⊤} = Set.Iio n := by
    ext i
    by_cases h : i < n <;> simp [h]
  rw [hdom]
  refine ⟨fun hu ↦ ⟨Set.ordConnected_Iio, fun i _ hi₂ ↦ ?_⟩, fun ⟨_, hu⟩ i hi ↦ ?_⟩
  · have hi : i + 2 < n := by
      by_contra hnc
      simp [hnc] at hi₂
    have h0 : i < n := by omega
    have h1 : i + 1 < n := by omega
    simpa only [h0, h1, hi, ↓reduceDIte, WithTop.untop₀_coe] using hu i hi
  · have h0 : i < n := by omega
    have h1 : i + 1 < n := by omega
    have h_ne0 : (if h : i < n then (u ⟨i, h⟩ : WithTop ℝ) else ⊤) ≠ ⊤ := by simp [h0]
    have h_ne2 : (if h : i + 2 < n then (u ⟨i + 2, h⟩ : WithTop ℝ) else ⊤) ≠ ⊤ := by simp [hi]
    have hstep := hu i h_ne0 h_ne2
    simpa only [h0, h1, hi, ↓reduceDIte, WithTop.untop₀_coe] using hstep

/-! ### Discrete slope inequalities and sharpness witnesses -/

private lemma div_le_div_of_pos_of_nonneg {dx₁ dx₂ dy₁ dy₂ : ℝ}
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (hdx : dx₂ ≤ dx₁)
    (hdy₁ : 0 ≤ dy₁) (hdy : dy₁ ≤ dy₂) :
    dy₁ / dx₁ ≤ dy₂ / dx₂ := by
  rw [div_le_div_iff₀ hdx₁ hdx₂]
  exact mul_le_mul hdy hdx hdx₂.le (hdy₁.trans hdy)

private lemma div_le_div_of_pos_of_nonpos {dx₁ dx₂ dy₁ dy₂ : ℝ}
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (hdx : dx₁ ≤ dx₂)
    (hdy₂ : dy₂ ≤ 0) (hdy : dy₁ ≤ dy₂) :
    dy₁ / dx₁ ≤ dy₂ / dx₂ := by
  rw [div_le_div_iff₀ hdx₁ hdx₂]
  have hmul : (-dy₂) * dx₁ ≤ (-dy₁) * dx₂ :=
    mul_le_mul (neg_le_neg hdy) hdx hdx₁.le (neg_nonneg.mpr (hdy.trans hdy₂))
  linarith

private lemma div_lt_div_of_pos_of_pos_left {dx₁ dx₂ dy₁ dy₂ : ℝ}
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (hdx : dx₂ < dx₁)
    (hdy₁ : 0 < dy₁) (hdy : dy₁ ≤ dy₂) :
    dy₁ / dx₁ < dy₂ / dx₂ := by
  rw [div_lt_div_iff₀ hdx₁ hdx₂]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hdx hdy₁) (mul_le_mul_of_nonneg_right hdy hdx₁.le)

private lemma div_lt_div_of_pos_of_nonneg_lt {dx₁ dx₂ dy₁ dy₂ : ℝ}
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (hdx : dx₂ ≤ dx₁)
    (hdy₁ : 0 ≤ dy₁) (hdy : dy₁ < dy₂) :
    dy₁ / dx₁ < dy₂ / dx₂ := by
  rw [div_lt_div_iff₀ hdx₁ hdx₂]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdx hdy₁) (mul_lt_mul_of_pos_right hdy hdx₁)

private lemma div_lt_div_of_pos_of_neg_right {dx₁ dx₂ dy₁ dy₂ : ℝ}
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (hdx : dx₁ < dx₂)
    (hdy₂ : dy₂ < 0) (hdy : dy₁ ≤ dy₂) :
    dy₁ / dx₁ < dy₂ / dx₂ := by
  rw [div_lt_div_iff₀ hdx₁ hdx₂]
  have hmul : (-dy₂) * dx₁ < (-dy₁) * dx₂ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hdx (neg_pos.mpr hdy₂))
      (mul_le_mul_of_nonneg_right (neg_le_neg hdy) hdx₂.le)
  linarith

private lemma div_lt_div_of_pos_of_nonpos_lt {dx₁ dx₂ dy₁ dy₂ : ℝ}
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (hdx : dx₁ ≤ dx₂)
    (hdy₂ : dy₂ ≤ 0) (hdy : dy₁ < dy₂) :
    dy₁ / dx₁ < dy₂ / dx₂ := by
  rw [div_lt_div_iff₀ hdx₁ hdx₂]
  have hmul : (-dy₂) * dx₁ < (-dy₁) * dx₂ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdx (neg_nonneg.mpr hdy₂))
      (mul_lt_mul_of_pos_right (neg_lt_neg hdy) hdx₂)
  linarith

private lemma sub_pos_fin_step {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (i : ℕ) (hi : i + 1 < n) :
    0 < x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ :=
  sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))

/-- If `x : ℕ → ℝ` is strictly increasing and sequentially concave while `y : ℕ → ℝ` is
nondecreasing and sequentially convex, then the consecutive discrete slopes
`(y (i + 1) - y i) / (x (i + 1) - x i)` are nondecreasing in `i`. -/
theorem slope_le_of_strictMono_isConcaveRealSeq {x y : ℕ → ℝ}
    (hx_mono : StrictMono x) (hx_conc : IsConcaveRealSeq x)
    (hy_mono : Monotone y) (hy_conv : IsConvexRealSeq y) (i : ℕ) :
    (y (i + 1) - y i) / (x (i + 1) - x i) ≤
      (y (i + 2) - y (i + 1)) / (x (i + 2) - x (i + 1)) := by
  refine div_le_div_of_pos_of_nonneg
    (sub_pos.mpr (hx_mono (Nat.lt_succ_self i)))
    (sub_pos.mpr (hx_mono (Nat.lt_succ_self (i + 1)))) ?_
    (sub_nonneg.mpr (hy_mono (Nat.le_succ i))) ?_
  · have hx := hx_conc i
    linarith
  · have hy := hy_conv i
    linarith

/-- Centered-index form of `slope_le_of_strictMono_isConcaveRealSeq` for `1 ≤ i`. -/
theorem slope_le_of_strictMono_isConcaveRealSeq_of_one_le {x y : ℕ → ℝ}
    (hx_mono : StrictMono x) (hx_conc : IsConcaveRealSeq x)
    (hy_mono : Monotone y) (hy_conv : IsConvexRealSeq y) {i : ℕ} (hi : 1 ≤ i) :
    (y i - y (i - 1)) / (x i - x (i - 1)) ≤
      (y (i + 1) - y i) / (x (i + 1) - x i) := by
  have h := slope_le_of_strictMono_isConcaveRealSeq hx_mono hx_conc hy_mono hy_conv (i - 1)
  have h1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have h2 : i - 1 + 2 = i + 1 := by omega
  rwa [h1, h2] at h

/-- Finite-sequence consecutive discrete slope inequality for strictly increasing concave `x` and
nondecreasing convex `y`. -/
theorem slope_le_of_strictMono_isConcaveFinSeq {n : ℕ} {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_conc : IsConcaveFinSeq x)
    (hy_mono : Monotone y) (hy_conv : IsConvexFinSeq y)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  refine div_le_div_of_pos_of_nonneg
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) hi) ?_
    (sub_nonneg.mpr (hy_mono (Fin.le_def.mpr (Nat.le_succ i)))) ?_
  · have hx := hx_conc i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-- Strict finite-sequence consecutive discrete slope inequality when `x` is strictly increasing
and strictly concave while `y` is strictly increasing and convex. -/
theorem slope_lt_of_strictMono_isStrictConcaveFinSeq {n : ℕ} {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_conc : IsStrictConcaveFinSeq x)
    (hy_mono : StrictMono y) (hy_conv : IsConvexFinSeq y)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) <
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  refine div_lt_div_of_pos_of_pos_left
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) hi) ?_
    (sub_pos_fin_step hy_mono i (by omega)) ?_
  · have hx := hx_conc i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-- Strict finite-sequence consecutive discrete slope inequality when `x` is strictly increasing
and concave while `y` is nondecreasing and strictly convex. -/
theorem slope_lt_of_strictMono_isConcaveFinSeq_isStrictConvexFinSeq {n : ℕ} {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_conc : IsConcaveFinSeq x)
    (hy_mono : Monotone y) (hy_conv : IsStrictConvexFinSeq y)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) <
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  refine div_lt_div_of_pos_of_nonneg_lt
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) hi) ?_
    (sub_nonneg.mpr (hy_mono (Fin.le_def.mpr (Nat.le_succ i)))) ?_
  · have hx := hx_conc i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-- Sharpness of positivity of `x (i + 1) - x i` in `slope_le_of_strictMono_isConcaveRealSeq`:
there exist a strictly decreasing, strictly concave sequence `x : ℕ → ℝ` and a strictly
increasing, strictly convex sequence `y : ℕ → ℝ` for which the first two consecutive discrete
slopes strictly decrease. -/
theorem exists_strictAnti_isConcaveRealSeq_not_slope_le :
    ∃ x y : ℕ → ℝ, StrictAnti x ∧ IsStrictConcaveRealSeq x ∧
      StrictMono y ∧ IsStrictConvexRealSeq y ∧
      (y 2 - y 1) / (x 2 - x 1) < (y 1 - y 0) / (x 1 - x 0) := by
  refine ⟨fun i ↦ -((i : ℝ) ^ 2 + (i : ℝ)), fun i ↦ (3 : ℝ) ^ i, ?_, ?_, ?_, ?_, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun i ↦ ?_
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    push_cast
    nlinarith
  · intro i
    push_cast
    linarith
  · refine strictMono_nat_of_lt_succ fun i ↦ ?_
    have hp : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
    rw [pow_succ]
    linarith
  · intro i
    dsimp only
    have hp : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
    rw [pow_succ, pow_add]
    norm_num
    linarith
  · norm_num

/-- Sharpness of nonnegativity of `y (i + 1) - y i` in `slope_le_of_strictMono_isConcaveRealSeq`:
there exist a strictly increasing, strictly concave sequence `x : ℕ → ℝ` and a strictly
decreasing, convex sequence `y : ℕ → ℝ` for which the first two consecutive discrete slopes
strictly decrease. -/
theorem exists_strictMono_isConcaveRealSeq_antitone_not_slope_le :
    ∃ x y : ℕ → ℝ, StrictMono x ∧ IsStrictConcaveRealSeq x ∧
      StrictAnti y ∧ IsConvexRealSeq y ∧
      (y 2 - y 1) / (x 2 - x 1) < (y 1 - y 0) / (x 1 - x 0) := by
  refine ⟨fun i ↦ 1 - 1 / ((i : ℝ) + 1), fun i ↦ -(i : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun i ↦ ?_
    have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2 : (i : ℝ) + 1 < ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hdiv : 1 / (((i + 1 : ℕ) : ℝ) + 1) < 1 / ((i : ℝ) + 1) :=
      one_div_lt_one_div_of_lt h1 h2
    linarith
  · intro i
    dsimp only
    push_cast
    have ha : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have ha1 : (0 : ℝ) < (i : ℝ) + 1 + 1 := by positivity
    have ha2 : (0 : ℝ) < (i : ℝ) + 2 + 1 := by positivity
    have hsum : 2 * (1 / ((i : ℝ) + 1 + 1)) < 1 / ((i : ℝ) + 1) + 1 / ((i : ℝ) + 2 + 1) := by
      rw [mul_one_div, div_add_div 1 1 (ne_of_gt ha) (ne_of_gt ha2),
        div_lt_div_iff₀ ha1 (mul_pos ha ha2)]
      linarith
    linarith
  · refine strictAnti_nat_of_succ_lt fun i ↦ ?_
    push_cast
    linarith
  · intro i
    dsimp only
    push_cast
    linarith
  · norm_num

/-- If `x : ℕ → ℝ` is strictly increasing and sequentially convex while `y : ℕ → ℝ` is
nonincreasing and sequentially convex, then the consecutive discrete slopes
`(y (i + 1) - y i) / (x (i + 1) - x i)` are nondecreasing in `i`. -/
theorem slope_le_of_strictMono_isConvexRealSeq {x y : ℕ → ℝ}
    (hx_mono : StrictMono x) (hx_conv : IsConvexRealSeq x)
    (hy_anti : Antitone y) (hy_conv : IsConvexRealSeq y) (i : ℕ) :
    (y (i + 1) - y i) / (x (i + 1) - x i) ≤
      (y (i + 2) - y (i + 1)) / (x (i + 2) - x (i + 1)) := by
  refine div_le_div_of_pos_of_nonpos
    (sub_pos.mpr (hx_mono (Nat.lt_succ_self i)))
    (sub_pos.mpr (hx_mono (Nat.lt_succ_self (i + 1)))) ?_
    (sub_nonpos.mpr (hy_anti (Nat.le_succ (i + 1)))) ?_
  · have hx := hx_conv i
    linarith
  · have hy := hy_conv i
    linarith

/-- Centered-index form of `slope_le_of_strictMono_isConvexRealSeq` for `1 ≤ i`. -/
theorem slope_le_of_strictMono_isConvexRealSeq_of_one_le {x y : ℕ → ℝ}
    (hx_mono : StrictMono x) (hx_conv : IsConvexRealSeq x)
    (hy_anti : Antitone y) (hy_conv : IsConvexRealSeq y) {i : ℕ} (hi : 1 ≤ i) :
    (y i - y (i - 1)) / (x i - x (i - 1)) ≤
      (y (i + 1) - y i) / (x (i + 1) - x i) := by
  have h := slope_le_of_strictMono_isConvexRealSeq hx_mono hx_conv hy_anti hy_conv (i - 1)
  have h1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have h2 : i - 1 + 2 = i + 1 := by omega
  rwa [h1, h2] at h

/-- Finite-sequence consecutive discrete slope inequality for strictly increasing convex `x` and
nonincreasing convex `y`. -/
theorem slope_le_of_strictMono_isConvexFinSeq {n : ℕ} {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_conv : IsConvexFinSeq x)
    (hy_anti : Antitone y) (hy_conv : IsConvexFinSeq y)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  refine div_le_div_of_pos_of_nonpos
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) hi) ?_
    (sub_nonpos.mpr (hy_anti (Fin.le_def.mpr (Nat.le_succ (i + 1))))) ?_
  · have hx := hx_conv i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-- Strict finite-sequence consecutive discrete slope inequality when `x` is strictly increasing
and strictly convex while `y` is strictly decreasing and convex. -/
theorem slope_lt_of_strictMono_isStrictConvexFinSeq {n : ℕ} {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_conv : IsStrictConvexFinSeq x)
    (hy_anti : StrictAnti y) (hy_conv : IsConvexFinSeq y)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) <
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  refine div_lt_div_of_pos_of_neg_right
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) hi) ?_
    (sub_neg.mpr (hy_anti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1))))) ?_
  · have hx := hx_conv i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-- Strict finite-sequence consecutive discrete slope inequality when `x` is strictly increasing
and convex while `y` is nonincreasing and strictly convex. -/
theorem slope_lt_of_strictMono_isConvexFinSeq_isStrictConvexFinSeq {n : ℕ} {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_conv : IsConvexFinSeq x)
    (hy_anti : Antitone y) (hy_conv : IsStrictConvexFinSeq y)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) <
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  refine div_lt_div_of_pos_of_nonpos_lt
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) hi) ?_
    (sub_nonpos.mpr (hy_anti (Fin.le_def.mpr (Nat.le_succ (i + 1))))) ?_
  · have hx := hx_conv i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-- Consecutive discrete slope inequality on a contiguous sub-sequence `[a, b]` when `x` is
strictly increasing and concave on `[a, b]` while `y` is nondecreasing on `[a, b]` and convex on
`[a, b]`. -/
theorem slope_le_of_strictMono_isConcaveFinSubseq {n : ℕ} {x y : Fin n → ℝ} {a b : Fin n}
    (hx_mono : StrictMono x) (hx_conc : IsConcaveFinSubseq x a b)
    (hy_mono : MonotoneOn y (Set.Icc a b)) (hy_conv : IsConvexFinSubseq y a b)
    {i : ℕ} (hi : (a : ℕ) ≤ i ∧ i + 2 ≤ (b : ℕ)) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
      (y ⟨i + 2, by omega⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, by omega⟩ - x ⟨i + 1, by omega⟩) := by
  have hi_mem : (⟨i, by omega⟩ : Fin n) ∈ Set.Icc a b :=
    ⟨Fin.le_def.mpr hi.1, Fin.le_def.mpr (show i ≤ (b : ℕ) by omega)⟩
  have hi1_mem : (⟨i + 1, by omega⟩ : Fin n) ∈ Set.Icc a b :=
    ⟨Fin.le_def.mpr (show (a : ℕ) ≤ i + 1 by omega),
      Fin.le_def.mpr (show i + 1 ≤ (b : ℕ) by omega)⟩
  refine div_le_div_of_pos_of_nonneg
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) (by omega)) ?_
    (sub_nonneg.mpr (hy_mono hi_mem hi1_mem (Fin.le_def.mpr (Nat.le_succ i)))) ?_
  · have hx := hx_conc i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-- Consecutive discrete slope inequality on a contiguous sub-sequence `[a, b]` when `x` is
strictly increasing and convex on `[a, b]` while `y` is nonincreasing on `[a, b]` and convex on
`[a, b]`. -/
theorem slope_le_of_strictMono_isConvexFinSubseq {n : ℕ} {x y : Fin n → ℝ} {a b : Fin n}
    (hx_mono : StrictMono x) (hx_conv : IsConvexFinSubseq x a b)
    (hy_anti : AntitoneOn y (Set.Icc a b)) (hy_conv : IsConvexFinSubseq y a b)
    {i : ℕ} (hi : (a : ℕ) ≤ i ∧ i + 2 ≤ (b : ℕ)) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
      (y ⟨i + 2, by omega⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, by omega⟩ - x ⟨i + 1, by omega⟩) := by
  have hi1_mem : (⟨i + 1, by omega⟩ : Fin n) ∈ Set.Icc a b :=
    ⟨Fin.le_def.mpr (show (a : ℕ) ≤ i + 1 by omega),
      Fin.le_def.mpr (show i + 1 ≤ (b : ℕ) by omega)⟩
  have hi2_mem : (⟨i + 2, by omega⟩ : Fin n) ∈ Set.Icc a b :=
    ⟨Fin.le_def.mpr (show (a : ℕ) ≤ i + 2 by omega), Fin.le_def.mpr hi.2⟩
  refine div_le_div_of_pos_of_nonpos
    (sub_pos_fin_step hx_mono i (by omega)) (sub_pos_fin_step hx_mono (i + 1) (by omega)) ?_
    (sub_nonpos.mpr (hy_anti hi1_mem hi2_mem (Fin.le_def.mpr (Nat.le_succ (i + 1))))) ?_
  · have hx := hx_conv i hi
    linarith
  · have hy := hy_conv i hi
    linarith

/-! ### Minimizer unimodality and prefix/suffix monotonicity -/

private lemma exists_min_fin : ∀ {n : ℕ}, 0 < n → ∀ (u : Fin n → ℝ),
    ∃ m : Fin n, ∀ i : Fin n, u m ≤ u i
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, u => ⟨⟨0, Nat.zero_lt_one⟩, fun i ↦ by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      rw [hi]⟩
  | k + 2, _, u => by
    obtain ⟨m₀, hm₀⟩ := exists_min_fin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ u i.castSucc)
    by_cases hlast : u m₀.castSucc ≤ u (Fin.last (k + 1))
    · refine ⟨m₀.castSucc, Fin.lastCases hlast fun i ↦ hm₀ i⟩
    · refine ⟨Fin.last (k + 1), Fin.lastCases le_rfl fun i ↦ ?_⟩
      exact (le_of_not_ge hlast).trans (hm₀ i)

/-- Any global minimizer `m` of a convex finite sequence `u : Fin n → ℝ` splits `Fin n` into a
nonincreasing prefix `Set.Iic m` and a nondecreasing suffix `Set.Ici m`. -/
theorem IsConvexFinSeq.antitoneOn_Iic_and_monotoneOn_Ici_of_isMin {n : ℕ} {u : Fin n → ℝ}
    (hu : IsConvexFinSeq u) {m : Fin n} (hm : ∀ i : Fin n, u m ≤ u i) :
    AntitoneOn u (Set.Iic m) ∧ MonotoneOn u (Set.Ici m) := by
  have hstep_left : ∀ (k : ℕ) (hk : k + 1 ≤ (m : ℕ)),
      u ⟨k + 1, by omega⟩ ≤ u ⟨k, by omega⟩ := by
    intro k hk
    have hsub := hu.sub_le_sub (i := k) (j := (m : ℕ) - 1) (by omega) (by omega)
    have hm_eq : (⟨(m : ℕ) - 1 + 1, by omega⟩ : Fin n) = m := by ext; dsimp only; omega
    rw [hm_eq] at hsub
    have hmin := hm ⟨(m : ℕ) - 1, by omega⟩
    linarith
  have hstep_right : ∀ (k : ℕ) (hmk : (m : ℕ) ≤ k) (hk : k + 1 < n),
      u ⟨k, by omega⟩ ≤ u ⟨k + 1, hk⟩ := by
    intro k hmk hk
    have hsub := hu.sub_le_sub (i := (m : ℕ)) (j := k) hmk hk
    rw [Fin.eta m m.isLt] at hsub
    have hmin := hm ⟨(m : ℕ) + 1, by omega⟩
    linarith
  have hrec_left : ∀ (i j : ℕ) (hij : i ≤ j) (hjm : j ≤ (m : ℕ)),
      u ⟨j, by omega⟩ ≤ u ⟨i, by omega⟩ := by
    intro i j
    induction j with
    | zero => intro hij _; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ j ih =>
      intro hij hjm
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hstep_left j hjm).trans (ih (Nat.lt_succ_iff.mp hlt) (by omega))
  have hrec_right : ∀ (i j : ℕ) (hmi : (m : ℕ) ≤ i) (hij : i ≤ j) (hj : j < n),
      u ⟨i, by omega⟩ ≤ u ⟨j, hj⟩ := by
    intro i j
    induction j with
    | zero => intro _ hij _; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ j ih =>
      intro hmi hij hj
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih hmi (Nat.lt_succ_iff.mp hlt) (by omega)).trans
          (hstep_right j (hmi.trans (Nat.lt_succ_iff.mp hlt)) hj)
  refine ⟨fun a _ b hb hab ↦ ?_, fun a ha b _ hab ↦ ?_⟩
  · simpa only [Fin.eta] using hrec_left a b (Fin.le_def.mp hab) (Fin.le_def.mp hb)
  · simpa only [Fin.eta] using hrec_right a b (Fin.le_def.mp ha) (Fin.le_def.mp hab) b.isLt

/-- Every nonempty convex finite sequence `u : Fin n → ℝ` admits an index `m : Fin n` such that
either `u i ≤ u m` for all `i < m` or `u m ≤ u i` for all `m < i`. -/
theorem IsConvexFinSeq.exists_prefix_le_or_le_suffix {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : IsConvexFinSeq u) :
    ∃ m : Fin n, (∀ i : Fin n, i < m → u i ≤ u m) ∨ (∀ i : Fin n, m < i → u m ≤ u i) := by
  obtain ⟨m, hm⟩ := exists_min_fin (NeZero.pos n) u
  have hmono := (hu.antitoneOn_Iic_and_monotoneOn_Ici_of_isMin hm).2
  exact ⟨m, Or.inr fun i hmi ↦ hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hmi.le) hmi.le⟩

/-- If `y : Fin n → ℝ` (`0 < n`) is convex with global minimizer `m`, while `x : Fin n → ℝ` is
strictly increasing, convex on `[0, m]`, and concave on `[m, n - 1]`, then the consecutive
discrete slopes `(y ⟨i + 1, _⟩ - y ⟨i, _⟩) / (x ⟨i + 1, _⟩ - x ⟨i, _⟩)` are nondecreasing across
the entire domain `Fin n`. -/
theorem slope_le_of_isMin_finSubseq {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) {m : Fin n} (hy_conv : IsConvexFinSeq y)
    (hy_min : ∀ k : Fin n, y m ≤ y k)
    (hx_conv : IsConvexFinSubseq x ⟨0, hn⟩ m)
    (hx_conc : IsConcaveFinSubseq x m ⟨n - 1, by omega⟩)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  obtain ⟨hy_anti, hy_mono⟩ := hy_conv.antitoneOn_Iic_and_monotoneOn_Ici_of_isMin hy_min
  by_cases hleft : i + 2 ≤ (m : ℕ)
  · exact slope_le_of_strictMono_isConvexFinSubseq hx_mono hx_conv
      (hy_anti.mono fun k hk ↦ hk.2) (hy_conv.isConvexFinSubseq ⟨0, hn⟩ m)
      ⟨Nat.zero_le i, hleft⟩
  · by_cases hmid : i + 1 = (m : ℕ)
    · have hm_eq : (⟨i + 1, by omega⟩ : Fin n) = m := Fin.ext hmid
      have hdy₁ : y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩ ≤ 0 := by
        rw [hm_eq]; exact sub_nonpos.mpr (hy_min ⟨i, by omega⟩)
      have hdy₂ : 0 ≤ y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩ := by
        rw [hm_eq]; exact sub_nonneg.mpr (hy_min ⟨i + 2, hi⟩)
      exact (div_nonpos_of_nonpos_of_nonneg hdy₁ (sub_pos_fin_step hx_mono i (by omega)).le).trans
        (div_nonneg hdy₂ (sub_pos_fin_step hx_mono (i + 1) hi).le)
    · have hlast : i + 2 ≤ ((⟨n - 1, by omega⟩ : Fin n) : ℕ) := show i + 2 ≤ n - 1 by omega
      exact slope_le_of_strictMono_isConcaveFinSubseq hx_mono hx_conc
        (hy_mono.mono fun k hk ↦ hk.1) (hy_conv.isConvexFinSubseq m ⟨n - 1, by omega⟩)
        ⟨by omega, hlast⟩

end Papers.arxiv_2404_12095
