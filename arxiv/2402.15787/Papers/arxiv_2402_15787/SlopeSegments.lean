module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Günter Rote, Moritz Rüber, Morteza
   Saghafian, "Grid Peeling of Parabolas", arXiv:2402.15787 (v1),
   https://arxiv.org/abs/2402.15787v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Farey.Mediant
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Papers.arxiv_2402_15787.GridParabola

import PaperLib.NumberTheory.Farey.Neighbors
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Integer Strips, Consecutive Slopes, Supporting Segments, and Extended-Strip Arithmetic

Integer-grid vertex and extended-strip coordinates for `gridParabolaInt t`, consecutive slopes in
`slopeSet t` and their Farey unimodularity and denominator-sum properties, supporting linear
functionals and endpoints on lattice sets, and exact arithmetic of lattice progressions inside
extended strips.

## Main declarations

* `Papers.arxiv_2402_15787.intChainRightVertex`, `Papers.arxiv_2402_15787.intChainLeftVertex`,
  `Papers.arxiv_2402_15787.intStripLeft`, `Papers.arxiv_2402_15787.intStripRight`,
  `Papers.arxiv_2402_15787.intExtStripLeft`, `Papers.arxiv_2402_15787.intExtStripRight`:
  integer-aligned chain vertices, strip boundaries, and extended-strip boundaries.
* `Papers.arxiv_2402_15787.primSlopeVec`, `Papers.arxiv_2402_15787.slopeForm`,
  `Papers.arxiv_2402_15787.IsConsecutiveSlope`: primitive slope vectors, supporting linear
  forms, consecutive slopes in `S_t`, and Farey properties `t < b + b'` and `a' b - a b' = 1`.
* `Papers.arxiv_2402_15787.supportLevel`, `Papers.arxiv_2402_15787.supportLatticePts`,
  `Papers.arxiv_2402_15787.leftSlopeEndpoint`, `Papers.arxiv_2402_15787.rightSlopeEndpoint`,
  `Papers.arxiv_2402_15787.extStripLineLeft`, `Papers.arxiv_2402_15787.extStripLineRight`,
  `Papers.arxiv_2402_15787.extStripLineCount`, `Papers.arxiv_2402_15787.extStripLineSteps`,
  `Papers.arxiv_2402_15787.extStripLinePts`, `Papers.arxiv_2402_15787.IsExtStripSubseg`:
  supporting levels/endpoints and extended-strip arithmetic progressions.

## Source correspondence

* `arXiv:2402.15787v1`, Section 4 (, strip and extended-strip definitions,
  Farey properties `(I)` and `(II)`, and Equation ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set

/-! ### 1. Integer Chain Vertices, Strips, Extended Strips, and Supporting Forms -/

/-- Right endpoint on `ℤ × ℤ` of the segment of slope `s` on `gridParabolaInt t`. -/
def intChainRightVertex (t : ℕ) (s : ℚ) : ℤ × ℤ :=
  if 0 ≤ s then
    (((t / 2 : ℕ) : ℤ) + ∑ r ∈ slopeIocFinset t 0 s, (slopeVector t r).1,
     ∑ r ∈ slopeIocFinset t 0 s, (slopeVector t r).2)
  else
    (((t / 2 : ℕ) : ℤ) - ∑ r ∈ slopeIocFinset t s 0, (slopeVector t r).1,
     -∑ r ∈ slopeIocFinset t s 0, (slopeVector t r).2)

theorem intChainRightVertex_def (t : ℕ) (s : ℚ) :
    intChainRightVertex t s =
      if 0 ≤ s then
        (((t / 2 : ℕ) : ℤ) + ∑ r ∈ slopeIocFinset t 0 s, (slopeVector t r).1,
         ∑ r ∈ slopeIocFinset t 0 s, (slopeVector t r).2)
      else
        (((t / 2 : ℕ) : ℤ) - ∑ r ∈ slopeIocFinset t s 0, (slopeVector t r).1,
         -∑ r ∈ slopeIocFinset t s 0, (slopeVector t r).2) := by rfl

@[simp] theorem intChainRightVertex_zero (t : ℕ) :
    intChainRightVertex t 0 = (((t / 2 : ℕ) : ℤ), 0) := by
  simp [intChainRightVertex_def, slopeIocFinset_eq_empty_of_le]

/-- Left endpoint on `ℤ × ℤ` of the segment of slope `s` on `gridParabolaInt t`. -/
def intChainLeftVertex (t : ℕ) (s : ℚ) : ℤ × ℤ := intChainRightVertex t s - slopeVector t s
theorem intChainLeftVertex_def (t : ℕ) (s : ℚ) :
    intChainLeftVertex t s = intChainRightVertex t s - slopeVector t s := by rfl
@[simp] theorem intChainLeftVertex_fst (t : ℕ) (s : ℚ) :
    (intChainLeftVertex t s).1 = (intChainRightVertex t s).1 - (slopeVector t s).1 := by rfl
@[simp] theorem intChainLeftVertex_snd (t : ℕ) (s : ℚ) :
    (intChainLeftVertex t s).2 = (intChainRightVertex t s).2 - (slopeVector t s).2 := by rfl

/-- Bridge expressing `chainRightVertex t s` via `intChainRightVertex t s` and `gridShift t`. -/
theorem chainRightVertex_eq_intChainRightVertex (t : ℕ) (s : ℚ) :
    chainRightVertex t s =
      (((intChainRightVertex t s).1 : ℝ) + gridShift t, ((intChainRightVertex t s).2 : ℝ)) := by
  rw [chainRightVertex_def, intChainRightVertex_def, ← natDiv_two_add_gridShift t]
  split_ifs with hs
  · ext <;> [ (dsimp only; simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast]; ring);
              (dsimp only; simp only [Int.cast_sum]) ]
  · ext <;> [ (dsimp only; simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast]; ring);
              (dsimp only; simp only [Int.cast_neg, Int.cast_sum]) ]

/-- Bridge expressing `chainLeftVertex t s` via `intChainLeftVertex t s` and `gridShift t`. -/
theorem chainLeftVertex_eq_intChainLeftVertex (t : ℕ) (s : ℚ) :
    chainLeftVertex t s =
      (((intChainLeftVertex t s).1 : ℝ) + gridShift t, ((intChainLeftVertex t s).2 : ℝ)) := by
  rw [chainLeftVertex_def, chainRightVertex_eq_intChainRightVertex, intChainLeftVertex_def]
  ext <;> [ (simp; ring); simp ]

/-- Additive step identity between `intChainRightVertex t s₁` and `intChainRightVertex t s₂`. -/
theorem intChainRightVertex_add_slopeIocFinset (t : ℕ) {s₁ s₂ : ℚ} (hs : s₁ ≤ s₂) :
    intChainRightVertex t s₂ =
      ((intChainRightVertex t s₁).1 + ∑ r ∈ slopeIocFinset t s₁ s₂, (slopeVector t r).1,
       (intChainRightVertex t s₁).2 + ∑ r ∈ slopeIocFinset t s₁ s₂, (slopeVector t r).2) := by
  have hR := chainRightVertex_add_slopeIocFinset t hs
  rw [chainRightVertex_eq_intChainRightVertex, chainRightVertex_eq_intChainRightVertex] at hR
  have h1 := congrArg Prod.fst hR
  have h2 := congrArg Prod.snd hR
  dsimp only at h1 h2
  ext
  · exact_mod_cast (by linarith : ((intChainRightVertex t s₂).1 : ℝ) =
      ((intChainRightVertex t s₁).1 : ℝ) + ∑ r ∈ slopeIocFinset t s₁ s₂, ((slopeVector t r).1 : ℝ))
  · exact_mod_cast h2

/-- Left integer x-coordinate of the strip of slope `s` for `gridParabolaInt t`. -/
def intStripLeft (t : ℕ) (s : ℚ) : ℤ := (intChainLeftVertex t s).1
theorem intStripLeft_def (t : ℕ) (s : ℚ) : intStripLeft t s = (intChainLeftVertex t s).1 := by rfl

/-- Right integer x-coordinate of the strip of slope `s` for `gridParabolaInt t`. -/
def intStripRight (t : ℕ) (s : ℚ) : ℤ := (intChainRightVertex t s).1
theorem intStripRight_def (t : ℕ) (s : ℚ) :
    intStripRight t s = (intChainRightVertex t s).1 := by rfl

/-- Left integer x-coordinate of the extended strip of slope `s` for `gridParabolaInt t`. -/
def intExtStripLeft (t : ℕ) (s : ℚ) : ℤ := intStripLeft t s - ((t / 2 : ℕ) : ℤ)
theorem intExtStripLeft_def (t : ℕ) (s : ℚ) :
    intExtStripLeft t s = intStripLeft t s - ((t / 2 : ℕ) : ℤ) := by rfl

/-- Right integer x-coordinate of the extended strip of slope `s` for `gridParabolaInt t`. -/
def intExtStripRight (t : ℕ) (s : ℚ) : ℤ := intStripRight t s + ((t / 2 : ℕ) : ℤ)
theorem intExtStripRight_def (t : ℕ) (s : ℚ) :
    intExtStripRight t s = intStripRight t s + ((t / 2 : ℕ) : ℤ) := by rfl

theorem stripLeft_eq_intStripLeft (t : ℕ) (s : ℚ) :
    stripLeft t s = (intStripLeft t s : ℝ) + gridShift t := by
  rw [stripLeft_def, chainLeftVertex_eq_intChainLeftVertex, intStripLeft_def]

theorem stripRight_eq_intStripRight (t : ℕ) (s : ℚ) :
    stripRight t s = (intStripRight t s : ℝ) + gridShift t := by
  rw [stripRight_def, chainRightVertex_eq_intChainRightVertex, intStripRight_def]

theorem extStripLeft_eq_intExtStripLeft (t : ℕ) (s : ℚ) :
    extStripLeft t s = (intExtStripLeft t s : ℝ) + gridShift t := by
  rw [extStripLeft_apply, stripLeft_eq_intStripLeft, intExtStripLeft_def]
  simp only [Int.cast_sub, Int.cast_natCast]; ring

theorem extStripRight_eq_intExtStripRight (t : ℕ) (s : ℚ) :
    extStripRight t s = (intExtStripRight t s : ℝ) + gridShift t := by
  rw [extStripRight_apply, stripRight_eq_intStripRight, intExtStripRight_def]
  simp only [Int.cast_add, Int.cast_natCast]; ring

theorem intStripRight_sub_intStripLeft (t : ℕ) (s : ℚ) :
    intStripRight t s - intStripLeft t s = (slopeVector t s).1 := by
  rw [intStripRight_def, intStripLeft_def, intChainLeftVertex_fst]; ring

theorem intStripLeft_le_intStripRight (t : ℕ) (s : ℚ) : intStripLeft t s ≤ intStripRight t s := by
  linarith [intStripRight_sub_intStripLeft t s, slopeVector_fst_nonneg t s]

theorem intStripLeft_lt_intStripRight {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    intStripLeft t s < intStripRight t s := by
  linarith [intStripRight_sub_intStripLeft t s, slopeVector_fst_pos hs]

/-- Primitive integer direction vector `(b, a)` of a reduced rational slope `s = a / b`. -/
def primSlopeVec (s : ℚ) : ℤ × ℤ := ((s.den : ℤ), s.num)
theorem primSlopeVec_def (s : ℚ) : primSlopeVec s = ((s.den : ℤ), s.num) := by rfl
@[simp] theorem primSlopeVec_fst (s : ℚ) : (primSlopeVec s).1 = (s.den : ℤ) := by rfl
@[simp] theorem primSlopeVec_snd (s : ℚ) : (primSlopeVec s).2 = s.num := by rfl
theorem primSlopeVec_zsmul_fst (k : ℤ) (s : ℚ) :
    (k • primSlopeVec s).1 = k * (s.den : ℤ) := by rfl
theorem primSlopeVec_zsmul_snd (k : ℤ) (s : ℚ) :
    (k • primSlopeVec s).2 = k * s.num := by rfl

/-- Supporting integer linear functional `b y - a x` associated to reduced slope `s = a / b`. -/
def slopeForm (s : ℚ) (p : ℤ × ℤ) : ℤ := (s.den : ℤ) * p.2 - s.num * p.1
theorem slopeForm_def (s : ℚ) :
    slopeForm s = fun p : ℤ × ℤ ↦ (s.den : ℤ) * p.2 - s.num * p.1 := by rfl
theorem slopeForm_apply (s : ℚ) (p : ℤ × ℤ) :
    slopeForm s p = (s.den : ℤ) * p.2 - s.num * p.1 := by rfl

theorem slopeForm_add (s : ℚ) (p q : ℤ × ℤ) :
    slopeForm s (p + q) = slopeForm s p + slopeForm s q := by
  simp only [slopeForm_apply, Prod.fst_add, Prod.snd_add]; ring

theorem slopeForm_sub (s : ℚ) (p q : ℤ × ℤ) :
    slopeForm s (p - q) = slopeForm s p - slopeForm s q := by
  simp only [slopeForm_apply, Prod.fst_sub, Prod.snd_sub]; ring

theorem slopeForm_zsmul (s : ℚ) (k : ℤ) (p : ℤ × ℤ) :
    slopeForm s (k • p) = k * slopeForm s p := by
  simp only [slopeForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] theorem slopeForm_primSlopeVec (s : ℚ) : slopeForm s (primSlopeVec s) = 0 := by
  simp only [slopeForm_apply, primSlopeVec_fst, primSlopeVec_snd]; ring

@[simp] theorem slopeForm_slopeVector (t : ℕ) (s : ℚ) : slopeForm s (slopeVector t s) = 0 := by
  simp only [slopeForm_apply, slopeVector_fst, slopeVector_snd]; ring

@[simp] theorem slopeForm_intChainRightVertex_eq_left (t : ℕ) (s : ℚ) :
    slopeForm s (intChainRightVertex t s) = slopeForm s (intChainLeftVertex t s) := by
  rw [intChainLeftVertex_def, slopeForm_sub, slopeForm_slopeVector, sub_zero]

/-- Convexity of the integer-aligned grid parabola `gridParabolaInt t` on `ℝ`. -/
theorem convexOn_gridParabolaInt (t : ℕ) : ConvexOn ℝ univ (gridParabolaInt t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [gridParabolaInt_apply, smul_eq_mul]
  have hshift : a * x + b * y + gridShift t =
      a • (x + gridShift t) + b • (y + gridShift t) := by
    simp only [smul_eq_mul]
    calc
      a * x + b * y + gridShift t = a * x + b * y + (a + b) * gridShift t := by rw [hab, one_mul]
      _ = a * (x + gridShift t) + b * (y + gridShift t) := by ring
  rw [hshift]
  exact (convexOn_gridParabola t).2 trivial trivial ha hb hab

/-- Exact half-space characterization of the initial epigraph `gridEpigraph (gridParabolaInt t)`. -/
theorem mem_gridEpigraph_gridParabolaInt_iff {t : ℕ} (ht : 1 ≤ t) {p : ℤ × ℤ} :
    p ∈ gridEpigraph (gridParabolaInt t) ↔
      ∀ s ∈ slopeSet t, slopeForm s (intChainLeftVertex t s) ≤ slopeForm s p := by
  have hline (s : ℚ) : chainSupportLine t s ((p.1 : ℝ) + gridShift t) ≤ (p.2 : ℝ) ↔
      slopeForm s (intChainLeftVertex t s) ≤ slopeForm s p := by
    have hden0 : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast s.pos
    have hden_ne : (s.den : ℝ) ≠ 0 := hden0.ne'
    have hs_eq : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := by exact_mod_cast s.num_div_den.symm
    rw [chainSupportLine_apply, chainLeftVertex_eq_intChainLeftVertex, hs_eq,
      show (p.1 : ℝ) + gridShift t - (((intChainLeftVertex t s).1 : ℝ) + gridShift t) =
        (p.1 : ℝ) - ((intChainLeftVertex t s).1 : ℝ) by ring,
      ← mul_le_mul_iff_right₀ hden0,
      show (s.den : ℝ) * (((intChainLeftVertex t s).2 : ℝ) +
          (s.num : ℝ) / (s.den : ℝ) * ((p.1 : ℝ) - ((intChainLeftVertex t s).1 : ℝ))) =
        (s.den : ℝ) * ((intChainLeftVertex t s).2 : ℝ) +
          (s.num : ℝ) * ((p.1 : ℝ) - ((intChainLeftVertex t s).1 : ℝ)) by field_simp,
      ← Int.cast_le (R := ℝ)]
    simp only [slopeForm_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [mem_gridEpigraph, gridParabolaInt_apply, gridParabola_of_pos ht,
    csSup_le_iff (bddAbove_image_chainSupportLine ht _) ⟨_, ⟨0, zero_mem_slopeSet ht, rfl⟩⟩]
  refine ⟨fun hall s hs ↦ (hline s).mp (hall _ ⟨s, hs, rfl⟩), ?_⟩
  rintro hall _ ⟨s, hs, rfl⟩; exact (hline s).mpr (hall s hs)

theorem intChainLeftVertex_mem_gridEpigraph {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    intChainLeftVertex t s ∈ gridEpigraph (gridParabolaInt t) := by
  rw [mem_gridEpigraph, gridParabolaInt_apply, ← intStripLeft_def, ← stripLeft_eq_intStripLeft,
    gridParabola_stripLeft ht hs, chainLeftVertex_eq_intChainLeftVertex]

theorem intChainRightVertex_mem_gridEpigraph {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    intChainRightVertex t s ∈ gridEpigraph (gridParabolaInt t) := by
  rw [mem_gridEpigraph, gridParabolaInt_apply, ← intStripRight_def, ← stripRight_eq_intStripRight,
    gridParabola_stripRight ht hs, chainRightVertex_eq_intChainRightVertex]

/-! ### 2. Consecutive Slopes in `S_t` and Farey Properties (I) & (II) -/

/-- Two slopes `s < s'` in `slopeSet t` are consecutive if no element of `slopeSet t` lies strictly
between them. -/
def IsConsecutiveSlope (t : ℕ) (s s' : ℚ) : Prop :=
  s ∈ slopeSet t ∧ s' ∈ slopeSet t ∧ s < s' ∧ slopeIocFinset t s s' = {s'}

theorem isConsecutiveSlope_def (t : ℕ) (s s' : ℚ) :
    IsConsecutiveSlope t s s' =
      (s ∈ slopeSet t ∧ s' ∈ slopeSet t ∧ s < s' ∧ slopeIocFinset t s s' = {s'}) := by rfl

@[simp] theorem isConsecutiveSlope_iff {t : ℕ} {s s' : ℚ} :
    IsConsecutiveSlope t s s' ↔
      s ∈ slopeSet t ∧ s' ∈ slopeSet t ∧ s < s' ∧ slopeIocFinset t s s' = {s'} := by rfl

theorem isConsecutiveSlope_iff_forall_not_between {t : ℕ} {s s' : ℚ} :
    IsConsecutiveSlope t s s' ↔
      s ∈ slopeSet t ∧ s' ∈ slopeSet t ∧ s < s' ∧ ∀ r ∈ slopeSet t, ¬ (s < r ∧ r < s') := by
  rw [isConsecutiveSlope_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hs' ↦ and_congr_right fun hlt ↦ ⟨?_, ?_⟩
  · intro hsing r hr ⟨hsr, hrs'⟩
    have hmem : r ∈ slopeIocFinset t s s' := mem_slopeIocFinset.mpr ⟨hr, hsr, hrs'.le⟩
    rw [hsing, Finset.mem_singleton] at hmem; exact hrs'.ne hmem
  · intro hno
    ext r
    rw [mem_slopeIocFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hr, hsr, hrs'⟩ ↦
      eq_of_le_of_not_lt hrs' fun hlt' ↦ hno r hr ⟨hsr, hlt'⟩, ?_⟩
    rintro rfl; exact ⟨hs', hlt, le_rfl⟩

theorem IsConsecutiveSlope.left_mem {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') :
    s ∈ slopeSet t := h.1
theorem IsConsecutiveSlope.right_mem {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') :
    s' ∈ slopeSet t := h.2.1
theorem IsConsecutiveSlope.lt {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') : s < s' := h.2.2.1
theorem IsConsecutiveSlope.one_le {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') : 1 ≤ t :=
  (Nat.succ_le_of_lt s.pos).trans (mem_slopeSet.mp h.left_mem)

theorem IsConsecutiveSlope.right_unique {t : ℕ} {s s₁ s₂ : ℚ}
    (h₁ : IsConsecutiveSlope t s s₁) (h₂ : IsConsecutiveSlope t s s₂) : s₁ = s₂ := by
  rw [isConsecutiveSlope_iff_forall_not_between] at h₁ h₂
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2.2.2 s₁ h₁.2.1 ⟨h₁.2.2.1, hlt⟩)
  · rfl
  · exact False.elim (h₁.2.2.2 s₂ h₂.2.1 ⟨h₂.2.2.1, hgt⟩)

theorem IsConsecutiveSlope.left_unique {t : ℕ} {s₁ s₂ s' : ℚ}
    (h₁ : IsConsecutiveSlope t s₁ s') (h₂ : IsConsecutiveSlope t s₂ s') : s₁ = s₂ := by
  rw [isConsecutiveSlope_iff_forall_not_between] at h₁ h₂
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact False.elim (h₁.2.2.2 s₂ h₂.1 ⟨hlt, h₂.2.2.1⟩)
  · rfl
  · exact False.elim (h₂.2.2.2 s₁ h₁.1 ⟨hgt, h₁.2.2.1⟩)

theorem isConsecutiveSlope_neg_iff {t : ℕ} {s s' : ℚ} :
    IsConsecutiveSlope t (-s') (-s) ↔ IsConsecutiveSlope t s s' := by
  rw [isConsecutiveSlope_iff_forall_not_between, isConsecutiveSlope_iff_forall_not_between]
  refine ⟨fun ⟨hs', hs, hlt, hno⟩ ↦
    ⟨neg_mem_slopeSet_iff.mp hs, neg_mem_slopeSet_iff.mp hs', by linarith, fun r hr ⟨h1, h2⟩ ↦
      hno (-r) (neg_mem_slopeSet_iff.mpr hr) ⟨by linarith, by linarith⟩⟩,
    fun ⟨hs, hs', hlt, hno⟩ ↦
      ⟨neg_mem_slopeSet_iff.mpr hs', neg_mem_slopeSet_iff.mpr hs, by linarith, fun r hr ⟨h1, h2⟩ ↦
        hno (-r) (neg_mem_slopeSet_iff.mpr hr) ⟨by linarith, by linarith⟩⟩⟩

/-- Every slope `s ∈ slopeSet t` (`1 ≤ t`) has a unique immediate successor in `slopeSet t`. -/
theorem exists_isConsecutiveSlope_right {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    ∃ s' : ℚ, IsConsecutiveSlope t s s' := by
  obtain ⟨s', hs'S, hlt, hsing, _⟩ := exists_succ_slope ht s
  exact ⟨s', hs, hs'S, hlt, hsing⟩

/-- Every slope `s' ∈ slopeSet t` (`1 ≤ t`) has a unique immediate predecessor in `slopeSet t`. -/
theorem exists_isConsecutiveSlope_left {t : ℕ} (ht : 1 ≤ t) {s' : ℚ} (hs' : s' ∈ slopeSet t) :
    ∃ s : ℚ, IsConsecutiveSlope t s s' := by
  obtain ⟨u, hu⟩ := exists_isConsecutiveSlope_right ht (neg_mem_slopeSet_iff.mpr hs')
  exact ⟨-u, by rwa [← isConsecutiveSlope_neg_iff, neg_neg]⟩

/-- Consecutive slopes share their common integer chain vertex on `gridParabolaInt t`. -/
theorem IsConsecutiveSlope.intChainLeftVertex_eq_right {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') :
    intChainLeftVertex t s' = intChainRightVertex t s := by
  have hstep := intChainRightVertex_add_slopeIocFinset t h.lt.le
  rw [h.2.2.2, Finset.sum_singleton, Finset.sum_singleton] at hstep
  rw [intChainLeftVertex_def, hstep]; ext <;> simp

theorem IsConsecutiveSlope.intStripLeft_eq_right {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') : intStripLeft t s' = intStripRight t s := by
  rw [intStripLeft_def, intStripRight_def, h.intChainLeftVertex_eq_right]

theorem IsConsecutiveSlope.stripLeft_eq_right {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') : stripLeft t s' = stripRight t s := by
  rw [stripLeft_eq_intStripLeft, stripRight_eq_intStripRight, h.intStripLeft_eq_right]

/-- Shifting consecutive slopes by `-⌊s⌋` produces consecutive Farey fractions of order `t`. -/
private theorem IsConsecutiveSlope.isConsecutiveFarey_sub_floor {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') :
    Rat.IsConsecutiveFarey t (s - (⌊s⌋ : ℚ)) (s' - (⌊s⌋ : ℚ)) := by
  rw [isConsecutiveSlope_iff_forall_not_between] at h
  obtain ⟨hs, hs', hlt, hno⟩ := h
  have ht : 1 ≤ t := (Nat.succ_le_of_lt s.pos).trans (mem_slopeSet.mp hs)
  let k : ℤ := ⌊s⌋
  have hk_le : (k : ℚ) ≤ s := Int.floor_le s
  have hk1_mem : (k : ℚ) + 1 ∈ slopeSet t := by
    simpa [Int.cast_add, Int.cast_one] using intCast_mem_slopeSet ht (k + 1)
  have hs'_le_k1 : s' ≤ (k : ℚ) + 1 :=
    le_of_not_gt fun hgt ↦ hno ((k : ℚ) + 1) hk1_mem ⟨Int.lt_floor_add_one s, hgt⟩
  rw [Rat.isConsecutiveFarey_iff]
  refine ⟨?_, ?_, by linarith, fun r hr ⟨h1, h2⟩ ↦ ?_⟩
  · rw [Rat.mem_fareyFinset]
    exact ⟨⟨by linarith, by linarith⟩, by rw [Rat.sub_intCast_den]; exact mem_slopeSet.mp hs⟩
  · rw [Rat.mem_fareyFinset]
    exact ⟨⟨by linarith, by linarith⟩, by rw [Rat.sub_intCast_den]; exact mem_slopeSet.mp hs'⟩
  · rw [Rat.mem_fareyFinset] at hr
    have hrk : r + (k : ℚ) ∈ slopeSet t := by rw [mem_slopeSet, Rat.add_intCast_den]; exact hr.2
    exact hno (r + (k : ℚ)) hrk ⟨by linarith, by linarith⟩

/-- Denominator-sum bound `t < s.den + s'.den` for consecutive slopes `s < s'` in `slopeSet t`. -/
theorem IsConsecutiveSlope.lt_add_den {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') :
    t < s.den + s'.den := by
  have hF := h.isConsecutiveFarey_sub_floor.lt_add_den
  rwa [Rat.sub_intCast_den, Rat.sub_intCast_den] at hF

/-- Consecutive slopes `s < s'` in `slopeSet t` are Farey neighbors (`a' b - a b' = 1`). -/
theorem IsConsecutiveSlope.areFareyNeighbors {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') :
    Rat.AreFareyNeighbors s s' := by
  have hF := h.isConsecutiveFarey_sub_floor.areFareyNeighbors
  simpa [sub_eq_add_neg, Rat.areFareyNeighbors_add_intCast_iff] using
    (Rat.areFareyNeighbors_add_intCast_iff (s - (⌊s⌋ : ℚ)) (s' - (⌊s⌋ : ℚ)) ⌊s⌋).mpr hF

theorem IsConsecutiveSlope.det_eq_one {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') :
    s'.num * (s.den : ℤ) - s.num * (s'.den : ℤ) = 1 :=
  Rat.areFareyNeighbors_iff.mp h.areFareyNeighbors

theorem IsConsecutiveSlope.slopeForm_primSlopeVec_right {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') : slopeForm s (primSlopeVec s') = 1 := by
  simp only [slopeForm_apply, primSlopeVec_fst, primSlopeVec_snd]; linarith [h.det_eq_one]

theorem IsConsecutiveSlope.slopeForm_primSlopeVec_left {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') : slopeForm s' (primSlopeVec s) = -1 := by
  simp only [slopeForm_apply, primSlopeVec_fst, primSlopeVec_snd]; linarith [h.det_eq_one]

/-- Exact unimodular reconstruction of `p.1 - q.1` from `slopeForm s` and `slopeForm s'`. -/
theorem IsConsecutiveSlope.fst_sub_eq_slopeForm {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') (p q : ℤ × ℤ) :
    (s'.den : ℤ) * (slopeForm s p - slopeForm s q) -
      (s.den : ℤ) * (slopeForm s' p - slopeForm s' q) = p.1 - q.1 := by
  simp only [slopeForm_apply]; linear_combination (p.1 - q.1) * h.det_eq_one

/-- Exact unimodular reconstruction of `p.2 - q.2` from `slopeForm s` and `slopeForm s'`. -/
theorem IsConsecutiveSlope.snd_sub_eq_slopeForm {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') (p q : ℤ × ℤ) :
    s'.num * (slopeForm s p - slopeForm s q) -
      s.num * (slopeForm s' p - slopeForm s' q) = p.2 - q.2 := by
  simp only [slopeForm_apply]; linear_combination (p.2 - q.2) * h.det_eq_one

/-- Unimodular lattice-basis property: `(b, a)` and `(b', a')` form a `ℤ`-basis of `ℤ × ℤ`. -/
theorem IsConsecutiveSlope.unimodular_basis {t : ℕ} {s s' : ℚ}
    (h : IsConsecutiveSlope t s s') (p : ℤ × ℤ) :
    ∃! uv : ℤ × ℤ, p = uv.1 • primSlopeVec s + uv.2 • primSlopeVec s' := by
  refine ⟨(-slopeForm s' p, slopeForm s p), ?_, ?_⟩
  · ext
    · have h1 := h.fst_sub_eq_slopeForm p (0, 0)
      simp only [slopeForm_apply, mul_zero, sub_zero, Prod.fst_add, primSlopeVec_zsmul_fst] at h1 ⊢
      linarith
    · have h2 := h.snd_sub_eq_slopeForm p (0, 0)
      simp only [slopeForm_apply, mul_zero, sub_zero, Prod.snd_add, primSlopeVec_zsmul_snd] at h2 ⊢
      linarith
  · rintro ⟨u, v⟩ rfl
    have hs := slopeForm_add s (u • primSlopeVec s) (v • primSlopeVec s')
    have hs' := slopeForm_add s' (u • primSlopeVec s) (v • primSlopeVec s')
    rw [slopeForm_zsmul, slopeForm_zsmul, slopeForm_primSlopeVec,
      h.slopeForm_primSlopeVec_right] at hs
    rw [slopeForm_zsmul, slopeForm_zsmul, h.slopeForm_primSlopeVec_left,
      slopeForm_primSlopeVec] at hs'
    ext <;> [linarith; linarith]

/-! ### 3. Supporting Levels, Supporting Lattice Segments, and Extended-Strip Arithmetic -/

/-- Minimum value of `slopeForm s` attained on a lattice set `U ⊆ ℤ × ℤ`. -/
noncomputable def supportLevel (U : Set (ℤ × ℤ)) (s : ℚ) : ℤ := sInf (slopeForm s '' U)
theorem supportLevel_def (U : Set (ℤ × ℤ)) (s : ℚ) :
    supportLevel U s = sInf (slopeForm s '' U) := by rfl

/-- Lattice points of `U` lying on the supporting grid line of slope `s`. -/
def supportLatticePts (U : Set (ℤ × ℤ)) (s : ℚ) : Set (ℤ × ℤ) :=
  { p ∈ U | slopeForm s p = supportLevel U s }
theorem supportLatticePts_def (U : Set (ℤ × ℤ)) (s : ℚ) :
    supportLatticePts U s = { p ∈ U | slopeForm s p = supportLevel U s } := by rfl
@[simp] theorem mem_supportLatticePts {U : Set (ℤ × ℤ)} {s : ℚ} {p : ℤ × ℤ} :
    p ∈ supportLatticePts U s ↔ p ∈ U ∧ slopeForm s p = supportLevel U s := by rfl

/-- Leftmost lattice point on the supporting grid line of slope `s` for `U`. -/
noncomputable def leftSlopeEndpoint (U : Set (ℤ × ℤ)) (s : ℚ) : ℤ × ℤ :=
  let x := sInf (Prod.fst '' supportLatticePts U s)
  (x, (supportLevel U s + s.num * x) / (s.den : ℤ))

theorem leftSlopeEndpoint_def (U : Set (ℤ × ℤ)) (s : ℚ) :
    leftSlopeEndpoint U s =
      (sInf (Prod.fst '' supportLatticePts U s),
       (supportLevel U s + s.num * sInf (Prod.fst '' supportLatticePts U s)) /
         (s.den : ℤ)) := by rfl

/-- Rightmost lattice point on the supporting grid line of slope `s` for `U`. -/
noncomputable def rightSlopeEndpoint (U : Set (ℤ × ℤ)) (s : ℚ) : ℤ × ℤ :=
  let x := sSup (Prod.fst '' supportLatticePts U s)
  (x, (supportLevel U s + s.num * x) / (s.den : ℤ))

theorem rightSlopeEndpoint_def (U : Set (ℤ × ℤ)) (s : ℚ) :
    rightSlopeEndpoint U s =
      (sSup (Prod.fst '' supportLatticePts U s),
       (supportLevel U s + s.num * sSup (Prod.fst '' supportLatticePts U s)) /
         (s.den : ℤ)) := by rfl

/-- Any two lattice points on the same grid line `slopeForm s = c` differ by a multiple of
`primSlopeVec s`. -/
theorem eq_add_zsmul_primSlopeVec_of_slopeForm_eq {s : ℚ} {p q : ℤ × ℤ}
    (hpq : slopeForm s p = slopeForm s q) :
    ∃ m : ℤ, p = q + m • primSlopeVec s := by
  have hrel : (s.den : ℤ) * (p.2 - q.2) = s.num * (p.1 - q.1) := by
    simp only [slopeForm_apply] at hpq; linarith
  have hcop : IsCoprime (s.den : ℤ) s.num :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using s.reduced.symm.gcd_eq_one)
  obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left ⟨p.2 - q.2, hrel.symm⟩
  have hden0 : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have hy : p.2 - q.2 = m * s.num := mul_left_cancel₀ hden0 (by rw [hrel, hm]; ring)
  exact ⟨m, by ext <;> [ (simp; linarith); (simp; linarith) ]⟩

/-- Leftmost lattice point on the grid line `slopeForm s p = c` inside the extended strip. -/
def extStripLineLeft (t : ℕ) (s : ℚ) (c : ℤ) : ℤ × ℤ :=
  let b : ℤ := (s.den : ℤ)
  let x₀ : ℤ := intExtStripLeft t s + (-c * Int.gcdA s.num b - intExtStripLeft t s) % b
  (x₀, (c + s.num * x₀) / b)

theorem extStripLineLeft_def (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLineLeft t s c =
      (intExtStripLeft t s +
         (-c * Int.gcdA s.num (s.den : ℤ) - intExtStripLeft t s) % (s.den : ℤ),
       (c + s.num * (intExtStripLeft t s +
         (-c * Int.gcdA s.num (s.den : ℤ) - intExtStripLeft t s) % (s.den : ℤ))) /
         (s.den : ℤ)) := by rfl

/-- Number of lattice points on `slopeForm s p = c` inside `[intExtStripLeft, intExtStripRight]`. -/
def extStripLineCount (t : ℕ) (s : ℚ) (c : ℤ) : ℕ :=
  if (extStripLineLeft t s c).1 - intExtStripLeft t s ≤
      ((t % s.den : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ) then 2 * (t / s.den) + 1 else 2 * (t / s.den)

theorem extStripLineCount_def (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLineCount t s c =
      if (extStripLineLeft t s c).1 - intExtStripLeft t s ≤
          ((t % s.den : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ) then
        2 * (t / s.den) + 1
      else 2 * (t / s.den) := by rfl

/-- Rightmost lattice point on the grid line `slopeForm s p = c` inside the extended strip. -/
def extStripLineRight (t : ℕ) (s : ℚ) (c : ℤ) : ℤ × ℤ :=
  extStripLineLeft t s c + ((extStripLineCount t s c - 1 : ℕ) : ℤ) • primSlopeVec s
theorem extStripLineRight_def (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLineRight t s c =
      extStripLineLeft t s c + ((extStripLineCount t s c - 1 : ℕ) : ℤ) • primSlopeVec s := by rfl

/-- Number of peeling steps spent on grid line `c` when filled across the extended strip. -/
def extStripLineSteps (t : ℕ) (s : ℚ) (c : ℤ) : ℕ := (extStripLineCount t s c + 1) / 2
theorem extStripLineSteps_def (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLineSteps t s c = (extStripLineCount t s c + 1) / 2 := by rfl

/-- Lattice points on the grid line `slopeForm s p = c` inside the extended strip of slope `s`. -/
def extStripLinePts (t : ℕ) (s : ℚ) (c : ℤ) : Set (ℤ × ℤ) :=
  { p : ℤ × ℤ | slopeForm s p = c ∧ intExtStripLeft t s ≤ p.1 ∧ p.1 ≤ intExtStripRight t s }
theorem extStripLinePts_def (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLinePts t s c =
      { p : ℤ × ℤ |
        slopeForm s p = c ∧ intExtStripLeft t s ≤ p.1 ∧ p.1 ≤ intExtStripRight t s } := by rfl
@[simp] theorem mem_extStripLinePts {t : ℕ} {s : ℚ} {c : ℤ} {p : ℤ × ℤ} :
    p ∈ extStripLinePts t s c ↔
      slopeForm s p = c ∧ intExtStripLeft t s ≤ p.1 ∧ p.1 ≤ intExtStripRight t s := by rfl

@[simp] theorem slopeForm_extStripLineLeft (t : ℕ) (s : ℚ) (c : ℤ) :
    slopeForm s (extStripLineLeft t s c) = c := by
  have hgcd : (Int.gcd s.num (s.den : ℤ) : ℤ) = 1 := by
    exact_mod_cast (by simpa [Int.gcd] using s.reduced.gcd_eq_one : Int.gcd s.num (s.den : ℤ) = 1)
  have hbez := Int.gcd_eq_gcd_ab s.num (s.den : ℤ)
  rw [hgcd] at hbez
  let u : ℤ := -c * Int.gcdA s.num (s.den : ℤ)
  let L₀ : ℤ := intExtStripLeft t s
  let x₀ : ℤ := L₀ + (u - L₀) % (s.den : ℤ)
  have hx₀ : x₀ = u - (s.den : ℤ) * ((u - L₀) / (s.den : ℤ)) := by
    have hdiv := Int.mul_ediv_add_emod (u - L₀) (s.den : ℤ); dsimp only [x₀]; linarith
  have hdvd : (s.den : ℤ) ∣ c + s.num * x₀ := by
    refine ⟨c * Int.gcdB s.num (s.den : ℤ) - s.num * ((u - L₀) / (s.den : ℤ)), ?_⟩
    rw [hx₀]; dsimp only [u]; linear_combination c * hbez
  rw [extStripLineLeft_def, slopeForm_apply]
  change (s.den : ℤ) * ((c + s.num * x₀) / (s.den : ℤ)) - s.num * x₀ = c
  rw [Int.mul_ediv_cancel' hdvd]; ring

@[simp] theorem slopeForm_extStripLineRight (t : ℕ) (s : ℚ) (c : ℤ) :
    slopeForm s (extStripLineRight t s c) = c := by
  rw [extStripLineRight_def, slopeForm_add, slopeForm_zsmul, slopeForm_primSlopeVec, mul_zero,
    add_zero, slopeForm_extStripLineLeft]

theorem extStripLineLeft_fst_bounds (t : ℕ) (s : ℚ) (c : ℤ) :
    intExtStripLeft t s ≤ (extStripLineLeft t s c).1 ∧
      (extStripLineLeft t s c).1 < intExtStripLeft t s + (s.den : ℤ) := by
  have hb : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
  have h1 := Int.emod_nonneg (-c * Int.gcdA s.num (s.den : ℤ) - intExtStripLeft t s) hb.ne'
  have h2 := Int.emod_lt_of_pos (-c * Int.gcdA s.num (s.den : ℤ) - intExtStripLeft t s) hb
  rw [extStripLineLeft_def]; dsimp only; exact ⟨by linarith, by linarith⟩

theorem two_le_extStripLineCount {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (c : ℤ) :
    2 ≤ extStripLineCount t s c := by
  have hq : 1 ≤ t / s.den := Nat.div_pos (mem_slopeSet.mp hs) s.pos
  rw [extStripLineCount_def]; split_ifs <;> omega

theorem extStripLineSteps_pos {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (c : ℤ) :
    0 < extStripLineSteps t s c := by
  have h2 := two_le_extStripLineCount hs c
  rw [extStripLineSteps_def]; omega

private theorem intExtStrip_width (t : ℕ) (s : ℚ) :
    intExtStripRight t s - intExtStripLeft t s =
      2 * (((t / s.den : ℕ) : ℤ) * (s.den : ℤ)) +
        (((t % s.den : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ)) := by
  have hdivZ : ((t / s.den : ℕ) : ℤ) * (s.den : ℤ) + ((t % s.den : ℕ) : ℤ) = (t : ℤ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_add_mod t s.den)
  have hdiv2Z : 2 * ((t / 2 : ℕ) : ℤ) + ((t % 2 : ℕ) : ℤ) = (t : ℤ) := by
    exact_mod_cast Nat.div_add_mod t 2
  rw [intExtStripRight_def, intExtStripLeft_def]
  linarith [intStripRight_sub_intStripLeft t s, slopeVector_fst t s]

theorem extStripLineRight_fst_bounds {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (c : ℤ) :
    (extStripLineRight t s c).1 ≤ intExtStripRight t s ∧
      intExtStripRight t s < (extStripLineRight t s c).1 + (s.den : ℤ) := by
  obtain ⟨hL1, hL2⟩ := extStripLineLeft_fst_bounds t s c
  have hW := intExtStrip_width t s
  have hq : 1 ≤ t / s.den := Nat.div_pos (mem_slopeSet.mp hs) s.pos
  have hr : t % s.den < s.den := Nat.mod_lt t s.pos
  have ht2 : t % 2 < 2 := Nat.mod_lt t (by omega)
  rw [extStripLineRight_def]; simp only [Prod.fst_add, primSlopeVec_zsmul_fst]
  rw [extStripLineCount_def]
  split_ifs with hcmp
  · rw [show (2 * (t / s.den) + 1 - 1 : ℕ) = 2 * (t / s.den) by omega, Nat.cast_mul,
      Nat.cast_ofNat, mul_assoc]; omega
  · rw [show ((2 * (t / s.den) - 1 : ℕ) : ℤ) = 2 * ((t / s.den : ℕ) : ℤ) - 1 by omega,
      show (2 * ((t / s.den : ℕ) : ℤ) - 1) * (s.den : ℤ) =
        2 * (((t / s.den : ℕ) : ℤ) * (s.den : ℤ)) - (s.den : ℤ) by ring]; omega

/-- Uniqueness of `extStripLineLeft t s c` from the left extended-strip boundary. -/
theorem eq_extStripLineLeft_of_bounds {t : ℕ} {s : ℚ} {c : ℤ} {p : ℤ × ℤ}
    (hc : slopeForm s p = c) (hlo : intExtStripLeft t s ≤ p.1)
    (hhi : p.1 - (s.den : ℤ) < intExtStripLeft t s) :
    p = extStripLineLeft t s c := by
  obtain ⟨m, rfl⟩ := eq_add_zsmul_primSlopeVec_of_slopeForm_eq
    (hc.trans (slopeForm_extStripLineLeft t s c).symm)
  obtain ⟨hL1, hL2⟩ := extStripLineLeft_fst_bounds t s c
  simp only [Prod.fst_add, primSlopeVec_zsmul_fst] at hlo hhi
  have hb : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
  have hm0 : m = 0 := by nlinarith
  simp [hm0]

/-- Uniqueness of `extStripLineRight t s c` from the right extended-strip boundary. -/
theorem eq_extStripLineRight_of_bounds {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) {c : ℤ} {p : ℤ × ℤ}
    (hc : slopeForm s p = c) (hhi : p.1 ≤ intExtStripRight t s)
    (hlo : intExtStripRight t s < p.1 + (s.den : ℤ)) :
    p = extStripLineRight t s c := by
  obtain ⟨m, rfl⟩ := eq_add_zsmul_primSlopeVec_of_slopeForm_eq
    (hc.trans (slopeForm_extStripLineRight t s c).symm)
  obtain ⟨hR1, hR2⟩ := extStripLineRight_fst_bounds hs c
  simp only [Prod.fst_add, primSlopeVec_zsmul_fst] at hhi hlo
  have hb : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
  have hm0 : m = 0 := by nlinarith
  simp [hm0]

/-- Explicit arithmetic-progression parameterization of `extStripLinePts t s c`. -/
theorem mem_extStripLinePts_iff_exists_index {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) {c : ℤ}
    {p : ℤ × ℤ} :
    p ∈ extStripLinePts t s c ↔
      ∃ i < extStripLineCount t s c, p = extStripLineLeft t s c + (i : ℤ) • primSlopeVec s := by
  rw [mem_extStripLinePts]
  obtain ⟨hL1, hL2⟩ := extStripLineLeft_fst_bounds t s c
  obtain ⟨hR1, hR2⟩ := extStripLineRight_fst_bounds hs c
  have hN := two_le_extStripLineCount hs c
  have hb : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
  constructor
  · rintro ⟨hc, hp1, hp2⟩
    obtain ⟨m, rfl⟩ := eq_add_zsmul_primSlopeVec_of_slopeForm_eq
      (hc.trans (slopeForm_extStripLineLeft t s c).symm)
    simp only [Prod.fst_add, primSlopeVec_zsmul_fst] at hp1 hp2
    rw [extStripLineRight_def] at hR2
    simp only [Prod.fst_add, primSlopeVec_zsmul_fst] at hR2
    have hm_nonneg : 0 ≤ m := by nlinarith
    have hm_lt : m < (extStripLineCount t s c : ℤ) := by
      have h1 : ((extStripLineCount t s c - 1 : ℕ) : ℤ) + 1 = (extStripLineCount t s c : ℤ) := by
        omega
      nlinarith
    exact ⟨m.toNat, by omega, by rw [Int.toNat_of_nonneg hm_nonneg]⟩
  · rintro ⟨i, hi, rfl⟩
    rw [extStripLineRight_def] at hR1
    simp only [Prod.fst_add, primSlopeVec_zsmul_fst] at hR1 ⊢
    refine ⟨by rw [slopeForm_add, slopeForm_zsmul]; simp, by nlinarith, ?_⟩
    have hi' : (i : ℤ) ≤ ((extStripLineCount t s c - 1 : ℕ) : ℤ) := by omega
    nlinarith

/-- Centered subsegment invariant: `[L, R]` is the `j`-th symmetrically peeled subsegment of
`extStripLinePts t s c`. -/
def IsExtStripSubseg (t : ℕ) (s : ℚ) (c : ℤ) (L R : ℤ × ℤ) : Prop :=
  ∃ j < extStripLineSteps t s c,
    L = extStripLineLeft t s c + (j : ℤ) • primSlopeVec s ∧
      R = extStripLineRight t s c - (j : ℤ) • primSlopeVec s

theorem isExtStripSubseg_def (t : ℕ) (s : ℚ) (c : ℤ) (L R : ℤ × ℤ) :
    IsExtStripSubseg t s c L R =
      ∃ j < extStripLineSteps t s c,
        L = extStripLineLeft t s c + (j : ℤ) • primSlopeVec s ∧
          R = extStripLineRight t s c - (j : ℤ) • primSlopeVec s := by rfl

/-- Initial segment `[intChainLeftVertex t s, intChainRightVertex t s]` at `m = 0` is sub-step
`(t / 2) / s.den` of its supporting extended-strip line. -/
theorem isExtStripSubseg_init {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    IsExtStripSubseg t s (slopeForm s (intChainLeftVertex t s))
      (intChainLeftVertex t s) (intChainRightVertex t s) := by
  let c₀ : ℤ := slopeForm s (intChainLeftVertex t s)
  let j₀ : ℕ := (t / 2) / s.den
  have hdiv : j₀ * s.den + (t / 2) % s.den = t / 2 := by
    simpa [j₀, Nat.mul_comm] using Nat.div_add_mod (t / 2) s.den
  have hrem : (t / 2) % s.den < s.den := Nat.mod_lt (t / 2) s.pos
  let pL : ℤ × ℤ := intChainLeftVertex t s - (j₀ : ℤ) • primSlopeVec s
  have hpL : pL = extStripLineLeft t s c₀ := by
    refine eq_extStripLineLeft_of_bounds
      (by rw [slopeForm_sub, slopeForm_zsmul]; simp [c₀]) ?_ ?_ <;>
      (simp only [pL, Prod.fst_sub, primSlopeVec_zsmul_fst, intExtStripLeft_def,
        intStripLeft_def]; omega)
  let pR : ℤ × ℤ := intChainRightVertex t s + (j₀ : ℤ) • primSlopeVec s
  have hpR : pR = extStripLineRight t s c₀ := by
    refine eq_extStripLineRight_of_bounds hs
      (by rw [slopeForm_add, slopeForm_zsmul]; simp [c₀]) ?_ ?_ <;>
      (simp only [pR, Prod.fst_add, primSlopeVec_zsmul_fst, intExtStripRight_def,
        intStripRight_def]; omega)
  have hj₀_lt : j₀ < extStripLineSteps t s c₀ := by
    have hEq : pR.1 - pL.1 = ((extStripLineCount t s c₀ - 1 : ℕ) : ℤ) * (s.den : ℤ) := by
      rw [hpL, hpR, extStripLineRight_def]; simp
    have hLR : pR.1 - pL.1 = ((2 * j₀ + t / s.den : ℕ) : ℤ) * (s.den : ℤ) := by
      simp only [pL, pR, Prod.fst_add, Prod.fst_sub, primSlopeVec_zsmul_fst, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      linarith [intStripRight_sub_intStripLeft t s, slopeVector_fst t s,
        intStripLeft_def t s, intStripRight_def t s]
    have hden0 : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
    have hcnt : extStripLineCount t s c₀ - 1 = 2 * j₀ + t / s.den := by
      exact_mod_cast mul_right_cancel₀ hden0 (hEq.symm.trans hLR)
    have hq : 1 ≤ t / s.den := Nat.div_pos (mem_slopeSet.mp hs) s.pos
    rw [extStripLineSteps_def]; omega
  exact ⟨j₀, hj₀_lt, by rw [← hpL]; simp [pL], by rw [← hpR]; simp [pR]⟩

/-- Final jump subsegment (`j = extStripLineSteps - 1`) characterizes both left and right
jump-position intervals and `1` or `2` remaining lattice points. -/
theorem extStripLine_jump_bounds {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (c : ℤ) :
    let j := extStripLineSteps t s c - 1
    let L := extStripLineLeft t s c + (j : ℤ) • primSlopeVec s
    let R := extStripLineRight t s c - (j : ℤ) • primSlopeVec s
    (R.1 - L.1 = 0 ∨ R.1 - L.1 = (s.den : ℤ)) ∧
      intStripLeft t s + ((t / 2 : ℕ) : ℤ) - ((s.den : ℤ) - 1) ≤ L.1 ∧
      L.1 ≤ intStripLeft t s + ((t / 2 : ℕ) : ℤ) ∧
      intStripRight t s - ((t / 2 : ℕ) : ℤ) ≤ R.1 ∧
      R.1 ≤ intStripRight t s - ((t / 2 : ℕ) : ℤ) + ((s.den : ℤ) - 1) := by
  dsimp only
  obtain ⟨hL1, hL2⟩ := extStripLineLeft_fst_bounds t s c
  have hq : 1 ≤ t / s.den := Nat.div_pos (mem_slopeSet.mp hs) s.pos
  have hr : t % s.den < s.den := Nat.mod_lt t s.pos
  have ht2 : t % 2 < 2 := Nat.mod_lt t (by omega)
  have hdiv : ((t / s.den : ℕ) : ℤ) * (s.den : ℤ) + ((t % s.den : ℕ) : ℤ) = (t : ℤ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_add_mod t s.den)
  have hdiv2 : 2 * ((t / 2 : ℕ) : ℤ) + ((t % 2 : ℕ) : ℤ) = (t : ℤ) := by
    exact_mod_cast Nat.div_add_mod t 2
  have hRL := intStripRight_sub_intStripLeft t s
  rw [slopeVector_fst] at hRL
  rw [extStripLineRight_def, extStripLineSteps_def, extStripLineCount_def]
  split_ifs with hcmp
  · rw [show (2 * (t / s.den) + 1 + 1) / 2 - 1 = t / s.den by omega,
      show 2 * (t / s.den) + 1 - 1 = 2 * (t / s.den) by omega]
    simp only [Prod.fst_add, Prod.fst_sub, primSlopeVec_zsmul_fst, Nat.cast_mul, Nat.cast_ofNat,
      mul_assoc]
    rw [intExtStripLeft_def] at hL1 hL2 hcmp
    exact ⟨Or.inl (by ring), by omega, by omega, by omega, by omega⟩
  · rw [show (2 * (t / s.den) + 1) / 2 - 1 = t / s.den - 1 by omega,
      show ((t / s.den - 1 : ℕ) : ℤ) = ((t / s.den : ℕ) : ℤ) - 1 by omega,
      show ((2 * (t / s.den) - 1 : ℕ) : ℤ) = 2 * ((t / s.den : ℕ) : ℤ) - 1 by omega]
    simp only [Prod.fst_add, Prod.fst_sub, primSlopeVec_zsmul_fst]
    rw [intExtStripLeft_def] at hL1 hL2 hcmp
    rw [show (((t / s.den : ℕ) : ℤ) - 1) * (s.den : ℤ) =
        ((t / s.den : ℕ) : ℤ) * (s.den : ℤ) - (s.den : ℤ) by ring,
      show (2 * ((t / s.den : ℕ) : ℤ) - 1) * (s.den : ℤ) =
        2 * (((t / s.den : ℕ) : ℤ) * (s.den : ℤ)) - (s.den : ℤ) by ring]
    exact ⟨Or.inr (by ring), by omega, by omega, by omega, by omega⟩

/-- Shifting `c` by `s.den` shifts `extStripLineLeft` up by `1` and preserves counts. -/
theorem extStripLineLeft_add_den (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLineLeft t s (c + (s.den : ℤ)) =
      ((extStripLineLeft t s c).1, (extStripLineLeft t s c).2 + 1) := by
  refine (eq_extStripLineLeft_of_bounds (c := c + (s.den : ℤ))
    (p := ((extStripLineLeft t s c).1, (extStripLineLeft t s c).2 + 1)) ?_
    (extStripLineLeft_fst_bounds t s c).1 ?_).symm
  · have h0 := slopeForm_extStripLineLeft t s c
    simp only [slopeForm_apply] at h0 ⊢; linarith
  · dsimp only; linarith [(extStripLineLeft_fst_bounds t s c).2]

@[simp] theorem extStripLineCount_add_den (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLineCount t s (c + (s.den : ℤ)) = extStripLineCount t s c := by
  rw [extStripLineCount_def, extStripLineCount_def, extStripLineLeft_add_den]

@[simp] theorem extStripLineSteps_add_den (t : ℕ) (s : ℚ) (c : ℤ) :
    extStripLineSteps t s (c + (s.den : ℤ)) = extStripLineSteps t s c := by
  rw [extStripLineSteps_def, extStripLineCount_add_den, ← extStripLineSteps_def]

/-- Across any `s.den` consecutive grid lines, the total number of peeling steps is
`2 * (t / 2) + 1`. -/
theorem sum_range_extStripLineSteps (t : ℕ) (s : ℚ) (c₀ : ℤ) :
    ∑ i ∈ Finset.range s.den, extStripLineSteps t s (c₀ + (i : ℤ)) = 2 * (t / 2) + 1 := by
  let b : ℕ := s.den
  have hb : 0 < b := s.pos
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  let A : ℤ := Int.gcdA s.num (b : ℤ)
  have hgcd : (Int.gcd s.num (b : ℤ) : ℤ) = 1 := by
    exact_mod_cast (by simpa [b, Int.gcd] using s.reduced.gcd_eq_one : Int.gcd s.num (b : ℤ) = 1)
  have hbez := Int.gcd_eq_gcd_ab s.num (b : ℤ)
  rw [hgcd] at hbez
  have hcopA : IsCoprime A (b : ℤ) :=
    ⟨s.num, Int.gcdB s.num (b : ℤ), by linear_combination -hbez⟩
  let φ : ℕ → ℕ := fun i ↦ ((-(c₀ + (i : ℤ)) * A - intExtStripLeft t s) % (b : ℤ)).toNat
  have hφ_sub : (Finset.range b).image φ ⊆ Finset.range b := by
    intro d hd; rw [Finset.mem_image] at hd; obtain ⟨i, _, rfl⟩ := hd
    rw [Finset.mem_range]; dsimp only [φ]
    have hlt := Int.emod_lt_of_pos (-(c₀ + (i : ℤ)) * A - intExtStripLeft t s) hbZ
    have hnn := Int.emod_nonneg (-(c₀ + (i : ℤ)) * A - intExtStripLeft t s) hbZ.ne'
    omega
  have hφ_inj : InjOn φ (Finset.range b) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have hnn₁ := Int.emod_nonneg (-(c₀ + (i₁ : ℤ)) * A - intExtStripLeft t s) hbZ.ne'
    have hnn₂ := Int.emod_nonneg (-(c₀ + (i₂ : ℤ)) * A - intExtStripLeft t s) hbZ.ne'
    have hmod : (-(c₀ + (i₁ : ℤ)) * A - intExtStripLeft t s) % (b : ℤ) =
        (-(c₀ + (i₂ : ℤ)) * A - intExtStripLeft t s) % (b : ℤ) := by
      have hcast : (φ i₁ : ℤ) = (φ i₂ : ℤ) := congrArg Nat.cast heq
      dsimp only [φ] at hcast
      rwa [Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂] at hcast
    have hdvd_mul : (b : ℤ) ∣ A * ((i₁ : ℤ) - (i₂ : ℤ)) := by
      convert Int.ModEq.dvd hmod using 1; ring
    obtain ⟨k, hk⟩ := hcopA.symm.dvd_of_dvd_mul_left hdvd_mul
    have hk1 : -1 < k := by nlinarith
    have hk2 : k < 1 := by nlinarith
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk; omega
  have himg_eq : (Finset.range b).image φ = Finset.range b :=
    Finset.eq_of_subset_of_card_le hφ_sub
      (by rw [Finset.card_image_of_injOn hφ_inj, Finset.card_range])
  let stepFn : ℕ → ℕ := fun d ↦
    t / b + if (d : ℤ) ≤ ((t % b : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ) then 1 else 0
  have hstep_eq (i : ℕ) : extStripLineSteps t s (c₀ + (i : ℤ)) = stepFn (φ i) := by
    have hnn := Int.emod_nonneg (-(c₀ + (i : ℤ)) * A - intExtStripLeft t s) hbZ.ne'
    have hφZ : (φ i : ℤ) = (-(c₀ + (i : ℤ)) * A - intExtStripLeft t s) % (b : ℤ) :=
      Int.toNat_of_nonneg hnn
    rw [extStripLineSteps_def, extStripLineCount_def, extStripLineLeft_def]
    dsimp only [b, A, stepFn]; rw [add_sub_cancel_left, ← hφZ]; split_ifs <;> omega
  have hbij : ∑ i ∈ Finset.range b, extStripLineSteps t s (c₀ + (i : ℤ)) =
      ∑ d ∈ Finset.range b, stepFn d := by
    conv_rhs => rw [← himg_eq, Finset.sum_image hφ_inj]
    exact Finset.sum_congr rfl fun i _ ↦ hstep_eq i
  rw [hbij]
  have hr : t % b < b := Nat.mod_lt t hb
  have ht2 : t % 2 < 2 := Nat.mod_lt t (by omega)
  have hdiv : b * (t / b) + t % b = t := Nat.div_add_mod t b
  have hdiv2 : 2 * (t / 2) + t % 2 = t := Nat.div_add_mod t 2
  have hsum_step : ∑ d ∈ Finset.range b, stepFn d =
      b * (t / b) +
        ((Finset.range b).filter
          (fun (d : ℕ) ↦ (d : ℤ) ≤ ((t % b : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ))).card := by
    simp only [stepFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id]
  have hfilt : (Finset.range b).filter
      (fun (d : ℕ) ↦ (d : ℤ) ≤ ((t % b : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ)) =
      Finset.range (t % b + 1 - t % 2) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsum_step, hfilt, Finset.card_range]; omega

end Papers.arxiv_2402_15787
