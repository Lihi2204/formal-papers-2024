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

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2402_15787.Defs

import Mathlib.Analysis.Convex.Continuous

/-!
# The Grid Parabola `P_t`, Strips, and the Reference Parabola `Π_t`

Polygonal construction, supporting lines, vertical strips and extended strips, convexity,
continuity, horizontal reflection symmetry, and unit-grid alignment of the grid parabola `P_t`
and its reference parabola `Π_t`.

## Main declarations

* `Papers.arxiv_2402_15787.slopeSet`, `Papers.arxiv_2402_15787.slopeIocFinset`,
  `Papers.arxiv_2402_15787.slopeVector`, `Papers.arxiv_2402_15787.vectorSet`,
  `Papers.arxiv_2402_15787.vectorSlice`, `Papers.arxiv_2402_15787.horizPeriod`:
  slopes `S_t`, edge vectors `V_t`, slices `V_t^{(i)}`, and horizontal period `H_t`.
* `Papers.arxiv_2402_15787.chainRightVertex`, `Papers.arxiv_2402_15787.chainLeftVertex`,
  `Papers.arxiv_2402_15787.chainSupportLine`, `Papers.arxiv_2402_15787.gridParabola`,
  `Papers.arxiv_2402_15787.gridShift`, `Papers.arxiv_2402_15787.centeredGrid`,
  `Papers.arxiv_2402_15787.gridParabolaInt`, `Papers.arxiv_2402_15787.centeredPeelCurve`:
  centered and integer-aligned grid parabolas `P_t`, supporting lines, convexity, continuity,
  and reflection symmetry.
* `Papers.arxiv_2402_15787.stripLeft`, `Papers.arxiv_2402_15787.stripRight`,
  `Papers.arxiv_2402_15787.stripWidth`, `Papers.arxiv_2402_15787.extStripLeft`,
  `Papers.arxiv_2402_15787.extStripRight`, `Papers.arxiv_2402_15787.refParabola`,
  `Papers.arxiv_2402_15787.refParabolaInt`: strips, extended strips, strip covering of `ℝ`,
  and reference parabola `Π_t`.

## Source correspondence

* `arXiv:2402.15787v1`, Section 2 and Section 4 (strip and
  extended-strip definitions).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set

/-- Set `S_t` of rational slopes whose reduced positive denominator is at most `t`. -/
def slopeSet (t : ℕ) : Set ℚ := { s : ℚ | s.den ≤ t }

theorem slopeSet_def (t : ℕ) : slopeSet t = { s : ℚ | s.den ≤ t } := by rfl
@[simp] theorem mem_slopeSet {t : ℕ} {s : ℚ} : s ∈ slopeSet t ↔ s.den ≤ t := by rfl

theorem intCast_mem_slopeSet {t : ℕ} (ht : 1 ≤ t) (k : ℤ) : (k : ℚ) ∈ slopeSet t := by
  simpa [mem_slopeSet] using ht

theorem natCast_mem_slopeSet {t : ℕ} (ht : 1 ≤ t) (n : ℕ) : (n : ℚ) ∈ slopeSet t := by
  simpa [mem_slopeSet] using ht

theorem zero_mem_slopeSet {t : ℕ} (ht : 1 ≤ t) : (0 : ℚ) ∈ slopeSet t := by
  simpa using intCast_mem_slopeSet ht 0

theorem neg_mem_slopeSet_iff {t : ℕ} {s : ℚ} : -s ∈ slopeSet t ↔ s ∈ slopeSet t := by
  simp [mem_slopeSet]

/-- Finite set of reduced rational slopes `r ∈ S_t` lying in `(s₁, s₂]`. -/
def slopeIocFinset (t : ℕ) (s₁ s₂ : ℚ) : Finset ℚ :=
  (Finset.Icc 1 t).biUnion fun b : ℕ ↦
    ((Finset.Ioc ⌊s₁ * (b : ℚ)⌋ ⌊s₂ * (b : ℚ)⌋).filter fun a : ℤ ↦ Int.gcd a b = 1).image
      fun a : ℤ ↦ (a : ℚ) / (b : ℚ)

theorem slopeIocFinset_def (t : ℕ) (s₁ s₂ : ℚ) :
    slopeIocFinset t s₁ s₂ =
      (Finset.Icc 1 t).biUnion fun b : ℕ ↦
        ((Finset.Ioc ⌊s₁ * (b : ℚ)⌋ ⌊s₂ * (b : ℚ)⌋).filter fun a : ℤ ↦ Int.gcd a b = 1).image
          fun a : ℤ ↦ (a : ℚ) / (b : ℚ) := by rfl

@[simp] theorem mem_slopeIocFinset {t : ℕ} {s₁ s₂ r : ℚ} :
    r ∈ slopeIocFinset t s₁ s₂ ↔ r ∈ slopeSet t ∧ s₁ < r ∧ r ≤ s₂ := by
  rw [slopeIocFinset_def]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Ioc, mem_slopeSet]
  constructor
  · rintro ⟨b, ⟨hb1, hbt⟩, a, ⟨⟨ha1, ha2⟩, hgcd⟩, rfl⟩
    let q : ℚ := (a : ℚ) / (b : ℚ)
    have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb1
    have hcop : Nat.Coprime a.natAbs b := by simpa [Int.gcd] using hgcd
    have hqeq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den
    have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff (by exact_mod_cast q.pos.ne') hb0.ne').mp hqeq
    have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmulQ
    have hmulN : q.num.natAbs * b = a.natAbs * q.den := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulZ
    have hden : q.den = b := Nat.dvd_antisymm
      (q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩)
      (hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩)
    exact ⟨hden.le.trans hbt, (lt_div_iff₀ hb0).mpr (Int.floor_lt.mp ha1),
      (div_le_iff₀ hb0).mpr (Int.le_floor.mp ha2)⟩
  · rintro ⟨hden, hs1, hs2⟩
    have hb0 : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
    refine ⟨r.den, ⟨Nat.succ_le_of_lt r.pos, hden⟩, r.num, ⟨⟨?_, ?_⟩, ?_⟩, r.num_div_den⟩
    · exact Int.floor_lt.mpr ((lt_div_iff₀ hb0).mp (by rwa [r.num_div_den]))
    · exact Int.le_floor.mpr ((div_le_iff₀ hb0).mp (by rwa [r.num_div_den]))
    · simpa [Int.gcd] using r.reduced

theorem slopeIocFinset_eq_empty_of_le {t : ℕ} {s₁ s₂ : ℚ} (hs : s₂ ≤ s₁) :
    slopeIocFinset t s₁ s₂ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_slopeIocFinset] at hr
  linarith

/-- Disjoint interval additivity of `slopeIocFinset` for `s₁ ≤ s₂ ≤ s₃`. -/
theorem slopeIocFinset_union {t : ℕ} {s₁ s₂ s₃ : ℚ} (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃) :
    Disjoint (slopeIocFinset t s₁ s₂) (slopeIocFinset t s₂ s₃) ∧
      slopeIocFinset t s₁ s₂ ∪ slopeIocFinset t s₂ s₃ = slopeIocFinset t s₁ s₃ := by
  refine ⟨Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_, ?_⟩
  · rw [mem_slopeIocFinset] at hr1 hr2
    linarith
  · ext r
    simp only [Finset.mem_union, mem_slopeIocFinset]
    exact ⟨fun h ↦ h.elim (fun ⟨hr, h1, h2⟩ ↦ ⟨hr, h1, h2.trans h₂₃⟩)
      (fun ⟨hr, h2, h3⟩ ↦ ⟨hr, h₁₂.trans_lt h2, h3⟩),
      fun ⟨hr, h1, h3⟩ ↦ (le_or_gt r s₂).imp (fun h2 ↦ ⟨hr, h1, h2⟩) (fun h2 ↦ ⟨hr, h2, h3⟩)⟩

/-- Longest integer vector `(q * b, q * a)` with `q = ⌊t / b⌋` for reduced slope `s = a / b`. -/
def slopeVector (t : ℕ) (s : ℚ) : ℤ × ℤ :=
  (((t / s.den : ℕ) : ℤ) * (s.den : ℤ), ((t / s.den : ℕ) : ℤ) * s.num)

theorem slopeVector_def (t : ℕ) (s : ℚ) :
    slopeVector t s =
      (((t / s.den : ℕ) : ℤ) * (s.den : ℤ), ((t / s.den : ℕ) : ℤ) * s.num) := by rfl

@[simp] theorem slopeVector_fst (t : ℕ) (s : ℚ) :
    (slopeVector t s).1 = ((t / s.den : ℕ) : ℤ) * (s.den : ℤ) := by rfl

@[simp] theorem slopeVector_snd (t : ℕ) (s : ℚ) :
    (slopeVector t s).2 = ((t / s.den : ℕ) : ℤ) * s.num := by rfl

@[simp] theorem slopeVector_zero (t : ℕ) : slopeVector t 0 = ((t : ℤ), 0) := by ext <;> simp

theorem slopeVector_neg (t : ℕ) (s : ℚ) :
    slopeVector t (-s) = ((slopeVector t s).1, -(slopeVector t s).2) := by ext <;> simp

theorem slopeVector_fst_nonneg (t : ℕ) (s : ℚ) : 0 ≤ (slopeVector t s).1 := by
  rw [slopeVector_fst]; positivity

theorem slopeVector_fst_pos {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    0 < (slopeVector t s).1 := by
  rw [slopeVector_fst]
  exact mul_pos (by exact_mod_cast Nat.div_pos (mem_slopeSet.mp hs) s.pos) (by exact_mod_cast s.pos)

theorem slopeVector_snd_cast (t : ℕ) (s : ℚ) :
    ((slopeVector t s).2 : ℝ) = (s : ℝ) * ((slopeVector t s).1 : ℝ) := by
  have hden : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have hs : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := by exact_mod_cast s.num_div_den.symm
  rw [slopeVector_snd, slopeVector_fst, hs]
  push_cast
  field_simp

/-- Set `V_t` of edge vectors forming the polygonal grid parabola `P_t`. -/
def vectorSet (t : ℕ) : Set (ℤ × ℤ) := slopeVector t '' slopeSet t

theorem vectorSet_def (t : ℕ) : vectorSet t = slopeVector t '' slopeSet t := by rfl
@[simp] theorem mem_vectorSet {t : ℕ} {v : ℤ × ℤ} :
    v ∈ vectorSet t ↔ ∃ s ∈ slopeSet t, slopeVector t s = v := by rfl

/-- Slice `V_t^{(i)}` of edge vectors in `V_t` whose slope lies in `(i, i + 1]`. -/
def vectorSlice (t : ℕ) (i : ℤ) : Set (ℤ × ℤ) :=
  slopeVector t '' (slopeIocFinset t (i : ℚ) ((i : ℚ) + 1) : Set ℚ)

theorem vectorSlice_def (t : ℕ) (i : ℤ) :
    vectorSlice t i = slopeVector t '' (slopeIocFinset t (i : ℚ) ((i : ℚ) + 1) : Set ℚ) := by rfl

@[simp] theorem mem_vectorSlice {t : ℕ} {i : ℤ} {v : ℤ × ℤ} :
    v ∈ vectorSlice t i ↔
      ∃ s ∈ slopeIocFinset t (i : ℚ) ((i : ℚ) + 1), slopeVector t s = v := by rfl

/-- Horizontal period `H_t = ∑_{x=1}^t φ(x) ⌊t / x⌋ x` of the grid parabola `P_t`. -/
def horizPeriod (t : ℕ) : ℕ := ∑ x ∈ Finset.Icc 1 t, Nat.totient x * (t / x) * x

theorem horizPeriod_def (t : ℕ) :
    horizPeriod t = ∑ x ∈ Finset.Icc 1 t, Nat.totient x * (t / x) * x := by rfl

@[simp] theorem horizPeriod_zero : horizPeriod 0 = 0 := by simp [horizPeriod_def]

theorem horizPeriod_pos {t : ℕ} (ht : 1 ≤ t) : 0 < horizPeriod t := by
  rw [horizPeriod_def]
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, ?_⟩
  simp; omega

/-- Right endpoint of the segment of slope `s` on the centered grid parabola `P_t`. -/
noncomputable def chainRightVertex (t : ℕ) (s : ℚ) : ℝ × ℝ :=
  if 0 ≤ s then
    ((t : ℝ) / 2 + ∑ r ∈ slopeIocFinset t 0 s, ((slopeVector t r).1 : ℝ),
     ∑ r ∈ slopeIocFinset t 0 s, ((slopeVector t r).2 : ℝ))
  else
    ((t : ℝ) / 2 - ∑ r ∈ slopeIocFinset t s 0, ((slopeVector t r).1 : ℝ),
     -∑ r ∈ slopeIocFinset t s 0, ((slopeVector t r).2 : ℝ))

theorem chainRightVertex_def (t : ℕ) (s : ℚ) :
    chainRightVertex t s =
      if 0 ≤ s then
        ((t : ℝ) / 2 + ∑ r ∈ slopeIocFinset t 0 s, ((slopeVector t r).1 : ℝ),
         ∑ r ∈ slopeIocFinset t 0 s, ((slopeVector t r).2 : ℝ))
      else
        ((t : ℝ) / 2 - ∑ r ∈ slopeIocFinset t s 0, ((slopeVector t r).1 : ℝ),
         -∑ r ∈ slopeIocFinset t s 0, ((slopeVector t r).2 : ℝ)) := by rfl

@[simp] theorem chainRightVertex_zero (t : ℕ) : chainRightVertex t 0 = ((t : ℝ) / 2, 0) := by
  simp [chainRightVertex_def, slopeIocFinset_eq_empty_of_le]

/-- Left endpoint of the segment of slope `s` on the centered grid parabola `P_t`. -/
noncomputable def chainLeftVertex (t : ℕ) (s : ℚ) : ℝ × ℝ :=
  ((chainRightVertex t s).1 - ((slopeVector t s).1 : ℝ),
   (chainRightVertex t s).2 - ((slopeVector t s).2 : ℝ))

theorem chainLeftVertex_def (t : ℕ) (s : ℚ) :
    chainLeftVertex t s =
      ((chainRightVertex t s).1 - ((slopeVector t s).1 : ℝ),
       (chainRightVertex t s).2 - ((slopeVector t s).2 : ℝ)) := by rfl

@[simp] theorem chainLeftVertex_fst (t : ℕ) (s : ℚ) :
    (chainLeftVertex t s).1 = (chainRightVertex t s).1 - ((slopeVector t s).1 : ℝ) := by rfl

@[simp] theorem chainLeftVertex_snd (t : ℕ) (s : ℚ) :
    (chainLeftVertex t s).2 = (chainRightVertex t s).2 - ((slopeVector t s).2 : ℝ) := by rfl

@[simp] theorem chainLeftVertex_zero (t : ℕ) : chainLeftVertex t 0 = (-(t : ℝ) / 2, 0) := by
  ext
  · simp; ring
  · simp

/-- Additive step identity between `chainRightVertex t s₁` and `chainRightVertex t s₂`. -/
theorem chainRightVertex_add_slopeIocFinset (t : ℕ) {s₁ s₂ : ℚ} (hs : s₁ ≤ s₂) :
    chainRightVertex t s₂ =
      ((chainRightVertex t s₁).1 + ∑ r ∈ slopeIocFinset t s₁ s₂, ((slopeVector t r).1 : ℝ),
       (chainRightVertex t s₁).2 + ∑ r ∈ slopeIocFinset t s₁ s₂, ((slopeVector t r).2 : ℝ)) := by
  by_cases h1 : 0 ≤ s₁
  · have h2 : 0 ≤ s₂ := h1.trans hs
    obtain ⟨hdisj, hunion⟩ := slopeIocFinset_union (t := t) h1 hs
    rw [chainRightVertex_def, chainRightVertex_def]
    simp only [h1, h2, ↓reduceIte]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    ext <;> [ (dsimp; ring) ; rfl ]
  · push Not at h1
    by_cases h2 : 0 ≤ s₂
    · obtain ⟨hdisj, hunion⟩ := slopeIocFinset_union (t := t) h1.le h2
      rw [chainRightVertex_def, chainRightVertex_def]
      simp only [not_le.mpr h1, h2, ↓reduceIte]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      ext <;> [ (dsimp; ring) ; (dsimp; ring) ]
    · push Not at h2
      obtain ⟨hdisj, hunion⟩ := slopeIocFinset_union (t := t) hs h2.le
      rw [chainRightVertex_def, chainRightVertex_def]
      simp only [not_le.mpr h1, not_le.mpr h2, ↓reduceIte]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      ext <;> [ (dsimp; ring) ; (dsimp; ring) ]

private theorem chainRightVertex_neg_of_pos {t : ℕ} (ht : 1 ≤ t) {s : ℚ}
    (hs : s ∈ slopeSet t) (hpos : 0 < s) :
    chainRightVertex t (-s) = (-(chainLeftVertex t s).1, (chainLeftVertex t s).2) := by
  have hneg : ¬ (0 ≤ -s) := by linarith
  have h0mem : (0 : ℚ) ∈ slopeIocFinset t (-s) 0 :=
    mem_slopeIocFinset.mpr ⟨zero_mem_slopeSet ht, by linarith, le_rfl⟩
  have hsmem : s ∈ slopeIocFinset t 0 s := mem_slopeIocFinset.mpr ⟨hs, hpos, le_rfl⟩
  have himg : (slopeIocFinset t (-s) 0).erase 0 =
      ((slopeIocFinset t 0 s).erase s).map ⟨Neg.neg, neg_injective⟩ := by
    ext r
    simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk,
      mem_slopeIocFinset]
    constructor
    · rintro ⟨hr0, hrS, hlt, hle⟩
      have hrlt : r < 0 := lt_of_le_of_ne hle hr0
      refine ⟨-r, ⟨fun h ↦ by linarith, neg_mem_slopeSet_iff.mpr hrS, by linarith, by linarith⟩,
        neg_neg r⟩
    · rintro ⟨u, ⟨hus, huS, hu0, hus'⟩, rfl⟩
      have hult : u < s := lt_of_le_of_ne hus' hus
      exact ⟨by linarith, neg_mem_slopeSet_iff.mpr huS, by linarith, by linarith⟩
  have hsum1 : ∑ r ∈ slopeIocFinset t (-s) 0, ((slopeVector t r).1 : ℝ) =
      (t : ℝ) + ∑ u ∈ slopeIocFinset t 0 s, ((slopeVector t u).1 : ℝ) -
        ((slopeVector t s).1 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h0mem, himg, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, slopeVector_zero, slopeVector_neg, Int.cast_natCast]
    linarith [Finset.add_sum_erase (slopeIocFinset t 0 s)
      (fun u ↦ ((slopeVector t u).1 : ℝ)) hsmem]
  have hsum2 : ∑ r ∈ slopeIocFinset t (-s) 0, ((slopeVector t r).2 : ℝ) =
      -(∑ u ∈ slopeIocFinset t 0 s, ((slopeVector t u).2 : ℝ) -
        ((slopeVector t s).2 : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ h0mem, himg, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, slopeVector_zero, slopeVector_neg, Int.cast_zero,
      Int.cast_neg, zero_add, Finset.sum_neg_distrib]
    linarith [Finset.add_sum_erase (slopeIocFinset t 0 s)
      (fun u ↦ ((slopeVector t u).2 : ℝ)) hsmem]
  rw [chainRightVertex_def, chainLeftVertex_def, chainRightVertex_def]
  simp only [hneg, hpos.le, ↓reduceIte, hsum1, hsum2]
  ext <;> [ (dsimp; ring) ; (dsimp; ring) ]

/-- Horizontal reflection swaps `chainRightVertex t (-s)` and `chainLeftVertex t s`. -/
theorem chainRightVertex_neg {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    chainRightVertex t (-s) = (-(chainLeftVertex t s).1, (chainLeftVertex t s).2) := by
  rcases lt_trichotomy 0 s with hpos | rfl | hneg
  · exact chainRightVertex_neg_of_pos ht hs hpos
  · ext
    · simp [chainRightVertex_zero, chainLeftVertex_zero]; ring
    · simp [chainRightVertex_zero, chainLeftVertex_zero]
  · have h := chainRightVertex_neg_of_pos ht (neg_mem_slopeSet_iff.mpr hs) (neg_pos.mpr hneg)
    rw [neg_neg] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [chainLeftVertex_fst, chainLeftVertex_snd, slopeVector_neg, Int.cast_neg] at h1 h2 ⊢
    ext <;> [ (dsimp; linarith) ; (dsimp; linarith) ]

/-- Horizontal reflection swaps `chainLeftVertex t (-s)` and `chainRightVertex t s`. -/
theorem chainLeftVertex_neg {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    chainLeftVertex t (-s) = (-(chainRightVertex t s).1, (chainRightVertex t s).2) := by
  have h := chainRightVertex_neg ht (neg_mem_slopeSet_iff.mpr hs)
  rw [neg_neg] at h
  ext <;> [linarith [congrArg Prod.fst h]; linarith [congrArg Prod.snd h]]

/-- Supporting affine line of the segment of slope `s` on the centered grid parabola `P_t`. -/
noncomputable def chainSupportLine (t : ℕ) (s : ℚ) (x : ℝ) : ℝ :=
  (chainLeftVertex t s).2 + (s : ℝ) * (x - (chainLeftVertex t s).1)

theorem chainSupportLine_def (t : ℕ) (s : ℚ) :
    chainSupportLine t s =
      fun x : ℝ ↦ (chainLeftVertex t s).2 + (s : ℝ) * (x - (chainLeftVertex t s).1) := by rfl

theorem chainSupportLine_apply (t : ℕ) (s : ℚ) (x : ℝ) :
    chainSupportLine t s x =
      (chainLeftVertex t s).2 + (s : ℝ) * (x - (chainLeftVertex t s).1) := by rfl

/-- Right-vertex formula for the supporting affine line `chainSupportLine t s`. -/
theorem chainSupportLine_eq_right (t : ℕ) (s : ℚ) (x : ℝ) :
    chainSupportLine t s x =
      (chainRightVertex t s).2 + (s : ℝ) * (x - (chainRightVertex t s).1) := by
  rw [chainSupportLine_apply, chainLeftVertex_fst, chainLeftVertex_snd, slopeVector_snd_cast]
  ring

theorem chainSupportLine_neg {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) (x : ℝ) :
    chainSupportLine t (-s) (-x) = chainSupportLine t s x := by
  rw [chainSupportLine_apply, chainLeftVertex_neg ht hs, chainSupportLine_eq_right]
  push_cast
  ring

/-- Centered polygonal grid parabola `P_t : ℝ → ℝ` (defined as `0` at `t = 0`). -/
noncomputable def gridParabola (t : ℕ) (x : ℝ) : ℝ :=
  if t = 0 then 0 else sSup ((fun s : ℚ ↦ chainSupportLine t s x) '' slopeSet t)

theorem gridParabola_def (t : ℕ) :
    gridParabola t = fun x : ℝ ↦
      if t = 0 then 0 else sSup ((fun s : ℚ ↦ chainSupportLine t s x) '' slopeSet t) := by rfl

@[simp] theorem gridParabola_zero_left (x : ℝ) : gridParabola 0 x = 0 := by
  simp [gridParabola_def]

theorem gridParabola_of_pos {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    gridParabola t x = sSup ((fun s : ℚ ↦ chainSupportLine t s x) '' slopeSet t) := by
  rw [gridParabola_def]; simp [Nat.ne_of_gt ht]

/-- Horizontal half-grid shift (`0` for even `t`, `1 / 2` for odd `t`) aligning `P_t` with `ℤ²`. -/
noncomputable def gridShift (t : ℕ) : ℝ := if Even t then 0 else (1 / 2 : ℝ)

theorem gridShift_def (t : ℕ) : gridShift t = if Even t then 0 else (1 / 2 : ℝ) := by rfl

theorem gridShift_of_even {t : ℕ} (ht : Even t) : gridShift t = 0 := by
  simp [gridShift_def, ht]

theorem gridShift_of_odd {t : ℕ} (ht : Odd t) : gridShift t = 1 / 2 := by
  simp [gridShift_def, Nat.not_even_iff_odd.mpr ht]

/-- Decomposition `(t : ℝ) / 2 = ⌊t / 2⌋ + gridShift t` valid for all `t : ℕ`. -/
theorem natDiv_two_add_gridShift (t : ℕ) :
    ((t / 2 : ℕ) : ℝ) + gridShift t = (t : ℝ) / 2 := by
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [gridShift_of_even (even_two_mul k)]; simp
  · rw [gridShift_of_odd ⟨k, rfl⟩, show (2 * k + 1) / 2 = k by omega]; push_cast; ring

/-- Centered unit square grid `𝒢_t = (ℤ + gridShift t) × ℤ` containing the vertices of `P_t`. -/
noncomputable def centeredGrid (t : ℕ) : Set (ℝ × ℝ) :=
  (fun p : ℤ × ℤ ↦ ((p.1 : ℝ) + gridShift t, (p.2 : ℝ))) '' univ

theorem centeredGrid_def (t : ℕ) :
    centeredGrid t = (fun p : ℤ × ℤ ↦ ((p.1 : ℝ) + gridShift t, (p.2 : ℝ))) '' univ := by rfl

@[simp] theorem mem_centeredGrid {t : ℕ} {q : ℝ × ℝ} :
    q ∈ centeredGrid t ↔ ∃ p : ℤ × ℤ, ((p.1 : ℝ) + gridShift t, (p.2 : ℝ)) = q := by
  simp [centeredGrid_def]

/-- Integer-aligned grid parabola `x ↦ P_t(x + gridShift t)` whose vertices lie in `ℤ × ℤ`. -/
noncomputable def gridParabolaInt (t : ℕ) (x : ℝ) : ℝ := gridParabola t (x + gridShift t)

theorem gridParabolaInt_def (t : ℕ) :
    gridParabolaInt t = fun x : ℝ ↦ gridParabola t (x + gridShift t) := by rfl

theorem gridParabolaInt_apply (t : ℕ) (x : ℝ) :
    gridParabolaInt t x = gridParabola t (x + gridShift t) := by rfl

theorem gridParabolaInt_of_even {t : ℕ} (ht : Even t) (x : ℝ) :
    gridParabolaInt t x = gridParabola t x := by
  simp [gridParabolaInt_apply, gridShift_of_even ht]

/-- Peeled lower-envelope curve with respect to the centered unit grid `centeredGrid t`. -/
noncomputable def centeredPeelCurve (t m : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  peelCurve m (fun u ↦ g (u + gridShift t)) (x - gridShift t)

theorem centeredPeelCurve_def (t m : ℕ) (g : ℝ → ℝ) :
    centeredPeelCurve t m g =
      fun x : ℝ ↦ peelCurve m (fun u ↦ g (u + gridShift t)) (x - gridShift t) := by rfl

theorem centeredPeelCurve_apply (t m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    centeredPeelCurve t m g x =
      peelCurve m (fun u ↦ g (u + gridShift t)) (x - gridShift t) := by rfl

theorem centeredPeelCurve_of_even {t : ℕ} (ht : Even t) (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    centeredPeelCurve t m g x = peelCurve m g x := by
  simp [centeredPeelCurve_apply, gridShift_of_even ht]

/-- Every right vertex `chainRightVertex t s` has integer coordinates modulo `gridShift t`. -/
theorem exists_int_chainRightVertex (t : ℕ) (s : ℚ) :
    ∃ p : ℤ × ℤ, chainRightVertex t s = ((p.1 : ℝ) + gridShift t, (p.2 : ℝ)) := by
  let k : ℤ := ((t / 2 : ℕ) : ℤ)
  have hk : (k : ℝ) = ((t / 2 : ℕ) : ℝ) := Int.cast_natCast (t / 2)
  rw [chainRightVertex_def, ← natDiv_two_add_gridShift t]
  split_ifs with hs
  · refine ⟨(k + ∑ r ∈ slopeIocFinset t 0 s, (slopeVector t r).1,
      ∑ r ∈ slopeIocFinset t 0 s, (slopeVector t r).2), ?_⟩
    ext <;> [
      (dsimp; simp only [Int.cast_add, Int.cast_sum, hk]; ring);
      (dsimp; simp only [Int.cast_sum])]
  · refine ⟨(k - ∑ r ∈ slopeIocFinset t s 0, (slopeVector t r).1,
      -∑ r ∈ slopeIocFinset t s 0, (slopeVector t r).2), ?_⟩
    ext <;> [
      (dsimp; simp only [Int.cast_sub, Int.cast_sum, hk]; ring);
      (dsimp; simp only [Int.cast_neg, Int.cast_sum])]

/-- Every left vertex `chainLeftVertex t s` has integer coordinates modulo `gridShift t`. -/
theorem exists_int_chainLeftVertex (t : ℕ) (s : ℚ) :
    ∃ p : ℤ × ℤ, chainLeftVertex t s = ((p.1 : ℝ) + gridShift t, (p.2 : ℝ)) := by
  obtain ⟨p, hp⟩ := exists_int_chainRightVertex t s
  refine ⟨(p.1 - (slopeVector t s).1, p.2 - (slopeVector t s).2), ?_⟩
  rw [chainLeftVertex_def, hp]
  ext
  · simp; ring
  · simp

theorem chainRightVertex_mem_centeredGrid (t : ℕ) (s : ℚ) :
    chainRightVertex t s ∈ centeredGrid t := by
  obtain ⟨p, hp⟩ := exists_int_chainRightVertex t s
  exact mem_centeredGrid.mpr ⟨p, hp.symm⟩

theorem chainLeftVertex_mem_centeredGrid (t : ℕ) (s : ℚ) :
    chainLeftVertex t s ∈ centeredGrid t := by
  obtain ⟨p, hp⟩ := exists_int_chainLeftVertex t s
  exact mem_centeredGrid.mpr ⟨p, hp.symm⟩

/-- Shifted by `+ gridShift t`, `chainRightVertex t s` also lies in `ℤ × ℤ`. -/
theorem exists_intCastPoint_chainRightVertex_add_gridShift (t : ℕ) (s : ℚ) :
    ∃ p : ℤ × ℤ,
      intCastPoint p = ((chainRightVertex t s).1 + gridShift t, (chainRightVertex t s).2) := by
  obtain ⟨p, hp⟩ := exists_int_chainRightVertex t s
  by_cases hev : Even t
  · exact ⟨p, by rw [hp, gridShift_of_even hev]; ext <;> simp⟩
  · refine ⟨(p.1 + 1, p.2), ?_⟩
    rw [hp, gridShift_of_odd (Nat.not_even_iff_odd.mp hev)]
    ext
    · simp; ring
    · simp

/-- Shifted by `+ gridShift t`, `chainLeftVertex t s` also lies in `ℤ × ℤ`. -/
theorem exists_intCastPoint_chainLeftVertex_add_gridShift (t : ℕ) (s : ℚ) :
    ∃ p : ℤ × ℤ,
      intCastPoint p = ((chainLeftVertex t s).1 + gridShift t, (chainLeftVertex t s).2) := by
  obtain ⟨p, hp⟩ := exists_int_chainLeftVertex t s
  by_cases hev : Even t
  · exact ⟨p, by rw [hp, gridShift_of_even hev]; ext <;> simp⟩
  · refine ⟨(p.1 + 1, p.2), ?_⟩
    rw [hp, gridShift_of_odd (Nat.not_even_iff_odd.mp hev)]
    ext
    · simp; ring
    · simp

/-- Left x-coordinate `L_s` of the strip of slope `s` on `P_t`. -/
noncomputable def stripLeft (t : ℕ) (s : ℚ) : ℝ := (chainLeftVertex t s).1

theorem stripLeft_def (t : ℕ) (s : ℚ) : stripLeft t s = (chainLeftVertex t s).1 := by rfl

/-- Right x-coordinate `R_s` of the strip of slope `s` on `P_t`. -/
noncomputable def stripRight (t : ℕ) (s : ℚ) : ℝ := (chainRightVertex t s).1

theorem stripRight_def (t : ℕ) (s : ℚ) : stripRight t s = (chainRightVertex t s).1 := by rfl

/-- Width `ℓ = R_s - L_s` of the strip of slope `s` on `P_t`. -/
noncomputable def stripWidth (t : ℕ) (s : ℚ) : ℝ := stripRight t s - stripLeft t s

theorem stripWidth_def (t : ℕ) (s : ℚ) : stripWidth t s = stripRight t s - stripLeft t s := by rfl

/-- Left x-coordinate `L̄_s = L_s - ⌊t / 2⌋` of the extended strip of slope `s`. -/
noncomputable def extStripLeft (t : ℕ) (s : ℚ) : ℝ := stripLeft t s - ((t / 2 : ℕ) : ℝ)

theorem extStripLeft_def (t : ℕ) :
    extStripLeft t = fun s : ℚ ↦ stripLeft t s - ((t / 2 : ℕ) : ℝ) := by rfl

theorem extStripLeft_apply (t : ℕ) (s : ℚ) :
    extStripLeft t s = stripLeft t s - ((t / 2 : ℕ) : ℝ) := by rfl

/-- Right x-coordinate `R̄_s = R_s + ⌊t / 2⌋` of the extended strip of slope `s`. -/
noncomputable def extStripRight (t : ℕ) (s : ℚ) : ℝ := stripRight t s + ((t / 2 : ℕ) : ℝ)

theorem extStripRight_def (t : ℕ) :
    extStripRight t = fun s : ℚ ↦ stripRight t s + ((t / 2 : ℕ) : ℝ) := by rfl

theorem extStripRight_apply (t : ℕ) (s : ℚ) :
    extStripRight t s = stripRight t s + ((t / 2 : ℕ) : ℝ) := by rfl

theorem stripWidth_eq_slopeVector_fst (t : ℕ) (s : ℚ) :
    stripWidth t s = ((slopeVector t s).1 : ℝ) := by
  rw [stripWidth_def, stripRight_def, stripLeft_def, chainLeftVertex_fst]; ring

theorem stripLeft_le_stripRight (t : ℕ) (s : ℚ) : stripLeft t s ≤ stripRight t s := by
  rw [← sub_nonneg, ← stripWidth_def, stripWidth_eq_slopeVector_fst]
  exact_mod_cast slopeVector_fst_nonneg t s

theorem stripLeft_lt_stripRight {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    stripLeft t s < stripRight t s := by
  rw [← sub_pos, ← stripWidth_def, stripWidth_eq_slopeVector_fst]
  exact_mod_cast slopeVector_fst_pos hs

/-- Every rational `s` (`1 ≤ t`) has an immediate successor `s' ∈ S_t` matching vertices. -/
theorem exists_succ_slope {t : ℕ} (ht : 1 ≤ t) (s : ℚ) :
    ∃ s' ∈ slopeSet t, s < s' ∧ slopeIocFinset t s s' = {s'} ∧
      chainLeftVertex t s' = chainRightVertex t s := by
  let M : ℚ := (⌊s⌋ : ℚ) + 1
  have hsM : s < M := Int.lt_floor_add_one s
  have hMS : M ∈ slopeSet t := by
    simpa [M, Int.cast_add, Int.cast_one] using intCast_mem_slopeSet ht (⌊s⌋ + 1)
  have hMmem : M ∈ slopeIocFinset t s M := mem_slopeIocFinset.mpr ⟨hMS, hsM, le_rfl⟩
  set s' : ℚ := (slopeIocFinset t s M).min' ⟨M, hMmem⟩
  have hs'mem := mem_slopeIocFinset.mp (Finset.min'_mem _ ⟨M, hMmem⟩)
  have hsing : slopeIocFinset t s s' = {s'} := by
    ext r
    rw [mem_slopeIocFinset, Finset.mem_singleton]
    refine ⟨fun hr ↦ le_antisymm hr.2.2 (Finset.min'_le _ r
      (mem_slopeIocFinset.mpr ⟨hr.1, hr.2.1, hr.2.2.trans hs'mem.2.2⟩)), ?_⟩
    rintro rfl
    exact ⟨hs'mem.1, hs'mem.2.1, le_rfl⟩
  refine ⟨s', hs'mem.1, hs'mem.2.1, hsing, ?_⟩
  have hstep := chainRightVertex_add_slopeIocFinset t hs'mem.2.1.le
  rw [hsing, Finset.sum_singleton, Finset.sum_singleton] at hstep
  rw [chainLeftVertex_def, hstep]
  ext <;> simp

private theorem chainSupportLine_sub_eq_right (t : ℕ) {s₁ s₂ : ℚ} (hs : s₁ ≤ s₂) (x : ℝ) :
    chainSupportLine t s₂ x - chainSupportLine t s₁ x =
      ((s₂ : ℝ) - (s₁ : ℝ)) * (x - stripRight t s₁) -
        ∑ r ∈ slopeIocFinset t s₁ s₂, ((s₂ : ℝ) - (r : ℝ)) * ((slopeVector t r).1 : ℝ) := by
  have hstep := chainRightVertex_add_slopeIocFinset t hs
  have h1 := congrArg Prod.fst hstep
  have h2 := congrArg Prod.snd hstep
  dsimp only at h1 h2
  rw [chainSupportLine_eq_right, chainSupportLine_eq_right, stripRight_def, h1, h2]
  simp only [slopeVector_snd_cast]
  have hcomb : ∑ r ∈ slopeIocFinset t s₁ s₂, (r : ℝ) * ((slopeVector t r).1 : ℝ) -
      (s₂ : ℝ) * ∑ r ∈ slopeIocFinset t s₁ s₂, ((slopeVector t r).1 : ℝ) =
      -∑ r ∈ slopeIocFinset t s₁ s₂, ((s₂ : ℝ) - (r : ℝ)) * ((slopeVector t r).1 : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  linarith

private theorem chainSupportLine_le_of_le_stripRight (t : ℕ) {s₁ s₂ : ℚ} (hs : s₁ ≤ s₂)
    {x : ℝ} (hx : x ≤ stripRight t s₁) :
    chainSupportLine t s₂ x ≤ chainSupportLine t s₁ x := by
  have hdiff := chainSupportLine_sub_eq_right t hs x
  have hmul : ((s₂ : ℝ) - (s₁ : ℝ)) * (x - stripRight t s₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hs)) (sub_nonpos.mpr hx)
  have hsum : 0 ≤ ∑ r ∈ slopeIocFinset t s₁ s₂,
      ((s₂ : ℝ) - (r : ℝ)) * ((slopeVector t r).1 : ℝ) :=
    Finset.sum_nonneg fun r hr ↦ mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast (mem_slopeIocFinset.mp hr).2.2))
      (by exact_mod_cast slopeVector_fst_nonneg t r)
  linarith

private theorem chainSupportLine_le_of_stripLeft_le (t : ℕ) {s₁ s₂ : ℚ} (hs : s₁ ≤ s₂)
    (hs₂ : s₂ ∈ slopeSet t) {x : ℝ} (hx : stripLeft t s₂ ≤ x) :
    chainSupportLine t s₁ x ≤ chainSupportLine t s₂ x := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  have hs2mem : s₂ ∈ slopeIocFinset t s₁ s₂ := mem_slopeIocFinset.mpr ⟨hs₂, hlt, le_rfl⟩
  have hstep := congrArg Prod.fst (chainRightVertex_add_slopeIocFinset t hs)
  dsimp only at hstep
  have hL₂ : stripLeft t s₂ = stripRight t s₁ +
      ∑ r ∈ (slopeIocFinset t s₁ s₂).erase s₂, ((slopeVector t r).1 : ℝ) := by
    rw [stripLeft_def, stripRight_def, chainLeftVertex_fst, hstep]
    linarith [Finset.add_sum_erase (slopeIocFinset t s₁ s₂)
      (fun r ↦ ((slopeVector t r).1 : ℝ)) hs2mem]
  have hdiff := chainSupportLine_sub_eq_right t hs x
  have herase2 := Finset.add_sum_erase (slopeIocFinset t s₁ s₂)
    (fun r ↦ ((s₂ : ℝ) - (r : ℝ)) * ((slopeVector t r).1 : ℝ)) hs2mem
  simp only [sub_self, zero_mul, zero_add] at herase2
  have hrewrite : chainSupportLine t s₂ x - chainSupportLine t s₁ x =
      ((s₂ : ℝ) - (s₁ : ℝ)) * (x - stripLeft t s₂) +
        ∑ r ∈ (slopeIocFinset t s₁ s₂).erase s₂,
          ((r : ℝ) - (s₁ : ℝ)) * ((slopeVector t r).1 : ℝ) := by
    rw [hdiff, ← herase2, hL₂]
    have hcomb : ((s₂ : ℝ) - (s₁ : ℝ)) *
        ∑ r ∈ (slopeIocFinset t s₁ s₂).erase s₂, ((slopeVector t r).1 : ℝ) -
        ∑ r ∈ (slopeIocFinset t s₁ s₂).erase s₂,
          ((s₂ : ℝ) - (r : ℝ)) * ((slopeVector t r).1 : ℝ) =
        ∑ r ∈ (slopeIocFinset t s₁ s₂).erase s₂,
          ((r : ℝ) - (s₁ : ℝ)) * ((slopeVector t r).1 : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  have hmul : 0 ≤ ((s₂ : ℝ) - (s₁ : ℝ)) * (x - stripLeft t s₂) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hs)) (sub_nonneg.mpr hx)
  have hsum : 0 ≤ ∑ r ∈ (slopeIocFinset t s₁ s₂).erase s₂,
      ((r : ℝ) - (s₁ : ℝ)) * ((slopeVector t r).1 : ℝ) :=
    Finset.sum_nonneg fun r hr ↦ mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast (mem_slopeIocFinset.mp (Finset.mem_erase.mp hr).2).2.1.le))
      (by exact_mod_cast slopeVector_fst_nonneg t r)
  linarith

private theorem nat_le_stripRight_nat {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    (n : ℝ) ≤ stripRight t (n : ℚ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, stripRight_def, chainRightVertex_zero]
    positivity
  | succ n ih =>
    have hle : (n : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ n
    have hstep := congrArg Prod.fst (chainRightVertex_add_slopeIocFinset t hle)
    dsimp only at hstep
    have hmem : ((n + 1 : ℕ) : ℚ) ∈ slopeIocFinset t (n : ℚ) ((n + 1 : ℕ) : ℚ) :=
      mem_slopeIocFinset.mpr ⟨natCast_mem_slopeSet ht (n + 1),
        by exact_mod_cast Nat.lt_succ_self n, le_rfl⟩
    have hge : ((slopeVector t ((n + 1 : ℕ) : ℚ)).1 : ℝ) ≤
        ∑ r ∈ slopeIocFinset t (n : ℚ) ((n + 1 : ℕ) : ℚ), ((slopeVector t r).1 : ℝ) :=
      Finset.single_le_sum (f := fun r ↦ ((slopeVector t r).1 : ℝ))
        (fun r _ ↦ by exact_mod_cast slopeVector_fst_nonneg t r) hmem
    have hv : (1 : ℝ) ≤ ((slopeVector t ((n + 1 : ℕ) : ℚ)).1 : ℝ) := by
      have hden : (((n + 1 : ℕ) : ℚ)).den = 1 := Rat.den_natCast (n + 1)
      simp only [slopeVector_fst, hden, Nat.div_one, Nat.cast_one, mul_one]
      exact_mod_cast ht
    rw [stripRight_def, hstep, ← stripRight_def, Nat.cast_succ]
    linarith

/-- For `1 ≤ t`, the strips `[stripLeft t s, stripRight t s]` for `s ∈ S_t` cover all of `ℝ`. -/
theorem exists_mem_strip {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    ∃ s ∈ slopeSet t, stripLeft t s ≤ x ∧ x ≤ stripRight t s := by
  let N : ℕ := ⌈|x|⌉₊
  have hxN : x ≤ stripRight t (N : ℚ) :=
    (le_abs_self x).trans ((Nat.le_ceil |x|).trans (nat_le_stripRight_nat ht N))
  have hNS : (N : ℚ) ∈ slopeSet t := natCast_mem_slopeSet ht N
  have hNx : stripLeft t (-(N : ℚ)) ≤ x := by
    rw [stripLeft_def, chainLeftVertex_neg ht hNS, ← stripRight_def]
    linarith [neg_abs_le x, (Nat.le_ceil |x|).trans (nat_le_stripRight_nat ht N)]
  let A : Finset ℚ := insert (-(N : ℚ)) (slopeIocFinset t (-(N : ℚ)) (N : ℚ))
  let F : Finset ℚ := A.filter fun r ↦ stripLeft t r ≤ x
  have hNmemF : -(N : ℚ) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hNx⟩
  let s : ℚ := F.max' ⟨-(N : ℚ), hNmemF⟩
  have hsF : s ∈ F := Finset.max'_mem F ⟨-(N : ℚ), hNmemF⟩
  obtain ⟨hsA, hsL⟩ := Finset.mem_filter.mp hsF
  have hsS : s ∈ slopeSet t := by
    rcases Finset.mem_insert.mp hsA with hs_eq | hsIoc
    · rw [hs_eq]; exact neg_mem_slopeSet_iff.mpr hNS
    · exact (mem_slopeIocFinset.mp hsIoc).1
  refine ⟨s, hsS, hsL, ?_⟩
  by_contra! hxR
  have hsleN : s ≤ (N : ℚ) := by
    rcases Finset.mem_insert.mp hsA with hs_eq | hsIoc
    · rw [hs_eq]; linarith [show (0 : ℚ) ≤ (N : ℚ) by positivity]
    · exact (mem_slopeIocFinset.mp hsIoc).2.2
  have hsltN : s < (N : ℚ) := lt_of_le_of_ne hsleN fun h ↦ by rw [h] at hxR; linarith
  obtain ⟨s', hs'S, hss', _, hmatch⟩ := exists_succ_slope ht s
  have hs'leN : s' ≤ (N : ℚ) := by
    by_contra! hNs'
    have hstepN := congrArg Prod.fst (chainRightVertex_add_slopeIocFinset t hNs'.le)
    dsimp only at hstepN
    have hs'N : ((slopeVector t s').1 : ℝ) ≤
        ∑ r ∈ slopeIocFinset t (N : ℚ) s', ((slopeVector t r).1 : ℝ) :=
      Finset.single_le_sum (f := fun r ↦ ((slopeVector t r).1 : ℝ))
        (fun r _ ↦ by exact_mod_cast slopeVector_fst_nonneg t r)
        (mem_slopeIocFinset.mpr ⟨hs'S, hNs', le_rfl⟩)
    have hLs' : (chainLeftVertex t s').1 = (chainRightVertex t s).1 := congrArg Prod.fst hmatch
    rw [chainLeftVertex_fst, ← stripRight_def, ← stripRight_def] at hLs'
    rw [← stripRight_def, ← stripRight_def] at hstepN
    linarith
  have hNs : -(N : ℚ) ≤ s := Finset.le_max' F (-(N : ℚ)) hNmemF
  have hs'A : s' ∈ A := Finset.mem_insert_of_mem
    (mem_slopeIocFinset.mpr ⟨hs'S, hNs.trans_lt hss', hs'leN⟩)
  have hs'L : stripLeft t s' ≤ x := by
    rw [stripLeft_def, hmatch, ← stripRight_def]; exact hxR.le
  linarith [Finset.le_max' F s' (Finset.mem_filter.mpr ⟨hs'A, hs'L⟩)]

/-- On `[stripLeft t s, stripRight t s]` (`1 ≤ t`, `s ∈ S_t`), `gridParabola t` equals
`chainSupportLine t s`. -/
theorem gridParabola_eq_on_strip {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) {x : ℝ}
    (hxL : stripLeft t s ≤ x) (hxR : x ≤ stripRight t s) :
    gridParabola t x = chainSupportLine t s x := by
  rw [gridParabola_of_pos ht]
  have hbound : ∀ r ∈ slopeSet t, chainSupportLine t r x ≤ chainSupportLine t s x := fun r _ ↦
    (le_total s r).elim (fun hsr ↦ chainSupportLine_le_of_le_stripRight t hsr hxR)
      (fun hrs ↦ chainSupportLine_le_of_stripLeft_le t hrs hs hxL)
  have hbdd : BddAbove ((fun r : ℚ ↦ chainSupportLine t r x) '' slopeSet t) :=
    ⟨chainSupportLine t s x, by rintro _ ⟨r, hr, rfl⟩; exact hbound r hr⟩
  refine le_antisymm (csSup_le ⟨_, ⟨s, hs, rfl⟩⟩ ?_) (le_csSup hbdd ⟨s, hs, rfl⟩)
  rintro _ ⟨r, hr, rfl⟩
  exact hbound r hr

/-- For `1 ≤ t`, the family of supporting lines at any `x : ℝ` is bounded above. -/
theorem bddAbove_image_chainSupportLine {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    BddAbove ((fun s : ℚ ↦ chainSupportLine t s x) '' slopeSet t) := by
  obtain ⟨s, hs, hxL, hxR⟩ := exists_mem_strip ht x
  refine ⟨chainSupportLine t s x, ?_⟩
  rintro _ ⟨r, _, rfl⟩
  exact (le_total s r).elim (fun hsr ↦ chainSupportLine_le_of_le_stripRight t hsr hxR)
    (fun hrs ↦ chainSupportLine_le_of_stripLeft_le t hrs hs hxL)

/-- Every supporting line `chainSupportLine t s` (`s ∈ S_t`, `1 ≤ t`) lies on or below `P_t`. -/
theorem chainSupportLine_le_gridParabola {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t)
    (x : ℝ) : chainSupportLine t s x ≤ gridParabola t x := by
  rw [gridParabola_of_pos ht]
  exact le_csSup (bddAbove_image_chainSupportLine ht x) ⟨s, hs, rfl⟩

theorem gridParabola_stripLeft {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    gridParabola t (stripLeft t s) = (chainLeftVertex t s).2 := by
  rw [gridParabola_eq_on_strip ht hs le_rfl (stripLeft_le_stripRight t s),
    chainSupportLine_apply, stripLeft_def]
  ring

theorem gridParabola_stripRight {t : ℕ} (ht : 1 ≤ t) {s : ℚ} (hs : s ∈ slopeSet t) :
    gridParabola t (stripRight t s) = (chainRightVertex t s).2 := by
  rw [gridParabola_eq_on_strip ht hs (stripLeft_le_stripRight t s) le_rfl,
    chainSupportLine_eq_right, stripRight_def]
  ring

/-- The polygonal grid parabola `gridParabola t` is convex on all of `ℝ`. -/
theorem convexOn_gridParabola (t : ℕ) : ConvexOn ℝ univ (gridParabola t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa [gridParabola_def] using convexOn_const (0 : ℝ) convex_univ
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    obtain ⟨s, hs, hxL, hxR⟩ := exists_mem_strip ht (a • x + b • y)
    rw [gridParabola_eq_on_strip ht hs hxL hxR]
    have hlin : chainSupportLine t s (a • x + b • y) =
        a • chainSupportLine t s x + b • chainSupportLine t s y := by
      simp only [chainSupportLine_apply, smul_eq_mul]
      calc
        (chainLeftVertex t s).2 + (s : ℝ) * (a * x + b * y - (chainLeftVertex t s).1) =
            (a + b) * (chainLeftVertex t s).2 +
              (s : ℝ) * (a * x + b * y - (a + b) * (chainLeftVertex t s).1) := by
          rw [hab, one_mul, one_mul]
        _ = a * ((chainLeftVertex t s).2 + (s : ℝ) * (x - (chainLeftVertex t s).1)) +
              b * ((chainLeftVertex t s).2 + (s : ℝ) * (y - (chainLeftVertex t s).1)) := by ring
    rw [hlin]
    simp only [smul_eq_mul]
    gcongr <;> exact chainSupportLine_le_gridParabola ht hs _

/-- The polygonal grid parabola `gridParabola t` is continuous on `ℝ`. -/
theorem continuous_gridParabola (t : ℕ) : Continuous (gridParabola t) :=
  (convexOn_gridParabola t).locallyLipschitz.continuous

/-- Even symmetry of the centered grid parabola `P_t(-x) = P_t(x)`. -/
theorem gridParabola_neg (t : ℕ) (x : ℝ) : gridParabola t (-x) = gridParabola t x := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [gridParabola_of_pos ht, gridParabola_of_pos ht]
    congr 1
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨-s, neg_mem_slopeSet_iff.mpr hs,
        by simpa using (chainSupportLine_neg ht (neg_mem_slopeSet_iff.mpr hs) x).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨-s, neg_mem_slopeSet_iff.mpr hs, chainSupportLine_neg ht hs x⟩

/-- Reference parabola `Π_t(x) = x² / (2 H_t)` approximated by `P_t`. -/
noncomputable def refParabola (t : ℕ) (x : ℝ) : ℝ := x ^ 2 / (2 * (horizPeriod t : ℝ))

theorem refParabola_def (t : ℕ) :
    refParabola t = fun x : ℝ ↦ x ^ 2 / (2 * (horizPeriod t : ℝ)) := by rfl

@[simp] theorem refParabola_apply (t : ℕ) (x : ℝ) :
    refParabola t x = x ^ 2 / (2 * (horizPeriod t : ℝ)) := by rfl

/-- Integer-grid aligned reference parabola `x ↦ Π_t(x + gridShift t)`. -/
noncomputable def refParabolaInt (t : ℕ) (x : ℝ) : ℝ := refParabola t (x + gridShift t)

theorem refParabolaInt_def (t : ℕ) :
    refParabolaInt t = fun x : ℝ ↦ refParabola t (x + gridShift t) := by rfl

@[simp] theorem refParabolaInt_apply (t : ℕ) (x : ℝ) :
    refParabolaInt t x = refParabola t (x + gridShift t) := by rfl

theorem refParabolaInt_of_even {t : ℕ} (ht : Even t) (x : ℝ) :
    refParabolaInt t x = refParabola t x := by
  simp [refParabolaInt_apply, gridShift_of_even ht]

end Papers.arxiv_2402_15787
