module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 49th Annual
   United States of America Mathematical Olympiad", arXiv:2404.11639 (v1),
   https://arxiv.org/abs/2404.11639v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Cube, Placed Beams, Face Interiors, and Validity Predicate

Reusable definitions and geometric infrastructure for USAMO 2020 Problem 2 from Béla Bajnok's
report (`arXiv:2404.11639v1`), imported by `Papers.arxiv-2404.11639.Problem2`.

## Main declarations

* `Papers.arxiv_2404_11639.cubeSolid`, `Papers.arxiv_2404_11639.cubeFace`,
  `Papers.arxiv_2404_11639.unitFaceCell`, `Papers.arxiv_2404_11639.IsPlacedBeam`,
  `Papers.arxiv_2404_11639.beamAxis`, `Papers.arxiv_2404_11639.beamX`,
  `Papers.arxiv_2404_11639.beamY`, `Papers.arxiv_2404_11639.beamZ`: geometric model of the
  $n \times n \times n$ cube $[0, n]^3 \subset \mathbb{R}^3$ and placed $1 \times 1 \times n$ beams.
* `Papers.arxiv_2404_11639.ncard_isPlacedBeam`,
  `Papers.arxiv_2404_11639.ncard_isPlacedBeam_2020`: exact count of $3n^2$ positions for $n \ge 2$
  (and $3 \cdot 2020^2$ for $n = 2020$).
* `Papers.arxiv_2404_11639.hyperplaneInterior`, `Papers.arxiv_2404_11639.lateralFaceInteriors`,
  `Papers.arxiv_2404_11639.IsValidBeamConfig`: two-dimensional relative face interiors and
  valid beam configuration predicate.
* `Papers.arxiv_2404_11639.permPoint`, `Papers.arxiv_2404_11639.permConfig`: coordinate
  permutation symmetries of valid beam configurations.

## Source correspondence

* Definitions and setup: `USAMO2020toMathMag.tex`, lines 82–96
  (`arXiv:2404.11639v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_11639

/-! ### Cube, faces, unit face cells, and placed beams in $\mathbb{R}^3$ -/

/-- The solid axis-aligned $n \times n \times n$ cube $[0, n]^3 \subset \mathbb{R}^3$. -/
def cubeSolid (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) n}

theorem cubeSolid_def (n : ℕ) :
    cubeSolid n = {p | ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) n} := by rfl

@[simp, grind =]
theorem mem_cubeSolid_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ cubeSolid n ↔ ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) n := by rfl

/-- One of the six boundary faces of `cubeSolid n`, specified by the normal coordinate `i : Fin 3`
and `side : Bool` (`false` for $p_i = 0$, `true` for $p_i = n$). -/
def cubeFace (n : ℕ) (i : Fin 3) (side : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ cubeSolid n | p i = if side then (n : ℝ) else 0}

theorem cubeFace_def (n : ℕ) (i : Fin 3) (side : Bool) :
    cubeFace n i side = {p ∈ cubeSolid n | p i = if side then (n : ℝ) else 0} := by rfl

@[simp, grind =]
theorem mem_cubeFace_iff {n : ℕ} {i : Fin 3} {side : Bool} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ cubeFace n i side ↔ p ∈ cubeSolid n ∧ p i = if side then (n : ℝ) else 0 := by rfl

/-- The $(a, b)$ unit square cell on `cubeFace n i side`, spanning $[a - 1, a] \times [b - 1, b]$
in the two coordinates other than `i` (ordered by `i.succAbove 0` and `i.succAbove 1`). -/
def unitFaceCell (n : ℕ) (i : Fin 3) (side : Bool) (a b : ℕ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ cubeFace n i side |
    p (i.succAbove 0) ∈ Set.Icc ((a : ℝ) - 1) a ∧
    p (i.succAbove 1) ∈ Set.Icc ((b : ℝ) - 1) b}

theorem unitFaceCell_def (n : ℕ) (i : Fin 3) (side : Bool) (a b : ℕ) :
    unitFaceCell n i side a b =
      {p ∈ cubeFace n i side |
        p (i.succAbove 0) ∈ Set.Icc ((a : ℝ) - 1) a ∧
        p (i.succAbove 1) ∈ Set.Icc ((b : ℝ) - 1) b} := by rfl

@[simp, grind =]
theorem mem_unitFaceCell_iff {n : ℕ} {i : Fin 3} {side : Bool} {a b : ℕ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ unitFaceCell n i side a b ↔
      p ∈ cubeFace n i side ∧
      p (i.succAbove 0) ∈ Set.Icc ((a : ℝ) - 1) a ∧
      p (i.succAbove 1) ∈ Set.Icc ((b : ℝ) - 1) b := by rfl

/-- Predicate asserting that `F` is one of the $n^2$ unit grid cells on `cubeFace n i side`. -/
def IsUnitFaceCell (n : ℕ) (i : Fin 3) (side : Bool)
    (F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ F = unitFaceCell n i side a b

/-- Geometric predicate for a $1 \times 1 \times n$ rectangular-prism beam placed in `cubeSolid n`:
there exist an axis `i` and opposite unit grid cells `F₀` on `cubeFace n i false` and `F₁` on
`cubeFace n i true`, related by orthogonal translation of length $n$ along axis `i`, such that `B`
is the convex hull `convexHull ℝ (F₀ ∪ F₁)`. -/
def IsPlacedBeam (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (i : Fin 3) (F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))),
    IsUnitFaceCell n i false F₀ ∧
    IsUnitFaceCell n i true F₁ ∧
    F₁ = (fun p ↦ p + (n : ℝ) • EuclideanSpace.single i (1 : ℝ)) '' F₀ ∧
    B = convexHull ℝ (F₀ ∪ F₁)

theorem isPlacedBeam_def (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 3))) :
    IsPlacedBeam n B ↔
      ∃ (i : Fin 3) (F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))),
        IsUnitFaceCell n i false F₀ ∧
        IsUnitFaceCell n i true F₁ ∧
        F₁ = (fun p ↦ p + (n : ℝ) • EuclideanSpace.single i (1 : ℝ)) '' F₀ ∧
        B = convexHull ℝ (F₀ ∪ F₁) := by rfl

/-- Unified coordinate constructor for a beam along axis `i : Fin 3` at transverse grid indices
`(a, b)`. -/
def beamAxis (n : ℕ) (i : Fin 3) (a b : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p i ∈ Set.Icc (0 : ℝ) n ∧
    p (i.succAbove 0) ∈ Set.Icc ((a : ℝ) - 1) a ∧
    p (i.succAbove 1) ∈ Set.Icc ((b : ℝ) - 1) b}

@[simp, grind =]
theorem mem_beamAxis_iff {n : ℕ} {i : Fin 3} {a b : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ beamAxis n i a b ↔
      p i ∈ Set.Icc (0 : ℝ) n ∧
      p (i.succAbove 0) ∈ Set.Icc ((a : ℝ) - 1) a ∧
      p (i.succAbove 1) ∈ Set.Icc ((b : ℝ) - 1) b := by rfl

/-- Type-$x$ beam $B_x(a, b) = [0, n] \times [a - 1, a] \times [b - 1, b]$. -/
def beamX (n a b : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) n ∧ p 1 ∈ Set.Icc ((a : ℝ) - 1) a ∧ p 2 ∈ Set.Icc ((b : ℝ) - 1) b}

/-- Type-$y$ beam $B_y(a, b) = [a - 1, a] \times [0, n] \times [b - 1, b]$. -/
def beamY (n a b : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc ((a : ℝ) - 1) a ∧ p 1 ∈ Set.Icc (0 : ℝ) n ∧ p 2 ∈ Set.Icc ((b : ℝ) - 1) b}

/-- Type-$z$ beam $B_z(a, b) = [a - 1, a] \times [b - 1, b] \times [0, n]$. -/
def beamZ (n a b : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc ((a : ℝ) - 1) a ∧ p 1 ∈ Set.Icc ((b : ℝ) - 1) b ∧ p 2 ∈ Set.Icc (0 : ℝ) n}

@[simp, grind =]
theorem mem_beamX_iff {n a b : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ beamX n a b ↔
      p 0 ∈ Set.Icc (0 : ℝ) n ∧ p 1 ∈ Set.Icc ((a : ℝ) - 1) a ∧ p 2 ∈ Set.Icc ((b : ℝ) - 1) b := by
  rfl

@[simp, grind =]
theorem mem_beamY_iff {n a b : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ beamY n a b ↔
      p 0 ∈ Set.Icc ((a : ℝ) - 1) a ∧ p 1 ∈ Set.Icc (0 : ℝ) n ∧ p 2 ∈ Set.Icc ((b : ℝ) - 1) b := by
  rfl

@[simp, grind =]
theorem mem_beamZ_iff {n a b : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ beamZ n a b ↔
      p 0 ∈ Set.Icc ((a : ℝ) - 1) a ∧ p 1 ∈ Set.Icc ((b : ℝ) - 1) b ∧ p 2 ∈ Set.Icc (0 : ℝ) n := by
  rfl

@[simp, grind =]
theorem beamAxis_zero (n a b : ℕ) : beamAxis n 0 a b = beamX n a b := by rfl

@[simp, grind =]
theorem beamAxis_one (n a b : ℕ) : beamAxis n 1 a b = beamY n a b := by
  ext p; change (p 1 ∈ _ ∧ p 0 ∈ _ ∧ p 2 ∈ _) ↔ (p 0 ∈ _ ∧ p 1 ∈ _ ∧ p 2 ∈ _); tauto

@[simp, grind =]
theorem beamAxis_two (n a b : ℕ) : beamAxis n 2 a b = beamZ n a b := by
  ext p; change (p 2 ∈ _ ∧ p 0 ∈ _ ∧ p 1 ∈ _) ↔ (p 0 ∈ _ ∧ p 1 ∈ _ ∧ p 2 ∈ _); tauto

theorem beamAxis_subset_cubeSolid {n a b : ℕ} (i : Fin 3)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n) :
    beamAxis n i a b ⊆ cubeSolid n := by
  intro p ⟨hi, h0, h1⟩ j
  have ha₁' : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha₁
  have ha₂' : (a : ℝ) ≤ n := Nat.cast_le.mpr ha₂
  have hb₁' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb₁
  have hb₂' : (b : ℝ) ≤ n := Nat.cast_le.mpr hb₂
  have h0_sub : p (i.succAbove 0) ∈ Set.Icc (0 : ℝ) n := ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have h1_sub : p (i.succAbove 1) ∈ Set.Icc (0 : ℝ) n := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  by_cases hji : j = i
  · exact hji ▸ hi
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    fin_cases k
    · exact h0_sub
    · exact h1_sub

private lemma mem_unitFaceCell_of_bounds {n a b : ℕ} {i : Fin 3} {side : Bool}
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n)
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ unitFaceCell n i side a b ↔
      p i = (if side then (n : ℝ) else 0) ∧
      p (i.succAbove 0) ∈ Set.Icc ((a : ℝ) - 1) a ∧
      p (i.succAbove 1) ∈ Set.Icc ((b : ℝ) - 1) b := by
  refine ⟨fun ⟨⟨_, hpi⟩, h0, h1⟩ ↦ ⟨hpi, h0, h1⟩, fun ⟨hpi, h0, h1⟩ ↦ ?_⟩
  have hmem : p ∈ beamAxis n i a b := ⟨by cases side <;> simp [hpi], h0, h1⟩
  exact ⟨⟨beamAxis_subset_cubeSolid i ha₁ ha₂ hb₁ hb₂ hmem, hpi⟩, h0, h1⟩

private lemma translate_unitFaceCell {n a b : ℕ} (i : Fin 3)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n) :
    (fun p ↦ p + (n : ℝ) • EuclideanSpace.single i (1 : ℝ)) '' unitFaceCell n i false a b =
      unitFaceCell n i true a b := by
  ext q
  rw [mem_unitFaceCell_of_bounds ha₁ ha₂ hb₁ hb₂]
  have hs0 : i.succAbove 0 ≠ i := Fin.succAbove_ne i 0
  have hs1 : i.succAbove 1 ≠ i := Fin.succAbove_ne i 1
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_unitFaceCell_of_bounds ha₁ ha₂ hb₁ hb₂] at hp
    exact ⟨by simp [hp.1], by simpa [PiLp.single_apply, hs0] using hp.2.1,
      by simpa [PiLp.single_apply, hs1] using hp.2.2⟩
  · rintro ⟨hqi, h0, h1⟩
    refine ⟨q - (n : ℝ) • EuclideanSpace.single i (1 : ℝ), ?_, sub_add_cancel _ _⟩
    rw [mem_unitFaceCell_of_bounds ha₁ ha₂ hb₁ hb₂]
    exact ⟨by simp at hqi; simp [hqi], by simpa [PiLp.single_apply, hs0] using h0,
      by simpa [PiLp.single_apply, hs1] using h1⟩

private lemma convex_beamAxis (n : ℕ) (i : Fin 3) (a b : ℕ) :
    Convex ℝ (beamAxis n i a b) := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let S : Fin 3 → Set ℝ :=
    i.insertNth (Set.Icc (0 : ℝ) n) ![Set.Icc ((a : ℝ) - 1) a, Set.Icc ((b : ℝ) - 1) b]
  have hS : Convex ℝ (Set.pi Set.univ S) := convex_pi fun k _ ↦ by
    by_cases hki : k = i
    · subst hki; simpa [S] using convex_Icc (0 : ℝ) n
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
      fin_cases m <;> simpa [S] using convex_Icc _ _
  have heq : beamAxis n i a b = L ⁻¹' Set.pi Set.univ S := by
    ext p
    simp only [mem_beamAxis_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun ⟨hi, h0, h1⟩ k ↦ ?_, fun hk ↦ ⟨by simpa [L, S] using hk i,
      by simpa [L, S] using hk (i.succAbove 0), by simpa [L, S] using hk (i.succAbove 1)⟩⟩
    by_cases hki : k = i
    · subst hki; simpa [L, S] using hi
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
      fin_cases m
      · simpa [L, S] using h0
      · simpa [L, S] using h1
  exact heq ▸ hS.linear_preimage L

private lemma convexHull_unitFaceCells_eq_beamAxis {n a b : ℕ} (i : Fin 3)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n) :
    convexHull ℝ (unitFaceCell n i false a b ∪ unitFaceCell n i true a b) =
      beamAxis n i a b := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_beamAxis n i a b)
    rintro p (hp | hp) <;>
    · rw [mem_unitFaceCell_of_bounds ha₁ ha₂ hb₁ hb₂] at hp
      exact ⟨by simp [hp.1], hp.2.1, hp.2.2⟩
  · rintro p ⟨⟨hp0, hpn⟩, h0, h1⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let p₀ : EuclideanSpace ℝ (Fin 3) := p - p i • EuclideanSpace.single i (1 : ℝ)
    let p₁ : EuclideanSpace ℝ (Fin 3) := p₀ + (n : ℝ) • EuclideanSpace.single i (1 : ℝ)
    have hs0 : i.succAbove 0 ≠ i := Fin.succAbove_ne i 0
    have hs1 : i.succAbove 1 ≠ i := Fin.succAbove_ne i 1
    have hp₀ : p₀ ∈ unitFaceCell n i false a b := by
      rw [mem_unitFaceCell_of_bounds ha₁ ha₂ hb₁ hb₂]
      exact ⟨by simp [p₀], by simpa [p₀, PiLp.single_apply, hs0] using h0,
        by simpa [p₀, PiLp.single_apply, hs1] using h1⟩
    have hp₁ : p₁ ∈ unitFaceCell n i true a b := by
      rw [← translate_unitFaceCell i ha₁ ha₂ hb₁ hb₂]; exact ⟨p₀, hp₀, rfl⟩
    let t : ℝ := p i / n
    have ht0 : 0 ≤ t := div_nonneg hp0 hn_pos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hn_pos).mpr hpn)
    have hcomb : (1 - t) • p₀ + t • p₁ = p := by
      ext k
      by_cases hk : k = i
      · subst hk
        have htn : t * (n : ℝ) = p k := div_mul_cancel₀ (p k) hn_pos.ne'
        simp [p₀, p₁, htn]
      · have hsum : (1 - t) * p k + t * p k = p k := by ring
        simpa [p₀, p₁, PiLp.single_apply, hk] using hsum
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inl hp₀))
      (subset_convexHull ℝ _ (Or.inr hp₁)) ht1 ht0 (sub_add_cancel 1 t)

/-- Exact classification of placed beams via `beamAxis`. -/
theorem isPlacedBeam_iff_beamAxis (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 3))) :
    IsPlacedBeam n B ↔
      ∃ (i : Fin 3) (a b : ℕ), 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ B = beamAxis n i a b := by
  constructor
  · rintro ⟨i, F₀, F₁, ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩, _, rfl, rfl⟩
    exact ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, by
      rw [translate_unitFaceCell i ha₁ ha₂ hb₁ hb₂,
        convexHull_unitFaceCells_eq_beamAxis i ha₁ ha₂ hb₁ hb₂]⟩
  · rintro ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩
    exact ⟨i, unitFaceCell n i false a b, unitFaceCell n i true a b,
      ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩, ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩,
      (translate_unitFaceCell i ha₁ ha₂ hb₁ hb₂).symm,
      (convexHull_unitFaceCells_eq_beamAxis i ha₁ ha₂ hb₁ hb₂).symm⟩

/-- Coordinate classification of placed beams into $B_x(a, b)$, $B_y(a, b)$, $B_z(a, b)$ with
$1 \le a, b \le n$. -/
theorem isPlacedBeam_iff (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 3))) :
    IsPlacedBeam n B ↔
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧
        (B = beamX n a b ∨ B = beamY n a b ∨ B = beamZ n a b) := by
  rw [isPlacedBeam_iff_beamAxis]
  constructor
  · rintro ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩
    exact ⟨a, b, ha₁, ha₂, hb₁, hb₂, by fin_cases i <;> simp⟩
  · rintro ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl | rfl | rfl⟩
    · exact ⟨0, a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩
    · exact ⟨1, a, b, ha₁, ha₂, hb₁, hb₂, (beamAxis_one n a b).symm⟩
    · exact ⟨2, a, b, ha₁, ha₂, hb₁, hb₂, (beamAxis_two n a b).symm⟩

private def mkAxisPt (i : Fin 3) (c u₀ u₁ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (i.insertNth (α := fun _ : Fin 3 ↦ ℝ) c ![u₀, u₁])

@[simp]
private lemma mkAxisPt_same (i : Fin 3) (c u₀ u₁ : ℝ) : mkAxisPt i c u₀ u₁ i = c :=
  Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) i c ![u₀, u₁]

@[simp]
private lemma mkAxisPt_succAbove_zero (i : Fin 3) (c u₀ u₁ : ℝ) :
    mkAxisPt i c u₀ u₁ (i.succAbove 0) = u₀ :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) i c ![u₀, u₁] 0

@[simp]
private lemma mkAxisPt_succAbove_one (i : Fin 3) (c u₀ u₁ : ℝ) :
    mkAxisPt i c u₀ u₁ (i.succAbove 1) = u₁ :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) i c ![u₀, u₁] 1

private lemma axisPt_mem_beamAxis {n a b : ℕ} (i : Fin 3) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) n) :
    mkAxisPt i c ((a : ℝ) - 1 / 2) ((b : ℝ) - 1 / 2) ∈ beamAxis n i a b := by
  refine ⟨by simpa using hc, ?_, ?_⟩
  · rw [mkAxisPt_succAbove_zero]; constructor <;> linarith
  · rw [mkAxisPt_succAbove_one]; constructor <;> linarith

/-- For $n \ge 2$, the axis `i` and transverse coordinates `(a, b)` of a placed beam are uniquely
determined by the point set `beamAxis n i a b`. -/
theorem beamAxis_injective_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {i₁ i₂ : Fin 3} {a₁ b₁ a₂ b₂ : ℕ}
    (_ha₁ : 1 ≤ a₁) (_ha₁' : a₁ ≤ n) (_hb₁ : 1 ≤ b₁) (_hb₁' : b₁ ≤ n)
    (_ha₂ : 1 ≤ a₂) (_ha₂' : a₂ ≤ n) (_hb₂ : 1 ≤ b₂) (_hb₂' : b₂ ≤ n)
    (hB : beamAxis n i₁ a₁ b₁ = beamAxis n i₂ a₂ b₂) :
    i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let mkPt (c : ℝ) := mkAxisPt i₁ c ((a₁ : ℝ) - 1 / 2) ((b₁ : ℝ) - 1 / 2)
  have h0 : mkPt 0 ∈ beamAxis n i₂ a₂ b₂ := hB ▸ axisPt_mem_beamAxis i₁ ⟨le_refl 0, by linarith⟩
  have hn_pt : mkPt n ∈ beamAxis n i₂ a₂ b₂ :=
    hB ▸ axisPt_mem_beamAxis i₁ ⟨by linarith, le_refl _⟩
  have hi : i₁ = i₂ := by
    by_contra hne
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    fin_cases k <;> dsimp only at hk
    · have u0 : (mkPt 0) i₁ ∈ Set.Icc ((a₂ : ℝ) - 1) a₂ := hk ▸ h0.2.1
      have un : (mkPt n) i₁ ∈ Set.Icc ((a₂ : ℝ) - 1) a₂ := hk ▸ hn_pt.2.1
      simp only [mkPt, mkAxisPt_same] at u0 un
      linarith [u0.1, un.2]
    · have u0 : (mkPt 0) i₁ ∈ Set.Icc ((b₂ : ℝ) - 1) b₂ := hk ▸ h0.2.2
      have un : (mkPt n) i₁ ∈ Set.Icc ((b₂ : ℝ) - 1) b₂ := hk ▸ hn_pt.2.2
      simp only [mkPt, mkAxisPt_same] at u0 un
      linarith [u0.1, un.2]
  subst hi
  rcases h0 with ⟨_, hm0, hm1⟩
  simp only [mkPt, mkAxisPt_succAbove_zero, mkAxisPt_succAbove_one] at hm0 hm1
  have ha_eq : a₁ = a₂ := by
    have hlt1 : a₂ < a₁ + 1 := by exact_mod_cast (by linarith [hm0.1] : (a₂ : ℝ) < a₁ + 1)
    have hlt2 : a₁ < a₂ + 1 := by exact_mod_cast (by linarith [hm0.2] : (a₁ : ℝ) < a₂ + 1)
    omega
  have hb_eq : b₁ = b₂ := by
    have hlt1 : b₂ < b₁ + 1 := by exact_mod_cast (by linarith [hm1.1] : (b₂ : ℝ) < b₁ + 1)
    have hlt2 : b₁ < b₂ + 1 := by exact_mod_cast (by linarith [hm1.2] : (b₁ : ℝ) < b₂ + 1)
    omega
  exact ⟨rfl, ha_eq, hb_eq⟩

/-- The finite set of all placed beams in `cubeSolid n`. -/
noncomputable def placedBeamsFinset (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  exact (Finset.univ ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)).image
    fun ⟨i, a, b⟩ ↦ beamAxis n i a b

@[simp, grind =]
theorem mem_placedBeamsFinset_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 3))} :
    B ∈ placedBeamsFinset n ↔ IsPlacedBeam n B := by
  classical
  rw [placedBeamsFinset, isPlacedBeam_iff_beamAxis]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and,
    Prod.exists]
  exact ⟨fun ⟨i, a, b, ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, hB⟩ ↦ ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, hB.symm⟩,
    fun ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, hB⟩ ↦ ⟨i, a, b, ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, hB.symm⟩⟩

/-- For $n \ge 2$, there are exactly $3n^2$ distinct placed beams in `cubeSolid n`. -/
theorem card_placedBeamsFinset {n : ℕ} (hn : 2 ≤ n) :
    (placedBeamsFinset n).card = 3 * n ^ 2 := by
  classical
  rw [placedBeamsFinset, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]; ring
  · rintro ⟨i₁, a₁, b₁⟩ h₁ ⟨i₂, a₂, b₂⟩ h₂ hB
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    rcases h₁ with ⟨_, h₁⟩
    rcases h₂ with ⟨_, h₂⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h₁ h₂
    obtain ⟨rfl, rfl, rfl⟩ := beamAxis_injective_of_two_le hn
      h₁.1.1 h₁.1.2 h₁.2.1 h₁.2.2 h₂.1.1 h₂.1.2 h₂.2.1 h₂.2.2 hB
    rfl

/-- Set-cardinality form of the count of placed beams: for $n \ge 2$, there are $3n^2$ possible
positions for a beam. -/
theorem ncard_isPlacedBeam {n : ℕ} (hn : 2 ≤ n) :
    {B | IsPlacedBeam n B}.ncard = 3 * n ^ 2 := by
  have heq :
      {B | IsPlacedBeam n B} = (placedBeamsFinset n : Set (Set (EuclideanSpace ℝ (Fin 3)))) := by
    ext B; simp
  rw [heq, Set.ncard_coe_finset, card_placedBeamsFinset hn]

/-- In the $2020 \times 2020 \times 2020$ cube, there are $3 \cdot 2020^2$ possible positions for
a beam. -/
theorem ncard_isPlacedBeam_2020 :
    {B | IsPlacedBeam 2020 B}.ncard = 3 * 2020 ^ 2 :=
  ncard_isPlacedBeam (by decide)

/-! ### Three-dimensional topological interiors of beams -/

private lemma interior_box (l u : Fin 3 → ℝ) :
    interior {p : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, p k ∈ Set.Icc (l k) (u k)} =
      {p : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, p k ∈ Set.Ioo (l k) (u k)} := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph
  have hpre : {p : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, p k ∈ Set.Icc (l k) (u k)} =
      e ⁻¹' Set.pi Set.univ (fun k ↦ Set.Icc (l k) (u k)) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    rfl
  rw [hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext p
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, interior_Icc,
    Set.mem_ofPred_eq]
  rfl

theorem interior_cubeSolid (n : ℕ) :
    interior (cubeSolid n) = {p | ∀ k : Fin 3, p k ∈ Set.Ioo (0 : ℝ) n} := by
  exact interior_box (fun _ ↦ 0) (fun _ ↦ n)

theorem interior_beamAxis (n : ℕ) (i : Fin 3) (a b : ℕ) :
    interior (beamAxis n i a b) =
      {p | p i ∈ Set.Ioo (0 : ℝ) n ∧
        p (i.succAbove 0) ∈ Set.Ioo ((a : ℝ) - 1) a ∧
        p (i.succAbove 1) ∈ Set.Ioo ((b : ℝ) - 1) b} := by
  let l : Fin 3 → ℝ := i.insertNth 0 ![(a : ℝ) - 1, (b : ℝ) - 1]
  let u : Fin 3 → ℝ := i.insertNth n ![(a : ℝ), (b : ℝ)]
  have heq : beamAxis n i a b = {p | ∀ k : Fin 3, p k ∈ Set.Icc (l k) (u k)} := by
    ext p
    rw [mem_beamAxis_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hi, h0, h1⟩ k ↦ ?_, fun hk ↦ ⟨by simpa [l, u] using hk i,
      by simpa [l, u] using hk (i.succAbove 0), by simpa [l, u] using hk (i.succAbove 1)⟩⟩
    by_cases hki : k = i
    · subst hki; simpa [l, u] using hi
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
      fin_cases m
      · simpa [l, u] using h0
      · simpa [l, u] using h1
  rw [heq, interior_box]
  ext p
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hk ↦ ⟨by simpa [l, u] using hk i,
    by simpa [l, u] using hk (i.succAbove 0), by simpa [l, u] using hk (i.succAbove 1)⟩,
    fun ⟨hi, h0, h1⟩ k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simpa [l, u] using hi
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
    fin_cases m
    · simpa [l, u] using h0
    · simpa [l, u] using h1

theorem interior_beamX (n a b : ℕ) :
    interior (beamX n a b) =
      {p | p 0 ∈ Set.Ioo (0 : ℝ) n ∧
        p 1 ∈ Set.Ioo ((a : ℝ) - 1) a ∧
        p 2 ∈ Set.Ioo ((b : ℝ) - 1) b} := by
  exact interior_beamAxis n 0 a b

theorem interior_beamY (n a b : ℕ) :
    interior (beamY n a b) =
      {p | p 0 ∈ Set.Ioo ((a : ℝ) - 1) a ∧
        p 1 ∈ Set.Ioo (0 : ℝ) n ∧
        p 2 ∈ Set.Ioo ((b : ℝ) - 1) b} := by
  rw [← beamAxis_one, interior_beamAxis]
  ext p; change (p 1 ∈ _ ∧ p 0 ∈ _ ∧ p 2 ∈ _) ↔ (p 0 ∈ _ ∧ p 1 ∈ _ ∧ p 2 ∈ _); tauto

theorem interior_beamZ (n a b : ℕ) :
    interior (beamZ n a b) =
      {p | p 0 ∈ Set.Ioo ((a : ℝ) - 1) a ∧
        p 1 ∈ Set.Ioo ((b : ℝ) - 1) b ∧
        p 2 ∈ Set.Ioo (0 : ℝ) n} := by
  rw [← beamAxis_two, interior_beamAxis]
  ext p; change (p 2 ∈ _ ∧ p 0 ∈ _ ∧ p 1 ∈ _) ↔ (p 0 ∈ _ ∧ p 1 ∈ _ ∧ p 2 ∈ _); tauto

/-! ### Two-dimensional relative interiors and valid beam configurations -/

/-- The coordinate affine hyperplane $\{p \in \mathbb{R}^3 \mid p_j = c\}$. -/
def coordHyperplane (j : Fin 3) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p j = c}

@[simp, grind =]
theorem mem_coordHyperplane_iff {j : Fin 3} {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ coordHyperplane j c ↔ p j = c := by rfl

/-- Two-dimensional topological relative interior of a subset `S` inside the coordinate affine
hyperplane `coordHyperplane j c`, equipped with the subspace topology from $\mathbb{R}^3$. -/
def hyperplaneInterior (j : Fin 3) (c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Subtype.val '' interior ((Subtype.val : coordHyperplane j c → EuclideanSpace ℝ (Fin 3)) ⁻¹' S)

theorem hyperplaneInterior_def (j : Fin 3) (c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    hyperplaneInterior j c S =
      Subtype.val ''
        interior ((Subtype.val : coordHyperplane j c → EuclideanSpace ℝ (Fin 3)) ⁻¹' S) := by rfl

private def coordHyperplaneHomeomorph (j : Fin 3) (c : ℝ) :
    coordHyperplane j c ≃ₜ (Fin 2 → ℝ) where
  toFun p k := p.1 (j.succAbove k)
  invFun x := ⟨WithLp.toLp 2 (j.insertNth c x), by simp⟩
  left_inv p := by
    ext m
    by_cases hmj : m = j
    · subst hmj; simpa using p.2.symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmj; simp
  right_inv x := by ext k; simp
  continuous_toFun :=
    continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ (j.succAbove k)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ ?_)) _
    by_cases hmj : m = j
    · subst hmj; simpa using continuous_const
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmj; simpa using continuous_apply k

/-- The subspace topological interior in `coordHyperplane j c` of a closed axis-aligned 2D
rectangle is the corresponding open 2D rectangle. -/
theorem hyperplaneInterior_rect (j : Fin 3) (c l₀ u₀ l₁ u₁ : ℝ) :
    hyperplaneInterior j c
        {p : EuclideanSpace ℝ (Fin 3) |
          p j = c ∧ p (j.succAbove 0) ∈ Set.Icc l₀ u₀ ∧ p (j.succAbove 1) ∈ Set.Icc l₁ u₁} =
      {p : EuclideanSpace ℝ (Fin 3) |
        p j = c ∧ p (j.succAbove 0) ∈ Set.Ioo l₀ u₀ ∧ p (j.succAbove 1) ∈ Set.Ioo l₁ u₁} := by
  let e := coordHyperplaneHomeomorph j c
  let R : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ fun k ↦ if k = 0 then Set.Icc l₀ u₀ else Set.Icc l₁ u₁
  have hpre :
      (Subtype.val : coordHyperplane j c → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        {p | p j = c ∧ p (j.succAbove 0) ∈ Set.Icc l₀ u₀ ∧ p (j.succAbove 1) ∈ Set.Icc l₁ u₁} =
      e ⁻¹' R := by
    ext ⟨p, hp⟩
    have hpj : p j = c := hp
    simp [e, coordHyperplaneHomeomorph, R, hpj, Fin.forall_fin_two]
  rw [hyperplaneInterior_def, hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext p
  constructor
  · rintro ⟨⟨q, hq⟩, hmem, rfl⟩
    have hqj : q j = c := hq
    have h0 : q (j.succAbove 0) ∈ Set.Ioo l₀ u₀ := by
      simpa [e, coordHyperplaneHomeomorph, R, interior_Icc] using hmem 0 (Set.mem_univ 0)
    have h1 : q (j.succAbove 1) ∈ Set.Ioo l₁ u₁ := by
      simpa [e, coordHyperplaneHomeomorph, R, interior_Icc] using hmem 1 (Set.mem_univ 1)
    exact ⟨hqj, h0, h1⟩
  · rintro ⟨hpj, h0, h1⟩
    refine ⟨⟨p, hpj⟩, fun k _ ↦ ?_, rfl⟩
    fin_cases k
    · simpa [e, coordHyperplaneHomeomorph, R, interior_Icc] using h0
    · simpa [e, coordHyperplaneHomeomorph, R, interior_Icc] using h1

/-- All two-dimensional supporting coordinate-hyperplane face interiors of a subset `B` of
$\mathbb{R}^3$. -/
def beamFaceInteriors (B : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  {U | ∃ (j : Fin 3) (c : ℝ),
    ((∀ p ∈ B, c ≤ p j) ∨ (∀ p ∈ B, p j ≤ c)) ∧
    U.Nonempty ∧
    U = hyperplaneInterior j c (B ∩ coordHyperplane j c)}

/-- The $1 \times n$ lateral face interiors of a placed beam `B` in `cubeSolid n`: for a
presentation of `B` along axis `i` between opposite unit cells `F₀` and `F₁`, the two-dimensional
subspace topological interiors of the supporting faces `B ∩ coordHyperplane j c` with `j ≠ i`. -/
def lateralFaceInteriors (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  {U | ∃ (i : Fin 3) (F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) (c : ℝ),
    IsUnitFaceCell n i false F₀ ∧
    IsUnitFaceCell n i true F₁ ∧
    F₁ = (fun p ↦ p + (n : ℝ) • EuclideanSpace.single i (1 : ℝ)) '' F₀ ∧
    B = convexHull ℝ (F₀ ∪ F₁) ∧
    j ≠ i ∧
    ((∀ p ∈ B, c ≤ p j) ∨ (∀ p ∈ B, p j ≤ c)) ∧
    U.Nonempty ∧
    U = hyperplaneInterior j c (B ∩ coordHyperplane j c)}

theorem lateralFaceInteriors_subset_beamFaceInteriors (n : ℕ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) :
    lateralFaceInteriors n B ⊆ beamFaceInteriors B := by
  rintro U ⟨_, _, _, j, c, _, _, _, _, _, hsupp, hne, hU⟩
  exact ⟨j, c, hsupp, hne, hU⟩

/-- Explicit open-rectangle coordinate description of one of the four $1 \times n$ lateral face
interiors of `beamAxis n i a b`, indexed by transverse coordinate `k : Fin 2` and `upper : Bool`. -/
def axisLateralFaceInterior (n : ℕ) (i : Fin 3) (a b : ℕ) (k : Fin 2) (upper : Bool) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  if k = 0 then
    {p | p i ∈ Set.Ioo (0 : ℝ) n ∧
      p (i.succAbove 0) = (if upper then (a : ℝ) else (a : ℝ) - 1) ∧
      p (i.succAbove 1) ∈ Set.Ioo ((b : ℝ) - 1) b}
  else
    {p | p i ∈ Set.Ioo (0 : ℝ) n ∧
      p (i.succAbove 0) ∈ Set.Ioo ((a : ℝ) - 1) a ∧
      p (i.succAbove 1) = (if upper then (b : ℝ) else (b : ℝ) - 1)}

@[simp]
theorem axisLateralFaceInterior_zero (n : ℕ) (i : Fin 3) (a b : ℕ) (upper : Bool) :
    axisLateralFaceInterior n i a b 0 upper =
      {p | p i ∈ Set.Ioo (0 : ℝ) n ∧
        p (i.succAbove 0) = (if upper then (a : ℝ) else (a : ℝ) - 1) ∧
        p (i.succAbove 1) ∈ Set.Ioo ((b : ℝ) - 1) b} := by rfl

@[simp]
theorem axisLateralFaceInterior_one (n : ℕ) (i : Fin 3) (a b : ℕ) (upper : Bool) :
    axisLateralFaceInterior n i a b 1 upper =
      {p | p i ∈ Set.Ioo (0 : ℝ) n ∧
        p (i.succAbove 0) ∈ Set.Ioo ((a : ℝ) - 1) a ∧
        p (i.succAbove 1) = (if upper then (b : ℝ) else (b : ℝ) - 1)} := by rfl

private lemma hyperplaneInterior_beamAxis_succAbove (n : ℕ) (i : Fin 3) (a b : ℕ)
    (k : Fin 2) (upper : Bool) :
    let c : ℝ :=
      if k = 0 then (if upper then (a : ℝ) else (a : ℝ) - 1)
      else (if upper then (b : ℝ) else (b : ℝ) - 1)
    hyperplaneInterior (i.succAbove k) c
        (beamAxis n i a b ∩ coordHyperplane (i.succAbove k) c) =
      axisLateralFaceInterior n i a b k upper := by
  intro c
  let ca : ℝ := if upper then (a : ℝ) else (a : ℝ) - 1
  let cb : ℝ := if upper then (b : ℝ) else (b : ℝ) - 1
  have h1 : ca ∈ Set.Icc ((a : ℝ) - 1) a := by cases upper <;> constructor <;> simp [ca]
  have h2 : cb ∈ Set.Icc ((b : ℝ) - 1) b := by cases upper <;> constructor <;> simp [cb]
  fin_cases i <;> fin_cases k
  · change hyperplaneInterior 1 ca (beamAxis n 0 a b ∩ coordHyperplane 1 ca) =
      axisLateralFaceInterior n 0 a b 0 upper
    rw [axisLateralFaceInterior_zero]
    refine Eq.trans ?_ (Eq.trans (hyperplaneInterior_rect 1 ca 0 n ((b : ℝ) - 1) b) ?_)
    · congr 1; ext p; simp only [Set.mem_inter_iff, mem_beamAxis_iff, mem_coordHyperplane_iff,
        Set.mem_ofPred_eq, Fin.isValue]
      exact ⟨fun ⟨⟨h0, _, hb'⟩, hpc⟩ ↦ ⟨hpc, h0, hb'⟩,
        fun ⟨hpc, h0, hb'⟩ ↦ ⟨⟨h0, hpc ▸ h1, hb'⟩, hpc⟩⟩
    · ext p; simp only [Set.mem_ofPred_eq, Fin.isValue, ca]; tauto
  · change hyperplaneInterior 2 cb (beamAxis n 0 a b ∩ coordHyperplane 2 cb) =
      axisLateralFaceInterior n 0 a b 1 upper
    rw [axisLateralFaceInterior_one]
    refine Eq.trans ?_ (Eq.trans (hyperplaneInterior_rect 2 cb 0 n ((a : ℝ) - 1) a) ?_)
    · congr 1; ext p; simp only [Set.mem_inter_iff, mem_beamAxis_iff, mem_coordHyperplane_iff,
        Set.mem_ofPred_eq, Fin.isValue]
      exact ⟨fun ⟨⟨h0, ha', _⟩, hpc⟩ ↦ ⟨hpc, h0, ha'⟩,
        fun ⟨hpc, h0, ha'⟩ ↦ ⟨⟨h0, ha', hpc ▸ h2⟩, hpc⟩⟩
    · ext p; simp only [Set.mem_ofPred_eq, Fin.isValue, cb]; tauto
  · change hyperplaneInterior 0 ca (beamAxis n 1 a b ∩ coordHyperplane 0 ca) =
      axisLateralFaceInterior n 1 a b 0 upper
    rw [axisLateralFaceInterior_zero]
    refine Eq.trans ?_ (Eq.trans (hyperplaneInterior_rect 0 ca 0 n ((b : ℝ) - 1) b) ?_)
    · congr 1; ext p; simp only [Set.mem_inter_iff, mem_beamAxis_iff, mem_coordHyperplane_iff,
        Set.mem_ofPred_eq, Fin.isValue]
      exact ⟨fun ⟨⟨h0, _, hb'⟩, hpc⟩ ↦ ⟨hpc, h0, hb'⟩,
        fun ⟨hpc, h0, hb'⟩ ↦ ⟨⟨h0, hpc ▸ h1, hb'⟩, hpc⟩⟩
    · ext p; simp only [Set.mem_ofPred_eq, Fin.isValue, ca]; tauto
  · change hyperplaneInterior 2 cb (beamAxis n 1 a b ∩ coordHyperplane 2 cb) =
      axisLateralFaceInterior n 1 a b 1 upper
    rw [axisLateralFaceInterior_one]
    refine Eq.trans ?_ (Eq.trans (hyperplaneInterior_rect 2 cb ((a : ℝ) - 1) a 0 n) ?_)
    · congr 1; ext p; simp only [Set.mem_inter_iff, mem_beamAxis_iff, mem_coordHyperplane_iff,
        Set.mem_ofPred_eq, Fin.isValue]
      exact ⟨fun ⟨⟨h0, ha', _⟩, hpc⟩ ↦ ⟨hpc, ha', h0⟩,
        fun ⟨hpc, ha', h0⟩ ↦ ⟨⟨h0, ha', hpc ▸ h2⟩, hpc⟩⟩
    · ext p; simp only [Set.mem_ofPred_eq, Fin.isValue, cb]; tauto
  · change hyperplaneInterior 0 ca (beamAxis n 2 a b ∩ coordHyperplane 0 ca) =
      axisLateralFaceInterior n 2 a b 0 upper
    rw [axisLateralFaceInterior_zero]
    refine Eq.trans ?_ (Eq.trans (hyperplaneInterior_rect 0 ca ((b : ℝ) - 1) b 0 n) ?_)
    · congr 1; ext p; simp only [Set.mem_inter_iff, mem_beamAxis_iff, mem_coordHyperplane_iff,
        Set.mem_ofPred_eq, Fin.isValue]
      exact ⟨fun ⟨⟨h0, _, hb'⟩, hpc⟩ ↦ ⟨hpc, hb', h0⟩,
        fun ⟨hpc, hb', h0⟩ ↦ ⟨⟨h0, hpc ▸ h1, hb'⟩, hpc⟩⟩
    · ext p; simp only [Set.mem_ofPred_eq, Fin.isValue, ca]; tauto
  · change hyperplaneInterior 1 cb (beamAxis n 2 a b ∩ coordHyperplane 1 cb) =
      axisLateralFaceInterior n 2 a b 1 upper
    rw [axisLateralFaceInterior_one]
    refine Eq.trans ?_ (Eq.trans (hyperplaneInterior_rect 1 cb ((a : ℝ) - 1) a 0 n) ?_)
    · congr 1; ext p; simp only [Set.mem_inter_iff, mem_beamAxis_iff, mem_coordHyperplane_iff,
        Set.mem_ofPred_eq, Fin.isValue]
      exact ⟨fun ⟨⟨h0, ha', _⟩, hpc⟩ ↦ ⟨hpc, ha', h0⟩,
        fun ⟨hpc, ha', h0⟩ ↦ ⟨⟨h0, ha', hpc ▸ h2⟩, hpc⟩⟩
    · ext p; simp only [Set.mem_ofPred_eq, Fin.isValue, cb]; tauto

/-- For $n \ge 1$, every lateral face interior of a unit-grid beam is nonempty. -/
theorem axisLateralFaceInterior_nonempty (n : ℕ) (hn : 1 ≤ n) (i : Fin 3) (a b : ℕ)
    (k : Fin 2) (upper : Bool) :
    (axisLateralFaceInterior n i a b k upper).Nonempty := by
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  fin_cases k
  · let c : ℝ := if upper then (a : ℝ) else (a : ℝ) - 1
    refine ⟨mkAxisPt i (1 / 2) c ((b : ℝ) - 1 / 2), ?_⟩
    change mkAxisPt i (1 / 2) c ((b : ℝ) - 1 / 2) ∈ axisLateralFaceInterior n i a b 0 upper
    rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq]
    refine ⟨?_, mkAxisPt_succAbove_zero _ _ _ _, ?_⟩
    · rw [mkAxisPt_same]; constructor <;> linarith
    · rw [mkAxisPt_succAbove_one]; constructor <;> linarith
  · let c : ℝ := if upper then (b : ℝ) else (b : ℝ) - 1
    refine ⟨mkAxisPt i (1 / 2) ((a : ℝ) - 1 / 2) c, ?_⟩
    change mkAxisPt i (1 / 2) ((a : ℝ) - 1 / 2) c ∈ axisLateralFaceInterior n i a b 1 upper
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, mkAxisPt_succAbove_one _ _ _ _⟩
    · rw [mkAxisPt_same]; constructor <;> linarith
    · rw [mkAxisPt_succAbove_zero]; constructor <;> linarith

private lemma supporting_coord_beamAxis_axis {n a b : ℕ} (i : Fin 3) {c : ℝ}
    (hsupp : (∀ p ∈ beamAxis n i a b, c ≤ p i) ∨ (∀ p ∈ beamAxis n i a b, p i ≤ c))
    (hne : (beamAxis n i a b ∩ coordHyperplane i c).Nonempty) :
    c = 0 ∨ c = n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hne with ⟨q, hqB, hqc⟩
  have hqc' : q i = c := hqc
  have hq0 := axisPt_mem_beamAxis (a := a) (b := b) i ⟨le_refl 0, hn0⟩
  have hqn := axisPt_mem_beamAxis (a := a) (b := b) i ⟨hn0, le_refl _⟩
  rcases hsupp with hlow | hhigh
  · left
    have h1 := hlow _ hq0
    rw [mkAxisPt_same] at h1
    linarith [hqB.1.1]
  · right
    have h1 := hhigh _ hqn
    rw [mkAxisPt_same] at h1
    linarith [hqB.1.2]

private lemma supporting_coord_beamAxis_succAbove {n a b : ℕ} {i : Fin 3}
    (k : Fin 2) {c : ℝ}
    (hsupp : (∀ p ∈ beamAxis n i a b, c ≤ p (i.succAbove k)) ∨
      (∀ p ∈ beamAxis n i a b, p (i.succAbove k) ≤ c))
    (hne : (beamAxis n i a b ∩ coordHyperplane (i.succAbove k) c).Nonempty) :
    ∃ upper : Bool,
      c = if k = 0 then (if upper then (a : ℝ) else (a : ℝ) - 1)
          else (if upper then (b : ℝ) else (b : ℝ) - 1) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hne with ⟨q, hqB, hqc⟩
  have hqc' : q (i.succAbove k) = c := hqc
  let pLow := mkAxisPt i 0 ((a : ℝ) - 1) ((b : ℝ) - 1)
  let pHigh := mkAxisPt i 0 (a : ℝ) (b : ℝ)
  have hpLow : pLow ∈ beamAxis n i a b := by
    refine ⟨⟨by simp [pLow], by simp [pLow]⟩, ?_, ?_⟩
    · simp only [pLow, mkAxisPt_succAbove_zero]; exact ⟨le_refl _, by linarith⟩
    · simp only [pLow, mkAxisPt_succAbove_one]; exact ⟨le_refl _, by linarith⟩
  have hpHigh : pHigh ∈ beamAxis n i a b := by
    refine ⟨⟨by simp [pHigh], by simp [pHigh]⟩, ?_, ?_⟩
    · simp only [pHigh, mkAxisPt_succAbove_zero]; exact ⟨by linarith, le_refl _⟩
    · simp only [pHigh, mkAxisPt_succAbove_one]; exact ⟨by linarith, le_refl _⟩
  fin_cases k
  · change q (i.succAbove 0) = c at hqc'
    change (∀ p ∈ beamAxis n i a b, c ≤ p (i.succAbove 0)) ∨
      (∀ p ∈ beamAxis n i a b, p (i.succAbove 0) ≤ c) at hsupp
    have hq_in := hqc' ▸ hqB.2.1
    rcases hsupp with hlow | hhigh
    · refine ⟨false, ?_⟩
      have h1 := hlow pLow hpLow
      simp only [pLow, mkAxisPt_succAbove_zero] at h1
      change c = (a : ℝ) - 1; linarith [hq_in.1]
    · refine ⟨true, ?_⟩
      have h1 := hhigh pHigh hpHigh
      simp only [pHigh, mkAxisPt_succAbove_zero] at h1
      change c = (a : ℝ); linarith [hq_in.2]
  · change q (i.succAbove 1) = c at hqc'
    change (∀ p ∈ beamAxis n i a b, c ≤ p (i.succAbove 1)) ∨
      (∀ p ∈ beamAxis n i a b, p (i.succAbove 1) ≤ c) at hsupp
    have hq_in := hqc' ▸ hqB.2.2
    rcases hsupp with hlow | hhigh
    · refine ⟨false, ?_⟩
      have h1 := hlow pLow hpLow
      simp only [pLow, mkAxisPt_succAbove_one] at h1
      change c = (b : ℝ) - 1; linarith [hq_in.1]
    · refine ⟨true, ?_⟩
      have h1 := hhigh pHigh hpHigh
      simp only [pHigh, mkAxisPt_succAbove_one] at h1
      change c = (b : ℝ); linarith [hq_in.2]

/-- Coordinate classification of `lateralFaceInteriors` on `beamAxis n i a b` when $n \ge 2$. -/
theorem mem_lateralFaceInteriors_beamAxis_iff {n a b : ℕ} (hn : 2 ≤ n) (i : Fin 3)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin 3))} :
    U ∈ lateralFaceInteriors n (beamAxis n i a b) ↔
      ∃ (k : Fin 2) (upper : Bool), U = axisLateralFaceInterior n i a b k upper := by
  constructor
  · rintro ⟨i', F₀, F₁, j, c, ⟨a', b', ha₁', ha₂', hb₁', hb₂', rfl⟩, _, rfl, hB, hji',
      hsupp, hne, rfl⟩
    rw [translate_unitFaceCell i' ha₁' ha₂' hb₁' hb₂',
      convexHull_unitFaceCells_eq_beamAxis i' ha₁' ha₂' hb₁' hb₂'] at hB
    obtain ⟨rfl, rfl, rfl⟩ := beamAxis_injective_of_two_le hn
      ha₁ ha₂ hb₁ hb₂ ha₁' ha₂' hb₁' hb₂' hB
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji'
    have hne_inter : (beamAxis n i a b ∩ coordHyperplane (i.succAbove k) c).Nonempty := by
      rcases hne with ⟨_, q, hq, rfl⟩
      have hq' : q ∈ Subtype.val ⁻¹' (beamAxis n i a b ∩ coordHyperplane (i.succAbove k) c) :=
        interior_subset hq
      exact ⟨q.1, hq'⟩
    obtain ⟨upper, rfl⟩ := supporting_coord_beamAxis_succAbove k hsupp hne_inter
    exact ⟨k, upper, hyperplaneInterior_beamAxis_succAbove n i a b k upper⟩
  · rintro ⟨k, upper, rfl⟩
    let c : ℝ :=
      if k = 0 then (if upper then (a : ℝ) else (a : ℝ) - 1)
      else (if upper then (b : ℝ) else (b : ℝ) - 1)
    have hsupp : (∀ p ∈ beamAxis n i a b, c ≤ p (i.succAbove k)) ∨
        (∀ p ∈ beamAxis n i a b, p (i.succAbove k) ≤ c) := by
      fin_cases k
      · cases upper
        · left; intro p hp
          change (if (0 : Fin 2) = 0 then (a : ℝ) - 1 else _) ≤ p (i.succAbove 0)
          dsimp only [↓reduceIte]; exact hp.2.1.1
        · right; intro p hp
          change p (i.succAbove 0) ≤ (if (0 : Fin 2) = 0 then (a : ℝ) else _)
          dsimp only [↓reduceIte]; exact hp.2.1.2
      · cases upper
        · left; intro p hp
          change (if (1 : Fin 2) = 0 then _ else (b : ℝ) - 1) ≤ p (i.succAbove 1)
          dsimp only [Fin.one_eq_zero_iff, reduceCtorEq, ↓reduceIte]; exact hp.2.2.1
        · right; intro p hp
          change p (i.succAbove 1) ≤ (if (1 : Fin 2) = 0 then _ else (b : ℝ))
          dsimp only [Fin.one_eq_zero_iff, reduceCtorEq, ↓reduceIte]; exact hp.2.2.2
    exact ⟨i, unitFaceCell n i false a b, unitFaceCell n i true a b, i.succAbove k, c,
      ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩, ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩,
      (translate_unitFaceCell i ha₁ ha₂ hb₁ hb₂).symm,
      (convexHull_unitFaceCells_eq_beamAxis i ha₁ ha₂ hb₁ hb₂).symm,
      Fin.succAbove_ne i k, hsupp,
      axisLateralFaceInterior_nonempty n (by omega) i a b k upper,
      (hyperplaneInterior_beamAxis_succAbove n i a b k upper).symm⟩

/-- Every placed beam in `cubeSolid n` ($n \ge 2$) has exactly $4$ distinct $1 \times n$ lateral
face interiors. -/
theorem ncard_lateralFaceInteriors_of_isPlacedBeam {n : ℕ} (hn : 2 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsPlacedBeam n B) :
    (lateralFaceInteriors n B).ncard = 4 := by
  classical
  obtain ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩ := (isPlacedBeam_iff_beamAxis n B).mp hB
  let f : Fin 2 × Bool → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun ⟨k, upper⟩ ↦ axisLateralFaceInterior n i a b k upper
  have hset : lateralFaceInteriors n (beamAxis n i a b) =
      ((Finset.univ : Finset (Fin 2 × Bool)).image f : Set _) := by
    ext U
    rw [mem_lateralFaceInteriors_beamAxis_iff hn i ha₁ ha₂ hb₁ hb₂]
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Prod.exists, f]
    exact ⟨fun ⟨k, upper, hU⟩ ↦ ⟨k, upper, hU.symm⟩, fun ⟨k, upper, hU⟩ ↦ ⟨k, upper, hU.symm⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · decide
  · rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ heq
    dsimp only [f] at heq
    obtain ⟨p, hp⟩ := axisLateralFaceInterior_nonempty n (by omega) i a b k₁ u₁
    have hp₂ : p ∈ axisLateralFaceInterior n i a b k₂ u₂ := heq ▸ hp
    fin_cases k₁ <;> fin_cases k₂
    · change p ∈ axisLateralFaceInterior n i a b 0 u₁ at hp
      change p ∈ axisLateralFaceInterior n i a b 0 u₂ at hp₂
      rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp hp₂
      cases u₁ <;> cases u₂
      · rfl
      · exfalso; have h1 := hp.2.1; have h2 := hp₂.2.1; simp at h1 h2; linarith
      · exfalso; have h1 := hp.2.1; have h2 := hp₂.2.1; simp at h1 h2; linarith
      · rfl
    · exfalso
      change p ∈ axisLateralFaceInterior n i a b 0 u₁ at hp
      change p ∈ axisLateralFaceInterior n i a b 1 u₂ at hp₂
      rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp
      rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp₂
      have h1 := hp.2.1; cases u₁ <;> simp at h1 <;> linarith [hp₂.2.1.1, hp₂.2.1.2]
    · exfalso
      change p ∈ axisLateralFaceInterior n i a b 1 u₁ at hp
      change p ∈ axisLateralFaceInterior n i a b 0 u₂ at hp₂
      rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp
      rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp₂
      have h2 := hp₂.2.1; cases u₂ <;> simp at h2 <;> linarith [hp.2.1.1, hp.2.1.2]
    · change p ∈ axisLateralFaceInterior n i a b 1 u₁ at hp
      change p ∈ axisLateralFaceInterior n i a b 1 u₂ at hp₂
      rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp hp₂
      cases u₁ <;> cases u₂
      · rfl
      · exfalso; have h1 := hp.2.2; have h2 := hp₂.2.2; simp at h1 h2; linarith
      · exfalso; have h1 := hp.2.2; have h2 := hp₂.2.2; simp at h1 h2; linarith
      · rfl

/-- Validity of a finite collection `C` of beams inside `cubeSolid n`:
1. Every element of `C` is a placed $1 \times 1 \times n$ rectangular-prism beam.
2. Distinct beams in `C` have disjoint three-dimensional topological interiors.
3. Every $1 \times n$ lateral face interior of every beam in `C` either lies in a boundary face of
   the cube or intersects a $1 \times n$ lateral face interior of another beam in `C`. -/
def IsValidBeamConfig (n : ℕ) (C : Finset (Set (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  (∀ B ∈ C, IsPlacedBeam n B) ∧
  (C : Set (Set (EuclideanSpace ℝ (Fin 3)))).Pairwise
    (fun B₁ B₂ ↦ Disjoint (interior B₁) (interior B₂)) ∧
  (∀ B ∈ C, ∀ U ∈ lateralFaceInteriors n B,
    (∃ (j : Fin 3) (side : Bool), U ⊆ cubeFace n j side) ∨
    (∃ B' ∈ C, B' ≠ B ∧ ∃ U' ∈ lateralFaceInteriors n B', (U ∩ U').Nonempty))

theorem isValidBeamConfig_def (n : ℕ) (C : Finset (Set (EuclideanSpace ℝ (Fin 3)))) :
    IsValidBeamConfig n C ↔
      (∀ B ∈ C, IsPlacedBeam n B) ∧
      (C : Set (Set (EuclideanSpace ℝ (Fin 3)))).Pairwise
        (fun B₁ B₂ ↦ Disjoint (interior B₁) (interior B₂)) ∧
      (∀ B ∈ C, ∀ U ∈ lateralFaceInteriors n B,
        (∃ (j : Fin 3) (side : Bool), U ⊆ cubeFace n j side) ∨
        (∃ B' ∈ C, B' ≠ B ∧ ∃ U' ∈ lateralFaceInteriors n B', (U ∩ U').Nonempty)) := by rfl

theorem axisLateralFaceInterior_subset_cubeSolid {n a b : ℕ} (i : Fin 3)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n) (k : Fin 2) (upper : Bool) :
    axisLateralFaceInterior n i a b k upper ⊆ cubeSolid n := by
  intro p hp
  refine beamAxis_subset_cubeSolid i ha₁ ha₂ hb₁ hb₂ ?_
  fin_cases k
  · change p ∈ axisLateralFaceInterior n i a b 0 upper at hp
    rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp
    exact ⟨Set.Ioo_subset_Icc_self hp.1, by cases upper <;> simp [hp.2.1],
      Set.Ioo_subset_Icc_self hp.2.2⟩
  · change p ∈ axisLateralFaceInterior n i a b 1 upper at hp
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp
    exact ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2.1,
      by cases upper <;> simp [hp.2.2]⟩

private lemma lateralFaceInterior_inter_cubeFace_iff_subset {n : ℕ}
    {B U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ lateralFaceInteriors n B)
    (j : Fin 3) (side : Bool) :
    (U ∩ cubeFace n j side).Nonempty ↔ U ⊆ cubeFace n j side := by
  rcases hU with ⟨i, F₀, F₁, j₀, c, ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩, _, rfl, rfl, hji,
    hsupp, hne, hUeq⟩
  rw [translate_unitFaceCell i ha₁ ha₂ hb₁ hb₂,
    convexHull_unitFaceCells_eq_beamAxis i ha₁ ha₂ hb₁ hb₂] at hsupp hUeq
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
  have hne_inter : (beamAxis n i a b ∩ coordHyperplane (i.succAbove k) c).Nonempty := by
    rcases hne with ⟨p, hp⟩; rw [hUeq] at hp; rcases hp with ⟨q, hq, rfl⟩
    have hq' : q ∈ Subtype.val ⁻¹' (beamAxis n i a b ∩ coordHyperplane (i.succAbove k) c) :=
      interior_subset hq
    exact ⟨q.1, hq'⟩
  obtain ⟨upper, rfl⟩ := supporting_coord_beamAxis_succAbove k hsupp hne_inter
  rw [hyperplaneInterior_beamAxis_succAbove n i a b k upper] at hUeq
  subst hUeq
  refine ⟨?_, fun hsub ↦ let ⟨p, hp⟩ := hne; ⟨p, hp, hsub hp⟩⟩
  rintro ⟨p, hpU, hpF⟩
  have ha₁' : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha₁
  have ha₂' : (a : ℝ) ≤ n := Nat.cast_le.mpr ha₂
  have hb₁' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb₁
  have hb₂' : (b : ℝ) ≤ n := Nat.cast_le.mpr hb₂
  have hpj : p j = if side then (n : ℝ) else 0 := hpF.2
  have h_not_i : j ≠ i := by
    intro hji'; subst hji'
    have hpi : p j ∈ Set.Ioo (0 : ℝ) n := by
      fin_cases k
      · change p ∈ axisLateralFaceInterior n j a b 0 upper at hpU; exact hpU.1
      · change p ∈ axisLateralFaceInterior n j a b 1 upper at hpU; exact hpU.1
    cases side <;> simp [hpj] at hpi
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h_not_i
  fin_cases k <;> fin_cases m
  · change p ∈ axisLateralFaceInterior n i a b 0 upper at hpU
    change p (i.succAbove 0) = _ at hpj
    rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hpU
    intro q hq
    refine ⟨axisLateralFaceInterior_subset_cubeSolid i ha₁ ha₂ hb₁ hb₂ 0 upper hq, ?_⟩
    change q ∈ axisLateralFaceInterior n i a b 0 upper at hq
    rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hq
    exact hq.2.1.trans (hpU.2.1.symm.trans hpj)
  · exfalso
    change p ∈ axisLateralFaceInterior n i a b 0 upper at hpU
    change p (i.succAbove 1) = _ at hpj
    rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hpU
    have hlt0 : 0 < p (i.succAbove 1) := by linarith [hpU.2.2.1]
    have hltn : p (i.succAbove 1) < n := by linarith [hpU.2.2.2]
    rw [hpj] at hlt0 hltn; cases side <;> simp at hlt0 hltn
  · exfalso
    change p ∈ axisLateralFaceInterior n i a b 1 upper at hpU
    change p (i.succAbove 0) = _ at hpj
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hpU
    have hlt0 : 0 < p (i.succAbove 0) := by linarith [hpU.2.1.1]
    have hltn : p (i.succAbove 0) < n := by linarith [hpU.2.1.2]
    rw [hpj] at hlt0 hltn; cases side <;> simp at hlt0 hltn
  · change p ∈ axisLateralFaceInterior n i a b 1 upper at hpU
    change p (i.succAbove 1) = _ at hpj
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hpU
    intro q hq
    refine ⟨axisLateralFaceInterior_subset_cubeSolid i ha₁ ha₂ hb₁ hb₂ 1 upper hq, ?_⟩
    change q ∈ axisLateralFaceInterior n i a b 1 upper at hq
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hq
    exact hq.2.2.trans (hpU.2.2.symm.trans hpj)

/-- Equivalence of `IsValidBeamConfig` with the formulation where touching a cube face means
nonempty intersection and touching another beam's face interior ranges over all six face interiors
(`beamFaceInteriors`). -/
theorem isValidBeamConfig_iff_touch_any_face (n : ℕ)
    (C : Finset (Set (EuclideanSpace ℝ (Fin 3)))) :
    IsValidBeamConfig n C ↔
      (∀ B ∈ C, IsPlacedBeam n B) ∧
      (C : Set (Set (EuclideanSpace ℝ (Fin 3)))).Pairwise
        (fun B₁ B₂ ↦ Disjoint (interior B₁) (interior B₂)) ∧
      (∀ B ∈ C, ∀ U ∈ lateralFaceInteriors n B,
        (∃ (j : Fin 3) (side : Bool), (U ∩ cubeFace n j side).Nonempty) ∨
        (∃ B' ∈ C, B' ≠ B ∧ ∃ U' ∈ beamFaceInteriors B', (U ∩ U').Nonempty)) := by
  refine and_congr_right fun hPlaced ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun B _ ↦ forall₂_congr fun U hU ↦ ?_
  have hCube :
      (∃ j side, U ⊆ cubeFace n j side) ↔ (∃ j side, (U ∩ cubeFace n j side).Nonempty) :=
    exists_congr fun j ↦ exists_congr fun side ↦
      (lateralFaceInterior_inter_cubeFace_iff_subset hU j side).symm
  by_cases hA : ∃ j side, U ⊆ cubeFace n j side
  · exact iff_of_true (Or.inl hA) (Or.inl (hCube.mp hA))
  · have hA' : ¬ ∃ j side, (U ∩ cubeFace n j side).Nonempty := fun h ↦ hA (hCube.mpr h)
    simp only [hA, hA', false_or]
    refine exists_congr fun B' ↦ and_congr_right fun hB'C ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun ⟨U', hU', hne⟩ ↦ ⟨U', lateralFaceInteriors_subset_beamFaceInteriors n B' hU', hne⟩,
      ?_⟩
    rintro ⟨U', ⟨j', c', hsupp', hne', rfl⟩, ⟨p, hpU, hpU'⟩⟩
    obtain ⟨i', a', b', ha₁', ha₂', hb₁', hb₂', rfl⟩ :=
      (isPlacedBeam_iff_beamAxis n B').mp (hPlaced B' hB'C)
    by_cases hji' : j' = i'
    · subst hji'
      exfalso
      rcases hpU' with ⟨q, hq, rfl⟩
      have hq_sub : q ∈ Subtype.val ⁻¹' (beamAxis n j' a' b' ∩ coordHyperplane j' c') :=
        interior_subset hq
      have hq_mem : q.1 ∈ beamAxis n j' a' b' ∩ coordHyperplane j' c' := hq_sub
      have hqj' : q.1 j' = c' := hq_mem.2
      have hc_eq := supporting_coord_beamAxis_axis j' hsupp' ⟨q.1, hq_mem⟩
      have hq_cube := beamAxis_subset_cubeSolid j' ha₁' ha₂' hb₁' hb₂' hq_mem.1
      rcases hc_eq with rfl | rfl
      · exact hA' ⟨j', false, ⟨q.1, hpU, hq_cube, hqj'⟩⟩
      · exact hA' ⟨j', true, ⟨q.1, hpU, hq_cube, hqj'⟩⟩
    · exact ⟨hyperplaneInterior j' c' (beamAxis n i' a' b' ∩ coordHyperplane j' c'),
        ⟨i', unitFaceCell n i' false a' b', unitFaceCell n i' true a' b', j', c',
          ⟨a', b', ha₁', ha₂', hb₁', hb₂', rfl⟩, ⟨a', b', ha₁', ha₂', hb₁', hb₂', rfl⟩,
          (translate_unitFaceCell i' ha₁' ha₂' hb₁' hb₂').symm,
          (convexHull_unitFaceCells_eq_beamAxis i' ha₁' ha₂' hb₁' hb₂').symm,
          hji', hsupp', hne', rfl⟩,
        ⟨p, hpU, hpU'⟩⟩

/-! ### Coordinate-permutation symmetry of `[0, n]³` -/

/-- Linear isometric equivalence on $\mathbb{R}^3$ induced by permuting the three coordinates
according to $\sigma \in S_3$. -/
noncomputable def permPoint (σ : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

theorem permPoint_apply (σ : Equiv.Perm (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    permPoint σ p k = p (σ.symm k) := by rfl

theorem permPoint_symm (σ : Equiv.Perm (Fin 3)) :
    (permPoint σ).symm = permPoint σ.symm := by
  ext p k; simp [permPoint]

theorem image_permPoint_involutive (σ : Equiv.Perm (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    permPoint σ.symm '' (permPoint σ '' S) = S := by
  rw [← permPoint_symm, Set.image_image]; simp

theorem image_permPoint_beamAxis (σ : Equiv.Perm (Fin 3)) (n : ℕ) (i : Fin 3) (a b : ℕ) :
    permPoint σ '' beamAxis n i a b =
      if σ (i.succAbove 0) = (σ i).succAbove 0 then beamAxis n (σ i) a b
      else beamAxis n (σ i) b a := by
  have hs0 : σ (i.succAbove 0) ≠ σ i := σ.injective.ne (Fin.succAbove_ne i 0)
  have hs1 : σ (i.succAbove 1) ≠ σ i := σ.injective.ne (Fin.succAbove_ne i 1)
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hs0
  obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hs1
  have hne : k₀ ≠ k₁ := fun h ↦
    Fin.succAbove_right_injective.ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
      (σ.injective (hk₀.symm.trans (h ▸ hk₁)))
  fin_cases k₀ <;> fin_cases k₁
  · exact absurd rfl hne
  · have heq : σ (i.succAbove 0) = (σ i).succAbove 0 := hk₀.symm
    have heq1 : σ (i.succAbove 1) = (σ i).succAbove 1 := hk₁.symm
    simp only [heq, ↓reduceIte]
    ext q; constructor
    · rintro ⟨p, ⟨hpi, hp0, hp1⟩, rfl⟩
      exact ⟨by simpa [permPoint_apply] using hpi,
        by rw [← heq]; simpa [permPoint_apply] using hp0,
        by rw [← heq1]; simpa [permPoint_apply] using hp1⟩
    · rintro ⟨hqi, hq0, hq1⟩
      refine ⟨permPoint σ.symm q, ⟨?_, ?_, ?_⟩, ?_⟩
      · simpa [permPoint_apply] using hqi
      · rw [← heq] at hq0; simpa [permPoint_apply] using hq0
      · rw [← heq1] at hq1; simpa [permPoint_apply] using hq1
      · rw [← permPoint_symm, (permPoint σ).apply_symm_apply]
  · have heq : σ (i.succAbove 0) = (σ i).succAbove 1 := hk₀.symm
    have heq1 : σ (i.succAbove 1) = (σ i).succAbove 0 := hk₁.symm
    have hif : σ (i.succAbove 0) ≠ (σ i).succAbove 0 := by
      rw [heq]; exact Fin.succAbove_right_injective.ne (by decide)
    simp only [hif, ↓reduceIte]
    ext q; constructor
    · rintro ⟨p, ⟨hpi, hp0, hp1⟩, rfl⟩
      exact ⟨by simpa [permPoint_apply] using hpi,
        by rw [← heq1]; simpa [permPoint_apply] using hp1,
        by rw [← heq]; simpa [permPoint_apply] using hp0⟩
    · rintro ⟨hqi, hq0, hq1⟩
      refine ⟨permPoint σ.symm q, ⟨?_, ?_, ?_⟩, ?_⟩
      · simpa [permPoint_apply] using hqi
      · rw [← heq] at hq1; simpa [permPoint_apply] using hq1
      · rw [← heq1] at hq0; simpa [permPoint_apply] using hq0
      · rw [← permPoint_symm, (permPoint σ).apply_symm_apply]
  · exact absurd rfl hne

private lemma image_permPoint_cubeSolid (σ : Equiv.Perm (Fin 3)) (n : ℕ) :
    permPoint σ '' cubeSolid n = cubeSolid n := by
  have hsub : ∀ τ : Equiv.Perm (Fin 3), permPoint τ '' cubeSolid n ⊆ cubeSolid n := by
    rintro τ _ ⟨p, hp, rfl⟩ k; exact hp (τ.symm k)
  apply Set.Subset.antisymm (hsub σ)
  intro p hp
  have himg := Set.mem_image_of_mem (permPoint σ) (hsub σ.symm ⟨p, hp, rfl⟩)
  rwa [← permPoint_symm, (permPoint σ).apply_symm_apply] at himg

private lemma image_permPoint_cubeFace (σ : Equiv.Perm (Fin 3)) (n : ℕ) (j : Fin 3) (side : Bool) :
    permPoint σ '' cubeFace n j side = cubeFace n (σ j) side := by
  have hsub : ∀ (τ : Equiv.Perm (Fin 3)) (m : Fin 3),
      permPoint τ '' cubeFace n m side ⊆ cubeFace n (τ m) side := by
    rintro τ m _ ⟨p, ⟨hpS, hpm⟩, rfl⟩
    refine ⟨?_, by simpa [permPoint_apply] using hpm⟩
    rw [← image_permPoint_cubeSolid τ n]; exact ⟨p, hpS, rfl⟩
  apply Set.Subset.antisymm (hsub σ j)
  intro q hq
  have hq' := hsub σ.symm (σ j) ⟨q, hq, rfl⟩
  simp only [Equiv.symm_apply_apply] at hq'
  have himg := Set.mem_image_of_mem (permPoint σ) hq'
  rwa [← permPoint_symm, (permPoint σ).apply_symm_apply] at himg

private lemma image_permPoint_coordHyperplane (σ : Equiv.Perm (Fin 3)) (j : Fin 3) (c : ℝ) :
    permPoint σ '' coordHyperplane j c = coordHyperplane (σ j) c := by
  ext q
  refine ⟨fun ⟨p, hp, h⟩ ↦ ?_,
    fun hq ↦ ⟨(permPoint σ).symm q, ?_, (permPoint σ).apply_symm_apply q⟩⟩
  · subst h; rw [mem_coordHyperplane_iff] at hp ⊢; simpa [permPoint_apply] using hp
  · rw [mem_coordHyperplane_iff] at hq ⊢; simpa [permPoint_symm, permPoint_apply] using hq

private lemma image_permPoint_hyperplaneInterior (σ : Equiv.Perm (Fin 3)) (j : Fin 3) (c : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    permPoint σ '' hyperplaneInterior j c S =
      hyperplaneInterior (σ j) c (permPoint σ '' S) := by
  have hmem₁ : ∀ p : coordHyperplane j c, permPoint σ p.1 ∈ coordHyperplane (σ j) c := fun p ↦ by
    have hpj : p.1 j = c := p.2; rw [mem_coordHyperplane_iff]; simpa [permPoint_apply] using hpj
  have hmem₂ : ∀ q : coordHyperplane (σ j) c,
      (permPoint σ).symm q.1 ∈ coordHyperplane j c := fun q ↦ by
    have hqj : q.1 (σ j) = c := q.2
    rw [mem_coordHyperplane_iff]; simpa [permPoint_symm, permPoint_apply] using hqj
  let h : coordHyperplane j c ≃ₜ coordHyperplane (σ j) c :=
    { toFun := fun p ↦ ⟨permPoint σ p.1, hmem₁ p⟩
      invFun := fun q ↦ ⟨(permPoint σ).symm q.1, hmem₂ q⟩
      left_inv := fun p ↦ Subtype.ext ((permPoint σ).symm_apply_apply p.1)
      right_inv := fun q ↦ Subtype.ext ((permPoint σ).apply_symm_apply q.1)
      continuous_toFun :=
        Continuous.subtype_mk ((permPoint σ).continuous.comp continuous_subtype_val) hmem₁
      continuous_invFun :=
        Continuous.subtype_mk ((permPoint σ).symm.continuous.comp continuous_subtype_val) hmem₂ }
  have hpre :
      (Subtype.val : coordHyperplane (σ j) c → EuclideanSpace ℝ (Fin 3)) ⁻¹' (permPoint σ '' S) =
      h '' ((Subtype.val : coordHyperplane j c → EuclideanSpace ℝ (Fin 3)) ⁻¹' S) := by
    ext q
    refine ⟨fun ⟨p, hpS, hpq⟩ ↦ ?_, fun ⟨p, hpS, h⟩ ↦ h ▸ ⟨p.1, hpS, rfl⟩⟩
    have hpj : p j = c := by
      have hqj : q.1 (σ j) = c := q.2; rw [← hpq] at hqj; simpa [permPoint_apply] using hqj
    exact ⟨⟨p, hpj⟩, hpS, Subtype.ext hpq⟩
  rw [hyperplaneInterior_def j c S, hyperplaneInterior_def (σ j) c (permPoint σ '' S),
    hpre, ← h.image_interior]
  ext x; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨p, hp, hpx⟩, hx⟩ ↦ ⟨h p, ⟨p, hp, rfl⟩, hx ▸ hpx ▸ rfl⟩,
    fun ⟨_, ⟨p, hp, hpx⟩, hx⟩ ↦ ⟨p.1, ⟨p, hp, rfl⟩, hx ▸ hpx ▸ rfl⟩⟩

private lemma isUnitFaceCell_image_permPoint (σ : Equiv.Perm (Fin 3)) {n : ℕ} {i : Fin 3}
    {side : Bool} {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsUnitFaceCell n i side F) :
    IsUnitFaceCell n (σ i) side (permPoint σ '' F) := by
  rcases hF with ⟨a, b, ha₁, ha₂, hb₁, hb₂, rfl⟩
  have hs0 : σ (i.succAbove 0) ≠ σ i := σ.injective.ne (Fin.succAbove_ne i 0)
  have hs1 : σ (i.succAbove 1) ≠ σ i := σ.injective.ne (Fin.succAbove_ne i 1)
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hs0
  obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hs1
  have hk_ne : k₀ ≠ k₁ := fun hkk ↦
    Fin.succAbove_right_injective.ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
      (σ.injective (hk₀.symm.trans (hkk ▸ hk₁)))
  fin_cases k₀ <;> fin_cases k₁
  · exact absurd rfl hk_ne
  · change (σ i).succAbove 0 = σ (i.succAbove 0) at hk₀
    change (σ i).succAbove 1 = σ (i.succAbove 1) at hk₁
    refine ⟨a, b, ha₁, ha₂, hb₁, hb₂, ?_⟩
    ext q; constructor
    · rintro ⟨p, ⟨hpF, hp0, hp1⟩, rfl⟩
      exact ⟨by rw [← image_permPoint_cubeFace]; exact ⟨p, hpF, rfl⟩,
        by rw [hk₀]; simpa [permPoint_apply] using hp0,
        by rw [hk₁]; simpa [permPoint_apply] using hp1⟩
    · rintro ⟨hqF, hq0, hq1⟩
      refine ⟨(permPoint σ).symm q, ⟨?_, ?_, ?_⟩, (permPoint σ).apply_symm_apply q⟩
      · rw [← image_permPoint_cubeFace] at hqF
        rcases hqF with ⟨p, hpF, hpq⟩; rwa [← hpq, (permPoint σ).symm_apply_apply]
      · rw [hk₀] at hq0; simpa [permPoint_symm, permPoint_apply] using hq0
      · rw [hk₁] at hq1; simpa [permPoint_symm, permPoint_apply] using hq1
  · change (σ i).succAbove 1 = σ (i.succAbove 0) at hk₀
    change (σ i).succAbove 0 = σ (i.succAbove 1) at hk₁
    refine ⟨b, a, hb₁, hb₂, ha₁, ha₂, ?_⟩
    ext q; constructor
    · rintro ⟨p, ⟨hpF, hp0, hp1⟩, rfl⟩
      exact ⟨by rw [← image_permPoint_cubeFace]; exact ⟨p, hpF, rfl⟩,
        by rw [hk₁]; simpa [permPoint_apply] using hp1,
        by rw [hk₀]; simpa [permPoint_apply] using hp0⟩
    · rintro ⟨hqF, hq0, hq1⟩
      refine ⟨(permPoint σ).symm q, ⟨?_, ?_, ?_⟩, (permPoint σ).apply_symm_apply q⟩
      · rw [← image_permPoint_cubeFace] at hqF
        rcases hqF with ⟨p, hpF, hpq⟩; rwa [← hpq, (permPoint σ).symm_apply_apply]
      · rw [hk₀] at hq1; simpa [permPoint_symm, permPoint_apply] using hq1
      · rw [hk₁] at hq0; simpa [permPoint_symm, permPoint_apply] using hq0
  · exact absurd rfl hk_ne

private lemma image_permPoint_translate (σ : Equiv.Perm (Fin 3)) (n : ℕ) (i : Fin 3)
    (F₀ : Set (EuclideanSpace ℝ (Fin 3))) :
    permPoint σ '' ((fun p ↦ p + (n : ℝ) • EuclideanSpace.single i (1 : ℝ)) '' F₀) =
      (fun p ↦ p + (n : ℝ) • EuclideanSpace.single (σ i) (1 : ℝ)) '' (permPoint σ '' F₀) := by
  ext q; simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [map_add, map_smul, permPoint, EuclideanSpace.piLpCongrLeft_single]

private lemma image_permPoint_convexHull (σ : Equiv.Perm (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    permPoint σ '' convexHull ℝ S = convexHull ℝ (permPoint σ '' S) := by
  have hcoe : (permPoint σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      (permPoint σ).toLinearEquiv.toLinearMap := rfl
  rw [hcoe, LinearMap.image_convexHull]

theorem isPlacedBeam_image_permPoint (σ : Equiv.Perm (Fin 3)) {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsPlacedBeam n B) :
    IsPlacedBeam n (permPoint σ '' B) := by
  rcases hB with ⟨i, F₀, F₁, hF₀, hF₁, rfl, rfl⟩
  refine ⟨σ i, permPoint σ '' F₀,
    permPoint σ '' ((fun p ↦ p + (n : ℝ) • EuclideanSpace.single i 1) '' F₀),
    isUnitFaceCell_image_permPoint σ hF₀, isUnitFaceCell_image_permPoint σ hF₁,
    image_permPoint_translate σ n i F₀, ?_⟩
  rw [image_permPoint_convexHull, Set.image_union]

private lemma mem_lateralFaceInteriors_image_permPoint (σ : Equiv.Perm (Fin 3)) {n : ℕ}
    {B U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ lateralFaceInteriors n B) :
    permPoint σ '' U ∈ lateralFaceInteriors n (permPoint σ '' B) := by
  rcases hU with ⟨i, F₀, F₁, j, c, hF₀, hF₁, htr, hB, hji, hsupp, hne, rfl⟩
  have hsupp' : (∀ q ∈ permPoint σ '' B, c ≤ q (σ j)) ∨
      (∀ q ∈ permPoint σ '' B, q (σ j) ≤ c) := by
    rcases hsupp with hlow | hhigh
    · left; rintro _ ⟨p, hp, rfl⟩; simpa [permPoint_apply] using hlow p hp
    · right; rintro _ ⟨p, hp, rfl⟩; simpa [permPoint_apply] using hhigh p hp
  have hinter : permPoint σ '' B ∩ coordHyperplane (σ j) c =
      permPoint σ '' (B ∩ coordHyperplane j c) := by
    rw [← image_permPoint_coordHyperplane σ j c, Set.image_inter (permPoint σ).injective]
  refine ⟨σ i, permPoint σ '' F₀, permPoint σ '' F₁, σ j, c,
    isUnitFaceCell_image_permPoint σ hF₀, isUnitFaceCell_image_permPoint σ hF₁,
    by rw [htr, image_permPoint_translate],
    by rw [hB, image_permPoint_convexHull, Set.image_union],
    σ.injective.ne hji, hsupp', hne.image _, ?_⟩
  rw [hinter, image_permPoint_hyperplaneInterior]

private lemma image_permPoint_lateralFaceInteriors (σ : Equiv.Perm (Fin 3)) {n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin 3))) :
    lateralFaceInteriors n (permPoint σ '' B) =
      (fun U ↦ permPoint σ '' U) '' lateralFaceInteriors n B := by
  ext V; constructor
  · intro hV
    have hV' := mem_lateralFaceInteriors_image_permPoint σ.symm hV
    rw [image_permPoint_involutive] at hV'
    exact ⟨permPoint σ.symm '' V, hV', by simpa using image_permPoint_involutive σ.symm V⟩
  · rintro ⟨U, hU, rfl⟩; exact mem_lateralFaceInteriors_image_permPoint σ hU

/-- Image of a finite family of subsets of $\mathbb{R}^3$ under the coordinate permutation
`permPoint σ`. -/
noncomputable def permConfig (σ : Equiv.Perm (Fin 3))
    (C : Finset (Set (EuclideanSpace ℝ (Fin 3)))) :
    Finset (Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  exact C.image (fun B ↦ permPoint σ '' B)

@[simp, grind =]
theorem mem_permConfig_iff (σ : Equiv.Perm (Fin 3))
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} {B : Set (EuclideanSpace ℝ (Fin 3))} :
    B ∈ permConfig σ C ↔ permPoint σ.symm '' B ∈ C := by
  classical
  rw [permConfig, Finset.mem_image]
  refine ⟨?_, fun h ↦
    ⟨permPoint σ.symm '' B, h, by simpa using image_permPoint_involutive σ.symm B⟩⟩
  rintro ⟨B₀, hB₀, rfl⟩; rwa [image_permPoint_involutive]

theorem card_permConfig (σ : Equiv.Perm (Fin 3))
    (C : Finset (Set (EuclideanSpace ℝ (Fin 3)))) :
    (permConfig σ C).card = C.card := by
  classical
  rw [permConfig, Finset.card_image_of_injective]
  exact fun _ _ h ↦ Set.image_injective.mpr (permPoint σ).injective h

private lemma image_permPoint_interior (σ : Equiv.Perm (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    permPoint σ '' interior S = interior (permPoint σ '' S) :=
  (permPoint σ).toHomeomorph.image_interior S

theorem isValidBeamConfig_permConfig (σ : Equiv.Perm (Fin 3)) {n : ℕ}
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} (hC : IsValidBeamConfig n C) :
    IsValidBeamConfig n (permConfig σ C) := by
  classical
  rcases hC with ⟨hPlaced, hDisj, hTouch⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B' hB'
    rw [permConfig, Finset.mem_image] at hB'
    rcases hB' with ⟨B, hB, rfl⟩
    exact isPlacedBeam_image_permPoint σ (hPlaced B hB)
  · intro B₁' h₁ B₂' h₂ hne
    rw [Finset.mem_coe, permConfig, Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨B₁, hB₁, rfl⟩
    rcases h₂ with ⟨B₂, hB₂, rfl⟩
    rw [← image_permPoint_interior, ← image_permPoint_interior]
    exact Set.disjoint_image_of_injective (permPoint σ).injective
      (hDisj hB₁ hB₂ fun h ↦ hne (congrArg _ h))
  · intro B' hB' V hV
    rw [permConfig, Finset.mem_image] at hB'
    rcases hB' with ⟨B, hB, rfl⟩
    rw [image_permPoint_lateralFaceInteriors] at hV
    rcases hV with ⟨U, hU, rfl⟩
    rcases hTouch B hB U hU with ⟨j, side, hsub⟩ | ⟨B₂, hB₂, hB₂ne, U₂, hU₂, p, hpU, hpU₂⟩
    · left
      exact ⟨σ j, side, image_permPoint_cubeFace σ n j side ▸ Set.image_mono hsub⟩
    · right
      refine ⟨permPoint σ '' B₂, ?_,
        fun h ↦ hB₂ne (Set.image_injective.mpr (permPoint σ).injective h),
        permPoint σ '' U₂, mem_lateralFaceInteriors_image_permPoint σ hU₂,
        permPoint σ p, ⟨p, hpU, rfl⟩, ⟨p, hpU₂, rfl⟩⟩
      rw [permConfig, Finset.mem_image]; exact ⟨B₂, hB₂, rfl⟩

end Papers.arxiv_2404_11639
