module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami, "On approximately
   Convex and Affine Sequences", arXiv:2406.15380 (v1), https://arxiv.org/abs/2406.15380v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Convex.Sequence.Interpolation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.AffineSequence
import TauCeti.Analysis.Convex.FourPoint

/-!
# Convex, Arithmetic, and Wright-Convex Sequences

This module formalizes under standard Lean axioms the foundational theory of convex, concave,
arithmetic, and Wright-convex real sequences (along with Wright-convex real functions on intervals)
from Angshuman R. Goswami, *On approximately Convex and Affine Sequences* (`arXiv:2406.15380v1`):

1. **Convex, concave, and arithmetic sequences**: definitions of `IsConvexSeq`, `IsConcaveSeq`,
   and `IsArithmeticSeq` on `ℕ → ℝ`, characterizations by monotonicity of consecutive differences
   and ordered difference inequalities, the identity `IsArithmeticSeq u ↔ IsConvexSeq u ∧
   IsConcaveSeq u`, and exact bridges to `TauCeti.IsConvexSeq` and piecewise-affine interpolation
   `TauCeti.linearInterpolate` on `[0, ∞)`.
2. **Wright convexity on real intervals**: definition of `IsWrightConvexOn`, four-point symmetric
   subinterval characterizations, and the implication `ConvexOn ℝ I f → IsWrightConvexOn I f`.
3. **Equivalence of sequential convexity and Wright convexity**: symmetric inward-step inequalities
   for convex sequences and the equivalence between sequential convexity and sequential Wright
   convexity in both `0`-indexed (`IsConvexSeq u ↔ IsWrightConvexSeq u`) and `1`-indexed
   (`IsConvexSeqPos u ↔ IsWrightConvexSeqPos u`) conventions, together with non-degenerate
   quadratic and concave witnesses.

## Main declarations

* Convex, concave, and arithmetic sequences: `IsConvexSeq`, `IsConcaveSeq`, `IsArithmeticSeq`,
  `isConvexSeq_iff_succ`, `isConcaveSeq_iff_succ`, `isConcaveSeq_iff_isConvexSeq_neg`,
  `isArithmeticSeq_iff_eq_add_mul_sub`, `isConvexSeq_iff_monotone_diff`,
  `isConvexSeq_iff_sub_le_sub`, `isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq`.
* Interpolation and height-sequence bridges: `isConvexSeq_iff_tauCeti_isConvexSeq`,
  `isConvexSeq_iff_convexOn_linearInterpolate`, `isConvexSeq_of_convexOn_Ici`.
* Functional Wright convexity: `IsWrightConvexOn`, `isWrightConvexOn_iff_four_point`,
  `isWrightConvexOn_iff_four_point_Icc`, `isWrightConvexOn_of_convexOn`.
* Sequential Wright convexity and step inequalities: `IsWrightConvexSeq`, `IsConvexSeqPos`,
  `IsWrightConvexSeqPos`, `isConvexSeqPos_iff_shift`, `isWrightConvexSeqPos_iff_shift`,
  `IsConvexSeq.add_step_le_add`, `IsConvexSeq.add_one_sub_one_le`,
  `IsConvexSeq.add_two_sub_two_le`, `IsConvexSeq.add_three_sub_three_le`,
  `IsConvexSeq.add_sub_le_add`, `isConvexSeq_iff_isWrightConvexSeq`,
  `isConvexSeqPos_iff_isWrightConvexSeqPos`.
* Concrete witnesses: `isConvexSeq_sq`, `isWrightConvexSeq_sq`, `not_isArithmeticSeq_sq`,
  `isConcaveSeq_neg_sq`, `not_isWrightConvexSeq_neg_sq`,
  `exists_isConvexSeqPos_not_isConvexSeq`.

## Source correspondence

Read against `main.tex` (`arXiv:2406.15380v1`):

* Introduction (Equation `(1)`, lines 120–130): `IsConvexSeq`, `IsConcaveSeq`, `IsArithmeticSeq`,
  `isConvexSeq_iff_sub_le_sub`, `isConvexSeq_iff_monotone_diff`,
  `isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq`.
* Introduction (lines 163–173): `IsWrightConvexOn`, `isWrightConvexOn_iff_four_point`,
  `isWrightConvexOn_iff_four_point_Icc`, `isWrightConvexOn_of_convexOn`.
* Introduction (lines 174–178) and Section 1, Theorem 1.5 (Equation `(12)`, lines 303–352):
  `IsWrightConvexSeq`,
  `IsConvexSeqPos`, `IsWrightConvexSeqPos`, `IsConvexSeq.add_step_le_add`,
  `IsConvexSeq.add_one_sub_one_le`, `IsConvexSeq.add_two_sub_two_le`,
  `IsConvexSeq.add_three_sub_three_le`, `IsConvexSeq.add_sub_le_add`,
  `isConvexSeq_iff_isWrightConvexSeq`, `isConvexSeqPos_iff_isWrightConvexSeqPos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15380

/-! ### Convex, concave, and arithmetic sequences -/

/-- A real sequence `u : ℕ → ℝ` is convex if `2 * u n ≤ u (n - 1) + u (n + 1)` holds for every
positive index `n ≥ 1`. -/
def IsConvexSeq (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 * u n ≤ u (n - 1) + u (n + 1)

/-- Unfolding characterization of `IsConvexSeq`. -/
theorem isConvexSeq_def (u : ℕ → ℝ) :
    IsConvexSeq u ↔ ∀ n : ℕ, 1 ≤ n → 2 * u n ≤ u (n - 1) + u (n + 1) :=
  Iff.rfl

@[simp, grind =]
theorem isConvexSeq_iff {u : ℕ → ℝ} :
    IsConvexSeq u ↔ ∀ n : ℕ, 1 ≤ n → 2 * u n ≤ u (n - 1) + u (n + 1) :=
  Iff.rfl

/-- Sequential convexity phrased without subtraction via shifted indices `n, n + 1, n + 2`. -/
theorem isConvexSeq_iff_succ {u : ℕ → ℝ} :
    IsConvexSeq u ↔ ∀ n : ℕ, 2 * u (n + 1) ≤ u n + u (n + 2) := by
  rw [isConvexSeq_def]
  constructor
  · intro hu n
    exact hu (n + 1) (by omega)
  · intro hu n hn
    cases n with
    | zero => omega
    | succ k => exact hu k

/-- A real sequence `u : ℕ → ℝ` is concave if `u (n - 1) + u (n + 1) ≤ 2 * u n` holds for every
positive index `n ≥ 1`. -/
def IsConcaveSeq (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → u (n - 1) + u (n + 1) ≤ 2 * u n

/-- Unfolding characterization of `IsConcaveSeq`. -/
theorem isConcaveSeq_def (u : ℕ → ℝ) :
    IsConcaveSeq u ↔ ∀ n : ℕ, 1 ≤ n → u (n - 1) + u (n + 1) ≤ 2 * u n :=
  Iff.rfl

@[simp, grind =]
theorem isConcaveSeq_iff {u : ℕ → ℝ} :
    IsConcaveSeq u ↔ ∀ n : ℕ, 1 ≤ n → u (n - 1) + u (n + 1) ≤ 2 * u n :=
  Iff.rfl

/-- Sequential concavity phrased via shifted indices `n, n + 1, n + 2`. -/
theorem isConcaveSeq_iff_succ {u : ℕ → ℝ} :
    IsConcaveSeq u ↔ ∀ n : ℕ, u n + u (n + 2) ≤ 2 * u (n + 1) := by
  rw [isConcaveSeq_def]
  constructor
  · intro hu n
    exact hu (n + 1) (by omega)
  · intro hu n hn
    cases n with
    | zero => omega
    | succ k => exact hu k

/-- A sequence `u` is concave if and only if its negation `-u` is convex. -/
theorem isConcaveSeq_iff_isConvexSeq_neg {u : ℕ → ℝ} :
    IsConcaveSeq u ↔ IsConvexSeq (-u) := by
  rw [isConcaveSeq_def, isConvexSeq_def]
  constructor
  · intro hu n hn
    have h := hu n hn
    simp only [Pi.neg_apply]
    linarith
  · intro hu n hn
    have h := hu n hn
    simp only [Pi.neg_apply] at h
    linarith

/-- Negating a sequence exchanges sequential convexity and concavity. -/
theorem isConvexSeq_neg_iff {u : ℕ → ℝ} :
    IsConvexSeq (-u) ↔ IsConcaveSeq u :=
  isConcaveSeq_iff_isConvexSeq_neg.symm

/-- A real sequence `u : ℕ → ℝ` is an arithmetic sequence (arithmetic progression) if there exist
initial term `a` and common difference `d` such that `u n = a + n * d` for all `n : ℕ`. -/
def IsArithmeticSeq (u : ℕ → ℝ) : Prop :=
  ∃ a d : ℝ, ∀ n : ℕ, u n = a + (n : ℝ) * d

/-- Unfolding characterization of `IsArithmeticSeq`. -/
theorem isArithmeticSeq_def (u : ℕ → ℝ) :
    IsArithmeticSeq u ↔ ∃ a d : ℝ, ∀ n : ℕ, u n = a + (n : ℝ) * d :=
  Iff.rfl

@[simp, grind =]
theorem isArithmeticSeq_iff {u : ℕ → ℝ} :
    IsArithmeticSeq u ↔ ∃ a d : ℝ, ∀ n : ℕ, u n = a + (n : ℝ) * d :=
  Iff.rfl

/-- A sequence `u` is arithmetic if and only if every term is recovered from `u 0` and the first
difference `u 1 - u 0` as `u n = u 0 + n * (u 1 - u 0)`. -/
theorem isArithmeticSeq_iff_eq_add_mul_sub {u : ℕ → ℝ} :
    IsArithmeticSeq u ↔ ∀ n : ℕ, u n = u 0 + (n : ℝ) * (u 1 - u 0) := by
  rw [isArithmeticSeq_def]
  constructor
  · rintro ⟨a, d, h⟩ n
    rw [h n, h 0, h 1]
    push_cast
    ring
  · intro h
    exact ⟨u 0, u 1 - u 0, h⟩

/-- Any affine sequence `n ↦ a + n * d` is an arithmetic sequence. -/
theorem isArithmeticSeq_affine (a d : ℝ) :
    IsArithmeticSeq (fun n : ℕ ↦ a + (n : ℝ) * d) :=
  ⟨a, d, fun _ ↦ rfl⟩

/-- Pointwise sum of two convex sequences is convex. -/
theorem IsConvexSeq.add {u v : ℕ → ℝ} (hu : IsConvexSeq u) (hv : IsConvexSeq v) :
    IsConvexSeq (u + v) := by
  rw [isConvexSeq_iff_succ] at hu hv ⊢
  intro n
  simp only [Pi.add_apply]
  linarith [hu n, hv n]

/-- Nonnegative scalar multiple of a convex sequence is convex. -/
theorem IsConvexSeq.smul {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : IsConvexSeq u) :
    IsConvexSeq (c • u) := by
  rw [isConvexSeq_iff_succ] at hu ⊢
  intro n
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hu n]

/-! ### Difference characterizations and arithmetic progressions -/

/-- A sequence `u` is convex if and only if its forward difference sequence `n ↦ u (n + 1) - u n`
is monotone nondecreasing on `ℕ`. -/
theorem isConvexSeq_iff_monotone_diff {u : ℕ → ℝ} :
    IsConvexSeq u ↔ Monotone (fun n : ℕ ↦ u (n + 1) - u n) := by
  rw [isConvexSeq_iff_succ]
  constructor
  · intro hu
    refine monotone_nat_of_le_succ fun n ↦ ?_
    linarith [hu n]
  · intro hm n
    have h := hm (Nat.le_succ n)
    dsimp only at h
    linarith

/-- A sequence `u` is convex if and only if `u i - u (i - 1) ≤ u j - u (j - 1)` holds for all
positive indices `1 ≤ i < j`. -/
theorem isConvexSeq_iff_sub_le_sub {u : ℕ → ℝ} :
    IsConvexSeq u ↔ ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → u i - u (i - 1) ≤ u j - u (j - 1) := by
  constructor
  · intro hu i j hi hij
    have hm : (fun n : ℕ ↦ u (n + 1) - u n) (i - 1) ≤ (fun n : ℕ ↦ u (n + 1) - u n) (j - 1) :=
      isConvexSeq_iff_monotone_diff.mp hu (by omega)
    dsimp only at hm
    have hi1 : i - 1 + 1 = i := by omega
    have hj1 : j - 1 + 1 = j := by omega
    rwa [hi1, hj1] at hm
  · intro h
    refine isConvexSeq_iff_succ.mpr fun n ↦ ?_
    have hn := h (i := n + 1) (j := n + 2) (by omega) (by omega)
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [Nat.add_sub_cancel, hsub] at hn
    linarith

/-- A sequence `u` is concave if and only if its forward difference sequence `n ↦ u (n + 1) - u n`
is antitone on `ℕ`. -/
theorem isConcaveSeq_iff_antitone_diff {u : ℕ → ℝ} :
    IsConcaveSeq u ↔ Antitone (fun n : ℕ ↦ u (n + 1) - u n) := by
  rw [isConcaveSeq_iff_isConvexSeq_neg, isConvexSeq_iff_monotone_diff]
  constructor
  · intro hm i j hij
    have h := hm hij
    simp only [Pi.neg_apply] at h
    linarith
  · intro ha i j hij
    have h := ha hij
    simp only [Pi.neg_apply]
    linarith

/-- A sequence is an arithmetic progression if and only if it is simultaneously convex and
concave. -/
theorem isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq {u : ℕ → ℝ} :
    IsArithmeticSeq u ↔ IsConvexSeq u ∧ IsConcaveSeq u := by
  constructor
  · rintro ⟨a, d, h⟩
    refine ⟨isConvexSeq_iff_succ.mpr fun n ↦ ?_, isConcaveSeq_iff_succ.mpr fun n ↦ ?_⟩ <;>
      · rw [h n, h (n + 1), h (n + 2)]
        push_cast
        linarith
  · rintro ⟨hconv, hconc⟩
    rw [isArithmeticSeq_iff_eq_add_mul_sub]
    have h2 : ∀ i : ℕ, u i + u (i + 2) = 2 • u (i + 1) := fun i ↦ by
      rw [two_nsmul]
      linarith [isConvexSeq_iff_succ.mp hconv i, isConcaveSeq_iff_succ.mp hconc i]
    intro n
    have hn := TauCeti.eq_add_nsmul_sub_of_add_eq_two_nsmul (N := n + 3)
      (fun i _ ↦ h2 i) n (by omega)
    rwa [nsmul_eq_mul] at hn

/-! ### Bridges to height sequences and piecewise-affine interpolation -/

/-- A real sequence `u : ℕ → ℝ` is convex if and only if its coercion `n ↦ (u n : WithTop ℝ)` is a
convex height sequence in `TauCeti.IsConvexSeq`. -/
theorem isConvexSeq_iff_tauCeti_isConvexSeq {u : ℕ → ℝ} :
    IsConvexSeq u ↔ TauCeti.IsConvexSeq (fun n : ℕ ↦ (u n : WithTop ℝ)) := by
  rw [isConvexSeq_iff_succ, TauCeti.isConvexSeq_iff_two_mul_le]
  constructor
  · intro hu
    refine ⟨⟨fun _ _ _ _ _ _ ↦ WithTop.coe_ne_top⟩, fun n _ _ ↦ ?_⟩
    simpa only [WithTop.untop₀_coe] using hu n
  · rintro ⟨-, hu⟩ n
    simpa only [WithTop.untop₀_coe] using hu n WithTop.coe_ne_top WithTop.coe_ne_top

/-- A real sequence `u : ℕ → ℝ` is convex if and only if its piecewise-affine interpolation
`TauCeti.linearInterpolate u` is convex on `[0, ∞)`. -/
theorem isConvexSeq_iff_convexOn_linearInterpolate {u : ℕ → ℝ} :
    IsConvexSeq u ↔ ConvexOn ℝ (Set.Ici (0 : ℝ)) (TauCeti.linearInterpolate u) := by
  rw [isConvexSeq_iff_tauCeti_isConvexSeq]
  have hdom : ∀ n : ℕ, ((u n : WithTop ℝ)) ≠ ⊤ ↔ 0 ≤ n := fun n ↦ by simp
  simpa only [Nat.cast_zero, WithTop.untop₀_coe] using
    (TauCeti.isConvexSeq_iff_convexOn_Ici (h := fun n : ℕ ↦ (u n : WithTop ℝ)) hdom)

/-- Sampling any function `g : ℝ → ℝ` convex on `[0, ∞)` at the natural numbers produces a convex
sequence. -/
theorem isConvexSeq_of_convexOn_Ici {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici (0 : ℝ)) g) :
    IsConvexSeq (fun n : ℕ ↦ g n) := by
  rw [isConvexSeq_iff_tauCeti_isConvexSeq]
  exact TauCeti.isConvexSeq_of_convexOn hg
    (fun n ↦ ⟨fun _ ↦ Nat.cast_nonneg n, fun _ ↦ WithTop.coe_ne_top⟩)
    (fun n _ ↦ by simp)

/-! ### Wright convexity of real functions on intervals -/

/-- A function `f : ℝ → ℝ` is Wright convex on `I : Set ℝ` if
`f (t * x + (1 - t) * y) + f ((1 - t) * x + t * y) ≤ f x + f y` holds for all `x, y ∈ I` and all
weights `t ∈ [0, 1]`. -/
def IsWrightConvexOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
    f (t * x + (1 - t) * y) + f ((1 - t) * x + t * y) ≤ f x + f y

/-- Unfolding characterization of `IsWrightConvexOn`. -/
theorem isWrightConvexOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsWrightConvexOn I f ↔
      ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t * x + (1 - t) * y) + f ((1 - t) * x + t * y) ≤ f x + f y :=
  Iff.rfl

@[simp, grind =]
theorem isWrightConvexOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsWrightConvexOn I f ↔
      ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t * x + (1 - t) * y) + f ((1 - t) * x + t * y) ≤ f x + f y :=
  Iff.rfl

private lemma wright_comb_of_four_point_le {I : Set ℝ} {f : ℝ → ℝ}
    (h4 : ∀ ⦃x u v y : ℝ⦄, x ∈ I → y ∈ I → x ≤ u → u ≤ v → v ≤ y → u + v = x + y →
      f u + f v ≤ f x + f y)
    {x y t : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t * x + (1 - t) * y) + f ((1 - t) * x + t * y) ≤ f x + f y := by
  obtain ⟨ht0, ht1⟩ := ht
  let a := t * x + (1 - t) * y
  let b := (1 - t) * x + t * y
  have hxa : x ≤ a := by
    have : 0 ≤ (1 - t) * (y - x) := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxy)
    dsimp [a]; linarith
  have hay : a ≤ y := by
    have : 0 ≤ t * (y - x) := mul_nonneg ht0 (sub_nonneg.mpr hxy)
    dsimp [a]; linarith
  have hxb : x ≤ b := by
    have : 0 ≤ t * (y - x) := mul_nonneg ht0 (sub_nonneg.mpr hxy)
    dsimp [b]; linarith
  have hby : b ≤ y := by
    have : 0 ≤ (1 - t) * (y - x) := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxy)
    dsimp [b]; linarith
  have hsum : a + b = x + y := by dsimp [a, b]; ring
  rcases le_total a b with hab | hba
  · exact h4 hx hy hxa hab hby hsum
  · have hb := h4 hx hy hxb hba hay (by linarith)
    linarith

/-- Four-point characterization of Wright convexity: `f` is Wright convex on `I` if and only if
`f u + f v ≤ f x + f y` whenever `x, y ∈ I` satisfy `x ≤ u ≤ v ≤ y` and `u + v = x + y`. -/
theorem isWrightConvexOn_iff_four_point {I : Set ℝ} {f : ℝ → ℝ} :
    IsWrightConvexOn I f ↔
      ∀ ⦃x u v y : ℝ⦄, x ∈ I → y ∈ I → x ≤ u → u ≤ v → v ≤ y → u + v = x + y →
        f u + f v ≤ f x + f y := by
  constructor
  · intro hf x u v y hx hy hxu huv hvy hsum
    rcases (hxu.trans (huv.trans hvy)).eq_or_lt with rfl | hxy
    · have hu : u = x := le_antisymm (huv.trans hvy) hxu
      have hv : v = x := le_antisymm hvy (hxu.trans huv)
      rw [hu, hv]
    · have hpos : 0 < y - x := sub_pos.mpr hxy
      have hne : y - x ≠ 0 := hpos.ne'
      let t : ℝ := (y - u) / (y - x)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (huv.trans hvy)) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hv : v = x + y - u := by linarith
      have hu_eq : t * x + (1 - t) * y = u := by
        dsimp [t]
        field_simp [hne]
        ring
      have hv_eq : (1 - t) * x + t * y = v := by
        rw [hv]
        dsimp [t]
        field_simp [hne]
        ring
      simpa only [hu_eq, hv_eq] using hf hx hy ⟨ht0, ht1⟩
  · intro h4 x y hx hy t ht
    rcases le_total x y with hxy | hyx
    · exact wright_comb_of_four_point_le h4 hx hy hxy ht
    · have h := wright_comb_of_four_point_le h4 hy hx hyx ht
      have h1 : t * y + (1 - t) * x = (1 - t) * x + t * y := add_comm _ _
      have h2 : (1 - t) * y + t * x = t * x + (1 - t) * y := add_comm _ _
      rw [h1, h2] at h
      linarith

/-- On a convex domain `I` (an interval in `ℝ`), `f` is Wright convex on `I` if and only if
`f u + f v ≤ f x + f y` for all nested closed intervals `[u, v] ⊆ [x, y] ⊆ I` with
`u + v = x + y`. -/
theorem isWrightConvexOn_iff_four_point_Icc {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) :
    IsWrightConvexOn I f ↔
      ∀ ⦃x u v y : ℝ⦄, Set.Icc x y ⊆ I → x ≤ u → u ≤ v → v ≤ y → u + v = x + y →
        f u + f v ≤ f x + f y := by
  rw [isWrightConvexOn_iff_four_point]
  constructor
  · intro hf x u v y hsub hxu huv hvy hsum
    have hxy : x ≤ y := hxu.trans (huv.trans hvy)
    exact hf (hsub ⟨le_refl x, hxy⟩) (hsub ⟨hxy, le_refl y⟩) hxu huv hvy hsum
  · intro h4 x u v y hx hy hxu huv hvy hsum
    have hsub : Set.Icc x y ⊆ I := fun z hz ↦ (convex_iff_ordConnected.mp hI).out hx hy hz
    exact h4 hsub hxu huv hvy hsum

/-- Every function convex on `I` is Wright convex on `I`. -/
theorem isWrightConvexOn_of_convexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    IsWrightConvexOn I f :=
  isWrightConvexOn_iff_four_point.mpr fun _ _ _ _ hx hy hxu huv hvy hsum ↦
    TauCeti.add_le_add_of_convexOn_of_add_eq hf hx hy hxu (huv.trans hvy) hsum

/-- Restriction of a Wright-convex function to a subset remains Wright convex. -/
theorem IsWrightConvexOn.mono {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsWrightConvexOn I f) (hJI : J ⊆ I) :
    IsWrightConvexOn J f :=
  fun _ _ hx hy _ ht ↦ hf (hJI hx) (hJI hy) ht

/-! ### Wright convexity of sequences and equivalence with sequential convexity -/

/-- A sequence `u : ℕ → ℝ` is Wright convex if `u q + u r ≤ u p + u s` holds for all indices
`p, q, r, s : ℕ` satisfying `p < q ≤ r < s` and `q + r = p + s`. -/
def IsWrightConvexSeq (u : ℕ → ℝ) : Prop :=
  ∀ ⦃p q r s : ℕ⦄, p < q → q ≤ r → r < s → q + r = p + s → u q + u r ≤ u p + u s

/-- Unfolding characterization of `IsWrightConvexSeq`. -/
theorem isWrightConvexSeq_def (u : ℕ → ℝ) :
    IsWrightConvexSeq u ↔
      ∀ ⦃p q r s : ℕ⦄, p < q → q ≤ r → r < s → q + r = p + s → u q + u r ≤ u p + u s :=
  Iff.rfl

@[simp, grind =]
theorem isWrightConvexSeq_iff {u : ℕ → ℝ} :
    IsWrightConvexSeq u ↔
      ∀ ⦃p q r s : ℕ⦄, p < q → q ≤ r → r < s → q + r = p + s → u q + u r ≤ u p + u s :=
  Iff.rfl

/-- Sequential convexity for `1`-indexed sequences `(u_n)_{n ≥ 1}`: the inequality
`2 * u n ≤ u (n - 1) + u (n + 1)` holds for all `n ≥ 2` (leaving `u 0` unconstrained). -/
def IsConvexSeqPos (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → 2 * u n ≤ u (n - 1) + u (n + 1)

/-- Unfolding characterization of `IsConvexSeqPos`. -/
theorem isConvexSeqPos_def (u : ℕ → ℝ) :
    IsConvexSeqPos u ↔ ∀ n : ℕ, 2 ≤ n → 2 * u n ≤ u (n - 1) + u (n + 1) :=
  Iff.rfl

@[simp, grind =]
theorem isConvexSeqPos_iff {u : ℕ → ℝ} :
    IsConvexSeqPos u ↔ ∀ n : ℕ, 2 ≤ n → 2 * u n ≤ u (n - 1) + u (n + 1) :=
  Iff.rfl

/-- `1`-indexed convexity of `u` is equivalent to `0`-indexed convexity of the shifted sequence
`k ↦ u (k + 1)`. -/
theorem isConvexSeqPos_iff_shift {u : ℕ → ℝ} :
    IsConvexSeqPos u ↔ IsConvexSeq (fun k : ℕ ↦ u (k + 1)) := by
  rw [isConvexSeqPos_def, isConvexSeq_def]
  constructor
  · intro hu k hk
    have h := hu (k + 1) (by omega)
    have hk1 : k - 1 + 1 = k := by omega
    simpa only [Nat.add_sub_cancel, hk1] using h
  · intro hu n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have hk1 : k - 1 + 1 = k := by omega
    simpa only [Nat.add_sub_cancel, hk1] using hu k hk

/-- Sequential Wright convexity for `1`-indexed sequences `(u_n)_{n ≥ 1}`: `u q + u r ≤ u p + u s`
holds for all positive indices `1 ≤ p < q ≤ r < s` with `q + r = p + s`. -/
def IsWrightConvexSeqPos (u : ℕ → ℝ) : Prop :=
  ∀ ⦃p q r s : ℕ⦄, 1 ≤ p → p < q → q ≤ r → r < s → q + r = p + s → u q + u r ≤ u p + u s

/-- Unfolding characterization of `IsWrightConvexSeqPos`. -/
theorem isWrightConvexSeqPos_def (u : ℕ → ℝ) :
    IsWrightConvexSeqPos u ↔
      ∀ ⦃p q r s : ℕ⦄, 1 ≤ p → p < q → q ≤ r → r < s → q + r = p + s →
        u q + u r ≤ u p + u s :=
  Iff.rfl

@[simp, grind =]
theorem isWrightConvexSeqPos_iff {u : ℕ → ℝ} :
    IsWrightConvexSeqPos u ↔
      ∀ ⦃p q r s : ℕ⦄, 1 ≤ p → p < q → q ≤ r → r < s → q + r = p + s →
        u q + u r ≤ u p + u s :=
  Iff.rfl

/-- `1`-indexed Wright convexity of `u` is equivalent to `0`-indexed Wright convexity of the
shifted sequence `k ↦ u (k + 1)`. -/
theorem isWrightConvexSeqPos_iff_shift {u : ℕ → ℝ} :
    IsWrightConvexSeqPos u ↔ IsWrightConvexSeq (fun k : ℕ ↦ u (k + 1)) := by
  rw [isWrightConvexSeqPos_def, isWrightConvexSeq_def]
  constructor
  · intro hu p q r s hpq hqr hrs hsum
    exact hu (p := p + 1) (q := q + 1) (r := r + 1) (s := s + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro hu p q r s hp hpq hqr hrs hsum
    have h := hu (p := p - 1) (q := q - 1) (r := r - 1) (s := s - 1)
      (by omega) (by omega) (by omega) (by omega)
    have hp1 : p - 1 + 1 = p := by omega
    have hq1 : q - 1 + 1 = q := by omega
    have hr1 : r - 1 + 1 = r := by omega
    have hs1 : s - 1 + 1 = s := by omega
    rwa [hp1, hq1, hr1, hs1] at h

/-- Symmetric inward step inequality for a convex sequence: when `p + (k + 1) ≤ s - (k + 1)`,
moving one unit inward from `p + k` and `s - k` does not increase the sum of sequence values. -/
theorem IsConvexSeq.add_step_le_add {u : ℕ → ℝ} (hu : IsConvexSeq u) {p s k : ℕ}
    (hks : p + (k + 1) ≤ s - (k + 1)) :
    u (p + k + 1) + u (s - k - 1) ≤ u (p + k) + u (s - k) := by
  have hm :
      (fun n : ℕ ↦ u (n + 1) - u n) (p + k) ≤ (fun n : ℕ ↦ u (n + 1) - u n) (s - k - 1) :=
    isConvexSeq_iff_monotone_diff.mp hu (by omega)
  dsimp only at hm
  have hs : s - k - 1 + 1 = s - k := by omega
  rw [hs] at hm
  linarith

/-- First inward step inequality `u (p + 1) + u (s - 1) ≤ u p + u s` for a convex sequence when
`p + 1 ≤ s - 1`. -/
theorem IsConvexSeq.add_one_sub_one_le {u : ℕ → ℝ} (hu : IsConvexSeq u) {p s : ℕ}
    (hps : p + 1 ≤ s - 1) :
    u (p + 1) + u (s - 1) ≤ u p + u s := by
  simpa using hu.add_step_le_add (p := p) (s := s) (k := 0) hps

/-- Second inward step inequality `u (p + 2) + u (s - 2) ≤ u (p + 1) + u (s - 1)` for a convex
sequence when `p + 2 ≤ s - 2`. -/
theorem IsConvexSeq.add_two_sub_two_le {u : ℕ → ℝ} (hu : IsConvexSeq u) {p s : ℕ}
    (hps : p + 2 ≤ s - 2) :
    u (p + 2) + u (s - 2) ≤ u (p + 1) + u (s - 1) := by
  have h := hu.add_step_le_add (p := p) (s := s) (k := 1) hps
  have hs : s - 1 - 1 = s - 2 := by omega
  simpa only [hs] using h

/-- Third inward step inequality `u (p + 3) + u (s - 3) ≤ u (p + 2) + u (s - 2)` for a convex
sequence when `p + 3 ≤ s - 3`. -/
theorem IsConvexSeq.add_three_sub_three_le {u : ℕ → ℝ} (hu : IsConvexSeq u) {p s : ℕ}
    (hps : p + 3 ≤ s - 3) :
    u (p + 3) + u (s - 3) ≤ u (p + 2) + u (s - 2) := by
  have h := hu.add_step_le_add (p := p) (s := s) (k := 2) hps
  have hs : s - 2 - 1 = s - 3 := by omega
  simpa only [hs] using h

/-- Multi-step symmetric inward chain for a convex sequence: `u (p + m) + u (s - m) ≤ u p + u s`
whenever `p + m ≤ s - m`. -/
theorem IsConvexSeq.add_sub_le_add {u : ℕ → ℝ} (hu : IsConvexSeq u) {p s m : ℕ}
    (hms : p + m ≤ s - m) :
    u (p + m) + u (s - m) ≤ u p + u s := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep := hu.add_step_le_add (p := p) (s := s) (k := k) hms
    have hprev := ih (by omega)
    have hp : p + (k + 1) = p + k + 1 := by omega
    have hs : s - (k + 1) = s - k - 1 := by omega
    rw [hp, hs]
    exact hstep.trans hprev

/-- For sequences on `ℕ`, ordinary sequential convexity and Wright convexity are equivalent. -/
theorem isConvexSeq_iff_isWrightConvexSeq {u : ℕ → ℝ} :
    IsConvexSeq u ↔ IsWrightConvexSeq u := by
  constructor
  · intro hu p q r s hpq hqr hrs hsum
    have hchain := hu.add_sub_le_add (p := p) (s := s) (m := q - p) (by omega)
    have hq : p + (q - p) = q := by omega
    have hr : s - (q - p) = r := by omega
    rwa [hq, hr] at hchain
  · intro hw n hn
    have h := hw (p := n - 1) (q := n) (r := n) (s := n + 1)
      (by omega) (le_refl n) (by omega) (by omega)
    linarith

/-- For `1`-indexed sequences `(u_n)_{n ≥ 1}`, sequential convexity (`IsConvexSeqPos`) and
sequential Wright convexity (`IsWrightConvexSeqPos`) are equivalent. -/
theorem isConvexSeqPos_iff_isWrightConvexSeqPos {u : ℕ → ℝ} :
    IsConvexSeqPos u ↔ IsWrightConvexSeqPos u := by
  rw [isConvexSeqPos_iff_shift, isWrightConvexSeqPos_iff_shift, isConvexSeq_iff_isWrightConvexSeq]

/-! ### Concrete non-degenerate witnesses -/

/-- The quadratic sequence `n ↦ (n : ℝ) ^ 2` is convex. -/
theorem isConvexSeq_sq : IsConvexSeq (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isConvexSeq_iff_succ.mpr fun n ↦ ?_
  have h : ((n : ℝ) ^ 2 + ((n + 2 : ℕ) : ℝ) ^ 2) - 2 * ((n + 1 : ℕ) : ℝ) ^ 2 = 2 := by
    push_cast
    ring
  linarith

/-- The quadratic sequence `n ↦ (n : ℝ) ^ 2` is Wright convex. -/
theorem isWrightConvexSeq_sq : IsWrightConvexSeq (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isConvexSeq_iff_isWrightConvexSeq.mp isConvexSeq_sq

/-- The quadratic sequence `n ↦ (n : ℝ) ^ 2` is not an arithmetic progression. -/
theorem not_isArithmeticSeq_sq : ¬ IsArithmeticSeq (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro h
  have h2 := isArithmeticSeq_iff_eq_add_mul_sub.mp h 2
  norm_num at h2

/-- The negated quadratic sequence `n ↦ -(n : ℝ) ^ 2` is concave. -/
theorem isConcaveSeq_neg_sq : IsConcaveSeq (fun n : ℕ ↦ -((n : ℝ) ^ 2)) :=
  isConcaveSeq_iff_isConvexSeq_neg.mpr (by simpa only [Pi.neg_def, neg_neg] using isConvexSeq_sq)

/-- The negated quadratic sequence `n ↦ -(n : ℝ) ^ 2` is not Wright convex. -/
theorem not_isWrightConvexSeq_neg_sq : ¬ IsWrightConvexSeq (fun n : ℕ ↦ -((n : ℝ) ^ 2)) := by
  intro h
  have h1 := h (p := 0) (q := 1) (r := 1) (s := 2) (by omega) (le_refl 1) (by omega) (by omega)
  norm_num at h1

/-- There exists a sequence that is `1`-indexed convex and `1`-indexed Wright convex on `{1, 2, …}`
without being `0`-indexed convex or arithmetic on `ℕ`. -/
theorem exists_isConvexSeqPos_not_isConvexSeq :
    ∃ u : ℕ → ℝ, IsConvexSeqPos u ∧ IsWrightConvexSeqPos u ∧
      ¬ IsConvexSeq u ∧ ¬ IsArithmeticSeq u := by
  have hpos : IsConvexSeqPos (fun n : ℕ ↦ if n = 0 then (-10 : ℝ) else (n : ℝ) ^ 2) := by
    refine isConvexSeqPos_iff_shift.mpr (isConvexSeq_iff_succ.mpr fun n ↦ ?_)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact isConvexSeq_iff_succ.mp isConvexSeq_sq (n + 1)
  refine ⟨fun n : ℕ ↦ if n = 0 then -10 else (n : ℝ) ^ 2, hpos,
    isConvexSeqPos_iff_isWrightConvexSeqPos.mp hpos, ?_, ?_⟩
  · intro hc
    have h0 := isConvexSeq_iff_succ.mp hc 0
    norm_num at h0
  · intro ha
    have h2 := isArithmeticSeq_iff_eq_add_mul_sub.mp ha 2
    norm_num at h2

end Papers.arxiv_2406_15380
