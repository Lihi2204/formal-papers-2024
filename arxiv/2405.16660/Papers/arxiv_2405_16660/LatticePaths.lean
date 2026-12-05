module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Segert, "A proof that HT is more
   likely to outnumber HH than vice versa in a sequence of n coin flips", arXiv:2405.16660,
   https://arxiv.org/abs/2405.16660v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2405_16660.Basic

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Colored Lattice Paths, Stanley's Diagonal Lemma, and the Lattice-Path Generating Function

This module formalizes the colored lattice-path proof of positivity for Simon Segert's
coin-flip win-probability differences (`arXiv:2405.16660v1`):

1. **Colored lattice paths**: finite step sets `S : Finset (ℕ × ℕ)` avoiding `(0, 0)`,
   color assignments `C : (ℕ × ℕ) → ℕ`, genuine path sequences `ColoredLatticePath S C`,
   endpoints `pathEndpoint`, finiteness of paths reaching `(a, b)`, path counts
   `latticePathCount S C a b` and `latticePathCountInt S C a b`, and their step-decomposition
   recurrences.
2. **Bivariate generating function (`lattice_gf`)**: formal and analytic bivariate generating
   function identities for `latticePathCount S C a b`.
3. **Stanley's diagonal lemma (`diag_gf`)**: formal algebraic diagonal extraction via
   `centralWeightedDelannoySeries 1 1 0` and complex-analytic diagonal generating function
   for `G(x, y) = 1 / (1 - x * f(x * y) - y * g(x * y) - h(x * y))` when `h(0) = 0`.
4. **Specialization to the coin-flip step set**: `segertStepSet = {(6, 5), (0, 1), (1, 1), (3, 3)}`
   with `segertColor`, establishing the diagonal generating function `2 * genFunc t + 1 / (1 - t)`
   on a neighborhood of `0`, exact values for `n ≤ 3`, and explicit combinatorial positivity
   witnesses `1 ≤ N(n, n)` for all `n` and `3 ≤ N(n, n)` for `n ≥ 3`.

## Main declarations

- `Papers.arxiv_2405_16660.ColoredStep`, `Papers.arxiv_2405_16660.ColoredLatticePath`,
  `Papers.arxiv_2405_16660.pathEndpoint`, `Papers.arxiv_2405_16660.coloredLatticePathsTo`,
  `Papers.arxiv_2405_16660.latticePathCount`, `Papers.arxiv_2405_16660.latticePathCountInt`,
  `Papers.arxiv_2405_16660.latticePathCount_eq_sum_filter`,
  `Papers.arxiv_2405_16660.latticePathCountInt_recurrence`
- `Papers.arxiv_2405_16660.latticeStepSeries`, `Papers.arxiv_2405_16660.latticeCountSeries`,
  `Papers.arxiv_2405_16660.one_sub_latticeStepSeries_mul_latticeCountSeries`,
  `Papers.arxiv_2405_16660.lattice_gf`, `Papers.arxiv_2405_16660.lattice_gf_of_small`
- `Papers.arxiv_2405_16660.bivarStepSeries`, `Papers.arxiv_2405_16660.bivarSeries`,
  `Papers.arxiv_2405_16660.bivarCoeff`, `Papers.arxiv_2405_16660.diagSeries`,
  `Papers.arxiv_2405_16660.diagSeries_sq_identity`,
  `Papers.arxiv_2405_16660.diag_gf_bivar`, `Papers.arxiv_2405_16660.diag_gf`
- `Papers.arxiv_2405_16660.segertStepSet`, `Papers.arxiv_2405_16660.segertColor`,
  `Papers.arxiv_2405_16660.latticeDiagGenerating_eq`,
  `Papers.arxiv_2405_16660.hasSum_genFunc_lattice`,
  `Papers.arxiv_2405_16660.hasFPowerSeriesAt_genFunc_lattice`,
  `Papers.arxiv_2405_16660.one_le_latticePathCount_segert`,
  `Papers.arxiv_2405_16660.three_le_latticePathCount_segert`

## Source correspondence

- `main.tex` (`arXiv:2405.16660v1`, Section 3.3):
  - Colored lattice path definitions: `ColoredStep`, `ColoredLatticePath`, `pathEndpoint`,
    `latticePathCount`, `latticePathCountInt`.
  - `\label{lattice_gf}`: `latticePathCount_eq_sum_filter`, `latticePathCountInt_recurrence`,
    `one_sub_latticeStepSeries_mul_latticeCountSeries`, `lattice_gf`.
  - `\label{diag_gf}` (Stanley): `bivarCoeff`, `diagSeries`, `diagSeries_sq_identity`,
    `diag_gf_bivar`, `diag_gf`.
  - `\label{lattice_thm}` (lattice-path generating function and combinatorial positivity):
    `segertStepSet`, `segertColor`, `latticeDiagGenerating_eq`, `hasSum_genFunc_lattice`,
    `hasFPowerSeriesAt_genFunc_lattice`, `one_le_latticePathCount_segert`,
    `three_le_latticePathCount_segert`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16660

open scoped BigOperators ENNReal Nat NNReal PowerSeries Topology

section ColoredLatticePaths

/-- A single colored lattice step from `S : Finset (ℕ × ℕ)` with color index `< C s`. -/
abbrev ColoredStep (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) : Type :=
  {p : (ℕ × ℕ) × ℕ // p.1 ∈ S ∧ p.2 < C p.1}

/-- A colored lattice path is a finite sequence of colored steps from `S`. -/
abbrev ColoredLatticePath (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) : Type :=
  List (ColoredStep S C)

/-- Finite set of all pairs `(s, c)` representing valid colored steps for `S` and `C`. -/
def coloredStepFinset (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (S ×ˢ Finset.range (S.sup C)).filter fun p ↦ p.1 ∈ S ∧ p.2 < C p.1

/-- Membership characterization for `coloredStepFinset`. -/
theorem mem_coloredStepFinset (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (p : (ℕ × ℕ) × ℕ) :
    p ∈ coloredStepFinset S C ↔ p.1 ∈ S ∧ p.2 < C p.1 := by
  rw [coloredStepFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨hp.1, lt_of_lt_of_le hp.2 (Finset.le_sup (f := C) hp.1)⟩, hp⟩⟩

/-- `ColoredStep S C` is finite. -/
instance instFintypeColoredStep (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) :
    Fintype (ColoredStep S C) :=
  Fintype.subtype (coloredStepFinset S C) (mem_coloredStepFinset S C)

/-- The endpoint of a colored lattice path in `ℕ × ℕ`, obtained by summing its step vectors. -/
def pathEndpoint {S : Finset (ℕ × ℕ)} {C : (ℕ × ℕ) → ℕ}
    (p : ColoredLatticePath S C) : ℕ × ℕ :=
  ((p.map fun x ↦ x.1.1.1).sum, (p.map fun x ↦ x.1.1.2).sum)

/-- Definitional unfolding of `pathEndpoint`. -/
theorem pathEndpoint_def {S : Finset (ℕ × ℕ)} {C : (ℕ × ℕ) → ℕ}
    (p : ColoredLatticePath S C) :
    pathEndpoint p = ((p.map fun x ↦ x.1.1.1).sum, (p.map fun x ↦ x.1.1.2).sum) := rfl

@[simp, grind =]
theorem pathEndpoint_nil {S : Finset (ℕ × ℕ)} {C : (ℕ × ℕ) → ℕ} :
    pathEndpoint ([] : ColoredLatticePath S C) = (0, 0) := rfl

@[simp, grind =]
theorem pathEndpoint_cons {S : Finset (ℕ × ℕ)} {C : (ℕ × ℕ) → ℕ}
    (x : ColoredStep S C) (p : ColoredLatticePath S C) :
    pathEndpoint (x :: p) = (x.1.1.1 + (pathEndpoint p).1, x.1.1.2 + (pathEndpoint p).2) := by
  simp [pathEndpoint]

@[simp]
theorem pathEndpoint_append {S : Finset (ℕ × ℕ)} {C : (ℕ × ℕ) → ℕ}
    (p q : ColoredLatticePath S C) :
    pathEndpoint (p ++ q) =
      ((pathEndpoint p).1 + (pathEndpoint q).1, (pathEndpoint p).2 + (pathEndpoint q).2) := by
  simp [pathEndpoint]

/-- When `(0, 0) ∉ S`, every step adds at least `1` to the coordinate sum, so path length is
bounded by the endpoint coordinate sum. -/
theorem length_le_pathEndpoint_sum {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S)
    {C : (ℕ × ℕ) → ℕ} (p : ColoredLatticePath S C) :
    p.length ≤ (pathEndpoint p).1 + (pathEndpoint p).2 := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have hx_ne : x.1.1 ≠ (0, 0) := fun h ↦ hS₀ (h ▸ x.2.1)
    have hx_pos : 1 ≤ x.1.1.1 + x.1.1.2 := by
      by_contra hlt; exact hx_ne (Prod.ext (by omega) (by omega))
    simp only [List.length_cons, pathEndpoint_cons]; omega

/-- Finset of all colored lattice paths of exact length `n`. -/
def coloredLatticePathsOfLength (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) :
    ℕ → Finset (ColoredLatticePath S C)
  | 0 => {[]}
  | n + 1 =>
    (Finset.univ : Finset (ColoredStep S C)).biUnion fun x ↦
      (coloredLatticePathsOfLength S C n).image (x :: ·)

/-- Membership in `coloredLatticePathsOfLength S C n` characterizes paths of length `n`. -/
theorem mem_coloredLatticePathsOfLength (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ)
    (n : ℕ) (p : ColoredLatticePath S C) :
    p ∈ coloredLatticePathsOfLength S C n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [coloredLatticePathsOfLength]
  | succ n ih =>
    simp only [coloredLatticePathsOfLength, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨x, q, hq, rfl⟩; simp [(ih q).mp hq]
    · intro hp; cases p with
      | nil => simp at hp
      | cons x q => exact ⟨x, q, (ih q).mpr (by simpa using hp), rfl⟩

/-- Finset of all colored lattice paths of length at most `a + b` ending at `(a, b)`. -/
def coloredLatticePathsTo (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (a b : ℕ) :
    Finset (ColoredLatticePath S C) :=
  ((Finset.range (a + b + 1)).biUnion (coloredLatticePathsOfLength S C)).filter
    fun p ↦ pathEndpoint p = (a, b)

/-- Membership characterization for `coloredLatticePathsTo` when `(0, 0) ∉ S`. -/
theorem mem_coloredLatticePathsTo {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S)
    (C : (ℕ × ℕ) → ℕ) {a b : ℕ} (p : ColoredLatticePath S C) :
    p ∈ coloredLatticePathsTo S C a b ↔ pathEndpoint p = (a, b) := by
  rw [coloredLatticePathsTo, Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨p.length, Finset.mem_range.mpr ?_,
    (mem_coloredLatticePathsOfLength S C p.length p).mpr rfl⟩, hp⟩⟩
  have hle := length_le_pathEndpoint_sum hS₀ p; rw [hp] at hle; omega

/-- When `(0, 0) ∉ S`, the set of colored lattice paths with endpoint `(a, b)` is finite. -/
theorem finite_setOf_pathEndpoint_eq {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S)
    (C : (ℕ × ℕ) → ℕ) (a b : ℕ) :
    {p : ColoredLatticePath S C | pathEndpoint p = (a, b)}.Finite := by
  have hset : {p : ColoredLatticePath S C | pathEndpoint p = (a, b)} =
      (coloredLatticePathsTo S C a b : Set (ColoredLatticePath S C)) := by
    ext p; simp [mem_coloredLatticePathsTo hS₀ C p]
  rw [hset]; exact Finset.finite_toSet _

/-- Number `N_{S, C}(a, b)` of colored lattice paths with endpoint `(a, b) ∈ ℕ × ℕ`. -/
noncomputable def latticePathCount (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (a b : ℕ) : ℕ :=
  {p : ColoredLatticePath S C | pathEndpoint p = (a, b)}.ncard

/-- Definitional unfolding of `latticePathCount`. -/
theorem latticePathCount_def (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (a b : ℕ) :
    latticePathCount S C a b = {p : ColoredLatticePath S C | pathEndpoint p = (a, b)}.ncard := rfl

/-- When `(0, 0) ∉ S`, `latticePathCount S C a b` equals `(coloredLatticePathsTo S C a b).card`. -/
theorem latticePathCount_eq_card {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S)
    (C : (ℕ × ℕ) → ℕ) (a b : ℕ) :
    latticePathCount S C a b = (coloredLatticePathsTo S C a b).card := by
  have hset : {p : ColoredLatticePath S C | pathEndpoint p = (a, b)} =
      (coloredLatticePathsTo S C a b : Set (ColoredLatticePath S C)) := by
    ext p; simp [mem_coloredLatticePathsTo hS₀ C p]
  rw [latticePathCount_def, hset, Set.ncard_coe_finset]

/-- Integer-indexed path count `N_{S, C}(a, b)` for `(a, b) ∈ ℤ × ℤ`, returning `0` whenever
`a < 0` or `b < 0`. -/
noncomputable def latticePathCountInt (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (a b : ℤ) : ℕ :=
  if 0 ≤ a ∧ 0 ≤ b then latticePathCount S C a.toNat b.toNat else 0

/-- Definitional unfolding of `latticePathCountInt`. -/
theorem latticePathCountInt_def (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (a b : ℤ) :
    latticePathCountInt S C a b =
      if 0 ≤ a ∧ 0 ≤ b then latticePathCount S C a.toNat b.toNat else 0 := rfl

@[simp, grind =]
theorem latticePathCountInt_ofNat (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (a b : ℕ) :
    latticePathCountInt S C a b = latticePathCount S C a b := by
  simp [latticePathCountInt_def]

@[simp]
theorem latticePathCountInt_of_neg_left (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ)
    {a : ℤ} (ha : a < 0) (b : ℤ) : latticePathCountInt S C a b = 0 := by
  rw [latticePathCountInt_def, ite_eq_right]; intro h; omega

@[simp]
theorem latticePathCountInt_of_neg_right (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ)
    (a : ℤ) {b : ℤ} (hb : b < 0) : latticePathCountInt S C a b = 0 := by
  rw [latticePathCountInt_def, ite_eq_right]; intro h; omega

/-- When `(0, 0) ∉ S`, the empty path is the unique colored lattice path ending at `(0, 0)`. -/
theorem latticePathCount_zero_zero {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S) (C : (ℕ × ℕ) → ℕ) :
    latticePathCount S C 0 0 = 1 := by
  rw [latticePathCount_eq_card hS₀]
  have hfin : coloredLatticePathsTo S C 0 0 = {[]} := by
    ext p; rw [mem_coloredLatticePathsTo hS₀ C p, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h ↦ by subst h; simp⟩
    have hlen := length_le_pathEndpoint_sum hS₀ p; rw [hp] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hfin, Finset.card_singleton]

/-- Step-decomposition recurrence for `latticePathCount` on `ℕ × ℕ` away from `(0, 0)`. -/
theorem latticePathCount_eq_sum_filter {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S)
    (C : (ℕ × ℕ) → ℕ) {a b : ℕ} (hab : (a, b) ≠ (0, 0)) :
    latticePathCount S C a b =
      ∑ s ∈ S.filter (fun s ↦ s.1 ≤ a ∧ s.2 ≤ b),
        C s * latticePathCount S C (a - s.1) (b - s.2) := by
  classical
  rw [latticePathCount_eq_card hS₀]
  let S' := S.filter fun s ↦ s.1 ≤ a ∧ s.2 ≤ b
  have e : (coloredLatticePathsTo S C a b) ≃
      Σ s : S', Fin (C s.1) × coloredLatticePathsTo S C (a - s.1.1) (b - s.1.2) :=
    { toFun := fun ⟨p, hp⟩ ↦ by
        have hp_end := (mem_coloredLatticePathsTo hS₀ C p).mp hp
        cases p with
        | nil => exact absurd (by simpa using hp_end.symm) hab
        | cons x q =>
          have hcons :
              (x.1.1.1 + (pathEndpoint q).1, x.1.1.2 + (pathEndpoint q).2) = (a, b) := by
            simpa [pathEndpoint_cons] using hp_end
          have h1 := congrArg Prod.fst hcons
          have h2 := congrArg Prod.snd hcons
          exact ⟨⟨x.1.1, Finset.mem_filter.mpr ⟨x.2.1, by omega, by omega⟩⟩,
            ⟨⟨x.1.2, x.2.2⟩, ⟨q, (mem_coloredLatticePathsTo hS₀ C q).mpr
              (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩⟩⟩
      invFun := fun ⟨⟨s, hs⟩, ⟨c, ⟨q, hq⟩⟩⟩ ↦ by
        have hs' : s ∈ S ∧ s.1 ≤ a ∧ s.2 ≤ b := by simpa [S'] using hs
        have hq' := (mem_coloredLatticePathsTo hS₀ C q).mp hq
        exact ⟨⟨(s, c.1), hs'.1, c.2⟩ :: q,
          (mem_coloredLatticePathsTo hS₀ C _).mpr (by
            rw [pathEndpoint_cons, hq']; dsimp; exact Prod.ext (by omega) (by omega))⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | nil => exact absurd (by simpa using ((mem_coloredLatticePathsTo hS₀ C []).mp hp).symm) hab
        | cons x q => rfl
      right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at hcard
  rw [hcard, Finset.univ_eq_attach,
    Finset.sum_attach S' fun s ↦ C s * (coloredLatticePathsTo S C (a - s.1) (b - s.2)).card]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [latticePathCount_eq_card hS₀]

/-- Full `ℤ × ℤ` recurrence for colored lattice path counts. -/
theorem latticePathCountInt_recurrence {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S)
    (C : (ℕ × ℕ) → ℕ) (a b : ℤ) :
    latticePathCountInt S C a b =
      (if a = 0 ∧ b = 0 then 1 else 0) +
        ∑ s ∈ S, C s * latticePathCountInt S C (a - s.1) (b - s.2) := by
  by_cases hneg : a < 0 ∨ b < 0
  · have hleft : latticePathCountInt S C a b = 0 := by
      rcases hneg with ha | hb
      · simp [ha]
      · simp [hb]
    have hsum : ∑ s ∈ S, C s * latticePathCountInt S C (a - s.1) (b - s.2) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rcases hneg with ha | hb
        · rw [latticePathCountInt_of_neg_left S C (by omega) (b - s.2), mul_zero]
        · rw [latticePathCountInt_of_neg_right S C (a - s.1) (by omega), mul_zero]
    rw [hleft, ite_eq_right (by omega), hsum, add_zero]
  · lift a to ℕ using (by omega); lift b to ℕ using (by omega)
    rw [latticePathCountInt_ofNat]
    by_cases hab0 : (a : ℤ) = 0 ∧ (b : ℤ) = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rw [latticePathCount_zero_zero hS₀ C, ite_eq_left ⟨rfl, rfl⟩]
      have hsum :
          ∑ s ∈ S, C s * latticePathCountInt S C ((0 : ℕ) - s.1) ((0 : ℕ) - s.2) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hs_pos : 0 < s.1 ∨ 0 < s.2 := by
            by_contra hle
            have hs0 : s = (0, 0) := Prod.ext (by omega) (by omega)
            rw [hs0] at hs; exact hS₀ hs
          rcases hs_pos with hs1 | hs2
          · rw [latticePathCountInt_of_neg_left S C (by omega), mul_zero]
          · rw [latticePathCountInt_of_neg_right S C _ (by omega), mul_zero]
      rw [hsum, add_zero]
    · have hab_nat : (a, b) ≠ (0, 0) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hab0 ⟨rfl, rfl⟩
      rw [ite_eq_right hab0, zero_add, latticePathCount_eq_sum_filter hS₀ C hab_nat]
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hle : s.1 ≤ a ∧ s.2 ≤ b
      · rw [ite_eq_left hle, show (a : ℤ) - s.1 = ((a - s.1 : ℕ) : ℤ) by omega,
          show (b : ℤ) - s.2 = ((b - s.2 : ℕ) : ℤ) by omega, latticePathCountInt_ofNat]
      · rw [ite_eq_right hle]
        rcases (by omega : a < s.1 ∨ b < s.2) with h1 | h2
        · rw [latticePathCountInt_of_neg_left S C (by omega), mul_zero]
        · rw [latticePathCountInt_of_neg_right S C _ (by omega), mul_zero]

end ColoredLatticePaths

section BivariateExponents

/-- Bivariate monomial exponent `e : Fin 2 →₀ ℕ` corresponding to `(a, b) : ℕ × ℕ`. -/
noncomputable def bivarExp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
theorem bivarExp_def (a b : ℕ) : bivarExp a b = Finsupp.single 0 a + Finsupp.single 1 b := rfl

@[simp] theorem bivarExp_apply_zero (a b : ℕ) : bivarExp a b 0 = a := by simp [bivarExp]
@[simp] theorem bivarExp_apply_one (a b : ℕ) : bivarExp a b 1 = b := by simp [bivarExp]
@[simp] theorem bivarExp_zero_zero : bivarExp 0 0 = 0 := by ext i; fin_cases i <;> simp

theorem bivarExp_eq_self (e : Fin 2 →₀ ℕ) : bivarExp (e 0) (e 1) = e := by
  ext i; fin_cases i <;> simp

theorem bivarExp_inj {a₁ b₁ a₂ b₂ : ℕ} : bivarExp a₁ b₁ = bivarExp a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
    fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

theorem bivarExp_add (a₁ b₁ a₂ b₂ : ℕ) :
    bivarExp a₁ b₁ + bivarExp a₂ b₂ = bivarExp (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp

theorem bivarExp_le_iff {a₁ b₁ a₂ b₂ : ℕ} :
    bivarExp a₁ b₁ ≤ bivarExp a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  rw [Finsupp.le_def]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h1, h2⟩ i ↦ by fin_cases i <;> simp [h1, h2]⟩

theorem bivarExp_sub {a₁ b₁ a₂ b₂ : ℕ} :
    bivarExp a₂ b₂ - bivarExp a₁ b₁ = bivarExp (a₂ - a₁) (b₂ - b₁) := by
  ext i; fin_cases i <;> simp

theorem bivarExp_degree (a b : ℕ) : (bivarExp a b).degree = a + b := by
  rw [Finsupp.degree_eq_weight_one]
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

end BivariateExponents

section SharedGeometricSeries

private lemma coeff_finset_sum_pow_zero_of_lt {S_Q : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S_Q)
    (w : (ℕ × ℕ) → ℂ) : ∀ d a b : ℕ, a + b < d →
      MvPowerSeries.coeff (bivarExp a b)
        ((∑ s ∈ S_Q, MvPowerSeries.monomial (bivarExp s.1 s.2) (w s)) ^ d) = 0 := by
  intro d; induction d with
  | zero => intro a b hab; omega
  | succ d ih =>
    intro a b hab
    rw [pow_succ', Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [MvPowerSeries.coeff_monomial_mul, bivarExp_le_iff]
    split_ifs with hle
    · have hs_pos : 1 ≤ s.1 + s.2 := by
        by_contra hlt
        have hs0 : s = (0, 0) := Prod.ext (by omega) (by omega)
        rw [hs0] at hs; exact hS₀ hs
      rw [bivarExp_sub, ih (a - s.1) (b - s.2) (by omega), mul_zero]
    · rfl

private lemma sum_norm_finset_pow_le {S_Q : Finset (ℕ × ℕ)} (w : (ℕ × ℕ) → ℂ) (x y : ℂ) :
    ∀ d : ℕ, ∀ U : Finset (ℕ × ℕ),
      ∑ p ∈ U, ‖MvPowerSeries.coeff (bivarExp p.1 p.2)
          ((∑ s ∈ S_Q, MvPowerSeries.monomial (bivarExp s.1 s.2) (w s)) ^ d)‖ *
          ‖x‖ ^ p.1 * ‖y‖ ^ p.2 ≤
        (∑ s ∈ S_Q, ‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2) ^ d := by
  set θ : ℝ := ∑ s ∈ S_Q, ‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2
  intro d; induction d with
  | zero =>
    intro U; rw [pow_zero]
    have hterm : ∀ p : ℕ × ℕ, ‖MvPowerSeries.coeff (bivarExp p.1 p.2)
        (1 : MvPowerSeries (Fin 2) ℂ)‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 =
        if p = (0, 0) then (1 : ℝ) else 0 := fun p ↦ by
      by_cases hp : p = (0, 0)
      · subst hp; simp
      · have hexp : bivarExp p.1 p.2 ≠ 0 := fun h ↦ hp <| Prod.ext
          (by simpa using congrArg (· 0) h) (by simpa using congrArg (· 1) h)
        classical rw [MvPowerSeries.coeff_one, ite_eq_right hexp, ite_eq_right hp]; simp
    simp_rw [hterm, Finset.sum_ite_eq']; split_ifs <;> norm_num
  | succ d ih =>
    intro U
    set Q : MvPowerSeries (Fin 2) ℂ := ∑ s ∈ S_Q, MvPowerSeries.monomial (bivarExp s.1 s.2) (w s)
    have hcoeff : ∀ p : ℕ × ℕ,
        ‖MvPowerSeries.coeff (bivarExp p.1 p.2) (Q ^ (d + 1))‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 ≤
          ∑ s ∈ S_Q, if s.1 ≤ p.1 ∧ s.2 ≤ p.2 then (‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2) *
            (‖MvPowerSeries.coeff (bivarExp (p.1 - s.1) (p.2 - s.2)) (Q ^ d)‖ *
              ‖x‖ ^ (p.1 - s.1) * ‖y‖ ^ (p.2 - s.2)) else 0 := fun p ↦ by
      rw [pow_succ', show Q = ∑ s ∈ S_Q, MvPowerSeries.monomial (bivarExp s.1 s.2) (w s) from rfl,
        Finset.sum_mul, map_sum]
      calc ‖∑ s ∈ S_Q, _‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2
          ≤ (∑ s ∈ S_Q, ‖MvPowerSeries.coeff (bivarExp p.1 p.2)
              (MvPowerSeries.monomial (bivarExp s.1 s.2) (w s) * Q ^ d)‖) *
              ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by gcongr; exact norm_sum_le _ _
        _ = ∑ s ∈ S_Q, _ := by
            simp only [Finset.sum_mul, MvPowerSeries.coeff_monomial_mul, bivarExp_le_iff]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            split_ifs with hle
            · rw [bivarExp_sub, norm_mul,
                show ‖x‖ ^ p.1 = ‖x‖ ^ s.1 * ‖x‖ ^ (p.1 - s.1) by
                  rw [← pow_add, Nat.add_sub_cancel' hle.1],
                show ‖y‖ ^ p.2 = ‖y‖ ^ s.2 * ‖y‖ ^ (p.2 - s.2) by
                  rw [← pow_add, Nat.add_sub_cancel' hle.2]]
              ring
            · simp
    calc ∑ p ∈ U, ‖MvPowerSeries.coeff (bivarExp p.1 p.2) (Q ^ (d + 1))‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2
        ≤ ∑ s ∈ S_Q, (‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2) *
            ∑ p ∈ U.filter (fun p ↦ s.1 ≤ p.1 ∧ s.2 ≤ p.2),
              ‖MvPowerSeries.coeff (bivarExp (p.1 - s.1) (p.2 - s.2)) (Q ^ d)‖ *
                ‖x‖ ^ (p.1 - s.1) * ‖y‖ ^ (p.2 - s.2) := by
          refine (Finset.sum_le_sum fun p _ ↦ hcoeff p).trans_eq ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum, ← Finset.sum_filter]
      _ ≤ ∑ s ∈ S_Q, (‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2) * θ ^ d := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hshift : ∑ p ∈ U.filter (fun p ↦ s.1 ≤ p.1 ∧ s.2 ≤ p.2),
                ‖MvPowerSeries.coeff (bivarExp (p.1 - s.1) (p.2 - s.2)) (Q ^ d)‖ *
                  ‖x‖ ^ (p.1 - s.1) * ‖y‖ ^ (p.2 - s.2) =
              ∑ q ∈ (U.filter (fun p ↦ s.1 ≤ p.1 ∧ s.2 ≤ p.2)).image
                  (fun p ↦ (p.1 - s.1, p.2 - s.2)),
                ‖MvPowerSeries.coeff (bivarExp q.1 q.2) (Q ^ d)‖ * ‖x‖ ^ q.1 * ‖y‖ ^ q.2 := by
            symm; refine Finset.sum_image fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
            have hp₁' := (Finset.mem_filter.mp hp₁).2; have hp₂' := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext (by have := congrArg Prod.fst heq; dsimp at this; omega)
              (by have := congrArg Prod.snd heq; dsimp at this; omega)
          gcongr; rw [hshift]; exact ih _
      _ = θ ^ (d + 1) := by rw [← Finset.sum_mul, pow_succ']

private lemma hasSum_inv_one_sub_of_finset_sum {S_Q : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S_Q)
    (w : (ℕ × ℕ) → ℂ) {x y : ℂ} (hxy : ∑ s ∈ S_Q, ‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2 < 1) :
    HasSum (fun p : ℕ × ℕ ↦ MvPowerSeries.coeff (bivarExp p.1 p.2)
        (MvPowerSeries.invOfUnit
          (1 - ∑ s ∈ S_Q, MvPowerSeries.monomial (bivarExp s.1 s.2) (w s)) 1) * x ^ p.1 * y ^ p.2)
      (1 / (1 - ∑ s ∈ S_Q, w s * x ^ s.1 * y ^ s.2)) := by
  classical
  set Q : MvPowerSeries (Fin 2) ℂ := ∑ s ∈ S_Q, MvPowerSeries.monomial (bivarExp s.1 s.2) (w s)
  set θ : ℝ := ∑ s ∈ S_Q, ‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2
  have hθ0 : 0 ≤ θ := Finset.sum_nonneg fun s _ ↦ by positivity
  let F : ℕ × (ℕ × ℕ) → ℂ := fun q ↦
    MvPowerSeries.coeff (bivarExp q.2.1 q.2.2) (Q ^ q.1) * x ^ q.2.1 * y ^ q.2.2
  have hF : Summable F := by
    refine (summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := (1 - θ)⁻¹) fun V ↦ ?_).of_norm
    let D := V.sup Prod.fst + 1; let U := V.image Prod.snd
    have hsub : V ⊆ Finset.range D ×ˢ U := fun q hq ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hq)),
        Finset.mem_image_of_mem _ hq⟩
    calc ∑ q ∈ V, ‖F q‖ ≤ ∑ q ∈ Finset.range D ×ˢ U, ‖F q‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ d ∈ Finset.range D, ∑ p ∈ U,
            ‖MvPowerSeries.coeff (bivarExp p.1 p.2) (Q ^ d)‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p _ ↦ by
            simp only [F, norm_mul, norm_pow]
      _ ≤ ∑ d ∈ Finset.range D, θ ^ d :=
          Finset.sum_le_sum fun d _ ↦ sum_norm_finset_pow_le w x y d U
      _ ≤ (1 - θ)⁻¹ := sum_le_hasSum _ (fun _ _ ↦ pow_nonneg hθ0 _)
          (hasSum_geometric_of_lt_one hθ0 hxy)
  let Q_poly : MvPolynomial (Fin 2) ℂ := ∑ s ∈ S_Q, MvPolynomial.monomial (bivarExp s.1 s.2) (w s)
  have hQ_coe : (Q_poly : MvPowerSeries (Fin 2) ℂ) = Q := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]; simp [Q]
  set z : ℂ := ∑ s ∈ S_Q, w s * x ^ s.1 * y ^ s.2
  have hz_norm : ‖z‖ < 1 := (norm_sum_le _ _).trans_lt (by
    simpa [norm_mul, norm_pow] using hxy)
  have hrow_sum : ∀ d : ℕ, (∑' p : ℕ × ℕ, F (d, p)) = z ^ d := fun d ↦ by
    let P_d : MvPolynomial (Fin 2) ℂ := Q_poly ^ d
    have hP_coe : (P_d : MvPowerSeries (Fin 2) ℂ) = Q ^ d := by simp [P_d, hQ_coe]
    let E_d : Finset (ℕ × ℕ) := P_d.support.image fun e ↦ (e 0, e 1)
    rw [tsum_eq_sum (s := E_d) (fun p hp ↦ by
      have hp_not : bivarExp p.1 p.2 ∉ P_d.support :=
        fun hmem ↦ hp (Finset.mem_image.mpr ⟨bivarExp p.1 p.2, hmem, by simp⟩)
      have hc0 : MvPowerSeries.coeff (bivarExp p.1 p.2) (Q ^ d) = 0 := by
        rw [← hP_coe, MvPolynomial.coeff_coe]; exact MvPolynomial.notMem_support_iff.mp hp_not
      simp [F, hc0])]
    have hE_eq : ∑ p ∈ E_d, F (d, p) = ∑ e ∈ P_d.support, P_d.coeff e * x ^ (e 0) * y ^ (e 1) := by
      rw [Finset.sum_image (fun e₁ _ e₂ _ heq ↦ by
        have h0 : e₁ 0 = e₂ 0 := congrArg Prod.fst heq
        have h1 : e₁ 1 = e₂ 1 := congrArg Prod.snd heq
        ext i; fin_cases i <;> [exact h0; exact h1])]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hcoe : MvPowerSeries.coeff (bivarExp (e 0) (e 1)) (Q ^ d) = P_d.coeff e := by
        rw [← hP_coe, MvPolynomial.coeff_coe, bivarExp_eq_self]
      simp [F, hcoe]
    have heval : MvPolynomial.eval ![x, y] P_d =
        ∑ e ∈ P_d.support, P_d.coeff e * x ^ (e 0) * y ^ (e 1) := by
      rw [MvPolynomial.eval_eq']
      exact Finset.sum_congr rfl fun e _ ↦ by simp [Fin.prod_univ_two, mul_assoc]
    have hQz : MvPolynomial.eval ![x, y] Q_poly = z := by
      simp [Q_poly, z, MvPolynomial.eval_monomial, Fin.prod_univ_two, mul_assoc]
    rw [hE_eq, ← heval]; simp [P_d, hQz]
  have hQ0 : MvPowerSeries.constantCoeff Q = 0 := by
    simp only [Q, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial_ne]
    intro h0
    have hs0 : s = (0, 0) := Prod.ext (by simpa using (congrArg (· 0) h0).symm)
      (by simpa using (congrArg (· 1) h0).symm)
    rw [hs0] at hs; exact hS₀ hs
  have hQ_subst : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero hQ0
  let geom : ℂ⟦X⟧ := PowerSeries.mk fun _ ↦ 1
  have hgeom : (1 - PowerSeries.X) * geom = 1 := by
    ext n; cases n with
    | zero => simp [geom, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n => simp [geom, sub_mul, PowerSeries.coeff_succ_X_mul]
  have hsubst_inv : (1 - Q) * PowerSeries.subst Q geom = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hQ_subst) hgeom
    simp only [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h
    exact h
  have hinv_eq : MvPowerSeries.invOfUnit (1 - Q) 1 = PowerSeries.subst Q geom :=
    (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hQ0])).mul_left_cancel
      ((MvPowerSeries.mul_invOfUnit (1 - Q) 1 (by simp [hQ0])).trans hsubst_inv.symm)
  have hcol_sum : ∀ p : ℕ × ℕ, (∑' d : ℕ, F (d, p)) =
      MvPowerSeries.coeff (bivarExp p.1 p.2) (MvPowerSeries.invOfUnit (1 - Q) 1) *
        x ^ p.1 * y ^ p.2 := fun p ↦ by
    have hfin : (∑' d : ℕ, F (d, p)) = ∑ d ∈ Finset.range (p.1 + p.2 + 1), F (d, p) := by
      refine tsum_eq_sum fun d hd ↦ ?_
      have hd' : p.1 + p.2 + 1 ≤ d := not_lt.mp (Finset.mem_range.not.mp hd)
      dsimp [F]
      rw [coeff_finset_sum_pow_zero_of_lt hS₀ w d p.1 p.2 hd', zero_mul, zero_mul]
    rw [hfin, hinv_eq, PowerSeries.coeff_subst hQ_subst geom (bivarExp p.1 p.2)]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (p.1 + p.2 + 1)) (fun d hd ↦ by
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
      exact hd (by
        dsimp [geom]
        rw [PowerSeries.coeff_mk, one_mul,
          coeff_finset_sum_pow_zero_of_lt hS₀ w d p.1 p.2 hnot]))]
    simp only [F, geom, PowerSeries.coeff_mk, one_smul, Finset.sum_mul]
  have htotal : (∑' q : ℕ × (ℕ × ℕ), F q) = 1 / (1 - z) := by
    rw [hF.tsum_prod]; simp_rw [hrow_sum]
    rw [(hasSum_geometric_of_norm_lt_one hz_norm).tsum_eq, one_div]
  have hhas : HasSum (fun p : ℕ × ℕ ↦ ∑' d : ℕ, F (d, p)) (1 / (1 - z)) := by
    rw [← htotal, ← Equiv.tsum_eq (Equiv.prodComm (ℕ × ℕ) ℕ) F]
    have hswap : (∑' q : (ℕ × ℕ) × ℕ, F q.swap) = ∑' p : ℕ × ℕ, ∑' d : ℕ, F (d, p) :=
      hF.prod_symm.tsum_prod
    rw [show (fun q : (ℕ × ℕ) × ℕ ↦ F (Equiv.prodComm (ℕ × ℕ) ℕ q)) =
        (fun q : (ℕ × ℕ) × ℕ ↦ F q.swap) from rfl, hswap]
    exact hF.prod_symm.prod.hasSum
  exact hhas.congr_fun fun p ↦ (hcol_sum p).symm

private lemma exists_radius_finset_norm_sum_lt_one {S_Q : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S_Q)
    (w : (ℕ × ℕ) → ℂ) : ∃ r : ℝ, 0 < r ∧ ∀ x y : ℂ, ‖x‖ < r → ‖y‖ < r →
      ∑ s ∈ S_Q, ‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2 < 1 := by
  let M : ℝ := ∑ s ∈ S_Q, ‖w s‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r, hr0, fun x y hx hy ↦ ?_⟩
  calc ∑ s ∈ S_Q, ‖w s‖ * ‖x‖ ^ s.1 * ‖y‖ ^ s.2
      ≤ ∑ s ∈ S_Q, ‖w s‖ * r := Finset.sum_le_sum fun s hs ↦ by
        have hs_pos : 1 ≤ s.1 + s.2 := by
          by_contra hlt
          have hs0 : s = (0, 0) := Prod.ext (by omega) (by omega)
          rw [hs0] at hs; exact hS₀ hs
        have hpow : ‖x‖ ^ s.1 * ‖y‖ ^ s.2 ≤ r := calc
          ‖x‖ ^ s.1 * ‖y‖ ^ s.2 ≤ r ^ s.1 * r ^ s.2 := by gcongr
          _ = r ^ (s.1 + s.2) := (pow_add r s.1 s.2).symm
          _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le ((min_le_left _ _).trans (by norm_num)) hs_pos
          _ = r := pow_one r
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = M * r := (Finset.sum_mul _ _ _).symm
    _ ≤ M * (1 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
    _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith

end SharedGeometricSeries

section LatticeGF

/-- Formal bivariate step polynomial `∑ s ∈ S, C s * X₀^s.1 * X₁^s.2` in `MvPowerSeries (Fin 2) R`.
-/
noncomputable def latticeStepSeries (R : Type*) [CommRing R]
    (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) : MvPowerSeries (Fin 2) R :=
  ∑ s ∈ S, MvPowerSeries.monomial (bivarExp s.1 s.2) (C s : R)

theorem latticeStepSeries_def (R : Type*) [CommRing R]
    (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) :
    latticeStepSeries R S C =
      ∑ s ∈ S, MvPowerSeries.monomial (bivarExp s.1 s.2) (C s : R) := rfl

/-- Constant coefficient of `latticeStepSeries` vanishes when `(0, 0) ∉ S`. -/
@[simp]
theorem constantCoeff_latticeStepSeries (R : Type*) [CommRing R]
    {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S) (C : (ℕ × ℕ) → ℕ) :
    MvPowerSeries.constantCoeff (latticeStepSeries R S C) = 0 := by
  rw [latticeStepSeries_def, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial_ne]
  intro h0
  have hs0 : s = (0, 0) := Prod.ext (by simpa using (congrArg (· 0) h0).symm)
    (by simpa using (congrArg (· 1) h0).symm)
  rw [hs0] at hs; exact hS₀ hs

/-- Formal bivariate generating series `∑ (a, b), N_{S, C}(a, b) X₀^a X₁^b`. -/
noncomputable def latticeCountSeries (R : Type*) [CommRing R]
    (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) : MvPowerSeries (Fin 2) R :=
  fun e ↦ (latticePathCount S C (e 0) (e 1) : R)

theorem latticeCountSeries_def (R : Type*) [CommRing R]
    (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) :
    latticeCountSeries R S C = fun e ↦ (latticePathCount S C (e 0) (e 1) : R) := rfl

@[simp]
theorem coeff_latticeCountSeries (R : Type*) [CommRing R]
    (S : Finset (ℕ × ℕ)) (C : (ℕ × ℕ) → ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (latticeCountSeries R S C) =
      (latticePathCount S C (e 0) (e 1) : R) := rfl

/-- Formal bivariate generating function identity in `MvPowerSeries (Fin 2) R`. -/
theorem one_sub_latticeStepSeries_mul_latticeCountSeries (R : Type*) [CommRing R]
    {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S) (C : (ℕ × ℕ) → ℕ) :
    (1 - latticeStepSeries R S C) * latticeCountSeries R S C = 1 := by
  classical
  ext e
  rw [sub_mul, one_mul, map_sub, latticeStepSeries_def, Finset.sum_mul, map_sum,
    coeff_latticeCountSeries]
  have hsum : ∑ s ∈ S, MvPowerSeries.coeff e
      (MvPowerSeries.monomial (bivarExp s.1 s.2) (C s : R) * latticeCountSeries R S C) =
      ∑ s ∈ S.filter (fun s ↦ s.1 ≤ e 0 ∧ s.2 ≤ e 1),
        (C s : R) * (latticePathCount S C (e 0 - s.1) (e 1 - s.2) : R) := by
    symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hle : s.1 ≤ e 0 ∧ s.2 ≤ e 1
    · have hle' : bivarExp s.1 s.2 ≤ e := by rw [← bivarExp_eq_self e, bivarExp_le_iff]; exact hle
      rw [ite_eq_left hle, MvPowerSeries.coeff_monomial_mul, ite_eq_left hle',
        coeff_latticeCountSeries]
      simp [bivarExp_apply_zero, bivarExp_apply_one]
    · have hle' : ¬ bivarExp s.1 s.2 ≤ e := by rw [← bivarExp_eq_self e, bivarExp_le_iff]; exact hle
      rw [ite_eq_right hle, MvPowerSeries.coeff_monomial_mul, ite_eq_right hle']
  rw [hsum]
  by_cases he0 : e = 0
  · subst he0
    simp only [Finsupp.coe_zero, Pi.zero_apply, latticePathCount_zero_zero hS₀ C, Nat.cast_one,
      MvPowerSeries.coeff_zero_one]
    have hf0 : S.filter (fun s ↦ s.1 ≤ 0 ∧ s.2 ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs hle
      have hs0 : s = (0, 0) := Prod.ext (by omega) (by omega)
      rw [hs0] at hs; exact hS₀ hs
    rw [hf0, Finset.sum_empty, sub_zero]
  · have hab : (e 0, e 1) ≠ (0, 0) := fun h ↦ by
      rcases Prod.mk.inj h with ⟨h0, h1⟩
      exact he0 (by ext i; fin_cases i <;> simp [h0, h1])
    have hrec := congrArg (Nat.cast (R := R)) (latticePathCount_eq_sum_filter hS₀ C hab)
    push_cast at hrec
    rw [hrec, sub_self, MvPowerSeries.coeff_one, ite_eq_right he0]

/-- Analytic bivariate generating function (`HasSum` form) for colored lattice paths whenever
`∑ s ∈ S, C s * ‖x‖^s.1 * ‖y‖^s.2 < 1`. -/
theorem lattice_gf {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S) (C : (ℕ × ℕ) → ℕ)
    {x y : ℂ} (hxy : ∑ s ∈ S, (C s : ℝ) * ‖x‖ ^ s.1 * ‖y‖ ^ s.2 < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (latticePathCount S C p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2)
      (1 / (1 - ∑ s ∈ S, (C s : ℂ) * x ^ s.1 * y ^ s.2)) := by
  have h := hasSum_inv_one_sub_of_finset_sum hS₀ (fun s ↦ (C s : ℂ))
    (by simpa [Complex.norm_natCast] using hxy)
  have hS0' : MvPowerSeries.constantCoeff (latticeStepSeries ℂ S C) = 0 :=
    constantCoeff_latticeStepSeries ℂ hS₀ C
  have heq : MvPowerSeries.invOfUnit
      (1 - ∑ s ∈ S, MvPowerSeries.monomial (bivarExp s.1 s.2) (C s : ℂ)) 1 =
      latticeCountSeries ℂ S C := by
    have hunit : IsUnit (1 - latticeStepSeries ℂ S C) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hS0', sub_zero]
      exact isUnit_one
    refine hunit.mul_left_cancel ?_
    rw [← latticeStepSeries_def, MvPowerSeries.mul_invOfUnit _ 1 (by
      rw [map_sub, map_one, hS0', sub_zero]; rfl),
      one_sub_latticeStepSeries_mul_latticeCountSeries ℂ hS₀ C]
  exact h.congr_fun fun p ↦ by
    rw [heq, coeff_latticeCountSeries, bivarExp_apply_zero, bivarExp_apply_one]

/-- Analytic bivariate generating function (`tsum` form) for colored lattice paths. -/
theorem lattice_gf_tsum {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S) (C : (ℕ × ℕ) → ℕ)
    {x y : ℂ} (hxy : ∑ s ∈ S, (C s : ℝ) * ‖x‖ ^ s.1 * ‖y‖ ^ s.2 < 1) :
    ∑' p : ℕ × ℕ, (latticePathCount S C p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2 =
      1 / (1 - ∑ s ∈ S, (C s : ℂ) * x ^ s.1 * y ^ s.2) :=
  (lattice_gf hS₀ C hxy).tsum_eq

/-- Analytic bivariate generating function on a uniform open polydisc
`{ (x, y) | ‖x‖ < r, ‖y‖ < r }` around `(0, 0)`. -/
theorem lattice_gf_of_small {S : Finset (ℕ × ℕ)} (hS₀ : (0, 0) ∉ S) (C : (ℕ × ℕ) → ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℂ, ‖x‖ < r → ‖y‖ < r →
      HasSum (fun p : ℕ × ℕ ↦ (latticePathCount S C p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2)
        (1 / (1 - ∑ s ∈ S, (C s : ℂ) * x ^ s.1 * y ^ s.2)) := by
  obtain ⟨r, hr0, hr⟩ := exists_radius_finset_norm_sum_lt_one hS₀ (fun s ↦ (C s : ℂ))
  exact ⟨r, hr0, fun x y hx hy ↦
    lattice_gf hS₀ C (by simpa [Complex.norm_natCast] using hr x y hx hy)⟩

end LatticeGF

section DiagonalGF

/-- The step series `X₀ * f(X₀ * X₁) + X₁ * g(X₀ * X₁) + h(X₀ * X₁)` in `MvPowerSeries (Fin 2) R`
for polynomials `f, g, h : Polynomial R`. -/
noncomputable def bivarStepSeries (R : Type*) [CommRing R]
    (f g h : Polynomial R) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.X 0 * Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) f +
    MvPowerSeries.X 1 * Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) g +
    Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) h

/-- Definitional unfolding of `bivarStepSeries`. -/
theorem bivarStepSeries_def (R : Type*) [CommRing R] (f g h : Polynomial R) :
    bivarStepSeries R f g h =
      MvPowerSeries.X 0 * Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) f +
        MvPowerSeries.X 1 * Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) g +
        Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) h := rfl

private theorem constantCoeff_aeval_polynomial {R : Type*} [CommRing R]
    {a : MvPowerSeries (Fin 2) R} (ha : MvPowerSeries.constantCoeff a = 0) (p : Polynomial R) :
    MvPowerSeries.constantCoeff (Polynomial.aeval a p) = p.eval 0 := by
  refine p.induction_on (fun r ↦ by simp [MvPowerSeries.algebraMap_apply])
    (fun p₁ p₂ h₁ h₂ ↦ by simp [h₁, h₂]) fun p₁ n h₁ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, pow_succ, ← mul_assoc,
    map_mul, Polynomial.aeval_X, ha, mul_zero]

/-- When `h.eval 0 = 0`, `bivarStepSeries R f g h` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_bivarStepSeries (R : Type*) [CommRing R]
    {f g h : Polynomial R} (hh : h.eval 0 = 0) :
    MvPowerSeries.constantCoeff (bivarStepSeries R f g h) = 0 := by
  rw [bivarStepSeries_def]
  simp only [map_add, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, zero_add]
  exact (constantCoeff_aeval_polynomial (by simp) h).trans hh

/-- Formal bivariate inverse series `(1 - x * f(x * y) - y * g(x * y) - h(x * y))⁻¹` in
`MvPowerSeries (Fin 2) R`. -/
noncomputable def bivarSeries (R : Type*) [CommRing R]
    (f g h : Polynomial R) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.invOfUnit (1 - bivarStepSeries R f g h) 1

/-- Definitional unfolding of `bivarSeries`. -/
theorem bivarSeries_def (R : Type*) [CommRing R] (f g h : Polynomial R) :
    bivarSeries R f g h = MvPowerSeries.invOfUnit (1 - bivarStepSeries R f g h) 1 := rfl

/-- Fundamental inverse relation `(1 - bivarStepSeries R f g h) * bivarSeries R f g h = 1`. -/
theorem one_sub_bivarStepSeries_mul_bivarSeries (R : Type*) [CommRing R]
    {f g h : Polynomial R} (hh : h.eval 0 = 0) :
    (1 - bivarStepSeries R f g h) * bivarSeries R f g h = 1 :=
  MvPowerSeries.mul_invOfUnit _ 1 (by simp [hh])

/-- Uniqueness of the formal inverse `bivarSeries R f g h` when `h.eval 0 = 0`. -/
theorem eq_bivarSeries_of_mul_eq_one {R : Type*} [CommRing R]
    {f g h : Polynomial R} (hh : h.eval 0 = 0) {S : MvPowerSeries (Fin 2) R}
    (hS : (1 - bivarStepSeries R f g h) * S = 1) :
    S = bivarSeries R f g h :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hh])).mul_left_cancel
    (hS.trans (one_sub_bivarStepSeries_mul_bivarSeries R hh).symm)

/-- Coefficient `[x^a y^b]` of `(1 - x * f(x * y) - y * g(x * y) - h(x * y))⁻¹`. -/
noncomputable def bivarCoeff {R : Type*} [CommRing R]
    (f g h : Polynomial R) (a b : ℕ) : R :=
  MvPowerSeries.coeff (bivarExp a b) (bivarSeries R f g h)

/-- Definitional unfolding of `bivarCoeff`. -/
theorem bivarCoeff_def {R : Type*} [CommRing R] (f g h : Polynomial R) (a b : ℕ) :
    bivarCoeff f g h a b = MvPowerSeries.coeff (bivarExp a b) (bivarSeries R f g h) := rfl

/-- Diagonal formal power series `∑ n, bivarCoeff f g h n n * X ^ n` in `R⟦X⟧`. -/
noncomputable def diagSeries {R : Type*} [CommRing R] (f g h : Polynomial R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ bivarCoeff f g h n n

/-- Definitional unfolding of `diagSeries`. -/
theorem diagSeries_def {R : Type*} [CommRing R] (f g h : Polynomial R) :
    diagSeries f g h = PowerSeries.mk fun n ↦ bivarCoeff f g h n n := rfl

@[simp, grind =]
theorem coeff_diagSeries {R : Type*} [CommRing R] (f g h : Polynomial R) (n : ℕ) :
    PowerSeries.coeff n (diagSeries f g h) = bivarCoeff f g h n n := PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_diagSeries {R : Type*} [CommRing R] (f g h : Polynomial R) :
    PowerSeries.constantCoeff (diagSeries f g h) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_diagSeries, bivarCoeff_def,
    bivarExp_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, bivarSeries_def,
    MvPowerSeries.constantCoeff_invOfUnit]
  simp

private lemma monomial_bivarExp_eq {R : Type*} [CommRing R] (a b : ℕ) (c : R) :
    MvPowerSeries.monomial (bivarExp a b) c =
      MvPowerSeries.C c * MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b := by
  rw [MvPowerSeries.monomial_eq', bivarExp_def,
    Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)]
  simp [Finsupp.prod_single_index, mul_assoc]

private theorem coeff_bivarExp_diag_mul_aeval {R : Type*} [CommRing R]
    (a b n : ℕ) (q : Polynomial R) :
    MvPowerSeries.coeff (bivarExp n n)
        (MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b *
          Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) q) =
      if a = b then PowerSeries.coeff n (PowerSeries.X ^ a * (q : R⟦X⟧)) else 0 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, Polynomial.coe_add, ih₁, ih₂]; split_ifs <;> simp
  | monomial m c =>
    have hmon : MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b *
          Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) (Polynomial.monomial m c) =
        MvPowerSeries.monomial (bivarExp (a + m) (b + m)) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, monomial_bivarExp_eq]
      ring
    have huni : PowerSeries.coeff n
          (PowerSeries.X ^ a * ((Polynomial.monomial m c : Polynomial R) : R⟦X⟧)) =
        if n = a + m then c else 0 := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X,
        show PowerSeries.X ^ a * (PowerSeries.C c * PowerSeries.X ^ m) =
          PowerSeries.C c * PowerSeries.X ^ (a + m) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    rw [hmon, huni]; classical
    simp only [MvPowerSeries.coeff_monomial, bivarExp_inj]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab, ite_eq_right]
      rintro ⟨h1, h2⟩; exact absurd (by omega : a = b) hab

private theorem coeff_bivarExp_diag_bivarStepSeries_pow {R : Type*} [CommRing R]
    (f g h : Polynomial R) (d n : ℕ) :
    MvPowerSeries.coeff (bivarExp n n) (bivarStepSeries R f g h ^ d) =
      ∑ k ∈ Finset.range (d / 2 + 1),
        (d.choose (2 * k) * (2 * k).choose k : R) *
          PowerSeries.coeff n
            ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ k * (h : R⟦X⟧) ^ (d - 2 * k)) := by
  set X₀ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
  set X₁ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
  set A := Polynomial.aeval (X₀ * X₁) f
  set B := Polynomial.aeval (X₀ * X₁) g
  set C := Polynomial.aeval (X₀ * X₁) h
  rw [bivarStepSeries_def, add_pow, map_sum]
  have hinner : ∀ i ∈ Finset.range (d + 1),
      MvPowerSeries.coeff (bivarExp n n)
          ((X₀ * A + X₁ * B) ^ i * C ^ (d - i) * ((d.choose i : ℕ) : MvPowerSeries (Fin 2) R)) =
        if 2 ∣ i then
          (d.choose i * i.choose (i / 2) : R) * PowerSeries.coeff n
            ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ (i / 2) * (h : R⟦X⟧) ^ (d - i))
        else 0 := fun i _ ↦ by
    rw [add_pow, Finset.sum_mul, Finset.sum_mul, map_sum]
    have hterm : ∀ j ∈ Finset.range (i + 1),
        MvPowerSeries.coeff (bivarExp n n)
            ((X₀ * A) ^ j * (X₁ * B) ^ (i - j) *
              ((i.choose j : ℕ) : MvPowerSeries (Fin 2) R) * C ^ (d - i) *
              ((d.choose i : ℕ) : MvPowerSeries (Fin 2) R)) =
          if j = i - j then (d.choose i * i.choose j : R) * PowerSeries.coeff n
            ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ j * (h : R⟦X⟧) ^ (d - i)) else 0 := by
      intro j _
      rw [show (X₀ * A) ^ j * (X₁ * B) ^ (i - j) *
            ((i.choose j : ℕ) : MvPowerSeries (Fin 2) R) * C ^ (d - i) *
            ((d.choose i : ℕ) : MvPowerSeries (Fin 2) R) =
          (d.choose i * i.choose j : ℕ) • (X₀ ^ j * X₁ ^ (i - j) *
            Polynomial.aeval (X₀ * X₁) (f ^ j * g ^ (i - j) * h ^ (d - i))) by
        simp only [A, B, C, map_mul, map_pow, mul_pow, nsmul_eq_mul, Nat.cast_mul]; ring]
      rw [map_nsmul, coeff_bivarExp_diag_mul_aeval, nsmul_eq_mul, Nat.cast_mul]
      split_ifs with hj
      · rw [← hj]; simp only [Polynomial.coe_mul, Polynomial.coe_pow, mul_pow, mul_assoc]
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hi : 2 ∣ i
    · obtain ⟨k, rfl⟩ := hi
      rw [Finset.sum_eq_single k (fun j hj hne ↦ ite_eq_right (by
        have hj' := Finset.mem_range.mp hj; omega))
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      rw [ite_eq_left (by omega), ite_eq_left (dvd_mul_right 2 k)]
      simp [show 2 * k / 2 = k by omega]
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_nbij' (· / 2) (2 * ·)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega)
    (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢; omega)
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
    (fun k _ ↦ by omega)
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; rw [show 2 * (i / 2) = i by omega])

private theorem coeff_mul_subst_eq_sum {R : Type*} [CommRing R]
    {a : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (B F : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (B * PowerSeries.subst a F) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (B * a ^ k) := by
  have ha_sub := PowerSeries.HasSubst.of_constantCoeff_zero ha
  let P : R⟦X⟧ :=
    ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k F) * PowerSeries.X ^ k
  have hdvd : PowerSeries.X ^ (n + 1) ∣ F - P := by
    rw [PowerSeries.X_pow_dvd_iff]; intro m hm
    rw [map_sub, map_sum, Finset.sum_eq_single m (fun k _ hne ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne.symm, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot)]
    simp
  obtain ⟨rem, hrem⟩ := hdvd
  have hF : F = P + PowerSeries.X ^ (n + 1) * rem := sub_eq_iff_eq_add'.mp hrem
  have hP_subst : PowerSeries.subst a P =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k F) * a ^ k := by
    simp only [P, ← PowerSeries.coe_substAlgHom ha_sub, map_sum, map_mul, map_pow,
      PowerSeries.substAlgHom_X]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← PowerSeries.algebraMap_eq, AlgHom.commutes]
  have hF_subst : PowerSeries.subst a F =
      PowerSeries.subst a P + a ^ (n + 1) * PowerSeries.subst a rem := by
    conv_lhs => rw [hF]
    rw [PowerSeries.subst_add ha_sub, PowerSeries.subst_mul ha_sub, PowerSeries.subst_pow ha_sub,
      PowerSeries.subst_X ha_sub]
  have hzero : PowerSeries.coeff n (B * (a ^ (n + 1) * PowerSeries.subst a rem)) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ha) (n + 1)) _) _)) n (Nat.lt_succ_self n)
  rw [hF_subst, mul_add, map_add, hzero, add_zero, hP_subst, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show B * (PowerSeries.C (PowerSeries.coeff k F) * a ^ k) =
      PowerSeries.C (PowerSeries.coeff k F) * (B * a ^ k) by ring, PowerSeries.coeff_C_mul]

private noncomputable def invOneSubPow (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun c ↦ ((m + c).choose m : R)

private theorem one_sub_X_pow_mul_invOneSubPow (R : Type*) [CommRing R] (m : ℕ) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (m + 1) * invOneSubPow R m = 1 := by
  induction m with
  | zero =>
    rw [pow_one]; ext c; cases c with
    | zero => simp [invOneSubPow, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ c => simp [invOneSubPow, sub_mul, PowerSeries.coeff_succ_X_mul]
  | succ m ih =>
    have hstep : (1 - PowerSeries.X : R⟦X⟧) * invOneSubPow R (m + 1) = invOneSubPow R m := by
      ext c; cases c with
      | zero => simp [invOneSubPow, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ c =>
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
        simp only [invOneSubPow, PowerSeries.coeff_mk]
        rw [show m + 1 + (c + 1) = (m + 1 + c) + 1 by omega, Nat.choose_succ_succ,
          Nat.cast_add, add_sub_cancel_right, show m + 1 + c = m + (c + 1) by omega]
    rw [pow_succ, mul_assoc, hstep, ih]

private lemma centralBinom_self_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 * i).choose i * (2 * (n - i)).choose (n - i) = 4 ^ n := by
  have h := congrArg (· * (4 : ℝ) ^ n) (Real.sum_range_centralBinomHalf_mul n)
  rw [one_mul, Finset.sum_mul] at h
  have h' : (∑ i ∈ Finset.range (n + 1),
      ((2 * i).choose i : ℝ) * ((2 * (n - i)).choose (n - i) : ℝ)) = (4 : ℝ) ^ n := by
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans h
    rw [Real.centralBinomHalf_def, Real.centralBinomHalf_def,
      Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    field_simp
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  exact_mod_cast h'

/-- **Algebraic form of Stanley's diagonal lemma**: over any commutative ring `R` with
`h.eval 0 = 0`, `((1 - h)^2 - 4 * X * f * g) * (diagSeries f g h)^2 = 1` in `R⟦X⟧`. -/
theorem diagSeries_sq_identity {R : Type*} [CommRing R]
    {f g h : Polynomial R} (hh : h.eval 0 = 0) :
    (((1 - h) ^ 2 - 4 * Polynomial.X * f * g : Polynomial R) : R⟦X⟧) *
      diagSeries f g h ^ 2 = 1 := by
  set H_ps : R⟦X⟧ := (h : R⟦X⟧)
  have hH0 : PowerSeries.constantCoeff H_ps = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, hh]
  have hH_subst := PowerSeries.HasSubst.of_constantCoeff_zero hH0
  let H_inv : R⟦X⟧ := PowerSeries.invOfUnit (1 - H_ps) 1
  have hH_inv : (1 - H_ps) * H_inv = 1 := PowerSeries.mul_invOfUnit (1 - H_ps) 1 (by simp [hH0])
  let U : R⟦X⟧ := PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧) * H_inv ^ 2
  have hU0 : PowerSeries.constantCoeff U = 0 := by simp [U]
  have hU_subst := PowerSeries.HasSubst.of_constantCoeff_zero hU0
  let CWD : R⟦X⟧ := PowerSeries.mk fun k ↦ ((2 * k).choose k : R)
  have hdiag_eq : diagSeries f g h = H_inv * PowerSeries.subst U CWD := by
    ext n; rw [coeff_diagSeries, bivarCoeff_def]
    set P : MvPowerSeries (Fin 2) R := bivarStepSeries R f g h
    have hP0 := constantCoeff_bivarStepSeries R (f := f) (g := g) hh
    have hP_subst := PowerSeries.HasSubst.of_constantCoeff_zero hP0
    let geom : R⟦X⟧ := PowerSeries.mk fun _ ↦ 1
    have hgeom : (1 - PowerSeries.X) * geom = 1 := by
      ext m; cases m with
      | zero => simp [geom, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ m => simp [geom, sub_mul, PowerSeries.coeff_succ_X_mul]
    have hsubst_inv : (1 - P) * PowerSeries.subst P geom = 1 := by
      have h' := congrArg (PowerSeries.substAlgHom hP_subst) hgeom
      simp only [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X,
        PowerSeries.coe_substAlgHom] at h'; exact h'
    rw [(eq_bivarSeries_of_mul_eq_one hh hsubst_inv).symm,
      PowerSeries.coeff_subst hP_subst geom (bivarExp n n)]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * n + 1)) (fun d hd ↦ by
      by_contra hnot; rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
      exact hd (by
        dsimp [geom]
        rw [PowerSeries.coeff_mk, one_mul,
          MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent
            (m := 1) (by rw [pow_one]; exact hP0) (by rw [bivarExp_degree]; omega)]))]
    simp only [geom, PowerSeries.coeff_mk, one_smul]
    simp_rw [coeff_bivarExp_diag_bivarStepSeries_pow]
    let T (k c : ℕ) : R := ((2 * k + c).choose (2 * k) * (2 * k).choose k : R) *
      PowerSeries.coeff n ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ k * H_ps ^ c)
    have hT_zero : ∀ k c : ℕ, n < k + c → T k c = 0 := fun k c hkc ↦ by
      have hdvd : PowerSeries.X ^ (k + c) ∣
          (PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ k * H_ps ^ c := by
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) k)
          (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hH0) c)
      dsimp [T]; rw [(PowerSeries.X_pow_dvd_iff.mp hdvd) n hkc, mul_zero]
    have hreidx : ∑ d ∈ Finset.range (2 * n + 1), ∑ k ∈ Finset.range (d / 2 + 1),
          (d.choose (2 * k) * (2 * k).choose k : R) * PowerSeries.coeff n
            ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ k * H_ps ^ (d - 2 * k)) =
        ∑ k ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), T k c := by
      let A₁ := (Finset.range (2 * n + 1)).sigma fun d ↦ Finset.range (d / 2 + 1)
      let B₁ := A₁.filter fun p ↦ p.2 + (p.1 - 2 * p.2) ≤ n
      let A₂ := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
      let B₂ := A₂.filter fun p ↦ p.1 + p.2 ≤ n
      have h1 : ∑ d ∈ Finset.range (2 * n + 1), ∑ k ∈ Finset.range (d / 2 + 1),
            (d.choose (2 * k) * (2 * k).choose k : R) * PowerSeries.coeff n
              ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ k * H_ps ^ (d - 2 * k)) =
          ∑ p ∈ B₁, T p.2 (p.1 - 2 * p.2) := by
        rw [Finset.sum_sigma' (Finset.range (2 * n + 1)) (fun d ↦ Finset.range (d / 2 + 1))
          (fun d k ↦ (d.choose (2 * k) * (2 * k).choose k : R) * PowerSeries.coeff n
            ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ k * H_ps ^ (d - 2 * k)))]
        symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
        by_cases hle : p.2 + (p.1 - 2 * p.2) ≤ n
        · rw [ite_eq_left hle]; dsimp [T]; rw [show 2 * p.2 + (p.1 - 2 * p.2) = p.1 by omega]
        · rw [ite_eq_right hle]
          have h0 := hT_zero p.2 (p.1 - 2 * p.2) (by omega)
          dsimp [T] at h0; rw [show 2 * p.2 + (p.1 - 2 * p.2) = p.1 by omega] at h0; exact h0.symm
      have h2 : ∑ k ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), T k c =
          ∑ p ∈ B₂, T p.1 p.2 := by
        rw [(Finset.sum_product' (Finset.range (n + 1)) (Finset.range (n + 1)) T).symm]
        symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hle : p.1 + p.2 ≤ n
        · rw [ite_eq_left hle]
        · rw [ite_eq_right hle, hT_zero p.1 p.2 (by omega)]
      rw [h1, h2]
      refine Finset.sum_nbij' (fun p ↦ (p.2, p.1 - 2 * p.2)) (fun q ↦ ⟨2 * q.1 + q.2, q.1⟩)
        (fun p hp ↦ by simp only [B₁, A₁, B₂, A₂, Finset.mem_filter, Finset.mem_sigma,
          Finset.mem_range, Finset.mem_product] at hp ⊢; omega)
        (fun q hq ↦ by simp only [B₁, A₁, B₂, A₂, Finset.mem_filter, Finset.mem_sigma,
          Finset.mem_range, Finset.mem_product] at hq ⊢; omega)
        (fun p hp ↦ by
          simp only [B₁, A₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
          exact Sigma.ext (by dsimp; omega) (by simp))
        (fun q _ ↦ Prod.ext rfl (by dsimp; omega)) (fun _ _ ↦ rfl)
    rw [hreidx]
    have hinner_c : ∀ k ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), T k c =
        ((2 * k).choose k : R) * PowerSeries.coeff n
          ((PowerSeries.X * (f : R⟦X⟧) * (g : R⟦X⟧)) ^ k * H_inv ^ (2 * k + 1)) := fun k _ ↦ by
      have hsubst_H : PowerSeries.subst H_ps (invOneSubPow R (2 * k)) = H_inv ^ (2 * k + 1) := by
        have hunit : IsUnit ((1 - H_ps) ^ (2 * k + 1)) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, map_sub, map_one, hH0, sub_zero,
            one_pow]
          exact isUnit_one
        refine hunit.mul_left_cancel ?_
        have h' := congrArg (PowerSeries.substAlgHom hH_subst)
          (one_sub_X_pow_mul_invOneSubPow R (2 * k))
        simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.substAlgHom_X,
          PowerSeries.coe_substAlgHom] at h'
        exact h'.trans (by rw [← mul_pow, hH_inv, one_pow])
      rw [← hsubst_H, coeff_mul_subst_eq_sum hH0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by
        simp only [T, invOneSubPow, PowerSeries.coeff_mk]; ring
    rw [Finset.sum_congr rfl hinner_c]; symm; rw [coeff_mul_subst_eq_sum hU0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcwd : PowerSeries.coeff k CWD = ((2 * k).choose k : R) := PowerSeries.coeff_mk k _
    rw [hcwd]; congr 1; simp only [U, mul_pow, ← pow_mul]; ring_nf
  rw [hdiag_eq, mul_pow]
  have hcwd_sq : (1 - 4 * U) * PowerSeries.subst U CWD ^ 2 = 1 := by
    have hbase : (1 - 4 * PowerSeries.X) * CWD ^ 2 = 1 := by
      have hsq : CWD ^ 2 = PowerSeries.mk fun n ↦ (4 : R) ^ n := by
        ext n; rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i CWD * PowerSeries.coeff j CWD), PowerSeries.coeff_mk]
        simpa [CWD, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using
          congrArg (Nat.cast (R := R)) (centralBinom_self_conv n)
      rw [hsq]; ext n; cases n with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ n =>
        rw [sub_mul, one_mul, mul_assoc, map_sub, ← map_ofNat PowerSeries.C 4,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; simp [pow_succ']
    simpa [map_mul, map_pow, map_sub, map_one, map_ofNat, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] using congrArg (PowerSeries.substAlgHom hU_subst) hbase
  have h4 : ((4 : Polynomial R) : R⟦X⟧) = 4 := by
    rw [← map_ofNat Polynomial.C 4, Polynomial.coe_C, map_ofNat]
  have hpoly : (((1 - h) ^ 2 - 4 * Polynomial.X * f * g : Polynomial R) : R⟦X⟧) * H_inv ^ 2 =
      1 - 4 * U := by
    simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_X, h4, U]
    rw [sub_mul, ← mul_pow, hH_inv, one_pow]; ring
  rw [← mul_assoc, hpoly, hcwd_sq]

/-- Over any commutative ring `R` in which `2` is invertible, `posSqrt` of the discriminant
series is the inverse of `diagSeries f g h`. -/
theorem posSqrt_mul_diagSeries {R : Type*} [CommRing R] [Invertible (2 : R)]
    {f g h : Polynomial R} (hh : h.eval 0 = 0) :
    PowerSeries.posSqrt (((1 - h) ^ 2 - 4 * Polynomial.X * f * g : Polynomial R) : R⟦X⟧) *
      diagSeries f g h = 1 := by
  set Q : R⟦X⟧ := (((1 - h) ^ 2 - 4 * Polynomial.X * f * g : Polynomial R) : R⟦X⟧)
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]; simp [hh]
  have hsq : (PowerSeries.posSqrt Q * diagSeries f g h) ^ 2 = 1 := by
    rw [mul_pow, PowerSeries.posSqrt_sq hQ0]; exact diagSeries_sq_identity hh
  have hunit : IsUnit (PowerSeries.posSqrt Q * diagSeries f g h + 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr <| by
      simp only [map_add, map_mul, map_one, PowerSeries.constantCoeff_posSqrt,
        constantCoeff_diagSeries, mul_one]
      simpa only [one_add_one_eq_two] using isUnit_of_invertible (2 : R)
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp (by linear_combination hsq))

/-- Analytic bivariate convergence of `bivarCoeff f g h` on a small polydisc around `(0, 0)`
over `ℂ` (`HasSum` form). -/
theorem diag_gf_bivar {f g h : Polynomial ℂ} (hh : h.eval 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℂ, ‖x‖ < r → ‖y‖ < r →
      HasSum (fun p : ℕ × ℕ ↦ bivarCoeff f g h p.1 p.2 * x ^ p.1 * y ^ p.2)
        (1 / (1 - x * f.eval (x * y) - y * g.eval (x * y) - h.eval (x * y))) := by
  classical
  let P_poly : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 * Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1) f +
      MvPolynomial.X 1 * Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1) g +
      Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1) h
  have hP_coe : (P_poly : MvPowerSeries (Fin 2) ℂ) = bivarStepSeries ℂ f g h := by
    have h1 : ∀ q : Polynomial ℂ,
        ((Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1) q : MvPolynomial (Fin 2) ℂ) :
          MvPowerSeries (Fin 2) ℂ) =
          Polynomial.aeval (MvPowerSeries.X 0 * MvPowerSeries.X 1) q := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial m c =>
        simp [← Polynomial.C_mul_X_pow_eq_monomial, MvPowerSeries.algebraMap_apply]
    simp [P_poly, bivarStepSeries_def, h1]
  let S_Q : Finset (ℕ × ℕ) := P_poly.support.image fun e ↦ (e 0, e 1)
  let w : (ℕ × ℕ) → ℂ := fun p ↦ P_poly.coeff (bivarExp p.1 p.2)
  have hS₀ : (0, 0) ∉ S_Q := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨e, he, he0⟩
    have hez : e = 0 := by
      ext i; fin_cases i <;> [exact congrArg Prod.fst he0; exact congrArg Prod.snd he0]
    subst hez
    have hc0 : P_poly.coeff 0 = 0 := by
      rw [← MvPolynomial.coeff_coe, hP_coe, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact constantCoeff_bivarStepSeries ℂ hh
    exact MvPolynomial.mem_support_iff.mp he hc0
  have h_inj : ∀ e₁ ∈ P_poly.support, ∀ e₂ ∈ P_poly.support,
      (e₁ 0, e₁ 1) = (e₂ 0, e₂ 1) → e₁ = e₂ := fun _ _ _ _ heq ↦ by
    have h0 := congrArg Prod.fst heq; have h1 := congrArg Prod.snd heq
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hP_fin : bivarStepSeries ℂ f g h =
      ∑ s ∈ S_Q, MvPowerSeries.monomial (bivarExp s.1 s.2) (w s) := by
    rw [← hP_coe]; dsimp only [S_Q]; rw [Finset.sum_image h_inj]
    conv_lhs => rw [P_poly.as_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [w, MvPolynomial.coe_monomial, bivarExp_eq_self]
  have heval_sum : ∀ x y : ℂ, ∑ s ∈ S_Q, w s * x ^ s.1 * y ^ s.2 =
      x * f.eval (x * y) + y * g.eval (x * y) + h.eval (x * y) := fun x y ↦ by
    have haeval : ∀ q : Polynomial ℂ,
        MvPolynomial.eval ![x, y] (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1) q) =
          q.eval (x * y) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | monomial m c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    have hpoly_val : MvPolynomial.eval ![x, y] P_poly =
        x * f.eval (x * y) + y * g.eval (x * y) + h.eval (x * y) := by simp [P_poly, haeval]
    rw [← hpoly_val, MvPolynomial.eval_eq']; dsimp only [S_Q]; rw [Finset.sum_image h_inj]
    exact Finset.sum_congr rfl fun e _ ↦ by
      simp [w, bivarExp_eq_self, Fin.prod_univ_two, mul_assoc]
  obtain ⟨r, hr0, hr⟩ := exists_radius_finset_norm_sum_lt_one hS₀ w
  refine ⟨r, hr0, fun x y hx hy ↦ ?_⟩
  have hsum := hasSum_inv_one_sub_of_finset_sum hS₀ w (hr x y hx hy)
  rw [← hP_fin, heval_sum x y] at hsum
  exact hsum.congr_fun (fun _ ↦ rfl) |>.trans_eq (by ring_nf)

private theorem taylorSeries_eval_polynomial_zero (p : Polynomial ℂ) :
    TauCeti.taylorSeries (fun t : ℂ ↦ p.eval t) 0 = (p : ℂ⟦X⟧) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hp₁ : AnalyticAt ℂ (fun t : ℂ ↦ p₁.eval t) 0 := AnalyticOnNhd.eval_polynomial p₁ 0 trivial
    have hp₂ : AnalyticAt ℂ (fun t : ℂ ↦ p₂.eval t) 0 := AnalyticOnNhd.eval_polynomial p₂ 0 trivial
    have hfun : (fun t : ℂ ↦ (p₁ + p₂).eval t) = (fun t ↦ p₁.eval t) + (fun t ↦ p₂.eval t) := by
      ext t; simp
    rw [hfun, TauCeti.taylorSeries_add hp₁ hp₂, ih₁, ih₂, Polynomial.coe_add]
  | monomial m c =>
    have hid : TauCeti.taylorSeries (fun t : ℂ ↦ t) 0 = PowerSeries.X := by
      simpa using (TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
    have hpow : TauCeti.taylorSeries (fun t : ℂ ↦ t ^ m) 0 = PowerSeries.X ^ m := by
      change TauCeti.taylorSeries ((fun t : ℂ ↦ t) ^ m) 0 = PowerSeries.X ^ m
      rw [TauCeti.taylorSeries_pow analyticAt_id m, hid]
    have hfun : (fun t : ℂ ↦ (Polynomial.monomial m c).eval t) =
        (fun _ ↦ c) * (fun t ↦ t ^ m) := by ext t; simp
    rw [hfun, TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.pow m),
      TauCeti.taylorSeries_const, hpow, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

/-- **Stanley's diagonal lemma (`diag_gf`)**: for polynomials `f, g, h : Polynomial ℂ` with
`h.eval 0 = 0`, the diagonal series `∑ n, bivarCoeff f g h n n * t^n` converges near `0` to
`1 / √((1 - h(t))^2 - 4 * t * f(t) * g(t))`. -/
theorem diag_gf {f g h : Polynomial ℂ} (hh : h.eval 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ →
      HasSum (fun n : ℕ ↦ bivarCoeff f g h n n * t ^ n)
        (1 / Complex.sqrt ((1 - h.eval t) ^ 2 - 4 * t * f.eval t * g.eval t)) := by
  let Q_poly : Polynomial ℂ := (1 - h) ^ 2 - 4 * Polynomial.X * f * g
  have hQ0 : Q_poly.eval 0 = 1 := by simp [Q_poly, hh]
  have hQ_an : AnalyticAt ℂ (fun t : ℂ ↦ Q_poly.eval t) 0 :=
    AnalyticOnNhd.eval_polynomial Q_poly 0 trivial
  have hsqrt_an : AnalyticAt ℂ (fun t : ℂ ↦ Complex.sqrt (Q_poly.eval t)) 0 := by
    change AnalyticAt ℂ (fun t : ℂ ↦ (Q_poly.eval t) ^ (2⁻¹ : ℂ)) 0
    exact hQ_an.cpow analyticAt_const (by rw [hQ0]; exact Complex.one_mem_slitPlane)
  let F : ℂ → ℂ := fun t ↦ 1 / Complex.sqrt (Q_poly.eval t)
  have hF_an : AnalyticAt ℂ F 0 :=
    analyticAt_const.div hsqrt_an (by rw [hQ0, Complex.sqrt_one]; exact one_ne_zero)
  have hF_sq : F * F * (fun t : ℂ ↦ Q_poly.eval t) =ᶠ[𝓝 0] 1 := by
    filter_upwards [hQ_an.continuousAt.eventually_ne (by rw [hQ0]; exact one_ne_zero)] with t ht
    have hsq : (Complex.sqrt (Q_poly.eval t)) ^ 2 = Q_poly.eval t :=
      Complex.cpow_ofNat_inv_pow (Q_poly.eval t) 2
    simp only [Pi.mul_apply, Pi.one_apply, F]
    rw [div_mul_div_comm, one_mul, ← sq, hsq, one_div_mul_cancel ht]
  have hT_eq : (Q_poly : ℂ⟦X⟧) * TauCeti.taylorSeries F 0 ^ 2 = 1 := by
    have ht2 := TauCeti.taylorSeries_congr hF_sq
    rw [TauCeti.taylorSeries_mul (hF_an.mul hF_an) hQ_an,
      TauCeti.taylorSeries_mul hF_an hF_an, ← sq, taylorSeries_eval_polynomial_zero,
      show (1 : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from rfl, TauCeti.taylorSeries_const, map_one] at ht2
    simpa [mul_comm] using ht2
  have hT0 : PowerSeries.constantCoeff (TauCeti.taylorSeries F 0) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    simp [F, hQ0]
  have hQ_unit : IsUnit (Q_poly : ℂ⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, hQ0]
    exact isUnit_one
  have hTD : TauCeti.taylorSeries F 0 = diagSeries f g h :=
    PowerSeries.eq_of_sq_eq_of_constantCoeff (by rw [hT0, constantCoeff_diagSeries])
      (by rw [hT0, mul_one]; norm_num)
      (hQ_unit.mul_left_cancel (hT_eq.trans (diagSeries_sq_identity hh).symm)) rfl
  obtain ⟨p, r, hp⟩ := hF_an
  obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℂ) hp.r_pos)
  refine ⟨δ, hδ0, fun t ht ↦ ?_⟩
  have ht_ball : t ∈ Metric.ball (0 : ℂ) δ := by rw [Metric.mem_ball, dist_zero_right]; exact ht
  have hhas := hp.hasSum (hδ_sub ht_ball)
  have hFt : F t = 1 / Complex.sqrt ((1 - h.eval t) ^ 2 - 4 * t * f.eval t * g.eval t) := by
    simp [F, Q_poly]
  rw [zero_add, hFt] at hhas
  refine hhas.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, mul_comm, ← hp.hasFPowerSeriesAt.coeff_taylorSeries n, hTD, coeff_diagSeries]

end DiagonalGF

section SegertLatticePaths

/-- Segert's step set `S = {(6, 5), (0, 1), (1, 1), (3, 3)}`. -/
def segertStepSet : Finset (ℕ × ℕ) := {(6, 5), (0, 1), (1, 1), (3, 3)}
theorem segertStepSet_def : segertStepSet = {(6, 5), (0, 1), (1, 1), (3, 3)} := rfl

/-- Color multiplicity assignment `C`: step `(3, 3)` has `2` colors and others have `1`. -/
def segertColor (s : ℕ × ℕ) : ℕ := if s = (3, 3) then 2 else 1
theorem segertColor_def (s : ℕ × ℕ) : segertColor s = if s = (3, 3) then 2 else 1 := rfl

@[simp] theorem segertColor_six_five : segertColor (6, 5) = 1 := by decide
@[simp] theorem segertColor_zero_one : segertColor (0, 1) = 1 := by decide
@[simp] theorem segertColor_one_one : segertColor (1, 1) = 1 := by decide
@[simp] theorem segertColor_three_three : segertColor (3, 3) = 2 := by decide
theorem zero_zero_notMem_segertStepSet : (0, 0) ∉ segertStepSet := by decide

/-- Every step in `segertStepSet` has at least `1` color under `segertColor`. -/
theorem one_le_segertColor : ∀ s ∈ segertStepSet, 1 ≤ segertColor s := by
  intro s _; rw [segertColor_def]; split_ifs <;> omega

/-- Polynomial `f(t) = t^5` in Stanley's diagonal instantiation for `segertStepSet`. -/
noncomputable def segertF : Polynomial ℂ := Polynomial.X ^ 5
/-- Polynomial `g(t) = 1` in Stanley's diagonal instantiation for `segertStepSet`. -/
noncomputable def segertG : Polynomial ℂ := 1
/-- Polynomial `h(t) = 2t^3 + t` in Stanley's diagonal instantiation for `segertStepSet`. -/
noncomputable def segertH : Polynomial ℂ := 2 * Polynomial.X ^ 3 + Polynomial.X

theorem segertF_def : segertF = Polynomial.X ^ 5 := rfl
theorem segertG_def : segertG = 1 := rfl
theorem segertH_def : segertH = 2 * Polynomial.X ^ 3 + Polynomial.X := rfl
@[simp] theorem segertH_eval_zero : segertH.eval 0 = 0 := by simp [segertH_def]

/-- Algebraic discriminant identity for Segert's step set. -/
theorem segert_disc_eq (t : ℂ) :
    (1 - segertH.eval t) ^ 2 - 4 * t * segertF.eval t * segertG.eval t =
      (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := by
  simp only [segertF_def, segertG_def, segertH_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]; ring

/-- The bivariate step polynomial for `(segertF, segertG, segertH)` matches `latticeStepSeries`. -/
theorem bivarStepSeries_segert_eq :
    bivarStepSeries ℂ segertF segertG segertH = latticeStepSeries ℂ segertStepSet segertColor := by
  rw [bivarStepSeries_def, latticeStepSeries_def, segertStepSet_def, segertF_def, segertG_def,
    segertH_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [segertColor_six_five, segertColor_zero_one, segertColor_one_one,
    segertColor_three_three, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul, map_pow, map_one,
    map_ofNat, Polynomial.aeval_X, monomial_bivarExp_eq]; ring

/-- Equality between Stanley's bivariate coefficients and colored lattice path counts. -/
theorem bivarCoeff_segert_eq (a b : ℕ) :
    bivarCoeff segertF segertG segertH a b =
      (latticePathCount segertStepSet segertColor a b : ℂ) := by
  have heq : latticeCountSeries ℂ segertStepSet segertColor =
      bivarSeries ℂ segertF segertG segertH :=
    eq_bivarSeries_of_mul_eq_one segertH_eval_zero <| by
      rw [bivarStepSeries_segert_eq]
      exact one_sub_latticeStepSeries_mul_latticeCountSeries ℂ
        zero_zero_notMem_segertStepSet segertColor
  rw [bivarCoeff_def, ← heq, coeff_latticeCountSeries, bivarExp_apply_zero, bivarExp_apply_one]

/-- Diagonal generating function for `segertStepSet`: on a neighborhood of `0`,
`∑ n, N_{S, C}(n, n) * t^n = 2 * genFunc t + 1 / (1 - t)`. -/
theorem latticeDiagGenerating_eq :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ →
      HasSum (fun n : ℕ ↦ (latticePathCount segertStepSet segertColor n n : ℂ) * t ^ n)
        (2 * genFunc t + 1 / (1 - t)) := by
  obtain ⟨δ, hδ0, hδ⟩ := diag_gf segertH_eval_zero (f := segertF) (g := segertG)
  refine ⟨δ, hδ0, fun t ht ↦ ?_⟩
  have h := hδ t ht; simp_rw [bivarCoeff_segert_eq, segert_disc_eq] at h
  have hrhs : 1 / Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)) =
      2 * genFunc t + 1 / (1 - t) := by
    rw [genFunc_def, show 1 / (2 * Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) =
        (1 / 2) * (1 / Complex.sqrt ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) by
      rw [one_div_mul_one_div],
      show 1 / (2 * (1 - t)) = (1 / 2) * (1 / (1 - t)) by rw [one_div_mul_one_div]]; ring
  rwa [hrhs] at h

/-- Complex `HasSum` expansion of `genFunc t` in terms of `latticePathCount segertStepSet`. -/
theorem hasSum_genFunc_lattice :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ →
      HasSum (fun n : ℕ ↦ (((latticePathCount segertStepSet segertColor n n : ℂ) - 1) / 2) * t ^ n)
        (genFunc t) := by
  obtain ⟨δ, hδ0, hδ⟩ := latticeDiagGenerating_eq
  refine ⟨min δ 1, lt_min hδ0 one_pos, fun t ht ↦ ?_⟩
  have h1 := hδ t (lt_of_lt_of_le ht (min_le_left _ _))
  have h2 : HasSum (fun n : ℕ ↦ (1 : ℂ) * t ^ n) (1 / (1 - t)) := by
    simpa [one_div] using hasSum_geometric_of_norm_lt_one (lt_of_lt_of_le ht (min_le_right _ _))
  have hsub := (h1.sub h2).div_const 2
  rw [show (2 * genFunc t + 1 / (1 - t) - 1 / (1 - t)) / 2 = genFunc t by ring] at hsub
  exact hsub.congr_fun fun _ ↦ by ring

/-- Formal multilinear power series expansion of `genFunc` at `0` in terms of
`latticePathCount segertStepSet segertColor n n`. -/
theorem hasFPowerSeriesAt_genFunc_lattice :
    HasFPowerSeriesAt genFunc
      (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ ((latticePathCount segertStepSet segertColor n n : ℂ) - 1) / 2) 0 := by
  obtain ⟨δ, hδ0, hδ⟩ := hasSum_genFunc_lattice
  let r : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hr_pos : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr (half_pos hδ0)
  have hr_lt : (r : ℝ) < δ := half_lt_self hδ0
  let p := FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ ((latticePathCount segertStepSet segertColor n n : ℂ) - 1) / 2
  have hsum_r := hδ (r : ℂ) (by
    simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hr_lt)
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_eventually_le 1 ?_
    have htend : Filter.Tendsto (fun n ↦ ‖p n‖ * (r : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Real.norm_of_nonneg r.coe_nonneg] using hsum_r.summable.tendsto_atTop_zero.norm
    exact (htend.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun n hn ↦
      le_of_lt (by simpa [Real.dist_eq, abs_of_nonneg (by positivity :
        0 ≤ ‖p n‖ * (r : ℝ) ^ n)] using hn)
  refine ⟨(r : ℝ≥0∞), hrad, hr_pos, fun {y} hy ↦ ?_⟩
  have hy_lt : ‖y‖ < δ := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy
    exact lt_trans (by simpa [← NNReal.coe_lt_coe] using hy) hr_lt
  rw [zero_add]
  refine (hδ y hy_lt).congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- Every diagonal position `(n, n)` is reachable by repeating `(1, 1)` `n` times. -/
theorem one_le_latticePathCount_segert (n : ℕ) :
    1 ≤ latticePathCount segertStepSet segertColor n n := by
  rw [latticePathCount_eq_card zero_zero_notMem_segertStepSet]
  let step11 : ColoredStep segertStepSet segertColor := ⟨((1, 1), 0), by decide, by simp⟩
  let p₀ : ColoredLatticePath segertStepSet segertColor := List.replicate n step11
  exact Finset.card_pos.mpr ⟨p₀, (mem_coloredLatticePathsTo zero_zero_notMem_segertStepSet
    segertColor p₀).mpr (by simp [p₀, pathEndpoint_def, step11])⟩

/-- Combinatorial positivity witness: for every `n ≥ 3`, there are at least `3` distinct colored
lattice paths in `(segertStepSet, segertColor)` ending at `(n, n)`. -/
theorem three_le_latticePathCount_segert {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ latticePathCount segertStepSet segertColor n n := by
  rw [latticePathCount_eq_card zero_zero_notMem_segertStepSet]
  let step11 : ColoredStep segertStepSet segertColor := ⟨((1, 1), 0), by decide, by simp⟩
  let step33_0 : ColoredStep segertStepSet segertColor := ⟨((3, 3), 0), by decide, by simp⟩
  let step33_1 : ColoredStep segertStepSet segertColor := ⟨((3, 3), 1), by decide, by simp⟩
  let p₀ : ColoredLatticePath segertStepSet segertColor := List.replicate n step11
  let p₁ : ColoredLatticePath segertStepSet segertColor := step33_0 :: List.replicate (n - 3) step11
  let p₂ : ColoredLatticePath segertStepSet segertColor := step33_1 :: List.replicate (n - 3) step11
  have hrep : pathEndpoint (List.replicate (n - 3) step11) = (n - 3, n - 3) := by
    simp [pathEndpoint_def, step11]
  have hp₀ : p₀ ∈ coloredLatticePathsTo segertStepSet segertColor n n :=
    (mem_coloredLatticePathsTo zero_zero_notMem_segertStepSet segertColor p₀).mpr
      (by simp [p₀, pathEndpoint_def, step11])
  have hp₁ : p₁ ∈ coloredLatticePathsTo segertStepSet segertColor n n :=
    (mem_coloredLatticePathsTo zero_zero_notMem_segertStepSet segertColor p₁).mpr (by
      rw [show p₁ = step33_0 :: List.replicate (n - 3) step11 from rfl, pathEndpoint_cons, hrep]
      exact Prod.ext (by change 3 + (n - 3) = n; omega) (by change 3 + (n - 3) = n; omega))
  have hp₂ : p₂ ∈ coloredLatticePathsTo segertStepSet segertColor n n :=
    (mem_coloredLatticePathsTo zero_zero_notMem_segertStepSet segertColor p₂).mpr (by
      rw [show p₂ = step33_1 :: List.replicate (n - 3) step11 from rfl, pathEndpoint_cons, hrep]
      exact Prod.ext (by change 3 + (n - 3) = n; omega) (by change 3 + (n - 3) = n; omega))
  have h01 : p₀ ≠ p₁ := fun h ↦ by have hl := congrArg List.length h; simp [p₀, p₁] at hl; omega
  have h02 : p₀ ≠ p₂ := fun h ↦ by have hl := congrArg List.length h; simp [p₀, p₂] at hl; omega
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have hc := congrArg (fun x : ColoredStep segertStepSet segertColor ↦ x.1.2)
      (List.head_eq_of_cons_eq h)
    simp [step33_0, step33_1] at hc
  have hsub : ({p₀, p₁, p₂} : Finset (ColoredLatticePath segertStepSet segertColor)) ⊆
      coloredLatticePathsTo segertStepSet segertColor n n := fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hcard : ({p₀, p₁, p₂} : Finset (ColoredLatticePath segertStepSet segertColor)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  exact hcard ▸ Finset.card_le_card hsub

private theorem latticePathCount_segert_of_lt {a b : ℕ} (hba : b < a) (ha : a < 6) :
    latticePathCount segertStepSet segertColor a b = 0 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    have hab : (a, b) ≠ (0, 0) := fun h ↦ by have := congrArg Prod.fst h; omega
    rw [latticePathCount_eq_sum_filter zero_zero_notMem_segertStepSet segertColor hab]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs' := Finset.mem_filter.mp hs; have hs_mem := hs'.1; have hs_le := hs'.2
    simp only [segertStepSet_def, Finset.mem_insert, Finset.mem_singleton] at hs_mem
    rcases hs_mem with rfl | rfl | rfl | rfl
    · have hle : 6 ≤ a ∧ 5 ≤ b := hs_le; omega
    · change segertColor (0, 1) * latticePathCount segertStepSet segertColor a (b - 1) = 0
      have hle : 0 ≤ a ∧ 1 ≤ b := hs_le
      rw [ih (b - 1) (by omega) (by omega) (by omega), mul_zero]
    · change segertColor (1, 1) * latticePathCount segertStepSet segertColor (a - 1) (b - 1) = 0
      have hle : 1 ≤ a ∧ 1 ≤ b := hs_le
      rw [ih (b - 1) (by omega) (by omega) (by omega), mul_zero]
    · change segertColor (3, 3) * latticePathCount segertStepSet segertColor (a - 3) (b - 3) = 0
      have hle : 3 ≤ a ∧ 3 ≤ b := hs_le
      rw [ih (b - 3) (by omega) (by omega) (by omega), mul_zero]

@[simp] theorem latticePathCount_segert_zero_zero :
    latticePathCount segertStepSet segertColor 0 0 = 1 :=
  latticePathCount_zero_zero zero_zero_notMem_segertStepSet segertColor

@[simp] theorem latticePathCount_segert_one_one :
    latticePathCount segertStepSet segertColor 1 1 = 1 := by
  rw [latticePathCount_eq_sum_filter zero_zero_notMem_segertStepSet segertColor (by decide),
    show segertStepSet.filter (fun s ↦ s.1 ≤ 1 ∧ s.2 ≤ 1) = {(0, 1), (1, 1)} by decide,
    Finset.sum_pair (by decide)]
  simp [latticePathCount_segert_of_lt (a := 1) (b := 0) (by omega) (by omega)]

@[simp] theorem latticePathCount_segert_two_two :
    latticePathCount segertStepSet segertColor 2 2 = 1 := by
  have h21 := latticePathCount_segert_of_lt (a := 2) (b := 1) (by omega) (by omega)
  rw [latticePathCount_eq_sum_filter zero_zero_notMem_segertStepSet segertColor (by decide),
    show segertStepSet.filter (fun s ↦ s.1 ≤ 2 ∧ s.2 ≤ 2) = {(0, 1), (1, 1)} by decide,
    Finset.sum_pair (by decide)]
  simp [h21]

@[simp] theorem latticePathCount_segert_three_three :
    latticePathCount segertStepSet segertColor 3 3 = 3 := by
  have h32 := latticePathCount_segert_of_lt (a := 3) (b := 2) (by omega) (by omega)
  rw [latticePathCount_eq_sum_filter zero_zero_notMem_segertStepSet segertColor (by decide),
    show segertStepSet.filter (fun s ↦ s.1 ≤ 3 ∧ s.2 ≤ 3) = {(0, 1), (1, 1), (3, 3)} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [h32]

end SegertLatticePaths

end Papers.arxiv_2405_16660
