module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubh N. Singh, Ranjan K. Ram, "On Isolated
   Gaps of Numerical Semigroups of embedding dimension two", arXiv:2406.09848,
   https://arxiv.org/abs/2406.09848v1, DOI: https://doi.org/10.1080/00927872.2024.2439500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09848.BlockProgression
public import Papers.arxiv_2406_09848.CombinatorialResults

/-!
# Isolated Gaps of Embedding-Dimension-Two Numerical Semigroups

This module completes the formalization of Section 4 of
Shubh N. Singh and Ranjan K. Ram, *On Isolated Gaps of Numerical Semigroups of
embedding dimension two* (`arXiv:2406.09848v1`), under standard Lean axioms:

1. **Exact formula for `h = min I(⟨a, b⟩)` and Smith's properties**:
   exact formulas for `minIsolatedGap` in terms of `numericalFrobenius` and the definitely least
   solution `(u, v)` of `a * x + b * y = 1`, the additive shift property `x = h + s` (`s ∈ S`),
   Smith's residue characterization of `h` modulo `a` and `b`, and perfection of `⟨a, b, h⟩`.
2. **Minimal isolated gaps modulo `a`**:
   exact characterization of `minimalIsolatedGapsMod a` both via the least `n > 0` with
   `h + n * b ∈ aℕ` and directly as `{h + j * b | j < |v|}` of cardinality `|v|`.
3. **Block progressions and full enumeration of `I(⟨a, b⟩)`**:
   exact formula `I_{i,a}(⟨a, b⟩) = {h_i + k * a | k < |u|}`, the sharp `< |u|` equivalence
   repairing `\label{lem-Ii(S)-elements-form}`, and the complete decomposition
   `I(⟨a, b⟩) = ⋃ j < |v|, {h + j * b + k * a | k < |u|}`.
4. **Isolated-gap matrix `L(⟨a, b⟩)` and Frobenius entry rule**:
   the `|v| × |u|` matrix `isolatedGapMatrix a b`, the Frobenius subtraction formulas (both
   0-based and 1-based), injectivity and range equality with `I(⟨a, b⟩)`, and concrete examples
   on `⟨9, 13⟩`, `⟨7, 11⟩`, and `⟨7, 16⟩`.

## Main declarations

* `coe_minIsolatedGap_closure_pair`,
  `minIsolatedGap_closure_pair`,
  `minIsolatedGap_closure_pair_eq_mul_sub`,
  `minIsolatedGap_add_natAbs_mul_eq`,
  `minIsolatedGap_closure_pair_dls`,
  `exists_eq_minIsolatedGap_add_of_mem_isolatedGaps`,
  `minIsolatedGap_eq_one_or_mod_eq`,
  `two_mul_minIsolatedGap_mem_closure_pair`,
  `isPerfectNumerical_closure_pair_insert_minIsolatedGap`
* `isLeast_minIsolatedGap_add_mul_mem_range_mul`,
  `minimalIsolatedGapsMod_closure_pair_eq_of_isLeast`,
  `minimalIsolatedGapsMod_closure_pair`,
  `ncard_minimalIsolatedGapsMod_closure_pair`,
  `ncard_minimalIsolatedGapsMod_closure_pair_int`
* `isLeast_minIsolatedGapMod_add_mul_eq_fst_natAbs`,
  `isolatedGapsMod_closure_pair`,
  `mem_isolatedGapsMod_closure_pair_iff_exists_lt`,
  `isolatedGaps_closure_pair_eq_biUnion`
* `minIsolatedGap_closure_9_13`,
  `numericalFrobenius_closure_7_11`,
  `minIsolatedGap_closure_7_11`,
  `isolatedGaps_closure_7_11`
* `isolatedGapMatrix`, `isolatedGapMatrix_def`,
  `isolatedGapMatrix_apply`, `coe_isolatedGapMatrix_apply`,
  `isolatedGapMatrix_apply_eq_frobenius_sub`,
  `isolatedGapMatrix_oneBased_int`,
  `injective_uncurry_isolatedGapMatrix`,
  `range_uncurry_isolatedGapMatrix`,
  `isolatedGapMatrix_closure_7_16`

## Source correspondence

Source file: `main.tex` (`arXiv:2406.09848v1`, Sections 1 and 4).

* Section 1 (line 78, citing Smith `[7, Theorem 3.1]`):
  `two_mul_minIsolatedGap_mem_closure_pair`,
  `isPerfectNumerical_closure_pair_insert_minIsolatedGap`.
* Section 4 (line 358, citing Smith `[7, Theorem 2.11, Proposition 3.3]`):
  `exists_eq_minIsolatedGap_add_of_mem_isolatedGaps`,
  `minIsolatedGap_eq_one_or_mod_eq`.
* `\label{th_minimal-isolated-gaps}` (lines 372–374, citing Smith `[7, Theorem 2.11]`):
  `isLeast_minIsolatedGap_add_mul_mem_range_mul`,
  `minimalIsolatedGapsMod_closure_pair_eq_of_isLeast`.
* `\label{pr_min-iso-gaps}` (lines 379–382):
  `minimalIsolatedGapsMod_closure_pair`,
  `ncard_minimalIsolatedGapsMod_closure_pair`,
  `ncard_minimalIsolatedGapsMod_closure_pair_int`.
* `\label{pr_block-isolated-gaps}` (lines 445–448):
  `isLeast_minIsolatedGapMod_add_mul_eq_fst_natAbs`,
  `isolatedGapsMod_closure_pair`,
  `mem_isolatedGapsMod_closure_pair_iff_exists_lt`.
* `\label{th_list-of-isolated-gaps}` (lines 455–465):
  `isolatedGaps_closure_pair_eq_biUnion`.
* `\label{pr_min-isolated-gap}` (lines 476–482):
  `coe_minIsolatedGap_closure_pair`,
  `minIsolatedGap_closure_pair`,
  `minIsolatedGap_closure_pair_eq_mul_sub`,
  `minIsolatedGap_add_natAbs_mul_eq`,
  `minIsolatedGap_closure_pair_dls`.
* Examples on `⟨9, 13⟩` and `⟨7, 11⟩` (lines 489–499):
  `minIsolatedGap_closure_9_13`,
  `numericalFrobenius_closure_7_11`,
  `minIsolatedGap_closure_7_11`,
  `isolatedGaps_closure_7_11`.
* Isolated-gap matrix `L(S)`, `⟨7, 16⟩` example, and Corollary (lines 504–540):
  `isolatedGapMatrix`, `coe_isolatedGapMatrix_apply`,
  `isolatedGapMatrix_apply_eq_frobenius_sub`,
  `isolatedGapMatrix_oneBased_int`,
  `injective_uncurry_isolatedGapMatrix`,
  `range_uncurry_isolatedGapMatrix`,
  `isolatedGapMatrix_closure_7_16`.

## Formalization Notes

None in this module (the converse note on `\label{lem-Ii(S)-elements-form}` is documented in
`BlockProgression.lean` and sharpened here in
`mem_isolatedGapsMod_closure_pair_iff_exists_lt`).
-/

public section

namespace Papers.arxiv_2406_09848

open AddSubmonoid

/-! ### Exact formula for `min I(⟨a, b⟩)` and Smith's properties -/

section MinIsolatedGapFormula

private lemma coe_gapReflect_linearComb {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    {k₁ k₂ : ℕ} (hk₁ : k₁ < u.natAbs) (hk₂ : k₂ < v.natAbs) :
    (gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) : ℤ) =
      (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius - (a : ℤ) * k₁ - (b : ℤ) * k₂ := by
  have hb : 1 < b := ha.trans hab
  have hNum : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  have hne : AddSubmonoid.closure ({a, b} : Set ℕ) ≠ ⊤ := closure_pair_ne_top ha hb
  have hsMem : a * k₁ + b * k₂ ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
    (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩
  have hsLt : ((a * k₁ + b * k₂ : ℕ) : ℤ) < (AddSubmonoid.closure ({a, b} : Set
      ℕ)).numericalFrobenius :=
    (mem_sporadicElements_iff.mp (mem_isolatedDualElements_iff.mp hsMem).1).2
  rw [coe_gapReflect hNum hne (le_of_lt hsLt)]
  push_cast
  ring

private lemma isLeast_isolatedGaps_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    IsLeast (isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)))
      (gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * (u.natAbs - 1) + b * (v.natAbs -
          1))) := by
  have hb : 1 < b := ha.trans hab
  have hu_pos : 0 < u.natAbs := huv.fst_natAbs_pos hb
  have hv_pos : 0 < v.natAbs := huv.snd_natAbs_pos ha
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hbij := bijOn_gapReflect_isolatedDualElements hSym
  have hs₀ : a * (u.natAbs - 1) + b * (v.natAbs - 1) ∈
      isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
    (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr
      ⟨u.natAbs - 1, by omega, v.natAbs - 1, by omega, rfl⟩
  refine ⟨hbij.mapsTo hs₀, fun x hx ↦ ?_⟩
  obtain ⟨s, hsT, rfl⟩ := hbij.surjOn hx
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ :=
    (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mp hsT
  have hle_lin : a * k₁ + b * k₂ ≤ a * (u.natAbs - 1) + b * (v.natAbs - 1) :=
    Nat.add_le_add (Nat.mul_le_mul_left a (by omega)) (Nat.mul_le_mul_left b (by omega))
  rw [gapReflect_def, gapReflect_def]
  omega

private lemma minIsolatedGap_closure_pair_eq_gapReflect {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * (u.natAbs - 1) + b * (v.natAbs -
          1)) := by
  have hleast := isLeast_isolatedGaps_closure_pair ha hab hcop huv
  exact (isLeast_isolatedGaps_minIsolatedGap ⟨_, hleast.1⟩).unique hleast

/-- Over `ℤ`, the smallest isolated gap of `⟨a, b⟩` equals
`F(⟨a, b⟩) - (|u| - 1) * a - (|v| - 1) * b`, where `(u, v)` is the definitely least solution of
`a * x + b * y = 1`. -/
theorem coe_minIsolatedGap_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    (minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) : ℤ) =
      (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius -
        (|u| - 1) * (a : ℤ) - (|v| - 1) * (b : ℤ) := by
  have hb : 1 < b := ha.trans hab
  have hu_pos : 0 < u.natAbs := huv.fst_natAbs_pos hb
  have hv_pos : 0 < v.natAbs := huv.snd_natAbs_pos ha
  rw [minIsolatedGap_closure_pair_eq_gapReflect ha hab hcop huv,
    coe_gapReflect_linearComb ha hab hcop huv (by omega) (by omega)]
  have hu1 : 1 ≤ u.natAbs := hu_pos
  have hv1 : 1 ≤ v.natAbs := hv_pos
  zify [hu1, hv1]
  ring

/-- Additive identity for the smallest isolated gap of `⟨a, b⟩`:
`min I(⟨a, b⟩) + |u| * a + |v| * b = a * b`. -/
theorem minIsolatedGap_add_natAbs_mul_eq {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ))
        + u.natAbs * a + v.natAbs * b = a * b := by
  have hb : 1 < b := ha.trans hab
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [coe_minIsolatedGap_closure_pair ha hab hcop huv,
    numericalFrobenius_closure_pair_int ha hb hcop]
  ring

/-- Natural-number Frobenius subtraction formula for the smallest isolated gap of `⟨a, b⟩`:
`min I(⟨a, b⟩) = (a * b - a - b) - (|u| - 1) * a - (|v| - 1) * b`. -/
theorem minIsolatedGap_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      (a * b - a - b) - (u.natAbs - 1) * a - (v.natAbs - 1) * b := by
  have hb : 1 < b := ha.trans hab
  have hu_pos : 0 < u.natAbs := huv.fst_natAbs_pos hb
  have hv_pos : 0 < v.natAbs := huv.snd_natAbs_pos ha
  have hsum := minIsolatedGap_add_natAbs_mul_eq ha hab hcop huv
  have h1 : u.natAbs * a = (u.natAbs - 1) * a + a := by
    have hu1 : (u.natAbs - 1) + 1 = u.natAbs := Nat.sub_add_cancel hu_pos
    calc
      u.natAbs * a = ((u.natAbs - 1) + 1) * a := by rw [hu1]
      _ = (u.natAbs - 1) * a + a := by rw [Nat.add_mul, one_mul]
  have h2 : v.natAbs * b = (v.natAbs - 1) * b + b := by
    have hv1 : (v.natAbs - 1) + 1 = v.natAbs := Nat.sub_add_cancel hv_pos
    calc
      v.natAbs * b = ((v.natAbs - 1) + 1) * b := by rw [hv1]
      _ = (v.natAbs - 1) * b + b := by rw [Nat.add_mul, one_mul]
  omega

/-- Simplified product-difference formula for the smallest isolated gap of `⟨a, b⟩`:
`min I(⟨a, b⟩) = a * b - |u| * a - |v| * b`. -/
theorem minIsolatedGap_closure_pair_eq_mul_sub {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ))
        = a * b - u.natAbs * a - v.natAbs * b := by
  have hsum := minIsolatedGap_add_natAbs_mul_eq ha hab hcop huv
  omega

/-- Direct `definitelyLeastSolution` version of the smallest isolated gap formula for
`⟨a, b⟩`. -/
theorem minIsolatedGap_closure_pair_dls {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b) :
    minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      a * b - (definitelyLeastSolution a b).1.natAbs * a -
        (definitelyLeastSolution a b).2.natAbs * b :=
  minIsolatedGap_closure_pair_eq_mul_sub ha hab hcop
    (definitelyLeastSolution_spec ha (ha.trans hab) hcop)

private lemma gapReflect_linearComb_eq_minIsolatedGap_add {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    {k₁ k₂ : ℕ} (hk₁ : k₁ < u.natAbs) (hk₂ : k₂ < v.natAbs) :
    gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) =
      minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) +
        (v.natAbs - 1 - k₂) * b + (u.natAbs - 1 - k₁) * a := by
  have hb : 1 < b := ha.trans hab
  apply Nat.cast_injective (R := ℤ)
  rw [coe_gapReflect_linearComb ha hab hcop huv hk₁ hk₂]
  push_cast
  rw [coe_minIsolatedGap_closure_pair ha hab hcop huv]
  have h1 : k₁ + 1 ≤ u.natAbs := hk₁
  have h2 : k₂ + 1 ≤ v.natAbs := hk₂
  have hu1 : (u.natAbs - 1 - k₁ : ℕ) = u.natAbs - (k₁ + 1) := by omega
  have hv1 : (v.natAbs - 1 - k₂ : ℕ) = v.natAbs - (k₂ + 1) := by omega
  rw [hu1, hv1]
  zify [h1, h2]
  ring

/-- Every isolated gap of `⟨a, b⟩` (with coprime `1 < a < b`) has the form
`min I(⟨a, b⟩) + s` for some `s ∈ ⟨a, b⟩`. -/
theorem exists_eq_minIsolatedGap_add_of_mem_isolatedGaps {a b x : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (hx : x ∈ isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ))) :
    ∃ s ∈ AddSubmonoid.closure ({a, b} : Set ℕ)
        , x = minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + s := by
  set u := (definitelyLeastSolution a b).1
  set v := (definitelyLeastSolution a b).2
  have hdls : IsDefinitelyLeastSolution a b (u, v) :=
    definitelyLeastSolution_spec ha (ha.trans hab) hcop
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  obtain ⟨t, htT, rfl⟩ := (bijOn_gapReflect_isolatedDualElements hSym).surjOn hx
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ :=
    (mem_isolatedDualElements_closure_pair_iff ha hab hcop hdls).mp htT
  refine ⟨(u.natAbs - 1 - k₁) * a + (v.natAbs - 1 - k₂) * b,
    (mem_closure_pair _ _ _).mpr ⟨u.natAbs - 1 - k₁, v.natAbs - 1 - k₂, by simp [smul_eq_mul]⟩, ?_⟩
  rw [gapReflect_linearComb_eq_minIsolatedGap_add ha hab hcop hdls hk₁ hk₂]
  ring

/-- Residue characterization of `h = min I(⟨a, b⟩)` for coprime `1 < a < b`:
either `h = 1`, `(h % a = 1 ∧ h % b = b - 1)`, or `(h % a = a - 1 ∧ h % b = 1)`. -/
theorem minIsolatedGap_eq_one_or_mod_eq {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b) :
    let h := minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ))
    h = 1 ∨ (h % a = 1 ∧ h % b = b - 1) ∨ (h % a = a - 1 ∧ h % b = 1) := by
  have hb : 1 < b := ha.trans hab
  set u := (definitelyLeastSolution a b).1
  set v := (definitelyLeastSolution a b).2
  have huv : IsDefinitelyLeastSolution a b (u, v) :=
    definitelyLeastSolution_spec ha hb hcop
  have hsol : (a : ℤ) * u + (b : ℤ) * v = 1 := huv.eq_one
  have hu2 : 2 * u.natAbs < b := huv.two_mul_fst_natAbs_lt ha hab
  have hv2 : 2 * v.natAbs ≤ a := huv.two_mul_snd_natAbs_le ha hb
  have hsum := minIsolatedGap_add_natAbs_mul_eq ha hab hcop huv
  dsimp only
  set h := minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ))
  rcases huv.neg_and_pos_or_pos_and_neg ha hb with ⟨hu_neg, hv_pos⟩ | ⟨hu_pos, hv_neg⟩
  · right; right
    have hbez_nat : v.natAbs * b = u.natAbs * a + 1 := by
      have h1 : ((v.natAbs * b : ℕ) : ℤ) = ((u.natAbs * a + 1 : ℕ) : ℤ) := by
        push_cast
        rw [abs_of_neg hu_neg, abs_of_pos hv_pos]
        linarith
      exact Nat.cast_injective h1
    have hmod_a : h % a = a - 1 := by
      have hmul : h = (b - 2 * u.natAbs - 1) * a + (a - 1) := by
        have h1 : (b - 2 * u.natAbs) * a = b * a - (2 * u.natAbs) * a := Nat.sub_mul b _ a
        have h2 : (b - 2 * u.natAbs - 1) * a + a = (b - 2 * u.natAbs) * a := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b - 2 * u.natAbs)]
          rw [Nat.add_mul, one_mul]
        have h3 : 2 * u.natAbs * a ≤ b * a := Nat.mul_le_mul_right a (le_of_lt hu2)
        have h4 : b * a = a * b := Nat.mul_comm b a
        have h5 : (2 * u.natAbs) * a = u.natAbs * a + u.natAbs * a := by ring
        omega
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod_b : h % b = 1 := by
      have hmul : h = (a - 2 * v.natAbs) * b + 1 := by
        have h1 : (a - 2 * v.natAbs) * b = a * b - (2 * v.natAbs) * b := Nat.sub_mul a _ b
        have h2 : (2 * v.natAbs) * b ≤ a * b := Nat.mul_le_mul_right b hv2
        have h3 : (2 * v.natAbs) * b = v.natAbs * b + v.natAbs * b := by ring
        omega
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    exact ⟨hmod_a, hmod_b⟩
  · right; left
    have hbez_nat : u.natAbs * a = v.natAbs * b + 1 := by
      have h1 : ((u.natAbs * a : ℕ) : ℤ) = ((v.natAbs * b + 1 : ℕ) : ℤ) := by
        push_cast
        rw [abs_of_pos hu_pos, abs_of_neg hv_neg]
        linarith
      exact Nat.cast_injective h1
    have hmod_a : h % a = 1 := by
      have hmul : h = (b - 2 * u.natAbs) * a + 1 := by
        have h1 : (b - 2 * u.natAbs) * a = b * a - (2 * u.natAbs) * a := Nat.sub_mul b _ a
        have h2 : (2 * u.natAbs) * a ≤ b * a := Nat.mul_le_mul_right a (le_of_lt hu2)
        have h3 : b * a = a * b := Nat.mul_comm b a
        have h4 : (2 * u.natAbs) * a = u.natAbs * a + u.natAbs * a := by ring
        omega
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
    have hmod_b : h % b = b - 1 := by
      have hv_lt : 2 * v.natAbs < a := by
        by_contra hge
        have heq : 2 * v.natAbs = a := by omega
        have h3 : (2 * v.natAbs) * b = v.natAbs * b + v.natAbs * b := by ring
        have h4 : a * b = v.natAbs * b + v.natAbs * b := by rw [← heq, h3]
        omega
      have hmul : h = (a - 2 * v.natAbs - 1) * b + (b - 1) := by
        have h1 : (a - 2 * v.natAbs) * b = a * b - (2 * v.natAbs) * b := Nat.sub_mul a _ b
        have h2 : (a - 2 * v.natAbs - 1) * b + b = (a - 2 * v.natAbs) * b := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a - 2 * v.natAbs)]
          rw [Nat.add_mul, one_mul]
        have h3 : (2 * v.natAbs) * b ≤ a * b := Nat.mul_le_mul_right b (le_of_lt hv_lt)
        have h4 : (2 * v.natAbs) * b = v.natAbs * b + v.natAbs * b := by ring
        omega
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hmod_a, hmod_b⟩

/-- Twice the smallest isolated gap of `⟨a, b⟩` belongs to `⟨a, b⟩` whenever `1 < a < b` are
coprime. -/
theorem two_mul_minIsolatedGap_mem_closure_pair {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) :
    2 * minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ))
        ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  have hb : 1 < b := ha.trans hab
  set u := (definitelyLeastSolution a b).1
  set v := (definitelyLeastSolution a b).2
  have huv : IsDefinitelyLeastSolution a b (u, v) :=
    definitelyLeastSolution_spec ha hb hcop
  have hu2 : 2 * u.natAbs ≤ b := huv.two_mul_fst_natAbs_le ha hb
  have hv2 : 2 * v.natAbs ≤ a := huv.two_mul_snd_natAbs_le ha hb
  have hsum := minIsolatedGap_add_natAbs_mul_eq ha hab hcop huv
  have heq : 2 * minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      (b - 2 * u.natAbs) * a + (a - 2 * v.natAbs) * b := by
    have h1 : (b - 2 * u.natAbs) * a = b * a - (2 * u.natAbs) * a := Nat.sub_mul b _ a
    have h2 : (a - 2 * v.natAbs) * b = a * b - (2 * v.natAbs) * b := Nat.sub_mul a _ b
    have h3 : (2 * u.natAbs) * a ≤ b * a := Nat.mul_le_mul_right a hu2
    have h4 : (2 * v.natAbs) * b ≤ a * b := Nat.mul_le_mul_right b hv2
    have h5 : b * a = a * b := Nat.mul_comm b a
    have h6 : (2 * u.natAbs) * a = 2 * (u.natAbs * a) := by ring
    have h7 : (2 * v.natAbs) * b = 2 * (v.natAbs * b) := by ring
    omega
  rw [heq]
  exact (mem_closure_pair _ _ _).mpr ⟨b - 2 * u.natAbs, a - 2 * v.natAbs, by simp [smul_eq_mul]⟩

/-- Adjoining the smallest isolated gap `h = min I(⟨a, b⟩)` to `⟨a, b⟩` (with coprime `1 < a < b`)
yields a perfect numerical semigroup `⟨a, b, h⟩`. -/
theorem isPerfectNumerical_closure_pair_insert_minIsolatedGap {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) :
    IsPerfectNumerical (AddSubmonoid.closure ({a, b, minIsolatedGap (AddSubmonoid.closure ({a,
        b} : Set ℕ))} : Set ℕ)) := by
  have hb : 1 < b := ha.trans hab
  set S := AddSubmonoid.closure ({a, b} : Set ℕ)
  set h := minIsolatedGap S
  set T := AddSubmonoid.closure ({a, b, h} : Set ℕ)
  have hS_le_T : S ≤ T := closure_mono fun z hz ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  have hNumS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  have hNumT : T.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound T).mpr
      ⟨S.numericalConductor, fun n hn ↦ hS_le_T (mem_of_numericalConductor_le hNumS hn)⟩
  have h2h : 2 * h ∈ S := two_mul_minIsolatedGap_mem_closure_pair ha hab hcop
  let M : AddSubmonoid ℕ :=
    { carrier := {t : ℕ | t ∈ S ∨ ∃ s ∈ S, t = s + h}
      zero_mem' := Or.inl S.zero_mem
      add_mem' := by
        rintro x y (hx | ⟨s₁, hs₁, rfl⟩) (hy | ⟨s₂, hs₂, rfl⟩)
        · exact Or.inl (S.add_mem hx hy)
        · exact Or.inr ⟨x + s₂, S.add_mem hx hs₂, (add_assoc x s₂ h).symm⟩
        · exact Or.inr ⟨s₁ + y, S.add_mem hs₁ hy, by ring⟩
        · refine Or.inl ?_
          have hrew : s₁ + h + (s₂ + h) = (s₁ + s₂) + 2 * h := by ring
          rw [hrew]
          exact S.add_mem (S.add_mem hs₁ hs₂) h2h }
  have hT_le_M : T ≤ M := closure_le.mpr fun z hz ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inr ⟨0, S.zero_mem, (zero_add h).symm⟩
  have hSymS : S.IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hIS_ne : (isolatedGaps S).Nonempty :=
    ⟨_, frobenius_toNat_mem_isolatedGaps hSymS (closure_pair_ne_top ha hb)⟩
  have hh_mem : h ∈ isolatedGaps S := minIsolatedGap_mem hIS_ne
  have hh_pos : 0 < h := minIsolatedGap_pos hIS_ne
  obtain ⟨_, hh_sub, hh_add⟩ := mem_isolatedGaps_iff.mp hh_mem
  rw [isPerfectNumerical_iff]
  refine ⟨hNumT, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨hxNotT, hxSubT, hxAddT⟩ := mem_isolatedGaps_iff.mp hx
  have hx_pos : 0 < x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    exact hxNotT (hx0 ▸ T.zero_mem)
  rcases hT_le_M hxSubT with hxSubS | ⟨s₁, hs₁, hsub_eq⟩
  · rcases hT_le_M hxAddT with hxAddS | ⟨s₂, hs₂, hadd_eq⟩
    · have hxNotS : x ∉ S := fun hxS ↦ hxNotT (hS_le_T hxS)
      have hxIS : x ∈ isolatedGaps S := mem_isolatedGaps_iff.mpr ⟨hxNotS, hxSubS, hxAddS⟩
      obtain ⟨s, hsS, rfl⟩ := exists_eq_minIsolatedGap_add_of_mem_isolatedGaps ha hab hcop hxIS
      exact hxNotT
        (T.add_mem (subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
          (hS_le_T hsS))
    · have hx_eq : x = s₂ + (h - 1) := by omega
      exact hxNotT (hS_le_T (hx_eq ▸ S.add_mem hs₂ hh_sub))
  · have hx_eq : x = s₁ + (h + 1) := by omega
    exact hxNotT (hS_le_T (hx_eq ▸ S.add_mem hs₁ hh_add))

end MinIsolatedGapFormula

/-! ### Minimal isolated gaps modulo `a` -/

section MinimalIsolatedGapsModA

/-- For coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
`v.natAbs` is the smallest positive integer `m` such that `min I(⟨a, b⟩) + m * b ∈ aℕ`. -/
theorem isLeast_minIsolatedGap_add_mul_mem_range_mul {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    IsLeast {m : ℕ | 0 < m ∧
      minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + m * b
          ∈ Set.range (· * a)} v.natAbs := by
  have hb : 1 < b := ha.trans hab
  have hu_lt : u.natAbs < b := huv.fst_natAbs_lt ha hb
  have hv_pos : 0 < v.natAbs := huv.snd_natAbs_pos ha
  have hv_lt : v.natAbs < a := huv.snd_natAbs_lt ha hb
  have hsum := minIsolatedGap_add_natAbs_mul_eq ha hab hcop huv
  have hmem_v : minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + v.natAbs * b
      = (b - u.natAbs) * a := by
    have hsub : (b - u.natAbs) * a = b * a - u.natAbs * a := Nat.sub_mul b u.natAbs a
    have hle : u.natAbs * a ≤ b * a := Nat.mul_le_mul_right a (le_of_lt hu_lt)
    have hcomm : b * a = a * b := Nat.mul_comm b a
    omega
  refine ⟨⟨hv_pos, ⟨b - u.natAbs, hmem_v.symm⟩⟩, ?_⟩
  rintro m ⟨hm_pos, k, hk⟩
  dsimp only at hk
  by_contra hlt
  push Not at hlt
  have hdiff : (v.natAbs - m) * b = (b - u.natAbs - k) * a := by
    have hsub1 : (v.natAbs - m) * b = v.natAbs * b - m * b := Nat.sub_mul v.natAbs m b
    have hle1 : m * b ≤ v.natAbs * b := Nat.mul_le_mul_right b (le_of_lt hlt)
    have hk_le : k ≤ b - u.natAbs := by
      have hka : k * a ≤ (b - u.natAbs) * a := by omega
      exact Nat.le_of_mul_le_mul_right hka (by omega)
    have hsub2 : (b - u.natAbs - k) * a = (b - u.natAbs) * a - k * a := Nat.sub_mul _ k a
    have hle2 : k * a ≤ (b - u.natAbs) * a := Nat.mul_le_mul_right a hk_le
    omega
  have hdvd_mul : a ∣ b * (v.natAbs - m) := ⟨b - u.natAbs - k, by rw [mul_comm b, hdiff, mul_comm]⟩
  have hdvd : a ∣ v.natAbs - m := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hale : a ≤ v.natAbs - m := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
the minimal isolated gaps modulo `a` of `⟨a, b⟩` are precisely
`{min I(⟨a, b⟩) + j * b | j < v.natAbs}`. -/
theorem minimalIsolatedGapsMod_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    minimalIsolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) a =
      (fun j ↦ minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + j * b) '' Set.Iio
          v.natAbs := by
  have hb : 1 < b := ha.trans hab
  have hu_pos : 0 < u.natAbs := huv.fst_natAbs_pos hb
  have hfiber_sInf : ∀ k₂ < v.natAbs,
      sInf ((fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
          Set.Iio u.natAbs) =
        minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + (v.natAbs - 1 - k₂) * b := by
    intro k₂ hk₂
    have hleast : IsLeast
        ((fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
            Set.Iio u.natAbs)
        (minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + (v.natAbs - 1 - k₂) * b) := by
      refine ⟨⟨u.natAbs - 1, Set.mem_Iio.mpr (by omega), ?_⟩, ?_⟩
      · dsimp only
        rw [gapReflect_linearComb_eq_minIsolatedGap_add ha hab hcop huv (by omega) hk₂]
        simp
      · rintro y ⟨k₁, hk₁, rfl⟩
        dsimp only
        rw [Set.mem_Iio] at hk₁
        rw [gapReflect_linearComb_eq_minIsolatedGap_add ha hab hcop huv hk₁ hk₂]
        exact Nat.le_add_right _ _
    have hsInf : IsLeast
        ((fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
            Set.Iio u.natAbs)
        (sInf ((fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
          Set.Iio u.natAbs)) :=
      ⟨Nat.sInf_mem ⟨_, hleast.1⟩, fun _ hx ↦ Nat.sInf_le hx⟩
    exact hsInf.unique hleast
  ext x
  rw [mem_minimalIsolatedGapsMod_iff]
  constructor
  · rintro ⟨i, hi, hne, rfl⟩
    have hB_mem : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ∈
        isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a :=
      mem_isolatedGapBlocks_iff.mpr ⟨i, hi, hne, rfl⟩
    rw [isolatedGapBlocks_closure_pair_eq_image ha hab hcop huv] at hB_mem
    obtain ⟨k₂, hk₂, hEq⟩ := hB_mem
    rw [Set.mem_Iio] at hk₂
    dsimp only at hEq
    refine ⟨v.natAbs - 1 - k₂, Set.mem_Iio.mpr (by omega), ?_⟩
    dsimp only
    rw [minIsolatedGapMod_def, ← hEq, hfiber_sInf k₂ hk₂]
  · rintro ⟨j, hj, rfl⟩
    rw [Set.mem_Iio] at hj
    dsimp only
    have hk₂ : v.natAbs - 1 - j < v.natAbs := by omega
    have hB_mem : (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ))
          (a * k₁ + b * (v.natAbs - 1 - j))) '' Set.Iio u.natAbs ∈
        isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a := by
      rw [isolatedGapBlocks_closure_pair_eq_image ha hab hcop huv]
      exact ⟨v.natAbs - 1 - j, Set.mem_Iio.mpr hk₂, rfl⟩
    obtain ⟨i, hi, hne, hB_eq⟩ := mem_isolatedGapBlocks_iff.mp hB_mem
    refine ⟨i, hi, hne, ?_⟩
    rw [minIsolatedGapMod_def, ← hB_eq, hfiber_sInf (v.natAbs - 1 - j) hk₂]
    have hj_eq : v.natAbs - 1 - (v.natAbs - 1 - j) = j := by omega
    rw [hj_eq]

/-- If `n` is the smallest positive integer such that `min I(⟨a, b⟩) + n * b ∈ aℕ` (with coprime
`1 < a < b`), then the minimal isolated gaps modulo `a` of `⟨a, b⟩` are precisely
`{min I(⟨a, b⟩) + j * b | j < n}`. -/
theorem minimalIsolatedGapsMod_closure_pair_eq_of_isLeast {a b n : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b)
    (hn : IsLeast {m : ℕ | 0 < m ∧
      minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + m * b ∈ Set.range (· * a)} n) :
    minimalIsolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) a =
      (fun j ↦ minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + j * b) '' Set.Iio n := by
  have hdls := definitelyLeastSolution_spec ha (ha.trans hab) hcop
  have hn_eq : n = (definitelyLeastSolution a b).2.natAbs :=
    hn.unique (isLeast_minIsolatedGap_add_mul_mem_range_mul ha hab hcop hdls)
  rw [hn_eq]
  exact minimalIsolatedGapsMod_closure_pair ha hab hcop hdls

private lemma ncard_Iio_nat (n : ℕ) : (Set.Iio n).ncard = n := by
  have hcoe : (Finset.range n : Set ℕ) = Set.Iio n := Finset.coe_range n
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]

/-- For coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
there are exactly `v.natAbs` minimal isolated gaps modulo `a` of `⟨a, b⟩`. -/
theorem ncard_minimalIsolatedGapsMod_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    (minimalIsolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) a).ncard = v.natAbs := by
  rw [minimalIsolatedGapsMod_closure_pair ha hab hcop huv]
  have hinj : Set.InjOn (fun j ↦ minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + j * b)
      (Set.Iio v.natAbs) := by
    intro j₁ _ j₂ _ heq
    have hmul : j₁ * b = j₂ * b := Nat.add_left_cancel heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  rw [hinj.ncard_image, ncard_Iio_nat]

/-- Integer-valued form of the count of minimal isolated gaps modulo `a`:
`(#minimalIsolatedGapsMod a : ℤ) = |v|`. -/
theorem ncard_minimalIsolatedGapsMod_closure_pair_int {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    ((minimalIsolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) a).ncard : ℤ) = |v| := by
  rw [ncard_minimalIsolatedGapsMod_closure_pair ha hab hcop huv, Int.natCast_natAbs]

end MinimalIsolatedGapsModA

/-! ### Block progressions and complete enumeration of `I(⟨a, b⟩)` -/

section BlockEnumeration

/-- For every nonempty residue block `I_{i, a}(⟨a, b⟩)` with `i ∈ [1, a - 1]`, `u.natAbs` is the
smallest positive integer `m` such that `min I_{i, a}(⟨a, b⟩) + m * a ∈ bℕ`. -/
theorem isLeast_minIsolatedGapMod_add_mul_eq_fst_natAbs {a b i : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    (hi : i ∈ Set.Icc 1 (a - 1))
        (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅) :
    IsLeast {m : ℕ | 0 < m ∧
      minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + m * a
          ∈ Set.range (· * b)} u.natAbs := by
  obtain ⟨n, hn⟩ := exists_isLeast_minIsolatedGapMod_add_mul_mem_range_mul (by omega) hcop hne
  have heq := isolatedGapsMod_closure_pair_eq_of_isLeast hne hn
  have hcard_n : (isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a).ncard = n := by
    rw [heq]
    have hinj : Set.InjOn (fun k ↦ minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i
        a + k * a)
        (Set.Iio n) := by
      intro k₁ _ k₂ _ hk
      exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hk)
    rw [hinj.ncard_image, ncard_Iio_nat]
  have hcard_u := ncard_isolatedGapsMod_closure_pair ha hab hcop huv hi hne
  have hnu : n = u.natAbs := hcard_n.symm.trans hcard_u
  exact hnu ▸ hn

/-- Exact progression description of a nonempty residue block `I_{i, a}(⟨a, b⟩)`:
`I_{i, a}(⟨a, b⟩) = {h_i + k * a | k < u.natAbs}`. -/
theorem isolatedGapsMod_closure_pair {a b i : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    (hi : i ∈ Set.Icc 1 (a - 1))
        (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅) :
    isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a =
      (fun k ↦ minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + k * a) ''
          Set.Iio u.natAbs :=
  isolatedGapsMod_closure_pair_eq_of_isLeast hne
    (isLeast_minIsolatedGapMod_add_mul_eq_fst_natAbs ha hab hcop huv hi hne)

/-- Sharp membership equivalence for a nonempty residue block `I_{i, a}(⟨a, b⟩)`:
`x ∈ I_{i, a}(⟨a, b⟩)` if and only if `x = h_i + k * a` for some `k < u.natAbs`. -/
theorem mem_isolatedGapsMod_closure_pair_iff_exists_lt {a b i x : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    (hi : i ∈ Set.Icc 1 (a - 1))
        (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅) :
    x ∈ isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ↔
      ∃ k < u.natAbs, x = minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + k * a
          := by
  rw [isolatedGapsMod_closure_pair ha hab hcop huv hi hne]
  simp only [Set.mem_image, Set.mem_Iio, eq_comm]

/-- Complete enumeration of `I(⟨a, b⟩)` for coprime `1 < a < b` with definitely least solution
`(u, v)` of `a * x + b * y = 1`:
`I(⟨a, b⟩) = ⋃ j < v.natAbs, {min I(⟨a, b⟩) + j * b + k * a | k < u.natAbs}`. -/
theorem isolatedGaps_closure_pair_eq_biUnion {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      ⋃ j < v.natAbs,
        (fun k ↦ minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + j * b + k * a) ''
          Set.Iio u.natAbs := by
  set S := AddSubmonoid.closure ({a, b} : Set ℕ)
  have ha_mem : a ∈ S := subset_closure (by simp)
  have hpart := isPartitionOn_isolatedGapBlocks ha_mem (by omega : a ≠ 0)
  have hmins := minimalIsolatedGapsMod_closure_pair ha hab hcop huv
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
  constructor
  · intro hx
    obtain ⟨B, ⟨hB, hxB⟩, _⟩ := hpart.existsUnique_mem hx
    obtain ⟨i, hi, hne, rfl⟩ := mem_isolatedGapBlocks_iff.mp hB
    obtain ⟨k, hk, rfl⟩ :=
      (mem_isolatedGapsMod_closure_pair_iff_exists_lt ha hab hcop huv hi hne).mp hxB
    have hhi_mem : minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ∈
        minimalIsolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) a :=
      mem_minimalIsolatedGapsMod_iff.mpr ⟨i, hi, hne, rfl⟩
    rw [hmins] at hhi_mem
    obtain ⟨j, hj, hji⟩ := hhi_mem
    dsimp only at hji
    exact ⟨j, hj, k, hk, by rw [hji]⟩
  · rintro ⟨j, hj, k, hk, rfl⟩
    have hmin_mem : minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + j * b ∈
        minimalIsolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) a := by
      rw [hmins]
      exact ⟨j, hj, rfl⟩
    obtain ⟨i, hi, hne, hji⟩ := mem_minimalIsolatedGapsMod_iff.mp hmin_mem
    have hx_mod : minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + k * a ∈
        isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a :=
      (mem_isolatedGapsMod_closure_pair_iff_exists_lt ha hab hcop huv hi hne).mpr ⟨k, hk, rfl⟩
    rw [← hji] at hx_mod
    exact isolatedGapsMod_subset_isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) i a hx_mod

end BlockEnumeration

/-! ### Concrete examples -/

section ConcreteExamples

/-- Concrete example `⟨9, 13⟩`: `min I(⟨9, 13⟩) = 64`. -/
theorem minIsolatedGap_closure_9_13 :
    minIsolatedGap (AddSubmonoid.closure ({9, 13} : Set ℕ)) = 64 := by
  rw [minIsolatedGap_closure_pair_dls (by decide) (by decide) (by decide),
    definitelyLeastSolution_9_13]
  decide

/-- Concrete example `⟨7, 11⟩`: `F(⟨7, 11⟩) = 59`. -/
theorem numericalFrobenius_closure_7_11 :
    (AddSubmonoid.closure ({7, 11} : Set ℕ)).numericalFrobenius = 59 := by
  rw [numericalFrobenius_closure_pair_int (by decide) (by decide) (by decide)]
  norm_num

/-- Concrete example `⟨7, 11⟩`: `min I(⟨7, 11⟩) = 34`. -/
theorem minIsolatedGap_closure_7_11 :
    minIsolatedGap (AddSubmonoid.closure ({7, 11} : Set ℕ)) = 34 := by
  rw [minIsolatedGap_closure_pair_dls (by decide) (by decide) (by decide),
    definitelyLeastSolution_7_11]
  decide

/-- Concrete example `⟨7, 11⟩`: `I(⟨7, 11⟩) = {34, 41, 45, 48, 52, 59}`. -/
theorem isolatedGaps_closure_7_11 :
    isolatedGaps (AddSubmonoid.closure ({7, 11} : Set ℕ)) = {34, 41, 45, 48, 52, 59} := by
  have hdls : IsDefinitelyLeastSolution 7 11 (-3, 2) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_7_11]
  rw [isolatedGaps_closure_pair_eq_biUnion (by decide) (by decide) (by decide) hdls,
    minIsolatedGap_closure_7_11]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hv2 : (2 : ℤ).natAbs = 2 := by decide
  have hu3 : (-3 : ℤ).natAbs = 3 := by decide
  rw [hv2, hu3]
  constructor
  · rintro ⟨j, hj, k, hk, rfl⟩
    interval_cases j <;> interval_cases k <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, 0, by omega, by decide⟩
    · exact ⟨0, by omega, 1, by omega, by decide⟩
    · exact ⟨1, by omega, 0, by omega, by decide⟩
    · exact ⟨0, by omega, 2, by omega, by decide⟩
    · exact ⟨1, by omega, 1, by omega, by decide⟩
    · exact ⟨1, by omega, 2, by omega, by decide⟩

/-- Concrete example `⟨7, 16⟩`: `min I(⟨7, 16⟩) = 15`. -/
theorem minIsolatedGap_closure_7_16 :
    minIsolatedGap (AddSubmonoid.closure ({7, 16} : Set ℕ)) = 15 := by
  rw [minIsolatedGap_closure_pair_dls (by decide) (by decide) (by decide),
    definitelyLeastSolution_7_16]
  decide

end ConcreteExamples

/-! ### Isolated-gap matrix `L(S)` -/

section IsolatedGapMatrix

/-- The `|v| × |u|` isolated-gap matrix `L(⟨a, b⟩)` whose `(i, j)`-entry (0-indexed) is
`min I(⟨a, b⟩) + i * b + j * a`. -/
noncomputable def isolatedGapMatrix (a b : ℕ) :
    Matrix (Fin (definitelyLeastSolution a b).2.natAbs)
      (Fin (definitelyLeastSolution a b).1.natAbs) ℕ :=
  Matrix.of fun i j ↦ minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + i.1 * b + j.1 * a

/-- Definitional unfolding of `isolatedGapMatrix`. -/
theorem isolatedGapMatrix_def (a b : ℕ) :
    isolatedGapMatrix a b =
      Matrix.of fun i j ↦ minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + i.1 * b +
          j.1 * a := by
  rfl

/-- Entry evaluation of `isolatedGapMatrix`. -/
@[simp, grind =]
theorem isolatedGapMatrix_apply (a b : ℕ)
    (i : Fin (definitelyLeastSolution a b).2.natAbs)
    (j : Fin (definitelyLeastSolution a b).1.natAbs) :
    isolatedGapMatrix a b i j =
      minIsolatedGap (AddSubmonoid.closure ({a, b} : Set ℕ)) + i.1 * b + j.1 * a := by
  rw [isolatedGapMatrix_def, Matrix.of_apply]

/-- Integer-valued Frobenius subtraction formula for the `(i, j)`-entry of `isolatedGapMatrix a b`
(0-based indexing). -/
theorem coe_isolatedGapMatrix_apply {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b)
    (i : Fin (definitelyLeastSolution a b).2.natAbs)
    (j : Fin (definitelyLeastSolution a b).1.natAbs) :
    (isolatedGapMatrix a b i j : ℤ) =
      (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius -
        (|(definitelyLeastSolution a b).1| - ((j.1 : ℤ) + 1)) * (a : ℤ) -
        (|(definitelyLeastSolution a b).2| - ((i.1 : ℤ) + 1)) * (b : ℤ) := by
  set u := (definitelyLeastSolution a b).1
  set v := (definitelyLeastSolution a b).2
  have hdls : IsDefinitelyLeastSolution a b (u, v) :=
    definitelyLeastSolution_spec ha (ha.trans hab) hcop
  rw [isolatedGapMatrix_apply]
  push_cast
  rw [coe_minIsolatedGap_closure_pair ha hab hcop hdls]
  ring

/-- Natural-number Frobenius subtraction formula for the `(i, j)`-entry of `isolatedGapMatrix a b`
(0-based indexing). -/
theorem isolatedGapMatrix_apply_eq_frobenius_sub {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b)
    (i : Fin (definitelyLeastSolution a b).2.natAbs)
    (j : Fin (definitelyLeastSolution a b).1.natAbs) :
    isolatedGapMatrix a b i j =
      (a * b - a - b) -
        ((definitelyLeastSolution a b).1.natAbs - (j.1 + 1)) * a -
        ((definitelyLeastSolution a b).2.natAbs - (i.1 + 1)) * b := by
  have hcoe := coe_isolatedGapMatrix_apply ha hab hcop i j
  have hb : 1 < b := ha.trans hab
  rw [numericalFrobenius_closure_pair ha hb hcop] at hcoe
  have hi_le : i.1 + 1 ≤ (definitelyLeastSolution a b).2.natAbs := i.2
  have hj_le : j.1 + 1 ≤ (definitelyLeastSolution a b).1.natAbs := j.2
  have h1 : (|(definitelyLeastSolution a b).1| - ((j.1 : ℤ) + 1)) * (a : ℤ) =
      ((((definitelyLeastSolution a b).1.natAbs - (j.1 + 1)) * a : ℕ) : ℤ) := by
    zify [hj_le]
  have h2 : (|(definitelyLeastSolution a b).2| - ((i.1 : ℤ) + 1)) * (b : ℤ) =
      ((((definitelyLeastSolution a b).2.natAbs - (i.1 + 1)) * b : ℕ) : ℤ) := by
    zify [hi_le]
  rw [h1, h2] at hcoe
  omega

/-- 1-based Frobenius entry rule for `isolatedGapMatrix a b`: for `1 ≤ i ≤ |v|` and
`1 ≤ j ≤ |u|`, the `(i - 1, j - 1)`-entry equals `F(⟨a, b⟩) - (|u| - j) * a - (|v| - i) * b`. -/
theorem isolatedGapMatrix_oneBased_int {a b i j : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    (hi : i ∈ Set.Icc 1 v.natAbs) (hj : j ∈ Set.Icc 1 u.natAbs) :
    (isolatedGapMatrix a b
      ⟨i - 1, by
        have hEq := (isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution
          ha (ha.trans hab) hcop).mp huv
        have hv : (definitelyLeastSolution a b).2 = v := congrArg Prod.snd hEq.symm
        rw [hv]
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hi.1 (by omega)) hi.2⟩
      ⟨j - 1, by
        have hEq := (isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution
          ha (ha.trans hab) hcop).mp huv
        have hu : (definitelyLeastSolution a b).1 = u := congrArg Prod.fst hEq.symm
        rw [hu]
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hj.1 (by omega)) hj.2⟩ : ℤ) =
      (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius -
        (|u| - (j : ℤ)) * (a : ℤ) - (|v| - (i : ℤ)) * (b : ℤ) := by
  have hEq : (u, v) = definitelyLeastSolution a b :=
    (isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution
      ha (ha.trans hab) hcop).mp huv
  rw [coe_isolatedGapMatrix_apply ha hab hcop]
  have hu : (definitelyLeastSolution a b).1 = u := congrArg Prod.fst hEq.symm
  have hv : (definitelyLeastSolution a b).2 = v := congrArg Prod.snd hEq.symm
  have hi1 : 1 ≤ i := hi.1
  have hj1 : 1 ≤ j := hj.1
  change (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius -
      (|(definitelyLeastSolution a b).1| - (((j - 1 : ℕ) : ℤ) + 1)) * (a : ℤ) -
      (|(definitelyLeastSolution a b).2| - (((i - 1 : ℕ) : ℤ) + 1)) * (b : ℤ) = _
  rw [hu, hv]
  zify [hi1, hj1]
  ring

/-- The entries of `isolatedGapMatrix a b` are pairwise distinct for coprime `1 < a < b`. -/
theorem injective_uncurry_isolatedGapMatrix {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) :
    Function.Injective (Function.uncurry (isolatedGapMatrix a b)) := by
  set u := (definitelyLeastSolution a b).1
  set v := (definitelyLeastSolution a b).2
  have hdls : IsDefinitelyLeastSolution a b (u, v) :=
    definitelyLeastSolution_spec ha (ha.trans hab) hcop
  have hinj := injOn_linearComb_Iio_prod ha hab hcop hdls
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  change isolatedGapMatrix a b i₁ j₁ = isolatedGapMatrix a b i₂ j₂ at heq
  rw [isolatedGapMatrix_apply, isolatedGapMatrix_apply] at heq
  have hlin : a * j₁.1 + b * i₁.1 = a * j₂.1 + b * i₂.1 := by linarith
  have hprod : (j₁.1, i₁.1) = (j₂.1, i₂.1) :=
    hinj ⟨Set.mem_Iio.mpr j₁.2, Set.mem_Iio.mpr i₁.2⟩
      ⟨Set.mem_Iio.mpr j₂.2, Set.mem_Iio.mpr i₂.2⟩ hlin
  exact Prod.ext (Fin.ext (congrArg Prod.snd hprod)) (Fin.ext (congrArg Prod.fst hprod))

/-- The set of entries of `isolatedGapMatrix a b` is precisely `I(⟨a, b⟩)`. -/
theorem range_uncurry_isolatedGapMatrix {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) :
    Set.range (Function.uncurry (isolatedGapMatrix a b)) =
      isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) := by
  set u := (definitelyLeastSolution a b).1
  set v := (definitelyLeastSolution a b).2
  have hdls : IsDefinitelyLeastSolution a b (u, v) :=
    definitelyLeastSolution_spec ha (ha.trans hab) hcop
  rw [isolatedGaps_closure_pair_eq_biUnion ha hab hcop hdls]
  ext x
  simp only [Set.mem_range, Prod.exists, Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i.1, i.2, j.1, j.2, (isolatedGapMatrix_apply a b i j).symm⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, isolatedGapMatrix_apply a b ⟨i, hi⟩ ⟨j, hj⟩⟩

/-- Explicit `3 × 7` isolated-gap matrix for `⟨7, 16⟩` (reindexed along `|v| = 3` and `|u| = 7`). -/
theorem isolatedGapMatrix_closure_7_16 :
    (isolatedGapMatrix 7 16).submatrix
        (finCongr (by rw [definitelyLeastSolution_7_16]; rfl))
        (finCongr (by rw [definitelyLeastSolution_7_16]; rfl)) =
      Matrix.of ![
        ![15, 22, 29, 36, 43, 50, 57],
        ![31, 38, 45, 52, 59, 66, 73],
        ![47, 54, 61, 68, 75, 82, 89]
      ] := by
  ext i j
  simp only [Matrix.submatrix_apply, isolatedGapMatrix_apply, minIsolatedGap_closure_7_16,
    finCongr_apply, Fin.val_cast, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> decide

end IsolatedGapMatrix

end Papers.arxiv_2406_09848
