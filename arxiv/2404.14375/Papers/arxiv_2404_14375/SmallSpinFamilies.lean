module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Two classes of
   Hadamard matrices of Goethals-Seidel type", arXiv:2404.14375,
   https://arxiv.org/abs/2404.14375v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14375.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Parameters and Hadamard Matrices of Spin Type for `v < 100`

This module formalizes Section 2 ("Parameters and Hadamard matrices of spin type for $v < 100$",
`main.tex` lines 191–426) of Dragomir Ž. Đoković, *"Two classes of Hadamard matrices of
Goethals-Seidel type"* (`arXiv:2404.14375v1`):

1. **Complete classification of spin-type parameter sets for `v < 100`** (`main.tex` line 193):
   `spinParamSetsLt100` (all 42 quadruples `(v, k₀, k, lam)` with `v < 100` satisfying
   `IsSpinTypeParamSet v k₀ k lam`, comprising the 40 distinct parameter sets printed in Section 2
   together with `(49, 18, 23, 38)` and `(79, 31, 38, 66)`) and the bidirectional characterization
   `isSpinTypeParamSet_iff_mem_spinParamSetsLt100`.
2. **All 38 valid spin-type difference families for `v < 100`** (`v = 7, 9, 13, 19, 21, 31, 37,
   39, 57, 61, 73, 91, 93`), certified with their exact symmetry classes (`IsGoodGSFamily`,
   `IsWilliamsonGSFamily`, `IsBestGSFamily`, `(k*)`, `(s*)`, `(*s)`, `(*k)`), `X₀`-invariance
   where stated, nondegeneracy `X 1 ≠ X 2`, and induced Hadamard / skew-Hadamard / Williamson-type
   matrices of order `4 * v` (with the repaired multipliers/subgroups on `91a` and `91d`).
3. **Affine-block equivalence and pairwise inequivalence on `(91; 40, 41, 41, 41; 72)`**
   (`main.tex` lines 386–397): `AreAffineBlockEquiv`, preservation of block cardinalities,
   `nonzeroSelfDiffMultiset`, and `minNonzeroSelfDiffCount`, shared initial block
   `spin91b_2 0 = spin91b_3 0`, and pairwise inequivalence of `spin91b_1`, `spin91b_2`, and
   `spin91b_3` via `min_{g ≠ 0} d₁(g) = 13, 15, 12`.

Every declaration in this module is proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_14375

open scoped BigOperators Pointwise Matrix Finset

/-! ### 1. Complete Classification of Spin-Type Parameter Sets for `v < 100` -/

/-- The complete list of all 42 spin-type special Goethals–Seidel parameter sets `(v, k₀, k, lam)`
with `v < 100` in lexicographic order. -/
def spinParamSetsLt100 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 3, 3), (7, 3, 2, 2), (9, 3, 3, 3), (13, 3, 6, 8), (13, 4, 5, 6), (19, 6, 8, 11),
   (19, 9, 7, 11), (21, 6, 10, 15), (21, 9, 8, 12), (27, 9, 12, 18), (31, 10, 15, 24),
   (31, 12, 13, 20), (37, 13, 17, 27), (37, 18, 15, 26), (39, 15, 17, 27), (39, 18, 16, 27),
   (43, 15, 21, 35), (43, 19, 18, 30), (49, 18, 23, 38), (49, 19, 22, 36), (49, 21, 21, 35),
   (57, 21, 28, 48), (57, 24, 25, 42), (61, 24, 28, 47), (61, 30, 26, 47), (63, 24, 30, 51),
   (63, 30, 27, 48), (67, 28, 30, 51), (67, 31, 29, 51), (73, 28, 36, 63), (73, 33, 32, 56),
   (79, 31, 38, 66), (79, 33, 36, 62), (81, 36, 36, 63), (91, 36, 45, 80), (91, 37, 43, 75),
   (91, 40, 41, 72), (91, 45, 40, 74), (93, 39, 43, 75), (93, 45, 41, 75), (97, 39, 47, 83),
   (97, 46, 43, 78)]
theorem spinParamSetsLt100_def : spinParamSetsLt100 =
  [(7, 1, 3, 3), (7, 3, 2, 2), (9, 3, 3, 3), (13, 3, 6, 8), (13, 4, 5, 6), (19, 6, 8, 11),
   (19, 9, 7, 11), (21, 6, 10, 15), (21, 9, 8, 12), (27, 9, 12, 18), (31, 10, 15, 24),
   (31, 12, 13, 20), (37, 13, 17, 27), (37, 18, 15, 26), (39, 15, 17, 27), (39, 18, 16, 27),
   (43, 15, 21, 35), (43, 19, 18, 30), (49, 18, 23, 38), (49, 19, 22, 36), (49, 21, 21, 35),
   (57, 21, 28, 48), (57, 24, 25, 42), (61, 24, 28, 47), (61, 30, 26, 47), (63, 24, 30, 51),
   (63, 30, 27, 48), (67, 28, 30, 51), (67, 31, 29, 51), (73, 28, 36, 63), (73, 33, 32, 56),
   (79, 31, 38, 66), (79, 33, 36, 62), (81, 36, 36, 63), (91, 36, 45, 80), (91, 37, 43, 75),
   (91, 40, 41, 72), (91, 45, 40, 74), (93, 39, 43, 75), (93, 45, 41, 75), (97, 39, 47, 83),
   (97, 46, 43, 78)] := by rfl

@[simp] theorem length_spinParamSetsLt100 : spinParamSetsLt100.length = 42 := by rfl
theorem nodup_spinParamSetsLt100 : spinParamSetsLt100.Nodup := by decide

private def genSpinParamSetsLt100 : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 50).flatMap fun m ↦
    if hasOrder3UnitBool (2 * m + 1) then
      (List.range 10).flatMap fun a ↦
        if 9 - a ≤ m then
          (List.range 6).filterMap fun b ↦
            if 5 - b ≤ m ∧ 2 * m + 1 ≤ (m - (9 - a)) + 3 * (m - (5 - b)) then
              if checkSpecialGSParamSet (2 * m + 1) (m - (9 - a)) (m - (5 - b))
                  ((m - (9 - a)) + 3 * (m - (5 - b)) - (2 * m + 1)) then
                some (2 * m + 1, m - (9 - a), m - (5 - b),
                  (m - (9 - a)) + 3 * (m - (5 - b)) - (2 * m + 1))
              else none
            else none
        else []
    else []

private lemma genSpinParamSetsLt100_eq : genSpinParamSetsLt100 = spinParamSetsLt100 := by rfl

private lemma natCast_mul_pred (x : ℕ) :
    ((x * (x - 1) : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  rcases x with _ | x <;> simp [Nat.cast_add]

private lemma spin_gap_bounds {m k₀ k lam : ℕ} (hm : m < 50) (hk₀ : k₀ ≤ m) (hk : k ≤ m)
    (hspec : IsSpecialGSParamSet (2 * m + 1) k₀ k lam) : m - k₀ < 10 ∧ m - k < 6 := by
  rcases isSpecialGSParamSet_iff_arith.mp hspec with ⟨_, _, _, hq, hl⟩
  have hqz : (k₀ : ℤ) * ((k₀ : ℤ) - 1) + 3 * ((k : ℤ) * ((k : ℤ) - 1)) =
      (lam : ℤ) * (2 * (m : ℤ)) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hq
    have hsub : ((2 * m + 1 - 1 : ℕ) : ℤ) = 2 * (m : ℤ) := by omega
    rw [Nat.cast_add, natCast_mul_pred, Nat.cast_mul, Nat.cast_ofNat, natCast_mul_pred,
      Nat.cast_mul, hsub] at h
    exact h
  have hlz : (lam : ℤ) = (k₀ : ℤ) + 3 * (k : ℤ) - (2 * (m : ℤ) + 1) := by omega
  rw [hlz] at hqz
  have hsq : (2 * ((m : ℤ) - (k₀ : ℤ)) + 1) ^ 2 +
      3 * (2 * ((m : ℤ) - (k : ℤ)) + 1) ^ 2 = 4 * (2 * (m : ℤ) + 1) := by
    linarith [show (2 * ((m : ℤ) - (k₀ : ℤ)) + 1) ^ 2 +
        3 * (2 * ((m : ℤ) - (k : ℤ)) + 1) ^ 2 - 4 * (2 * (m : ℤ) + 1) =
      4 * ((k₀ : ℤ) * ((k₀ : ℤ) - 1) + 3 * ((k : ℤ) * ((k : ℤ) - 1)) -
        ((k₀ : ℤ) + 3 * (k : ℤ) - (2 * (m : ℤ) + 1)) * (2 * (m : ℤ))) by ring]
  have hm_le : (m : ℤ) ≤ 49 := by omega
  have hb0 : (m : ℤ) - (k₀ : ℤ) < 10 := by
    by_contra hge
    have h21 : 21 ≤ 2 * ((m : ℤ) - (k₀ : ℤ)) + 1 := by omega
    nlinarith [sq_nonneg (2 * ((m : ℤ) - (k : ℤ)) + 1)]
  have hb1 : (m : ℤ) - (k : ℤ) < 6 := by
    by_contra hge
    have h13 : 13 ≤ 2 * ((m : ℤ) - (k : ℤ)) + 1 := by omega
    nlinarith [sq_nonneg (2 * ((m : ℤ) - (k₀ : ℤ)) + 1)]
  exact ⟨by omega, by omega⟩

/-- Exact membership characterization of `spinParamSetsLt100` among all parameter quadruples. -/
theorem mem_spinParamSetsLt100_iff {v k₀ k lam : ℕ} :
    (v, k₀, k, lam) ∈ spinParamSetsLt100 ↔ v < 100 ∧ IsSpinTypeParamSet v k₀ k lam := by
  rw [← genSpinParamSetsLt100_eq, genSpinParamSetsLt100, isSpinTypeParamSet_iff, List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hm_mem⟩
    rw [List.mem_range] at hm
    split_ifs at hm_mem with hord
    · rw [List.mem_flatMap] at hm_mem
      rcases hm_mem with ⟨a, _, ha_mem⟩
      split_ifs at ha_mem with hai
      · rw [List.mem_filterMap] at ha_mem
        rcases ha_mem with ⟨b, _, hb_mem⟩
        split_ifs at hb_mem with hbj hspec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hb_mem
          rcases hb_mem with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨by omega, ⟨m, rfl⟩, by omega, by omega,
            checkSpecialGSParamSet_eq_true_iff.mp hspec, hasOrder3UnitBool_eq_true_iff.mp hord⟩
      · simp at ha_mem
    · simp at hm_mem
  · rintro ⟨hv, ⟨m, rfl⟩, hk₀, hk, hspec, hord⟩
    have hm : m < 50 := by omega
    obtain ⟨hd0, hd1⟩ := spin_gap_bounds hm (by omega) (by omega) hspec
    have hl := (isSpecialGSParamSet_iff_arith.mp hspec).2.2.2.2
    refine ⟨m, List.mem_range.mpr hm, ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hasOrder3UnitBool_eq_true_iff.mpr hord) h]
    refine List.mem_flatMap.mpr ⟨9 - (m - k₀), List.mem_range.mpr (by omega), ?_⟩
    have hi : 9 - (9 - (m - k₀)) = m - k₀ := by omega
    rw [hi, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - k₀ ≤ m) h]
    refine List.mem_filterMap.mpr ⟨5 - (m - k), List.mem_range.mpr (by omega), ?_⟩
    have hj : 5 - (5 - (m - k)) = m - k := by omega
    have hk0_eq : m - (m - k₀) = k₀ := by omega
    have hk_eq : m - (m - k) = k := by omega
    have hlam_eq : k₀ + 3 * k - (2 * m + 1) = lam := by omega
    rw [hj, hk0_eq, hk_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h, hlam_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (checkSpecialGSParamSet_eq_true_iff.mpr hspec) h]

/-- Bidirectional classification of spin-type parameter sets `(v, k₀, k, lam)` with `v < 100`. -/
theorem isSpinTypeParamSet_iff_mem_spinParamSetsLt100 {v k₀ k lam : ℕ} (hv : v < 100) :
    IsSpinTypeParamSet v k₀ k lam ↔ (v, k₀, k, lam) ∈ spinParamSetsLt100 := by
  rw [mem_spinParamSetsLt100_iff, and_iff_right hv]

/-! ### 2. Private Certificate Packaging Helpers for Section 2 Spin Families -/

section CertHelpers

private lemma cert_spin_base {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧ (cyclicGSMatrix X).IsHadamard :=
  ⟨hasSpinStructure_of_checkSpinGenerated hu hspin,
   generatedFamily_one_ne_two_of_check hu _ hnd,
   isHadamard_of_checkSpinGenerated k₀ k lam hu hspin⟩

private lemma cert_spin_good {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hfix : checkOrbitFixed v u H reps₀ = true)
    (hk0 : checkOrbitSkew v H reps₀ = true) (hs1 : checkOrbitSymm v H reps₁ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      unitMulFinset (zmodUnit v u hu) (X 0) = X 0 ∧ IsGoodGSFamily X ∧
      (cyclicGSMatrix X).IsSkewHadamard := by
  have hb := cert_spin_base hu hspin hnd
  exact ⟨hb.1, hb.2.1, by simpa only [generatedFamily_zero] using
      unitMulFinset_orbitFinset_eq_of_check hu hfix,
    isGoodGSFamily_of_check hu hb.1.isMultiplierPair hk0 hs1,
    isSkewHadamard_of_checkSpinGenerated k₀ k lam hu hspin hk0⟩

private lemma cert_spin_williamson {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hfix : checkOrbitFixed v u H reps₀ = true)
    (hs0 : checkOrbitSymm v H reps₀ = true) (hs1 : checkOrbitSymm v H reps₁ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      unitMulFinset (zmodUnit v u hu) (X 0) = X 0 ∧ IsWilliamsonGSFamily X ∧
      Matrix.IsWilliamsonType (Finset.cyclicGSBlock (X 0)) (Finset.cyclicGSBlock (X 1))
        (Finset.cyclicGSBlock (X 2)) (Finset.cyclicGSBlock (X 3)) ∧
      (cyclicGSMatrix X).IsHadamard := by
  have hb := cert_spin_base hu hspin hnd
  have hw := isWilliamsonGSFamily_of_check hu hb.1.isMultiplierPair hs0 hs1
  exact ⟨hb.1, hb.2.1, by simpa only [generatedFamily_zero] using
      unitMulFinset_orbitFinset_eq_of_check hu hfix, hw,
    hw.isWilliamsonType_cyclicGSBlock hb.1.isGoethalsSeidelDifferenceFamily, hb.2.2⟩

private lemma cert_spin_best {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hfix : checkOrbitFixed v u H reps₀ = true)
    (hs0 : checkOrbitSymm v H reps₀ = true) (hk1 : checkOrbitSkew v H reps₁ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      unitMulFinset (zmodUnit v u hu) (X 0) = X 0 ∧ IsBestGSFamily X ∧
      (cyclicGSMatrix X).IsHadamard := by
  have hb := cert_spin_base hu hspin hnd
  exact ⟨hb.1, hb.2.1, by simpa only [generatedFamily_zero] using
      unitMulFinset_orbitFinset_eq_of_check hu hfix,
    isBestGSFamily_of_check hu hb.1.isMultiplierPair hs0 hk1, hb.2.2⟩

private lemma cert_spin_kstar_fixed {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hfix : checkOrbitFixed v u H reps₀ = true)
    (hk0 : checkOrbitSkew v H reps₀ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      unitMulFinset (zmodUnit v u hu) (X 0) = X 0 ∧ (X 0).IsSkewSubset ∧
      (cyclicGSMatrix X).IsSkewHadamard := by
  have hb := cert_spin_base hu hspin hnd
  exact ⟨hb.1, hb.2.1, by simpa only [generatedFamily_zero] using
      unitMulFinset_orbitFinset_eq_of_check hu hfix,
    by simpa only [generatedFamily_zero] using isSkewSubset_orbitFinset_of_check hk0,
    isSkewHadamard_of_checkSpinGenerated k₀ k lam hu hspin hk0⟩

private lemma cert_spin_sstar_fixed {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hfix : checkOrbitFixed v u H reps₀ = true)
    (hs0 : checkOrbitSymm v H reps₀ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      unitMulFinset (zmodUnit v u hu) (X 0) = X 0 ∧ (X 0).IsNegClosed ∧
      (cyclicGSMatrix X).IsHadamard := by
  have hb := cert_spin_base hu hspin hnd
  exact ⟨hb.1, hb.2.1, by simpa only [generatedFamily_zero] using
      unitMulFinset_orbitFinset_eq_of_check hu hfix,
    by simpa only [generatedFamily_zero] using isNegClosed_orbitFinset_of_check hs0, hb.2.2⟩

private lemma cert_spin_sstar {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hs0 : checkOrbitSymm v H reps₀ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      (X 0).IsNegClosed ∧ (cyclicGSMatrix X).IsHadamard := by
  have hb := cert_spin_base hu hspin hnd
  exact ⟨hb.1, hb.2.1,
    by simpa only [generatedFamily_zero] using isNegClosed_orbitFinset_of_check hs0, hb.2.2⟩

private lemma cert_spin_stars {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hs1 : checkOrbitSymm v H reps₁ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      (∀ i : Fin 4, i ≠ 0 → (X i).IsNegClosed) ∧ (cyclicGSMatrix X).IsHadamard := by
  have hb := cert_spin_base hu hspin hnd
  have hs := hb.1.isMultiplierPair.blocks_same_size_and_symmetry
  have h1 : (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀)
      (orbitFinset v H reps₁) 1).IsNegClosed := by
    simpa only [generatedFamily_one] using isNegClosed_orbitFinset_of_check hs1
  refine ⟨hb.1, hb.2.1, fun i hi ↦ ?_, hb.2.2⟩
  fin_cases i; exacts [absurd rfl hi, h1, hs.2.1.mpr h1, hs.2.2.1.mpr h1]

private lemma cert_spin_stars_fixed {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hfix : checkOrbitFixed v u H reps₀ = true)
    (hs1 : checkOrbitSymm v H reps₁ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      unitMulFinset (zmodUnit v u hu) (X 0) = X 0 ∧
      (∀ i : Fin 4, i ≠ 0 → (X i).IsNegClosed) ∧ (cyclicGSMatrix X).IsHadamard := by
  have hc := cert_spin_stars hu hspin hnd hs1
  exact ⟨hc.1, hc.2.1, by simpa only [generatedFamily_zero] using
    unitMulFinset_orbitFinset_eq_of_check hu hfix, hc.2.2.1, hc.2.2.2⟩

private lemma cert_spin_stark {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ} (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hnd : checkNondegenOrbit v u H reps₁ = true) (hk1 : checkOrbitSkew v H reps₁ = true) :
    let X := generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)
    HasSpinStructure k₀ k lam X (zmodUnit v u hu) ∧ X 1 ≠ X 2 ∧
      (∀ i : Fin 4, i ≠ 0 → (X i).IsSkewSubset) ∧ (cyclicGSMatrix X).IsHadamard := by
  have hb := cert_spin_base hu hspin hnd
  have hs := hb.1.isMultiplierPair.blocks_same_size_and_symmetry
  have h1 : (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀)
      (orbitFinset v H reps₁) 1).IsSkewSubset := by
    simpa only [generatedFamily_one] using isSkewSubset_orbitFinset_of_check hk1
  refine ⟨hb.1, hb.2.1, fun i hi ↦ ?_, hb.2.2⟩
  fin_cases i; exacts [absurd rfl hi, h1, hs.2.2.2.1.mpr h1, hs.2.2.2.2.mpr h1]

end CertHelpers

/-! ### 3. Spin-Type Difference Families and Hadamard Matrices for `7 ≤ v ≤ 93` -/

/-- Good `(ks)` spin family for `(7; 3, 2, 2, 2; 2)` with `μ = 2` and `X₀ = {1, 2, 4}` fixed. -/
def spin7a : Fin 4 → Finset (ZMod 7) :=
  generatedFamily 7 (zmodUnit 7 2) (orbitFinset 7 [1] [1, 2, 4]) (orbitFinset 7 [1] [1, 6])
theorem spin7a_def : spin7a =
    generatedFamily 7 (zmodUnit 7 2) (orbitFinset 7 [1] [1, 2, 4]) (orbitFinset 7 [1] [1, 6]) := by
  rfl
theorem hasSpinStructure_spin7a :
    HasSpinStructure 3 2 2 spin7a (zmodUnit 7 2) ∧ spin7a 1 ≠ spin7a 2 ∧
      unitMulFinset (zmodUnit 7 2) (spin7a 0) = spin7a 0 ∧ IsGoodGSFamily spin7a ∧
      (cyclicGSMatrix spin7a).IsSkewHadamard := by
  exact cert_spin_good (by decide) rfl rfl rfl rfl rfl

/-- Williamson `(ss)` spin family for `(7; 1, 3, 3, 3; 3)` with `μ = 2` and `X₀ = {0}` fixed. -/
def spin7b : Fin 4 → Finset (ZMod 7) :=
  generatedFamily 7 (zmodUnit 7 2) (orbitFinset 7 [1] [0]) (orbitFinset 7 [1] [0, 1, 6])
theorem spin7b_def : spin7b = generatedFamily 7 (zmodUnit 7 2)
  (orbitFinset 7 [1] [0]) (orbitFinset 7 [1] [0, 1, 6]) := by rfl
theorem hasSpinStructure_spin7b :
    HasSpinStructure 1 3 3 spin7b (zmodUnit 7 2) ∧ spin7b 1 ≠ spin7b 2 ∧
      unitMulFinset (zmodUnit 7 2) (spin7b 0) = spin7b 0 ∧ IsWilliamsonGSFamily spin7b ∧
      Matrix.IsWilliamsonType (Finset.cyclicGSBlock (spin7b 0)) (Finset.cyclicGSBlock (spin7b 1))
        (Finset.cyclicGSBlock (spin7b 2)) (Finset.cyclicGSBlock (spin7b 3)) ∧
      (cyclicGSMatrix spin7b).IsHadamard := by
  exact cert_spin_williamson (by decide) rfl rfl rfl rfl rfl

/-- Williamson `(ss)` spin family for `(9; 3, 3, 3, 3; 3)` with `μ = 4` and `X₀` fixed. -/
def spin9 : Fin 4 → Finset (ZMod 9) :=
  generatedFamily 9 (zmodUnit 9 4) (orbitFinset 9 [1] [0, 3, 6]) (orbitFinset 9 [1] [0, 1, 8])
theorem spin9_def : spin9 =
    generatedFamily 9 (zmodUnit 9 4) (orbitFinset 9 [1] [0, 3, 6])
      (orbitFinset 9 [1] [0, 1, 8]) := by rfl
theorem hasSpinStructure_spin9 :
    HasSpinStructure 3 3 3 spin9 (zmodUnit 9 4) ∧ spin9 1 ≠ spin9 2 ∧
      unitMulFinset (zmodUnit 9 4) (spin9 0) = spin9 0 ∧ IsWilliamsonGSFamily spin9 ∧
      Matrix.IsWilliamsonType (Finset.cyclicGSBlock (spin9 0)) (Finset.cyclicGSBlock (spin9 1))
        (Finset.cyclicGSBlock (spin9 2)) (Finset.cyclicGSBlock (spin9 3)) ∧
      (cyclicGSMatrix spin9).IsHadamard := by
  exact cert_spin_williamson (by decide) rfl rfl rfl rfl rfl

/-- `(*s)` spin family for `(13; 4, 5, 5, 5; 6)` with `μ = 3`. -/
def spin13a : Fin 4 → Finset (ZMod 13) :=
  generatedFamily 13 (zmodUnit 13 3) (orbitFinset 13 [1] [0, 1, 4, 6])
    (orbitFinset 13 [1] [0, 4, 6, 7, 9])
theorem spin13a_def : spin13a =
    generatedFamily 13 (zmodUnit 13 3) (orbitFinset 13 [1] [0, 1, 4, 6])
      (orbitFinset 13 [1] [0, 4, 6, 7, 9]) := by rfl
theorem hasSpinStructure_spin13a :
    HasSpinStructure 4 5 6 spin13a (zmodUnit 13 3) ∧ spin13a 1 ≠ spin13a 2 ∧
      (∀ i : Fin 4, i ≠ 0 → (spin13a i).IsNegClosed) ∧ (cyclicGSMatrix spin13a).IsHadamard := by
  exact cert_spin_stars (by decide) rfl rfl rfl

/-- `(*k)` spin family for `(13; 3, 6, 6, 6; 8)` with `μ = 3`. -/
def spin13b : Fin 4 → Finset (ZMod 13) :=
  generatedFamily 13 (zmodUnit 13 3) (orbitFinset 13 [1] [6, 7, 10])
    (orbitFinset 13 [1] [1, 2, 3, 4, 6, 8])
theorem spin13b_def : spin13b =
    generatedFamily 13 (zmodUnit 13 3) (orbitFinset 13 [1] [6, 7, 10])
      (orbitFinset 13 [1] [1, 2, 3, 4, 6, 8]) := by rfl
theorem hasSpinStructure_spin13b :
    HasSpinStructure 3 6 8 spin13b (zmodUnit 13 3) ∧ spin13b 1 ≠ spin13b 2 ∧
      (∀ i : Fin 4, i ≠ 0 → (spin13b i).IsSkewSubset) ∧ (cyclicGSMatrix spin13b).IsHadamard := by
  exact cert_spin_stark (by decide) rfl rfl rfl

/-- Good `(ks)` spin family for `(19; 9, 7, 7, 7; 11)` with `μ = -2 ≡ 17` and `X₀` fixed. -/
def spin19a_good : Fin 4 → Finset (ZMod 19) :=
  generatedFamily 19 (zmodUnit 19 17) (orbitFinset 19 [1] [1, 4, 5, 6, 7, 9, 11, 16, 17])
    (orbitFinset 19 [1] [0, 1, 7, 8, 11, 12, 18])
theorem spin19a_good_def : spin19a_good =
    generatedFamily 19 (zmodUnit 19 17) (orbitFinset 19 [1] [1, 4, 5, 6, 7, 9, 11, 16, 17])
      (orbitFinset 19 [1] [0, 1, 7, 8, 11, 12, 18]) := by rfl
theorem val_zmodUnit_19_17 : ((zmodUnit 19 17 : (ZMod 19)ˣ) : ZMod 19) = -2 := by decide
theorem hasSpinStructure_spin19a_good :
    HasSpinStructure 9 7 11 spin19a_good (zmodUnit 19 17) ∧ spin19a_good 1 ≠ spin19a_good 2 ∧
      unitMulFinset (zmodUnit 19 17) (spin19a_good 0) = spin19a_good 0 ∧
      IsGoodGSFamily spin19a_good ∧ (cyclicGSMatrix spin19a_good).IsSkewHadamard := by
  exact cert_spin_good (by decide) rfl rfl rfl rfl rfl

/-- First `(k*)` spin family for `(19; 9, 7, 7, 7; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19a_1 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18]) (orbitFinset 19 [1] [0, 1, 6, 8, 13, 15, 16])
theorem spin19a_1_def : spin19a_1 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18])
  (orbitFinset 19 [1] [0, 1, 6, 8, 13, 15, 16]) := by rfl
theorem hasSpinStructure_spin19a_1 :
    HasSpinStructure 9 7 11 spin19a_1 (zmodUnit 19 7) ∧ spin19a_1 1 ≠ spin19a_1 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19a_1 0) = spin19a_1 0 ∧ (spin19a_1 0).IsSkewSubset ∧
      (cyclicGSMatrix spin19a_1).IsSkewHadamard := by
  exact cert_spin_kstar_fixed (by decide) rfl rfl rfl rfl
/-- Second `(k*)` spin family for `(19; 9, 7, 7, 7; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19a_2 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18]) (orbitFinset 19 [1] [0, 2, 8, 9, 10, 11, 13])
theorem spin19a_2_def : spin19a_2 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18])
  (orbitFinset 19 [1] [0, 2, 8, 9, 10, 11, 13]) := by rfl
theorem hasSpinStructure_spin19a_2 :
    HasSpinStructure 9 7 11 spin19a_2 (zmodUnit 19 7) ∧ spin19a_2 1 ≠ spin19a_2 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19a_2 0) = spin19a_2 0 ∧ (spin19a_2 0).IsSkewSubset ∧
      (cyclicGSMatrix spin19a_2).IsSkewHadamard := by
  exact cert_spin_kstar_fixed (by decide) rfl rfl rfl rfl
/-- Third `(k*)` spin family for `(19; 9, 7, 7, 7; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19a_3 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18]) (orbitFinset 19 [1] [0, 2, 8, 9, 10, 11, 14])
theorem spin19a_3_def : spin19a_3 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18])
  (orbitFinset 19 [1] [0, 2, 8, 9, 10, 11, 14]) := by rfl
theorem hasSpinStructure_spin19a_3 :
    HasSpinStructure 9 7 11 spin19a_3 (zmodUnit 19 7) ∧ spin19a_3 1 ≠ spin19a_3 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19a_3 0) = spin19a_3 0 ∧ (spin19a_3 0).IsSkewSubset ∧
      (cyclicGSMatrix spin19a_3).IsSkewHadamard := by
  exact cert_spin_kstar_fixed (by decide) rfl rfl rfl rfl
/-- Fourth `(k*)` spin family for `(19; 9, 7, 7, 7; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19a_4 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18]) (orbitFinset 19 [1] [0, 1, 4, 5, 12, 15, 18])
theorem spin19a_4_def : spin19a_4 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18])
  (orbitFinset 19 [1] [0, 1, 4, 5, 12, 15, 18]) := by rfl
theorem hasSpinStructure_spin19a_4 :
    HasSpinStructure 9 7 11 spin19a_4 (zmodUnit 19 7) ∧ spin19a_4 1 ≠ spin19a_4 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19a_4 0) = spin19a_4 0 ∧ (spin19a_4 0).IsSkewSubset ∧
      (cyclicGSMatrix spin19a_4).IsSkewHadamard := by
  exact cert_spin_kstar_fixed (by decide) rfl rfl rfl rfl

/-- First `(s*)` spin family for `(19; 6, 8, 8, 8; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19b_1 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) (orbitFinset 19 [1] [0, 1, 5, 8, 9, 10, 11, 13])
theorem spin19b_1_def : spin19b_1 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15])
  (orbitFinset 19 [1] [0, 1, 5, 8, 9, 10, 11, 13]) := by rfl
theorem hasSpinStructure_spin19b_1 :
    HasSpinStructure 6 8 11 spin19b_1 (zmodUnit 19 7) ∧ spin19b_1 1 ≠ spin19b_1 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19b_1 0) = spin19b_1 0 ∧ (spin19b_1 0).IsNegClosed ∧
      (cyclicGSMatrix spin19b_1).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl
/-- Second `(s*)` spin family for `(19; 6, 8, 8, 8; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19b_2 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) (orbitFinset 19 [1] [0, 1, 8, 9, 10, 11, 13, 14])
theorem spin19b_2_def : spin19b_2 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15])
  (orbitFinset 19 [1] [0, 1, 8, 9, 10, 11, 13, 14]) := by rfl
theorem hasSpinStructure_spin19b_2 :
    HasSpinStructure 6 8 11 spin19b_2 (zmodUnit 19 7) ∧ spin19b_2 1 ≠ spin19b_2 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19b_2 0) = spin19b_2 0 ∧ (spin19b_2 0).IsNegClosed ∧
      (cyclicGSMatrix spin19b_2).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl
/-- Third `(s*)` spin family for `(19; 6, 8, 8, 8; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19b_3 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) (orbitFinset 19 [1] [0, 1, 8, 9, 10, 11, 14, 17])
theorem spin19b_3_def : spin19b_3 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15])
  (orbitFinset 19 [1] [0, 1, 8, 9, 10, 11, 14, 17]) := by rfl
theorem hasSpinStructure_spin19b_3 :
    HasSpinStructure 6 8 11 spin19b_3 (zmodUnit 19 7) ∧ spin19b_3 1 ≠ spin19b_3 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19b_3 0) = spin19b_3 0 ∧ (spin19b_3 0).IsNegClosed ∧
      (cyclicGSMatrix spin19b_3).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl
/-- Fourth `(s*)` spin family for `(19; 6, 8, 8, 8; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19b_4 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) (orbitFinset 19 [1] [0, 4, 7, 9, 10, 11, 14, 18])
theorem spin19b_4_def : spin19b_4 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15])
  (orbitFinset 19 [1] [0, 4, 7, 9, 10, 11, 14, 18]) := by rfl
theorem hasSpinStructure_spin19b_4 :
    HasSpinStructure 6 8 11 spin19b_4 (zmodUnit 19 7) ∧ spin19b_4 1 ≠ spin19b_4 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19b_4 0) = spin19b_4 0 ∧ (spin19b_4 0).IsNegClosed ∧
      (cyclicGSMatrix spin19b_4).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl
/-- Fifth `(s*)` spin family for `(19; 6, 8, 8, 8; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19b_5 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) (orbitFinset 19 [1] [0, 4, 8, 9, 10, 11, 12, 13])
theorem spin19b_5_def : spin19b_5 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15])
  (orbitFinset 19 [1] [0, 4, 8, 9, 10, 11, 12, 13]) := by rfl
theorem hasSpinStructure_spin19b_5 :
    HasSpinStructure 6 8 11 spin19b_5 (zmodUnit 19 7) ∧ spin19b_5 1 ≠ spin19b_5 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19b_5 0) = spin19b_5 0 ∧ (spin19b_5 0).IsNegClosed ∧
      (cyclicGSMatrix spin19b_5).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl
/-- Sixth `(s*)` spin family for `(19; 6, 8, 8, 8; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19b_6 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) (orbitFinset 19 [1] [0, 6, 9, 10, 11, 12, 14, 18])
theorem spin19b_6_def : spin19b_6 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15])
  (orbitFinset 19 [1] [0, 6, 9, 10, 11, 12, 14, 18]) := by rfl
theorem hasSpinStructure_spin19b_6 :
    HasSpinStructure 6 8 11 spin19b_6 (zmodUnit 19 7) ∧ spin19b_6 1 ≠ spin19b_6 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19b_6 0) = spin19b_6 0 ∧ (spin19b_6 0).IsNegClosed ∧
      (cyclicGSMatrix spin19b_6).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl
/-- Seventh `(s*)` spin family for `(19; 6, 8, 8, 8; 11)` with `μ = 7` and `X₀` fixed. -/
def spin19b_7 : Fin 4 → Finset (ZMod 19) := generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) (orbitFinset 19 [1] [0, 6, 9, 10, 11, 12, 16, 17])
theorem spin19b_7_def : spin19b_7 = generatedFamily 19 (zmodUnit 19 7)
  (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15])
  (orbitFinset 19 [1] [0, 6, 9, 10, 11, 12, 16, 17]) := by rfl
theorem hasSpinStructure_spin19b_7 :
    HasSpinStructure 6 8 11 spin19b_7 (zmodUnit 19 7) ∧ spin19b_7 1 ≠ spin19b_7 2 ∧
      unitMulFinset (zmodUnit 19 7) (spin19b_7 0) = spin19b_7 0 ∧ (spin19b_7 0).IsNegClosed ∧
      (cyclicGSMatrix spin19b_7).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl

/-- `(*s)` spin family for `(21; 9, 8, 8, 8; 12)` with `μ = 4`. -/
def spin21a : Fin 4 → Finset (ZMod 21) :=
  generatedFamily 21 (zmodUnit 21 4) (orbitFinset 21 [1] [1, 4, 5, 8, 10, 11, 12, 17, 19])
    (orbitFinset 21 [1] [1, 3, 8, 9, 12, 13, 18, 20])
theorem spin21a_def : spin21a =
    generatedFamily 21 (zmodUnit 21 4) (orbitFinset 21 [1] [1, 4, 5, 8, 10, 11, 12, 17, 19])
      (orbitFinset 21 [1] [1, 3, 8, 9, 12, 13, 18, 20]) := by rfl
theorem hasSpinStructure_spin21a :
    HasSpinStructure 9 8 12 spin21a (zmodUnit 21 4) ∧ spin21a 1 ≠ spin21a 2 ∧
      (∀ i : Fin 4, i ≠ 0 → (spin21a i).IsNegClosed) ∧ (cyclicGSMatrix spin21a).IsHadamard := by
  exact cert_spin_stars (by decide) rfl rfl rfl

/-- Spin family for `(21; 6, 10, 10, 10; 15)` with `μ = 4`. -/
def spin21b : Fin 4 → Finset (ZMod 21) := generatedFamily 21 (zmodUnit 21 4)
  (orbitFinset 21 [1] [0, 8, 10, 11, 12, 16])
  (orbitFinset 21 [1] [0, 1, 2, 5, 6, 7, 13, 15, 16, 19])
theorem spin21b_def : spin21b = generatedFamily 21 (zmodUnit 21 4)
  (orbitFinset 21 [1] [0, 8, 10, 11, 12, 16])
  (orbitFinset 21 [1] [0, 1, 2, 5, 6, 7, 13, 15, 16, 19]) := by rfl
theorem hasSpinStructure_spin21b :
    HasSpinStructure 6 10 15 spin21b (zmodUnit 21 4) ∧ spin21b 1 ≠ spin21b 2 ∧
      (cyclicGSMatrix spin21b).IsHadamard := by exact cert_spin_base (by decide) rfl rfl

/-- `(*s)` spin family for `(31; 12, 13, 13, 13; 20)` with `μ = 5`. -/
def spin31a : Fin 4 → Finset (ZMod 31) := generatedFamily 31 (zmodUnit 31 5)
  (orbitFinset 31 [1] [2, 4, 6, 12, 14, 16, 17, 19, 25, 26, 28, 29])
  (orbitFinset 31 [1] [0, 3, 9, 11, 13, 14, 15, 16, 17, 18, 20, 22, 28])
theorem spin31a_def : spin31a = generatedFamily 31 (zmodUnit 31 5)
  (orbitFinset 31 [1] [2, 4, 6, 12, 14, 16, 17, 19, 25, 26, 28, 29])
  (orbitFinset 31 [1] [0, 3, 9, 11, 13, 14, 15, 16, 17, 18, 20, 22, 28]) := by rfl
theorem hasSpinStructure_spin31a :
    HasSpinStructure 12 13 20 spin31a (zmodUnit 31 5) ∧ spin31a 1 ≠ spin31a 2 ∧
      (∀ i : Fin 4, i ≠ 0 → (spin31a i).IsNegClosed) ∧ (cyclicGSMatrix spin31a).IsHadamard := by
  exact cert_spin_stars (by decide) rfl rfl rfl

/-- `(*k)` spin family for `(31; 10, 15, 15, 15; 24)` with `μ = 5`. -/
def spin31b : Fin 4 → Finset (ZMod 31) := generatedFamily 31 (zmodUnit 31 5)
  (orbitFinset 31 [1] [0, 2, 10, 13, 16, 17, 20, 26, 28, 29])
  (orbitFinset 31 [1] [1, 4, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 28, 29])
theorem spin31b_def : spin31b = generatedFamily 31 (zmodUnit 31 5)
  (orbitFinset 31 [1] [0, 2, 10, 13, 16, 17, 20, 26, 28, 29])
  (orbitFinset 31 [1] [1, 4, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 28, 29]) := by rfl
theorem hasSpinStructure_spin31b :
    HasSpinStructure 10 15 24 spin31b (zmodUnit 31 5) ∧ spin31b 1 ≠ spin31b 2 ∧
      (∀ i : Fin 4, i ≠ 0 → (spin31b i).IsSkewSubset) ∧ (cyclicGSMatrix spin31b).IsHadamard := by
  exact cert_spin_stark (by decide) rfl rfl rfl

/-- Good `(ks)` spin family for `(37; 18, 15, 15, 15; 26)` with `μ = 10` and `X₀` fixed. -/
def spin37a : Fin 4 → Finset (ZMod 37) := generatedFamily 37 (zmodUnit 37 10)
  (orbitFinset 37 [1] [2, 3, 4, 6, 8, 11, 15, 18, 20, 21, 23, 24, 25, 27, 28, 30, 32, 36])
  (orbitFinset 37 [1] [0, 1, 2, 5, 9, 13, 14, 15, 22, 23, 24, 28, 32, 35, 36])
theorem spin37a_def : spin37a = generatedFamily 37 (zmodUnit 37 10)
  (orbitFinset 37 [1] [2, 3, 4, 6, 8, 11, 15, 18, 20, 21, 23, 24, 25, 27, 28, 30, 32, 36])
  (orbitFinset 37 [1] [0, 1, 2, 5, 9, 13, 14, 15, 22, 23, 24, 28, 32, 35, 36]) := by rfl
theorem hasSpinStructure_spin37a :
    HasSpinStructure 18 15 26 spin37a (zmodUnit 37 10) ∧ spin37a 1 ≠ spin37a 2 ∧
      unitMulFinset (zmodUnit 37 10) (spin37a 0) = spin37a 0 ∧ IsGoodGSFamily spin37a ∧
      (cyclicGSMatrix spin37a).IsSkewHadamard := by
  exact cert_spin_good (by decide) rfl rfl rfl rfl rfl

/-- Williamson `(ss)` spin family for `(37; 13, 17, 17, 17; 27)` with `μ = 10` and `X₀` fixed. -/
def spin37b : Fin 4 → Finset (ZMod 37) := generatedFamily 37 (zmodUnit 37 10)
  (orbitFinset 37 [1] [0, 3, 4, 5, 7, 13, 18, 19, 24, 30, 32, 33, 34])
  (orbitFinset 37 [1] [0, 1, 2, 3, 4, 6, 12, 13, 18, 19, 24, 25, 31, 33, 34, 35, 36])
theorem spin37b_def : spin37b = generatedFamily 37 (zmodUnit 37 10)
  (orbitFinset 37 [1] [0, 3, 4, 5, 7, 13, 18, 19, 24, 30, 32, 33, 34])
  (orbitFinset 37 [1] [0, 1, 2, 3, 4, 6, 12, 13, 18, 19, 24, 25, 31, 33, 34, 35, 36]) := by rfl
theorem hasSpinStructure_spin37b :
    HasSpinStructure 13 17 27 spin37b (zmodUnit 37 10) ∧ spin37b 1 ≠ spin37b 2 ∧
      unitMulFinset (zmodUnit 37 10) (spin37b 0) = spin37b 0 ∧ IsWilliamsonGSFamily spin37b ∧
      Matrix.IsWilliamsonType (Finset.cyclicGSBlock (spin37b 0))
        (Finset.cyclicGSBlock (spin37b 1)) (Finset.cyclicGSBlock (spin37b 2))
        (Finset.cyclicGSBlock (spin37b 3)) ∧
      (cyclicGSMatrix spin37b).IsHadamard := by
  exact cert_spin_williamson (by decide) rfl rfl rfl rfl rfl

/-- `(s*)` spin family for `(39; 18, 16, 16, 16; 27)` with `μ = 16` and `X₀` fixed. -/
def spin39a : Fin 4 → Finset (ZMod 39) := generatedFamily 39 (zmodUnit 39 16)
  (orbitFinset 39 [1] [1, 4, 6, 10, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 29, 33, 35, 38])
  (orbitFinset 39 [1] [0, 2, 4, 6, 7, 10, 11, 14, 16, 19, 20, 22, 26, 32, 33, 38])
theorem spin39a_def : spin39a = generatedFamily 39 (zmodUnit 39 16)
  (orbitFinset 39 [1] [1, 4, 6, 10, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 29, 33, 35, 38])
  (orbitFinset 39 [1] [0, 2, 4, 6, 7, 10, 11, 14, 16, 19, 20, 22, 26, 32, 33, 38]) := by rfl
theorem hasSpinStructure_spin39a :
    HasSpinStructure 18 16 27 spin39a (zmodUnit 39 16) ∧ spin39a 1 ≠ spin39a 2 ∧
      unitMulFinset (zmodUnit 39 16) (spin39a 0) = spin39a 0 ∧ (spin39a 0).IsNegClosed ∧
      (cyclicGSMatrix spin39a).IsHadamard := by
  exact cert_spin_sstar_fixed (by decide) rfl rfl rfl rfl

/-- Williamson `(ss)` spin family for `(39; 15, 17, 17, 17; 27)` with `μ = 16` and `X₀` fixed. -/
def spin39b : Fin 4 → Finset (ZMod 39) := generatedFamily 39 (zmodUnit 39 16)
  (orbitFinset 39 [1] [0, 4, 8, 10, 11, 13, 14, 19, 20, 25, 26, 28, 29, 31, 35])
  (orbitFinset 39 [1] [0, 1, 4, 5, 6, 8, 11, 12, 14, 25, 27, 28, 31, 33, 34, 35, 38])
theorem spin39b_def : spin39b = generatedFamily 39 (zmodUnit 39 16)
  (orbitFinset 39 [1] [0, 4, 8, 10, 11, 13, 14, 19, 20, 25, 26, 28, 29, 31, 35])
  (orbitFinset 39 [1] [0, 1, 4, 5, 6, 8, 11, 12, 14, 25, 27, 28, 31, 33, 34, 35, 38]) := by rfl
theorem hasSpinStructure_spin39b :
    HasSpinStructure 15 17 27 spin39b (zmodUnit 39 16) ∧ spin39b 1 ≠ spin39b 2 ∧
      unitMulFinset (zmodUnit 39 16) (spin39b 0) = spin39b 0 ∧ IsWilliamsonGSFamily spin39b ∧
      Matrix.IsWilliamsonType (Finset.cyclicGSBlock (spin39b 0))
        (Finset.cyclicGSBlock (spin39b 1)) (Finset.cyclicGSBlock (spin39b 2))
        (Finset.cyclicGSBlock (spin39b 3)) ∧
      (cyclicGSMatrix spin39b).IsHadamard := by
  exact cert_spin_williamson (by decide) rfl rfl rfl rfl rfl

/-- First Best `(sk)` spin family for `(57; 21, 28, 28, 28; 48)` with `μ = 7` and `X₀` fixed. -/
def spin57_1 : Fin 4 → Finset (ZMod 57) := generatedFamily 57 (zmodUnit 57 7)
  (orbitFinset 57 [1]
    [0, 4, 11, 12, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 37, 38, 39, 45, 46, 53])
  (orbitFinset 57 [1] [1, 2, 5, 6, 7, 8, 9, 10, 12, 17, 19, 21, 22, 24, 25, 28, 30, 31, 34,
    37, 39, 41, 42, 43, 44, 46, 53, 54])
theorem spin57_1_def : spin57_1 = generatedFamily 57 (zmodUnit 57 7)
  (orbitFinset 57 [1]
    [0, 4, 11, 12, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 37, 38, 39, 45, 46, 53])
  (orbitFinset 57 [1] [1, 2, 5, 6, 7, 8, 9, 10, 12, 17, 19, 21, 22, 24, 25, 28, 30, 31, 34,
    37, 39, 41, 42, 43, 44, 46, 53, 54]) := by rfl
theorem hasSpinStructure_spin57_1 :
    HasSpinStructure 21 28 48 spin57_1 (zmodUnit 57 7) ∧ spin57_1 1 ≠ spin57_1 2 ∧
      unitMulFinset (zmodUnit 57 7) (spin57_1 0) = spin57_1 0 ∧ IsBestGSFamily spin57_1 ∧
      (cyclicGSMatrix spin57_1).IsHadamard := by
  exact cert_spin_best (by decide) rfl rfl rfl rfl rfl
/-- Second Best `(sk)` spin family for `(57; 21, 28, 28, 28; 48)` with `μ = 7` and `X₀` fixed. -/
def spin57_2 : Fin 4 → Finset (ZMod 57) := generatedFamily 57 (zmodUnit 57 7)
  (orbitFinset 57 [1]
    [0, 4, 5, 12, 17, 18, 19, 22, 25, 27, 28, 29, 30, 32, 35, 38, 39, 40, 45, 52, 53])
  (orbitFinset 57 [1] [2, 4, 6, 7, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28,
    36, 42, 43, 45, 46, 48, 52, 54, 56])
theorem spin57_2_def : spin57_2 = generatedFamily 57 (zmodUnit 57 7)
  (orbitFinset 57 [1]
    [0, 4, 5, 12, 17, 18, 19, 22, 25, 27, 28, 29, 30, 32, 35, 38, 39, 40, 45, 52, 53])
  (orbitFinset 57 [1] [2, 4, 6, 7, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28,
    36, 42, 43, 45, 46, 48, 52, 54, 56]) := by rfl
theorem hasSpinStructure_spin57_2 :
    HasSpinStructure 21 28 48 spin57_2 (zmodUnit 57 7) ∧ spin57_2 1 ≠ spin57_2 2 ∧
      unitMulFinset (zmodUnit 57 7) (spin57_2 0) = spin57_2 0 ∧ IsBestGSFamily spin57_2 ∧
      (cyclicGSMatrix spin57_2).IsHadamard := by
  exact cert_spin_best (by decide) rfl rfl rfl rfl rfl

/-- `(k*)` spin family for `(61; 30, 26, 26, 26; 47)` with `μ = 13`, `H = [1, 9, 20, 34, 58]`,
and `X₀` fixed, yielding a skew-Hadamard matrix of order `244`. -/
def spin61 : Fin 4 → Finset (ZMod 61) := generatedFamily 61 (zmodUnit 61 13)
  (orbitFinset 61 [1, 9, 20, 34, 58] [3, 4, 5, 6, 8, 10])
  (orbitFinset 61 [1, 9, 20, 34, 58] [0, 8, 10, 13, 23, 26])
theorem spin61_def : spin61 = generatedFamily 61 (zmodUnit 61 13)
  (orbitFinset 61 [1, 9, 20, 34, 58] [3, 4, 5, 6, 8, 10])
  (orbitFinset 61 [1, 9, 20, 34, 58] [0, 8, 10, 13, 23, 26]) := by rfl
theorem hasSpinStructure_spin61 :
    HasSpinStructure 30 26 47 spin61 (zmodUnit 61 13) ∧ spin61 1 ≠ spin61 2 ∧
      unitMulFinset (zmodUnit 61 13) (spin61 0) = spin61 0 ∧ (spin61 0).IsSkewSubset ∧
      (cyclicGSMatrix spin61).IsSkewHadamard := by
  exact cert_spin_kstar_fixed (by decide) rfl rfl rfl rfl

/-- First `(*s)` spin family for `(73; 28, 36, 36, 36; 63)` with `μ = 4`, `H = [1, 8, 64]`,
and `X₀` fixed. -/
def spin73_1 : Fin 4 → Finset (ZMod 73) := generatedFamily 73 (zmodUnit 73 4)
  (orbitFinset 73 [1, 8, 64] [0, 9, 13, 18, 25, 26, 27, 35, 36, 43])
  (orbitFinset 73 [1, 8, 64] [1, 2, 4, 9, 11, 14, 18, 21, 26, 34, 36, 43])
theorem spin73_1_def : spin73_1 = generatedFamily 73 (zmodUnit 73 4)
  (orbitFinset 73 [1, 8, 64] [0, 9, 13, 18, 25, 26, 27, 35, 36, 43])
  (orbitFinset 73 [1, 8, 64] [1, 2, 4, 9, 11, 14, 18, 21, 26, 34, 36, 43]) := by rfl
theorem hasSpinStructure_spin73_1 :
    HasSpinStructure 28 36 63 spin73_1 (zmodUnit 73 4) ∧ spin73_1 1 ≠ spin73_1 2 ∧
      unitMulFinset (zmodUnit 73 4) (spin73_1 0) = spin73_1 0 ∧
      (∀ i : Fin 4, i ≠ 0 → (spin73_1 i).IsNegClosed) ∧ (cyclicGSMatrix spin73_1).IsHadamard := by
  exact cert_spin_stars_fixed (by decide) rfl rfl rfl rfl
/-- Second `(*s)` spin family for `(73; 28, 36, 36, 36; 63)` with `μ = 4`, `H = [1, 8, 64]`,
and `X₀` fixed. -/
def spin73_2 : Fin 4 → Finset (ZMod 73) := generatedFamily 73 (zmodUnit 73 4)
  (orbitFinset 73 [1, 8, 64] [0, 5, 7, 9, 14, 17, 18, 33, 34, 36])
  (orbitFinset 73 [1, 8, 64] [4, 5, 7, 12, 14, 17, 21, 33, 34, 35, 36, 43])
theorem spin73_2_def : spin73_2 = generatedFamily 73 (zmodUnit 73 4)
  (orbitFinset 73 [1, 8, 64] [0, 5, 7, 9, 14, 17, 18, 33, 34, 36])
  (orbitFinset 73 [1, 8, 64] [4, 5, 7, 12, 14, 17, 21, 33, 34, 35, 36, 43]) := by rfl
theorem hasSpinStructure_spin73_2 :
    HasSpinStructure 28 36 63 spin73_2 (zmodUnit 73 4) ∧ spin73_2 1 ≠ spin73_2 2 ∧
      unitMulFinset (zmodUnit 73 4) (spin73_2 0) = spin73_2 0 ∧
      (∀ i : Fin 4, i ≠ 0 → (spin73_2 i).IsNegClosed) ∧ (cyclicGSMatrix spin73_2).IsHadamard := by
  exact cert_spin_stars_fixed (by decide) rfl rfl rfl rfl

/-- Repaired spin family for `(91; 45, 40, 40, 40; 74)` with `μ = 16` and `H = [1, 9, 81]`. -/
def spin91a : Fin 4 → Finset (ZMod 91) := generatedFamily 91 (zmodUnit 91 16)
  (orbitFinset 91 [1, 9, 81] [1, 5, 6, 7, 13, 14, 16, 19, 20, 24, 28, 29, 39, 47, 49])
  (orbitFinset 91 [1, 9, 81] [0, 3, 8, 13, 16, 23, 24, 38, 40, 46, 47, 48, 49, 57])
theorem spin91a_def : spin91a = generatedFamily 91 (zmodUnit 91 16)
  (orbitFinset 91 [1, 9, 81] [1, 5, 6, 7, 13, 14, 16, 19, 20, 24, 28, 29, 39, 47, 49])
  (orbitFinset 91 [1, 9, 81] [0, 3, 8, 13, 16, 23, 24, 38, 40, 46, 47, 48, 49, 57]) := by rfl
theorem hasSpinStructure_spin91a :
    HasSpinStructure 45 40 74 spin91a (zmodUnit 91 16) ∧ spin91a 1 ≠ spin91a 2 ∧
      (cyclicGSMatrix spin91a).IsHadamard := by exact cert_spin_base (by decide) rfl rfl

/-- First spin family for `(91; 40, 41, 41, 41; 72)` with `μ = 9` and `H = [1, 22, 29]`. -/
def spin91b_1 : Fin 4 → Finset (ZMod 91) := generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 22, 29] [0, 3, 4, 5, 6, 10, 12, 23, 27, 31, 36, 39, 40, 62, 65, 78])
  (orbitFinset 91 [1, 22, 29] [2, 4, 5, 8, 11, 20, 23, 24, 27, 28, 36, 39, 40, 49, 52])
theorem spin91b_1_def : spin91b_1 = generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 22, 29] [0, 3, 4, 5, 6, 10, 12, 23, 27, 31, 36, 39, 40, 62, 65, 78])
  (orbitFinset 91 [1, 22, 29] [2, 4, 5, 8, 11, 20, 23, 24, 27, 28, 36, 39, 40, 49, 52]) := by rfl
theorem hasSpinStructure_spin91b_1 :
    HasSpinStructure 40 41 72 spin91b_1 (zmodUnit 91 9) ∧ spin91b_1 1 ≠ spin91b_1 2 ∧
      (cyclicGSMatrix spin91b_1).IsHadamard := by exact cert_spin_base (by decide) rfl rfl
/-- Second spin family for `(91; 40, 41, 41, 41; 72)` with `μ = 9` and `H = [1, 22, 29]`. -/
def spin91b_2 : Fin 4 → Finset (ZMod 91) := generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 22, 29] [0, 1, 3, 4, 9, 20, 23, 24, 27, 33, 36, 39, 40, 53, 65, 78])
  (orbitFinset 91 [1, 22, 29] [6, 9, 14, 15, 18, 23, 24, 27, 28, 33, 36, 37, 39, 40, 52])
theorem spin91b_2_def : spin91b_2 = generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 22, 29] [0, 1, 3, 4, 9, 20, 23, 24, 27, 33, 36, 39, 40, 53, 65, 78])
  (orbitFinset 91 [1, 22, 29] [6, 9, 14, 15, 18, 23, 24, 27, 28, 33, 36, 37, 39, 40, 52]) := by rfl
theorem hasSpinStructure_spin91b_2 :
    HasSpinStructure 40 41 72 spin91b_2 (zmodUnit 91 9) ∧ spin91b_2 1 ≠ spin91b_2 2 ∧
      (cyclicGSMatrix spin91b_2).IsHadamard := by exact cert_spin_base (by decide) rfl rfl
/-- Third spin family for `(91; 40, 41, 41, 41; 72)` with `μ = 9` and `H = [1, 22, 29]`. -/
def spin91b_3 : Fin 4 → Finset (ZMod 91) := generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 22, 29] [0, 1, 3, 4, 9, 20, 23, 24, 27, 33, 36, 39, 40, 53, 65, 78])
  (orbitFinset 91 [1, 22, 29] [1, 2, 5, 7, 15, 20, 23, 24, 27, 28, 36, 39, 40, 52, 53])
theorem spin91b_3_def : spin91b_3 = generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 22, 29] [0, 1, 3, 4, 9, 20, 23, 24, 27, 33, 36, 39, 40, 53, 65, 78])
  (orbitFinset 91 [1, 22, 29] [1, 2, 5, 7, 15, 20, 23, 24, 27, 28, 36, 39, 40, 52, 53]) := by rfl
theorem hasSpinStructure_spin91b_3 :
    HasSpinStructure 40 41 72 spin91b_3 (zmodUnit 91 9) ∧ spin91b_3 1 ≠ spin91b_3 2 ∧
      (cyclicGSMatrix spin91b_3).IsHadamard := by exact cert_spin_base (by decide) rfl rfl

/-- First `(s*)` spin family for `(91; 37, 43, 43, 43; 75)` with `μ = 9` and `H = [1, 16, 74]`. -/
def spin91c_1 : Fin 4 → Finset (ZMod 91) := generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 16, 74] [0, 3, 4, 5, 8, 11, 19, 25, 27, 43, 45, 50, 55])
  (orbitFinset 91 [1, 16, 74] [0, 1, 4, 5, 13, 14, 15, 25, 28, 33, 38, 43, 44, 49, 55])
theorem spin91c_1_def : spin91c_1 = generatedFamily 91 (zmodUnit 91 9)
  (orbitFinset 91 [1, 16, 74] [0, 3, 4, 5, 8, 11, 19, 25, 27, 43, 45, 50, 55])
  (orbitFinset 91 [1, 16, 74] [0, 1, 4, 5, 13, 14, 15, 25, 28, 33, 38, 43, 44, 49, 55]) := by rfl
theorem hasSpinStructure_spin91c_1 :
    HasSpinStructure 37 43 75 spin91c_1 (zmodUnit 91 9) ∧ spin91c_1 1 ≠ spin91c_1 2 ∧
      (spin91c_1 0).IsNegClosed ∧ (cyclicGSMatrix spin91c_1).IsHadamard := by
  exact cert_spin_sstar (by decide) rfl rfl rfl
/-- Second spin family for `(91; 37, 43, 43, 43; 75)` with `μ = 16` and `H = [1, 9, 81]`. -/
def spin91c_2 : Fin 4 → Finset (ZMod 91) := generatedFamily 91 (zmodUnit 91 16)
  (orbitFinset 91 [1, 9, 81] [0, 6, 8, 12, 13, 19, 20, 24, 38, 39, 40, 48, 57])
  (orbitFinset 91 [1, 9, 81] [0, 2, 15, 16, 19, 23, 24, 28, 30, 38, 40, 47, 48, 49, 57])
theorem spin91c_2_def : spin91c_2 = generatedFamily 91 (zmodUnit 91 16)
  (orbitFinset 91 [1, 9, 81] [0, 6, 8, 12, 13, 19, 20, 24, 38, 39, 40, 48, 57])
  (orbitFinset 91 [1, 9, 81] [0, 2, 15, 16, 19, 23, 24, 28, 30, 38, 40, 47, 48, 49, 57]) := by rfl
theorem hasSpinStructure_spin91c_2 :
    HasSpinStructure 37 43 75 spin91c_2 (zmodUnit 91 16) ∧ spin91c_2 1 ≠ spin91c_2 2 ∧
      (cyclicGSMatrix spin91c_2).IsHadamard := by exact cert_spin_base (by decide) rfl rfl

/-- Repaired spin family for `(91; 36, 45, 45, 45; 80)` with `μ = 16` and `H = [1, 9, 81]`. -/
def spin91d : Fin 4 → Finset (ZMod 91) := generatedFamily 91 (zmodUnit 91 16)
  (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
  (orbitFinset 91 [1, 9, 81] [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49, 57])
theorem spin91d_def : spin91d = generatedFamily 91 (zmodUnit 91 16)
  (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
  (orbitFinset 91 [1, 9, 81] [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49, 57]) := by rfl
theorem hasSpinStructure_spin91d :
    HasSpinStructure 36 45 80 spin91d (zmodUnit 91 16) ∧ spin91d 1 ≠ spin91d 2 ∧
      (cyclicGSMatrix spin91d).IsHadamard := by exact cert_spin_base (by decide) rfl rfl

/-- Spin family for `(93; 45, 41, 41, 41; 75)` with `μ = 25` and `H = [1, 4, 16, 64, 70]`. -/
def spin93 : Fin 4 → Finset (ZMod 93) := generatedFamily 93 (zmodUnit 93 25)
  (orbitFinset 93 [1, 4, 16, 64, 70] [3, 10, 11, 14, 21, 23, 33, 34, 46])
  (orbitFinset 93 [1, 4, 16, 64, 70] [3, 9, 11, 17, 23, 33, 34, 46, 62])
theorem spin93_def : spin93 = generatedFamily 93 (zmodUnit 93 25)
  (orbitFinset 93 [1, 4, 16, 64, 70] [3, 10, 11, 14, 21, 23, 33, 34, 46])
  (orbitFinset 93 [1, 4, 16, 64, 70] [3, 9, 11, 17, 23, 33, 34, 46, 62]) := by rfl
theorem hasSpinStructure_spin93 :
    HasSpinStructure 45 41 75 spin93 (zmodUnit 93 25) ∧ spin93 1 ≠ spin93 2 ∧
      (cyclicGSMatrix spin93).IsHadamard := by exact cert_spin_base (by decide) rfl rfl

private lemma generatedFamily_ne_of_mask1_ne {v : ℕ} [NeZero v] {μ₁ μ₂ : (ZMod v)ˣ}
    {X₀ Y₀ : Finset (ZMod v)} {H₁ r₁ H₂ r₂ : List ℕ}
    (hne : orbitMask v H₁ r₁ ≠ orbitMask v H₂ r₂) :
    generatedFamily v μ₁ X₀ (orbitFinset v H₁ r₁) ≠
      generatedFamily v μ₂ Y₀ (orbitFinset v H₂ r₂) := fun h ↦
  hne ((orbitFinset_eq_iff_orbitMask_eq v H₁ r₁ H₂ r₂).mp
    (by simpa only [generatedFamily_one] using congrFun h 1))

private lemma nodup_map_generatedFamily {v : ℕ} [NeZero v] (μ : (ZMod v)ˣ)
    (X₀ : Finset (ZMod v)) (H : List ℕ) : ∀ rs : List (List ℕ),
    (rs.map (orbitMask v H)).Nodup →
      (rs.map fun r ↦ generatedFamily v μ X₀ (orbitFinset v H r)).Nodup
  | [], _ => List.nodup_nil
  | r :: rs, h => by
    rw [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨r', hr', heq⟩ ↦ h.1 ⟨r', hr',
      (orbitFinset_eq_iff_orbitMask_eq v H r' H r).mp
        (by simpa only [generatedFamily_one] using congrFun heq 1)⟩,
      nodup_map_generatedFamily μ X₀ H rs h.2⟩

theorem nodup_spin19a : [spin19a_1, spin19a_2, spin19a_3, spin19a_4].Nodup := by
  simpa only [List.map, spin19a_1_def, spin19a_2_def, spin19a_3_def, spin19a_4_def] using
    nodup_map_generatedFamily (zmodUnit 19 7)
      (orbitFinset 19 [1] [2, 3, 4, 6, 8, 9, 12, 14, 18]) [1]
      [[0, 1, 6, 8, 13, 15, 16], [0, 2, 8, 9, 10, 11, 13],
       [0, 2, 8, 9, 10, 11, 14], [0, 1, 4, 5, 12, 15, 18]] (by decide)

theorem nodup_spin19b :
    [spin19b_1, spin19b_2, spin19b_3, spin19b_4, spin19b_5, spin19b_6, spin19b_7].Nodup := by
  simpa only [List.map, spin19b_1_def, spin19b_2_def, spin19b_3_def, spin19b_4_def,
      spin19b_5_def, spin19b_6_def, spin19b_7_def] using
    nodup_map_generatedFamily (zmodUnit 19 7) (orbitFinset 19 [1] [4, 6, 9, 10, 13, 15]) [1]
      [[0, 1, 5, 8, 9, 10, 11, 13], [0, 1, 8, 9, 10, 11, 13, 14],
       [0, 1, 8, 9, 10, 11, 14, 17], [0, 4, 7, 9, 10, 11, 14, 18],
       [0, 4, 8, 9, 10, 11, 12, 13], [0, 6, 9, 10, 11, 12, 14, 18],
       [0, 6, 9, 10, 11, 12, 16, 17]] (by decide)

theorem spin57_1_ne_spin57_2 : spin57_1 ≠ spin57_2 := by
  rw [spin57_1_def, spin57_2_def]; exact generatedFamily_ne_of_mask1_ne (by decide)
theorem spin73_1_ne_spin73_2 : spin73_1 ≠ spin73_2 := by
  rw [spin73_1_def, spin73_2_def]; exact generatedFamily_ne_of_mask1_ne (by decide)
theorem spin91c_1_ne_spin91c_2 : spin91c_1 ≠ spin91c_2 := by
  rw [spin91c_1_def, spin91c_2_def]; exact generatedFamily_ne_of_mask1_ne (by decide)

/-! ### 4. Affine-Block Equivalence and Pairwise Inequivalence on `(91; 40, 41, 41, 41; 72)` -/

/-- Standard affine-block equivalence of 4-block difference families over `ZMod v`: `Y` is obtained
from `X` by permuting the four blocks, applying a group automorphism `x ↦ u * x` (`u ∈ (ZMod v)ˣ`),
and translating each block independently. -/
def AreAffineBlockEquiv {v : ℕ} (X Y : Fin 4 → Finset (ZMod v)) : Prop :=
  ∃ (u : (ZMod v)ˣ) (t : Fin 4 → ZMod v) (σ : Equiv.Perm (Fin 4)),
    ∀ i : Fin 4, Y i = (unitMulFinset u (X (σ i))).image (· + t i)

theorem areAffineBlockEquiv_def {v : ℕ} (X Y : Fin 4 → Finset (ZMod v)) :
    AreAffineBlockEquiv X Y =
      ∃ (u : (ZMod v)ˣ) (t : Fin 4 → ZMod v) (σ : Equiv.Perm (Fin 4)),
        ∀ i : Fin 4, Y i = (unitMulFinset u (X (σ i))).image (· + t i) := by rfl

@[simp, grind =] theorem areAffineBlockEquiv_iff {v : ℕ} {X Y : Fin 4 → Finset (ZMod v)} :
    AreAffineBlockEquiv X Y ↔
      ∃ (u : (ZMod v)ˣ) (t : Fin 4 → ZMod v) (σ : Equiv.Perm (Fin 4)),
        ∀ i : Fin 4, Y i = (unitMulFinset u (X (σ i))).image (· + t i) := by rfl

private lemma unitMulFinset_image_add {v : ℕ} (u : (ZMod v)ˣ) (A : Finset (ZMod v)) (c : ZMod v) :
    unitMulFinset u (A.image (· + c)) = (unitMulFinset u A).image (· + (u : ZMod v) * c) := by
  ext y; simp only [mem_unitMulFinset, Finset.mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(u : ZMod v) * a, ⟨a, ha, rfl⟩, (mul_add (u : ZMod v) a c).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a + c, ⟨a, ha, rfl⟩, mul_add (u : ZMod v) a c⟩

private lemma image_add_image_add {v : ℕ} (A : Finset (ZMod v)) (c₁ c₂ : ZMod v) :
    (A.image (· + c₁)).image (· + c₂) = A.image (· + (c₁ + c₂)) := by
  ext y; simp [add_assoc]

theorem AreAffineBlockEquiv.refl {v : ℕ} (X : Fin 4 → Finset (ZMod v)) :
    AreAffineBlockEquiv X X := by
  exact ⟨1, 0, 1, fun i ↦ by ext y; simp⟩

theorem AreAffineBlockEquiv.symm {v : ℕ} {X Y : Fin 4 → Finset (ZMod v)}
    (h : AreAffineBlockEquiv X Y) : AreAffineBlockEquiv Y X := by
  rcases h with ⟨u, t, σ, hY⟩
  refine ⟨u⁻¹, fun i ↦ -(((u⁻¹ : (ZMod v)ˣ) : ZMod v) * t (σ.symm i)), σ.symm, fun i ↦ ?_⟩
  rw [hY (σ.symm i), σ.apply_symm_apply, unitMulFinset_image_add, unitMulFinset_inv_cancel_left,
    image_add_image_add, add_neg_cancel]
  ext y; simp

theorem AreAffineBlockEquiv.trans {v : ℕ} {X Y Z : Fin 4 → Finset (ZMod v)}
    (hXY : AreAffineBlockEquiv X Y) (hYZ : AreAffineBlockEquiv Y Z) :
    AreAffineBlockEquiv X Z := by
  rcases hXY with ⟨u₁, t₁, σ₁, hY⟩
  rcases hYZ with ⟨u₂, t₂, σ₂, hZ⟩
  refine ⟨u₂ * u₁, fun i ↦ (u₂ : ZMod v) * t₁ (σ₂ i) + t₂ i, σ₁ * σ₂, fun i ↦ ?_⟩
  rw [hZ i, hY (σ₂ i), unitMulFinset_image_add, ← unitMulFinset_mul, image_add_image_add]
  rfl

/-- Affine-block equivalence preserves block cardinalities up to the block permutation `σ`. -/
theorem AreAffineBlockEquiv.exists_perm_card_eq {v : ℕ} {X Y : Fin 4 → Finset (ZMod v)}
    (h : AreAffineBlockEquiv X Y) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4, #(Y i) = #(X (σ i)) := by
  rcases h with ⟨u, t, σ, hY⟩
  refine ⟨σ, fun i ↦ ?_⟩
  rw [hY i, Finset.card_image_of_injective _ (add_left_injective (t i)), card_unitMulFinset]

/-- Multiset of nonzero self-difference counts `{addDiffCount A A g | g ∈ (ZMod v) \ {0}}`. -/
def nonzeroSelfDiffMultiset {v : ℕ} [NeZero v] (A : Finset (ZMod v)) : Multiset ℕ :=
  ((Finset.univ : Finset (ZMod v)).erase 0).val.map (Finset.addDiffCount A A)

theorem nonzeroSelfDiffMultiset_def {v : ℕ} [NeZero v] (A : Finset (ZMod v)) :
    nonzeroSelfDiffMultiset A =
      ((Finset.univ : Finset (ZMod v)).erase 0).val.map (Finset.addDiffCount A A) := by rfl

/-- Minimum nonzero self-difference count `min_{g ≠ 0} addDiffCount A A g` on `ZMod v`
(defaulting to `0` if `v = 1`). -/
def minNonzeroSelfDiffCount {v : ℕ} [NeZero v] (A : Finset (ZMod v)) : ℕ :=
  if h : (nonzeroSelfDiffMultiset A).toFinset.Nonempty
  then (nonzeroSelfDiffMultiset A).toFinset.min' h
  else 0

theorem minNonzeroSelfDiffCount_def {v : ℕ} [NeZero v] (A : Finset (ZMod v)) :
    minNonzeroSelfDiffCount A =
      if h : (nonzeroSelfDiffMultiset A).toFinset.Nonempty
      then (nonzeroSelfDiffMultiset A).toFinset.min' h
      else 0 := by rfl

private lemma image_unit_mul_erase_zero {v : ℕ} [NeZero v] (u : (ZMod v)ˣ) :
    ((Finset.univ : Finset (ZMod v)).erase 0).image (fun g ↦ (u : ZMod v) * g) =
      (Finset.univ : Finset (ZMod v)).erase 0 := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase]
  refine ⟨?_, fun ⟨hy, _⟩ ↦ ⟨((u⁻¹ : (ZMod v)ˣ) : ZMod v) * y, ⟨?_, Finset.mem_univ _⟩, ?_⟩⟩
  · rintro ⟨g, ⟨hg, _⟩, rfl⟩
    refine ⟨fun h0 ↦ hg ?_, Finset.mem_univ _⟩
    simpa [← mul_assoc] using congrArg (((u⁻¹ : (ZMod v)ˣ) : ZMod v) * ·) h0
  · intro h0
    exact hy (by simpa [← mul_assoc] using congrArg ((u : ZMod v) * ·) h0)
  · rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Group automorphisms `x ↦ u * x` and translations preserve `nonzeroSelfDiffMultiset`. -/
theorem nonzeroSelfDiffMultiset_affine {v : ℕ} [NeZero v] (u : (ZMod v)ˣ) (t : ZMod v)
    (A : Finset (ZMod v)) :
    nonzeroSelfDiffMultiset ((unitMulFinset u A).image (· + t)) = nonzeroSelfDiffMultiset A := by
  have hinj : Function.Injective (fun g : ZMod v ↦ (u : ZMod v) * g) := fun x y h ↦ by
    simpa [← mul_assoc] using congrArg (((u⁻¹ : (ZMod v)ˣ) : ZMod v) * ·) h
  have hval : ((Finset.univ : Finset (ZMod v)).erase 0).val =
      ((Finset.univ : Finset (ZMod v)).erase 0).val.map (fun g ↦ (u : ZMod v) * g) := by
    conv_lhs => rw [← image_unit_mul_erase_zero u]
    exact Finset.image_val_of_injOn hinj.injOn
  rw [nonzeroSelfDiffMultiset_def, nonzeroSelfDiffMultiset_def]
  conv_lhs => rw [hval, Multiset.map_map]
  refine congrArg (((Finset.univ : Finset (ZMod v)).erase 0).val.map ·) (funext fun g ↦ ?_)
  simp only [Function.comp_apply, Finset.addDiffCount_image_add_right, addDiffCount_unitMulFinset]

@[simp] theorem nonzeroSelfDiffMultiset_unitMulFinset {v : ℕ} [NeZero v] (u : (ZMod v)ˣ)
    (A : Finset (ZMod v)) :
    nonzeroSelfDiffMultiset (unitMulFinset u A) = nonzeroSelfDiffMultiset A := by
  simpa using nonzeroSelfDiffMultiset_affine u 0 A

/-- Exact minimum characterization of `minNonzeroSelfDiffCount` when `1 < v`. -/
theorem minNonzeroSelfDiffCount_eq_iff {v : ℕ} [NeZero v] (hv : 1 < v) (A : Finset (ZMod v))
    (m : ℕ) :
    minNonzeroSelfDiffCount A = m ↔
      (∃ g : ZMod v, g ≠ 0 ∧ Finset.addDiffCount A A g = m) ∧
        ∀ g : ZMod v, g ≠ 0 → m ≤ Finset.addDiffCount A A g := by
  let _ : Fact (1 < v) := ⟨hv⟩
  have hmem_iff : ∀ x : ℕ, x ∈ (nonzeroSelfDiffMultiset A).toFinset ↔
      ∃ g : ZMod v, g ≠ 0 ∧ Finset.addDiffCount A A g = x := fun x ↦ by
    simp only [nonzeroSelfDiffMultiset_def, Multiset.mem_toFinset, Multiset.mem_map,
      Finset.mem_val, Finset.mem_erase, Finset.mem_univ, and_true]
  have hne : (nonzeroSelfDiffMultiset A).toFinset.Nonempty :=
    ⟨Finset.addDiffCount A A 1, (hmem_iff _).mpr ⟨1, one_ne_zero, rfl⟩⟩
  rw [minNonzeroSelfDiffCount_def]
  split_ifs
  rw [Finset.min'_eq_iff, hmem_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hall g hg ↦ hall _ ((hmem_iff _).mpr ⟨g, hg, rfl⟩),
     fun hall x hx ↦ by rcases (hmem_iff x).mp hx with ⟨g, hg, rfl⟩; exact hall g hg⟩

/-- On special multiplier pairs with `k₀ ≠ k`, affine-block equivalence preserves the multiset of
nonzero self-difference counts on `X 1`. -/
theorem AreAffineBlockEquiv.nonzeroSelfDiffMultiset_one_eq_of_isMultiplierPair
    {v k₀ k lam₁ lam₂ : ℕ} [NeZero v] {X Y : Fin 4 → Finset (ZMod v)} {μ₁ μ₂ : (ZMod v)ˣ}
    (hX : IsMultiplierPair k₀ k lam₁ X μ₁) (hY : IsMultiplierPair k₀ k lam₂ Y μ₂) (hk : k₀ ≠ k)
    (heq : AreAffineBlockEquiv X Y) :
    nonzeroSelfDiffMultiset (X 1) = nonzeroSelfDiffMultiset (Y 1) := by
  rcases heq with ⟨u, t, σ, hY_eq⟩
  have hcardY1 : #(Y 1) = k := hY.isGoethalsSeidelDifferenceFamily.isDifferenceFamily.card_block 1
  have hcardX0 : #(X 0) = k₀ := hX.isGoethalsSeidelDifferenceFamily.isDifferenceFamily.card_block 0
  have hcard_eq : #(Y 1) = #(X (σ 1)) := by
    rw [hY_eq 1, Finset.card_image_of_injective _ (add_left_injective (t 1)), card_unitMulFinset]
  have hσ_ne : σ 1 ≠ 0 := fun h0 ↦ hk (by rw [← hcardX0, ← h0, ← hcard_eq, hcardY1])
  rw [hY_eq 1, nonzeroSelfDiffMultiset_affine]
  rcases isMultiplierPair_iff.mp hX with ⟨_, h12, h23⟩
  have h13 : unitMulFinset (μ₁ ^ 2) (X 1) = X 3 := by rw [sq, unitMulFinset_mul, h12, h23]
  have hi : σ 1 = 1 ∨ σ 1 = 2 ∨ σ 1 = 3 := by
    generalize σ 1 = j at hσ_ne; fin_cases j <;> simp at hσ_ne ⊢
  rcases hi with h1 | h2 | h3
  · rw [h1]
  · rw [h2, ← h12, nonzeroSelfDiffMultiset_unitMulFinset]
  · rw [h3, ← h13, nonzeroSelfDiffMultiset_unitMulFinset]

/-- On special multiplier pairs with `k₀ ≠ k`, affine-block equivalence preserves
`minNonzeroSelfDiffCount (X 1)`. -/
theorem AreAffineBlockEquiv.minNonzeroSelfDiffCount_one_eq_of_isMultiplierPair
    {v k₀ k lam₁ lam₂ : ℕ} [NeZero v] {X Y : Fin 4 → Finset (ZMod v)} {μ₁ μ₂ : (ZMod v)ˣ}
    (hX : IsMultiplierPair k₀ k lam₁ X μ₁) (hY : IsMultiplierPair k₀ k lam₂ Y μ₂) (hk : k₀ ≠ k)
    (heq : AreAffineBlockEquiv X Y) :
    minNonzeroSelfDiffCount (X 1) = minNonzeroSelfDiffCount (Y 1) := by
  simp only [minNonzeroSelfDiffCount_def,
    heq.nonzeroSelfDiffMultiset_one_eq_of_isMultiplierPair hX hY hk]

private def allRotPopGe (v m mask : ℕ) : ℕ → Bool
  | 0 => true
  | g + 1 => (if 0 < g then decide (m ≤ popCount v (rotAnd v mask g)) else true) &&
      allRotPopGe v m mask g

private def checkOrbitMinDiff (v m g₀ : ℕ) (H reps : List ℕ) : Bool :=
  let mask := orbitMask v H reps
  (1 < v) && (0 < g₀) && (g₀ < v) && (popCount v (rotAnd v mask g₀) == m) &&
    allRotPopGe v m mask v

private lemma minNonzeroSelfDiffCount_orbitFinset_of_check {v m g₀ : ℕ} [NeZero v]
    {H reps : List ℕ} (hcert : checkOrbitMinDiff v m g₀ H reps = true) :
    minNonzeroSelfDiffCount (orbitFinset v H reps) = m := by
  have hall : ∀ n : ℕ, allRotPopGe v m (orbitMask v H reps) n = true →
      ∀ r < n, 0 < r → m ≤ popCount v (rotAnd v (orbitMask v H reps) r) := by
    intro n; induction n with
    | zero => intro _ _ hr; omega
    | succ k ih =>
      intro hok r hr hr0
      simp only [allRotPopGe, Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le (by omega : r ≤ k) with rfl | hlt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr0 h, decide_eq_true_eq] at hok; exact hok.1
      · exact ih hok.2 r hlt hr0
  simp only [checkOrbitMinDiff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨hv1, hg0⟩, hgv⟩, hpop⟩, hloop⟩
  rw [minNonzeroSelfDiffCount_eq_iff hv1]
  refine ⟨⟨(g₀ : ZMod v), ?_, ?_⟩, fun g hg ↦ ?_⟩
  · intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hgv, ZMod.val_zero] at hval; omega
  · rw [addDiffCount_orbitFinset_eq v H reps hg0 hgv, hpop]
  · have hg0' : 0 < g.val := Nat.pos_of_ne_zero fun h0 ↦
      hg (by rw [← ZMod.natCast_zmod_val g, h0, Nat.cast_zero])
    rw [← ZMod.natCast_zmod_val g, addDiffCount_orbitFinset_eq v H reps hg0' (ZMod.val_lt g)]
    exact hall v hloop g.val (ZMod.val_lt g) hg0'

/-- The second and third `(91; 40, 41, 41, 41; 72)` spin families share the same initial block
`X₀`. -/
theorem spin91b_2_zero_eq_spin91b_3_zero : spin91b_2 0 = spin91b_3 0 := by
  rw [spin91b_2_def, spin91b_3_def, generatedFamily_zero, generatedFamily_zero]

theorem minNonzeroSelfDiffCount_spin91b_1 : minNonzeroSelfDiffCount (spin91b_1 1) = 13 := by
  rw [spin91b_1_def, generatedFamily_one]
  exact minNonzeroSelfDiffCount_orbitFinset_of_check (g₀ := 13) rfl

theorem minNonzeroSelfDiffCount_spin91b_2 : minNonzeroSelfDiffCount (spin91b_2 1) = 15 := by
  rw [spin91b_2_def, generatedFamily_one]
  exact minNonzeroSelfDiffCount_orbitFinset_of_check (g₀ := 23) rfl

theorem minNonzeroSelfDiffCount_spin91b_3 : minNonzeroSelfDiffCount (spin91b_3 1) = 12 := by
  rw [spin91b_3_def, generatedFamily_one]
  exact minNonzeroSelfDiffCount_orbitFinset_of_check (g₀ := 26) rfl

theorem not_areAffineBlockEquiv_spin91b_1_spin91b_2 :
    ¬ AreAffineBlockEquiv spin91b_1 spin91b_2 := fun h ↦ by
  have heq := h.minNonzeroSelfDiffCount_one_eq_of_isMultiplierPair
    hasSpinStructure_spin91b_1.1.isMultiplierPair
    hasSpinStructure_spin91b_2.1.isMultiplierPair (by decide)
  rw [minNonzeroSelfDiffCount_spin91b_1, minNonzeroSelfDiffCount_spin91b_2] at heq
  omega

theorem not_areAffineBlockEquiv_spin91b_1_spin91b_3 :
    ¬ AreAffineBlockEquiv spin91b_1 spin91b_3 := fun h ↦ by
  have heq := h.minNonzeroSelfDiffCount_one_eq_of_isMultiplierPair
    hasSpinStructure_spin91b_1.1.isMultiplierPair
    hasSpinStructure_spin91b_3.1.isMultiplierPair (by decide)
  rw [minNonzeroSelfDiffCount_spin91b_1, minNonzeroSelfDiffCount_spin91b_3] at heq
  omega

theorem not_areAffineBlockEquiv_spin91b_2_spin91b_3 :
    ¬ AreAffineBlockEquiv spin91b_2 spin91b_3 := fun h ↦ by
  have heq := h.minNonzeroSelfDiffCount_one_eq_of_isMultiplierPair
    hasSpinStructure_spin91b_2.1.isMultiplierPair
    hasSpinStructure_spin91b_3.1.isMultiplierPair (by decide)
  rw [minNonzeroSelfDiffCount_spin91b_2, minNonzeroSelfDiffCount_spin91b_3] at heq
  omega

/-- The three `(91; 40, 41, 41, 41; 72)` spin difference families `spin91b_1`, `spin91b_2`, and
`spin91b_3` are pairwise affine-block inequivalent even though `spin91b_2 0 = spin91b_3 0`. -/
theorem pairwise_not_areAffineBlockEquiv_spin91b :
    spin91b_2 0 = spin91b_3 0 ∧
      [spin91b_1, spin91b_2, spin91b_3].Pairwise (fun X Y ↦ ¬ AreAffineBlockEquiv X Y) := by
  refine ⟨spin91b_2_zero_eq_spin91b_3_zero, ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  exact ⟨⟨not_areAffineBlockEquiv_spin91b_1_spin91b_2,
    not_areAffineBlockEquiv_spin91b_1_spin91b_3⟩, not_areAffineBlockEquiv_spin91b_2_spin91b_3⟩

end Papers.arxiv_2404_14375
