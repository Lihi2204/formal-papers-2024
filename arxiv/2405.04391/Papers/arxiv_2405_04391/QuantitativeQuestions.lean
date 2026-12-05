module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.LinearFormSunflower
public import Papers.arxiv_2405_04391.Preliminaries
public import Papers.arxiv_2405_04391.SunflowerBalls

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Quantitative Bounds and Conditional Sunflower Consequences

This module formalizes Section 4.1 (`lines 337–358`) of Thomas Karam, *On small densities defined
without pseudorandomness* (`arXiv:2405.04391v1`), under standard Lean axioms:

1. **Inverse-power decay specialization (`cubeDensityPowerDecayConjecture_implies_boundedCard`)**:
   Specializes `LinearMap.CubeDensityPowerDecayConjecture` (Question 4.1 for the main theorem) to
   `LinearMap.BoundedCardCubeDensityPowerDecayConjecture` (Question 4.1 for the bounded-cardinality
   corollary) via the Cauchy–Davenport upper bound on `Finset.transSumsetThreshold`.
2. **Conditional sunflower extraction and improved ball cube-density bounds
   (`exists_sunflower_subset_of_ball_of_sunflowerConjectureAt`,
   `exists_sunflower_of_ball_of_sunflowerConjecture`,
   `cubeDensity_le_of_ball_of_sunflowerConjecture`,
   `cubeDensity_le_of_ball_of_full_sunflowerConjecture`)**: Bridges the sparse-vector sunflower
   conjecture `ZMod.LinearFormSunflowerConjectureAt` (Conjecture 4.2) to
   `IsLinearFormSunflower` and derives the improved stretched-exponential ball bound eliminating
   the `r!` factor.
3. **Exponential dependence in the sparsity parameter `r` (`two_pow_lt_sunflower_threshold`,
   `not_exists_uniform_sunflower_constants`)**: Constructs a `2 ^ r`-vector binary-encoding gadget
   in `(ZMod p) ^ (2 * r)` (`p ≥ 2`) admitting no `3`-element sunflower, proving
   `(2 : ℝ) ^ r < c₁ * (3 : ℝ) ^ c₂` and ruling out constants `c₁, c₂` uniform in `r`.

All declarations in this module live in `Papers.arxiv_2405_04391`.

## Main declarations

* `cubeDensityPowerDecayConjecture_implies_boundedCard`: specialization from
  `LinearMap.CubeDensityPowerDecayConjecture` to
  `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`.
* `exists_sunflower_subset_of_ball_of_sunflowerConjectureAt`,
  `exists_sunflower_of_ball_of_sunflowerConjecture`: extraction of `IsLinearFormSunflower`
  subfamilies inside support balls from `ZMod.LinearFormSunflowerConjectureAt` and
  `ZMod.LinearFormSunflowerConjecture`.
* `cubeDensity_le_of_ball_of_sunflowerConjecture`,
  `cubeDensity_le_of_ball_of_full_sunflowerConjecture`: conditional ball cube-density upper
  bounds without `r!`.
* `two_pow_lt_sunflower_threshold`, `not_exists_uniform_sunflower_constants`: exponential lower
  bound `(2 : ℝ) ^ r < c₁ * (3 : ℝ) ^ c₂` and impossibility of `r`-uniform sunflower constants.

## Source correspondence

* Section 4.1, Question 4.1 (`lines 341–345` of `arXiv:2405.04391v1`) ↔
  `cubeDensityPowerDecayConjecture_implies_boundedCard` (relating
  `LinearMap.CubeDensityPowerDecayConjecture` and
  `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`).
* Section 4.1, Conjecture 4.2 (`lines 347–353` of `arXiv:2405.04391v1`) ↔
  `exists_sunflower_subset_of_ball_of_sunflowerConjectureAt`,
  `exists_sunflower_of_ball_of_sunflowerConjecture`,
  `cubeDensity_le_of_ball_of_sunflowerConjecture`,
  `cubeDensity_le_of_ball_of_full_sunflowerConjecture`.
* Section 4.1, Remark on dependence on `r` (`lines 349–356` of `arXiv:2405.04391v1`) ↔
  `two_pow_lt_sunflower_threshold`, `not_exists_uniform_sunflower_constants`.

## Formalization Notes

* `LinearMap.CubeDensityPowerDecayConjecture`
  (`PaperLib.Combinatorics.Additive.LinearFormSunflower`) uses the translation-invariant
  threshold `Finset.transSumsetThreshold` (`L*`), and `ZMod.LinearFormSunflowerConjectureAt`
  restricts core agreement on `X₀` to indices `i, j ∈ I` rather than all `1 ≤ i, j ≤ k`; see
  `README.md#formalization-notes` and `Papers/arxiv_2405_04391/Errata.lean`.
-/

public section

namespace Papers.arxiv_2405_04391

open LinearMap
open scoped BigOperators

/-! ### Power-Decay Conjecture Specialization -/

section PowerDecayQuestions

/-- Inverse-power cube-density decay in the main theorem specializes to the bounded-cardinality
setting via the Cauchy–Davenport upper bound on `Finset.transSumsetThreshold`. -/
theorem cubeDensityPowerDecayConjecture_implies_boundedCard :
    LinearMap.CubeDensityPowerDecayConjecture →
      LinearMap.BoundedCardCubeDensityPowerDecayConjecture :=
  LinearMap.CubeDensityPowerDecayConjecture.boundedCard

end PowerDecayQuestions

/-! ### Conditional Sunflower Extraction and Improved Ball Bounds -/

section ConditionalSunflower

private lemma exists_linearFormSunflower_of_vec {p n k t : ℕ} (ht : 1 ≤ t)
    (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    {I : Finset (Fin k)} {X₀ : Finset (Fin n)} {X : Fin k → Finset (Fin n)} (hcard : I.card = t)
    (hdisj : ∀ i ∈ I, Disjoint X₀ (X i)) (hpair : (I : Set (Fin k)).PairwiseDisjoint X)
    (hsupp : ∀ i ∈ I, Finset.univ.filter (fun j ↦ (φ i - φ₀) (Pi.single j 1) ≠ 0) = X₀ ∪ X i)
    (hcoinc : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀,
      (φ i - φ₀) (Pi.single x 1) = (φ j - φ₀) (Pi.single x 1)) :
    ∃ φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p, IsLinearFormSunflower I φ₀' φ := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let φ₀' := φ₀ + ∑ w ∈ X₀, (φ i₀ - φ₀) (Pi.single w 1) •
    LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) w
  refine ⟨φ₀', (isLinearFormSunflower_iff I φ₀' φ).mpr ?_⟩
  have hpet : ∀ i ∈ I, (φ i - φ₀').zmodSupport = X i := fun i hi ↦ by
    ext z; rw [mem_zmodSupport_iff]
    have hval : (φ i - φ₀') (Pi.single z 1) = (φ i - φ₀) (Pi.single z 1) -
        ∑ w ∈ X₀, (φ i₀ - φ₀) (Pi.single w 1) *
          Pi.single (M := fun _ : Fin n ↦ ZMod p) z 1 w := by
      simp [φ₀', sub_add_eq_sub_sub, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hval]
    by_cases hz : z ∈ X₀
    · have hsum : (∑ w ∈ X₀, (φ i₀ - φ₀) (Pi.single w 1) *
          Pi.single (M := fun _ : Fin n ↦ ZMod p) z 1 w) = (φ i₀ - φ₀) (Pi.single z 1) := by
        rw [Finset.sum_eq_single z (fun w _ hwz ↦ by rw [Pi.single_eq_of_ne hwz, mul_zero])
          (fun hnot ↦ absurd hz hnot), Pi.single_eq_same, mul_one]
      rw [hsum, hcoinc i hi i₀ hi₀ z hz, sub_self]
      exact ⟨fun h0 ↦ absurd rfl h0,
        fun hzX ↦ absurd hzX (Finset.disjoint_left.mp (hdisj i hi) hz)⟩
    · have hsum : (∑ w ∈ X₀, (φ i₀ - φ₀) (Pi.single w 1) *
          Pi.single (M := fun _ : Fin n ↦ ZMod p) z 1 w) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          rw [Pi.single_eq_of_ne (fun heq : w = z ↦ hz (heq ▸ hw)), mul_zero]
      rw [hsum, sub_zero]
      have hmem : z ∈ Finset.univ.filter (fun j ↦ (φ i - φ₀) (Pi.single j 1) ≠ 0) ↔
          z ∈ X₀ ∪ X i := by rw [hsupp i hi]
      simpa [hz] using hmem
  intro i₁ hi₁ i₂ hi₂ hne; rw [hpet i₁ hi₁, hpet i₂ hi₂]; exact hpair hi₁ hi₂ hne

/-- Bridge from `ZMod.LinearFormSunflowerConjectureAt` to `IsLinearFormSunflower`. -/
theorem exists_sunflower_subset_of_ball_of_sunflowerConjectureAt {p r : ℕ}
    (hconj : ZMod.LinearFormSunflowerConjectureAt p r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n k t : ℕ) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
        (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) → (∀ i, φ i ∈ supportBall φ₀ r) →
        ∃ (I : Finset (Fin k)) (φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
          I.card = t ∧ IsLinearFormSunflower I φ₀' φ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hsun⟩ := (ZMod.linearFormSunflowerConjectureAt_iff p r).mp hconj
  refine ⟨c₁, c₂, hc₁, hc₂, fun n k t φ₀ φ hk ht hkt hball ↦ ?_⟩
  let v : Fin k → Fin n → ZMod p := fun i j ↦ (φ i - φ₀) (Pi.single j 1)
  have hv : ∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r := fun i ↦ by
    have hfilt : Finset.univ.filter (fun j ↦ v i j ≠ 0) = (φ i - φ₀).zmodSupport := by
      ext j; simp [v, mem_zmodSupport_iff]
    rw [hfilt, ← supportDist_def]; exact mem_supportBall_iff.mp (hball i)
  obtain ⟨I, X₀, X, hcard, hdisj, hpair, hsupp, hcoinc⟩ := hsun n k t hk ht hkt v hv
  obtain ⟨φ₀', hsun'⟩ := exists_linearFormSunflower_of_vec ht φ₀ φ hcard hdisj hpair hsupp hcoinc
  exact ⟨I, φ₀', hcard, hsun'⟩

/-- Bridge from `ZMod.LinearFormSunflowerConjecture` (`1 ≤ p`, `1 ≤ r`) to
`IsLinearFormSunflower`. -/
theorem exists_sunflower_of_ball_of_sunflowerConjecture
    (hconj : ZMod.LinearFormSunflowerConjecture) {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n k t : ℕ) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
      (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p), 1 ≤ k → 1 ≤ t →
      c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) → (∀ i, φ i ∈ supportBall φ₀ r) →
      ∃ (I : Finset (Fin k)) (φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        I.card = t ∧ IsLinearFormSunflower I φ₀' φ :=
  exists_sunflower_subset_of_ball_of_sunflowerConjectureAt
    ((ZMod.linearFormSunflowerConjecture_iff.mp hconj) p r hp hr)

/-- Conditional improved ball cube-density bound removing `r!` under
`ZMod.LinearFormSunflowerConjectureAt p r`. -/
theorem cubeDensity_le_of_ball_of_sunflowerConjecture {p r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) (hconj : ZMod.LinearFormSunflowerConjectureAt p r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n k : ℕ) {E : Fin k → Finset (ZMod p)}
      {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
      {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p},
      1 ≤ k → (∀ i, E i ≠ Finset.univ) → (∀ i, φ i ∈ supportBall φ₀ r) → (∀ i j, i ≠ j →
        2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
          (φ j - φ i).zmodSupport.card) →
      Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
        (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^ (⌊((k : ℝ) / c₁) ^ (1 / c₂)⌋₊ - 1) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hsun⟩ := exists_sunflower_subset_of_ball_of_sunflowerConjectureAt hconj
  refine ⟨c₁, c₂, hc₁, hc₂, fun n k E φ₀ φ hk hE hball hsep ↦ ?_⟩
  set t : ℕ := ⌊((k : ℝ) / c₁) ^ (1 / c₂)⌋₊
  by_cases ht2 : 2 ≤ t
  · have hkc : 0 ≤ (k : ℝ) / c₁ := div_nonneg (Nat.cast_nonneg k) hc₁.le
    have hkt : c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) := by
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg t)
        (Nat.floor_le (Real.rpow_nonneg hkc _)) hc₂.le
      rw [← Real.rpow_mul hkc, one_div_mul_cancel hc₂.ne', Real.rpow_one] at hrpow
      exact (mul_le_mul_of_nonneg_left hrpow hc₁.le).trans_eq (mul_div_cancel₀ _ hc₁.ne')
    obtain ⟨I, φ₀', hI_card, hsun'⟩ := hsun n k t φ₀ φ hk (by omega) hkt hball
    obtain ⟨I', _, hI'_card, hsun'', hsupp'⟩ := exists_petal_subset_card_pred_of_sep
      (Finset.subset_univ I) (Finset.card_pos.mp (by omega)) hsun'
      (fun i _ j _ hij ↦ hsep i j hij)
    refine (Finset.cubeDensity_mono (Q := fun x ↦ ∀ i ∈ I', φ i x ∈ E i)
      fun _ _ hx i _ ↦ hx i).trans ?_
    have hbound := cubeDensity_le_of_sunflower hS (fun i _ ↦ hE i) hsun'' fun i hi ↦
      (Finset.sup_mono (Finset.subset_univ I')).trans (hsupp' i hi)
    rwa [hI'_card, hI_card] at hbound
  · rw [show t - 1 = 0 by omega, pow_zero, mul_one]
    exact (Finset.cubeDensity_le_one S _).trans (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

/-- Conditional improved ball bound assuming `ZMod.LinearFormSunflowerConjecture` (`1 ≤ r`). -/
theorem cubeDensity_le_of_ball_of_full_sunflowerConjecture {p r : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    (hconj : ZMod.LinearFormSunflowerConjecture) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n k : ℕ) {E : Fin k → Finset (ZMod p)}
      {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
      {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p},
      1 ≤ k → (∀ i, E i ≠ Finset.univ) → (∀ i, φ i ∈ supportBall φ₀ r) → (∀ i j, i ≠ j →
        2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
          (φ j - φ i).zmodSupport.card) →
      Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
        (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^ (⌊((k : ℝ) / c₁) ^ (1 / c₂)⌋₊ - 1) :=
  cubeDensity_le_of_ball_of_sunflowerConjecture hS
    ((ZMod.linearFormSunflowerConjecture_iff.mp hconj) p r (Fact.out : p.Prime).one_lt.le hr)

end ConditionalSunflower

/-! ### Exponential Lower Bound on Sunflower Constants in `r` -/

section SunflowerLowerBound

private def pairBitVec (p r : ℕ) (i : Fin (2 ^ r)) (m : Fin (2 * r)) : ZMod p :=
  if m.1 % 2 = 0 then (if i.1.testBit (m.1 / 2) = false then 1 else 0)
  else (if i.1.testBit (m.1 / 2) = true then 1 else 0)

private lemma pairBitVec_support_card_le {p r : ℕ} (i : Fin (2 ^ r)) :
    (Finset.univ.filter fun m : Fin (2 * r) ↦ pairBitVec p r i m ≠ 0).card ≤ r := by
  let act : Fin r → Fin (2 * r) := fun j ↦
    if i.1.testBit j.1 = false then ⟨2 * j.1, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩
  have hsub : (Finset.univ.filter fun m : Fin (2 * r) ↦ pairBitVec p r i m ≠ 0) ⊆
      Finset.univ.image act := by
    intro m hm; have hm_ne := (Finset.mem_filter.mp hm).2
    let j : Fin r := ⟨m.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    dsimp only [act, pairBitVec] at hm_ne ⊢
    by_cases hmod : m.1 % 2 = 0 <;> by_cases hb : i.1.testBit j.1 = false
    · simp only [hb]; exact Fin.ext (by dsimp [j]; omega)
    · simp [j, hmod, hb] at hm_ne
    · simp [j, hmod, hb] at hm_ne
    · simp only [hb]; exact Fin.ext (by dsimp [j]; omega)
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))

private lemma pairBitVec_active_mem_supp {p r : ℕ} (hp : 2 ≤ p) (i : Fin (2 ^ r)) (j : Fin r) :
    (if i.1.testBit j.1 = false then (⟨2 * j.1, by omega⟩ : Fin (2 * r))
      else ⟨2 * j.1 + 1, by omega⟩) ∈
      Finset.univ.filter (fun m : Fin (2 * r) ↦ pairBitVec p r i m ≠ 0) := by
  have : Fact (1 < p) := ⟨hp⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only [pairBitVec]
  by_cases hbit : i.1.testBit j.1 = false
  · simp [hbit, show (2 * j.1) / 2 = j.1 by omega, show (2 * j.1) % 2 = 0 by omega]
  · simp [hbit, show (2 * j.1 + 1) / 2 = j.1 by omega]

private lemma pairBitVec_bit_of_mem {p r : ℕ} (i : Fin (2 ^ r)) (j : Fin r) {b : Bool}
    (hm : (if b = false then (⟨2 * j.1, by omega⟩ : Fin (2 * r))
      else ⟨2 * j.1 + 1, by omega⟩) ∈ Finset.univ.filter fun m ↦ pairBitVec p r i m ≠ 0) :
    i.1.testBit j.1 = b := by
  have hm' := (Finset.mem_filter.mp hm).2; dsimp only [pairBitVec] at hm'
  cases b
  · simp only [↓reduceIte, show (2 * j.1) / 2 = j.1 by omega,
      show (2 * j.1) % 2 = 0 by omega] at hm'
    by_contra hne; simp [Bool.eq_true_of_not_eq_false hne] at hm'
  · simp only [Bool.true_eq_false, ↓reduceIte, show (2 * j.1 + 1) / 2 = j.1 by omega,
      show (2 * j.1 + 1) % 2 ≠ 0 by omega] at hm'
    by_contra hne; simp [Bool.eq_false_of_not_eq_true hne] at hm'

private lemma pairBitVec_no_three_sunflower {p r : ℕ} (hp : 2 ≤ p)
    {I : Finset (Fin (2 ^ r))} {X₀ : Finset (Fin (2 * r))}
    {X : Fin (2 ^ r) → Finset (Fin (2 * r))} (hcard : I.card = 3)
    (hpair : (I : Set (Fin (2 ^ r))).PairwiseDisjoint X)
    (hsupp : ∀ i ∈ I, Finset.univ.filter (fun m ↦ pairBitVec p r i m ≠ 0) = X₀ ∪ X i) : False := by
  obtain ⟨i₁, I', hi₁I', hI'_ins, _⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨i₂, hi₂I', i₃, hi₃I', h23⟩ := Finset.one_lt_card.mp (by omega : 1 < I'.card)
  have hi₁I : i₁ ∈ I := hI'_ins ▸ Finset.mem_insert_self i₁ I'
  have hi₂I : i₂ ∈ I := hI'_ins ▸ Finset.mem_insert_of_mem hi₂I'
  have hi₃I : i₃ ∈ I := hI'_ins ▸ Finset.mem_insert_of_mem hi₃I'
  have h12 : i₁ ≠ i₂ := fun heq ↦ hi₁I' (heq ▸ hi₂I')
  have h13 : i₁ ≠ i₃ := fun heq ↦ hi₁I' (heq ▸ hi₃I')
  have htest_eq : ∀ j : Fin r, i₁.1.testBit j.1 = i₂.1.testBit j.1 := fun j ↦ by
    let c₀ : Fin (2 * r) := ⟨2 * j.1, by omega⟩
    let c₁ : Fin (2 * r) := ⟨2 * j.1 + 1, by omega⟩
    by_cases hc₀ : c₀ ∈ X₀
    · rw [pairBitVec_bit_of_mem i₁ j (b := false) (hsupp i₁ hi₁I ▸ Finset.mem_union_left _ hc₀),
        pairBitVec_bit_of_mem i₂ j (b := false) (hsupp i₂ hi₂I ▸ Finset.mem_union_left _ hc₀)]
    · by_cases hc₁ : c₁ ∈ X₀
      · rw [pairBitVec_bit_of_mem i₁ j (b := true) (hsupp i₁ hi₁I ▸ Finset.mem_union_left _ hc₁),
          pairBitVec_bit_of_mem i₂ j (b := true) (hsupp i₂ hi₂I ▸ Finset.mem_union_left _ hc₁)]
      · exfalso
        have hmemX : ∀ u ∈ I, (if u.1.testBit j.1 = false then c₀ else c₁) ∈ X u := fun u hu ↦ by
          have hmem := pairBitVec_active_mem_supp hp u j; rw [hsupp u hu] at hmem
          split_ifs at hmem ⊢ with hb
          · exact (Finset.mem_union.mp hmem).resolve_left hc₀
          · exact (Finset.mem_union.mp hmem).resolve_left hc₁
        have hm₁ := hmemX i₁ hi₁I; have hm₂ := hmemX i₂ hi₂I; have hm₃ := hmemX i₃ hi₃I
        cases hb₁ : i₁.1.testBit j.1 <;> cases hb₂ : i₂.1.testBit j.1 <;>
          cases hb₃ : i₃.1.testBit j.1 <;> simp only [hb₁, hb₂, hb₃, ↓reduceIte] at hm₁ hm₂ hm₃
        · exact (Finset.disjoint_left.mp (hpair hi₁I hi₂I h12) hm₁) hm₂
        · exact (Finset.disjoint_left.mp (hpair hi₁I hi₂I h12) hm₁) hm₂
        · exact (Finset.disjoint_left.mp (hpair hi₁I hi₃I h13) hm₁) hm₃
        · exact (Finset.disjoint_left.mp (hpair hi₂I hi₃I h23) hm₂) hm₃
        · exact (Finset.disjoint_left.mp (hpair hi₂I hi₃I h23) hm₂) hm₃
        · exact (Finset.disjoint_left.mp (hpair hi₁I hi₃I h13) hm₁) hm₃
        · exact (Finset.disjoint_left.mp (hpair hi₁I hi₂I h12) hm₁) hm₂
        · exact (Finset.disjoint_left.mp (hpair hi₁I hi₂I h12) hm₁) hm₂
  exact h12 (Fin.ext (Nat.eq_of_testBit_eq fun j ↦ by
    by_cases hj : j < r
    · exact htest_eq ⟨j, hj⟩
    · have h2 : 2 ^ r ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (i₁.2.trans_le h2),
        Nat.testBit_eq_false_of_lt (i₂.2.trans_le h2)]))

/-- Any constants `c₁, c₂` witnessing `ZMod.LinearFormSunflowerConjectureAt p r` (`2 ≤ p`) satisfy
`(2 : ℝ) ^ r < c₁ * (3 : ℝ) ^ c₂`, via the `2 ^ r`-vector gadget in `(ZMod p) ^ (2 * r)`. -/
theorem two_pow_lt_sunflower_threshold {p r : ℕ} (hp : 2 ≤ p) {c₁ c₂ : ℝ}
    (h : ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
      ∀ (v : Fin k → Fin n → ZMod p), (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
        ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
          I.card = t ∧ (∀ i ∈ I, Disjoint X₀ (X i)) ∧ (I : Set (Fin k)).PairwiseDisjoint X ∧
          (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
          (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x)) :
    (2 : ℝ) ^ r < c₁ * (3 : ℝ) ^ c₂ := by
  by_contra hle; push Not at hle
  obtain ⟨I, X₀, X, hcard, _, hpair, hsupp, _⟩ := h (2 * r) (2 ^ r) 3
    (Nat.one_le_pow r 2 (by decide)) (by decide)
    (by simpa [Nat.cast_pow] using hle) (pairBitVec p r) pairBitVec_support_card_le
  exact pairBitVec_no_three_sunflower hp hcard hpair hsupp

/-- The constants `c₁, c₂` in `ZMod.LinearFormSunflowerConjectureAt p r` cannot be uniform in
`r`. -/
theorem not_exists_uniform_sunflower_constants {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (r : ℕ), 1 ≤ r →
      ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
        ∀ (v : Fin k → Fin n → ZMod p), (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
          ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
            I.card = t ∧ (∀ i ∈ I, Disjoint X₀ (X i)) ∧ (I : Set (Fin k)).PairwiseDisjoint X ∧
            (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
            (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x) := by
  rintro ⟨c₁, c₂, _, _, hall⟩
  let r : ℕ := max 1 (Nat.ceil (c₁ * (3 : ℝ) ^ c₂))
  have hlt := two_pow_lt_sunflower_threshold hp (hall r (le_max_left 1 _))
  have hM_le : c₁ * (3 : ℝ) ^ c₂ ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (c₁ * (3 : ℝ) ^ c₂)))
  have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast (Nat.lt_pow_self (a := 2) (n := r) (by decide)).le
  linarith

end SunflowerLowerBound

end Papers.arxiv_2405_04391
