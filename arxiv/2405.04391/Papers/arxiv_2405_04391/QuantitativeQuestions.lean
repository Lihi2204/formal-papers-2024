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
import Mathlib.Tactic.Positivity
import Papers.arxiv_2405_04391.GreedyBallDichotomy

/-!
# Quantitative Bounds and Conditional Sunflower Consequences

This module formalizes Section 4.1 (`lines 337–358`) of Thomas Karam, *On small densities defined
without pseudorandomness* (`arXiv:2405.04391v1`), under standard Lean axioms:

1. **Inverse-power decay specialization (`cubeDensityPowerDecayConjecture_implies_boundedCard`)**:
   Specializes `LinearMap.CubeDensityPowerDecayConjecture` (Question 4.1 for the main theorem) to
   `LinearMap.BoundedCardCubeDensityPowerDecayConjecture` (Question 4.1 for the bounded-cardinality
   corollary) via the Cauchy–Davenport upper bound on `Finset.transSumsetThreshold`.
2. **Sharp exponential-in-`r` sunflower conjecture and conditional density improvements
   (`ExpLinearFormSunflowerConjectureAt`, `ExpLinearFormSunflowerConjecture`,
   `exists_sunflower_subset_of_ball_of_sunflowerConjectureAt`,
   `exists_sunflower_of_ball_of_sunflowerConjecture`,
   `cubeDensity_le_of_ball_of_sunflowerConjecture`,
   `cubeDensity_le_of_ball_of_full_sunflowerConjecture`,
   `cubeDensity_le_eps_of_sep_and_k_ge_of_sunflowerConjecture`)**:
   Formulates the intended Conjecture 4.2 threshold `k ≥ (c₁(p) * t ^ c₂(p)) ^ r` with
   `c₁(p), c₂(p) > 0` independent of `r`, bridges it to `IsLinearFormSunflower`, derives the
   improved ball cube-density bound genuinely eliminating `r!` in favor of `c₁ ^ r`, and proves
   that the first three factors `p ^ u * c₁ ^ r` in equation (8) are bounded by a power
   `C * ε ^ (-a)`.
3. **Unconditional Erdős–Rado proof of the `r`-dependent predicate
   (`zmod_linearFormSunflowerConjecture_holds`)**: Proves that `ZMod.LinearFormSunflowerConjecture`
   (which quantifies `∃ c₁ c₂` inside `∀ p r`) holds unconditionally for every `p ≥ 1` and `r ≥ 1`
   with `c₁ = p ^ r * r!` and `c₂ = r + 1`.
4. **Exponential dependence in the sparsity parameter `r` (`two_pow_lt_sunflower_threshold`,
   `not_exists_uniform_sunflower_constants`)**: Constructs a `2 ^ r`-vector binary-encoding gadget
   in `(ZMod p) ^ (2 * r)` (`p ≥ 2`) admitting no `3`-element sunflower, proving
   `(2 : ℝ) ^ r < c₁ * (3 : ℝ) ^ c₂` and ruling out `r`-uniform constants without `^ r`.

All declarations in this module live in `Papers.arxiv_2405_04391`.

## Main declarations

* `cubeDensityPowerDecayConjecture_implies_boundedCard`: specialization from
  `LinearMap.CubeDensityPowerDecayConjecture` to
  `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`.
* `ExpLinearFormSunflowerConjectureAt`, `ExpLinearFormSunflowerConjecture`: sharp Conjecture 4.2
  predicates with `r`-independent constants `c₁(p), c₂(p) > 0` and threshold `(c₁ * t ^ c₂) ^ r`.
* `exists_sunflower_subset_of_ball_of_sunflowerConjectureAt`,
  `exists_sunflower_of_ball_of_sunflowerConjecture`: extraction of `IsLinearFormSunflower`
  subfamilies inside support balls from `ExpLinearFormSunflowerConjectureAt` and
  `ExpLinearFormSunflowerConjecture`.
* `cubeDensity_le_of_ball_of_sunflowerConjecture`,
  `cubeDensity_le_of_ball_of_full_sunflowerConjecture`: conditional ball cube-density upper
  bounds eliminating `r!` in favor of `c₁ ^ r` with `c₁, c₂` independent of `r`.
* `cubeDensity_le_eps_of_sep_and_k_ge_of_sunflowerConjecture`: conditional replacement of
  `p ^ r * r!` in equation (8) by `c₁ ^ r ≤ C * ε ^ (-a)`.
* `zmod_linearFormSunflowerConjecture_holds`: unconditional Erdős–Rado proof of the
  `r`-dependent predicate `ZMod.LinearFormSunflowerConjecture`.
* `two_pow_lt_sunflower_threshold`, `not_exists_uniform_sunflower_constants`: exponential lower
  bound `(2 : ℝ) ^ r < c₁ * (3 : ℝ) ^ c₂` and impossibility of `r`-uniform constants without `^ r`.

## Source correspondence

* Section 4.1, Question 4.1 (`lines 341–345` of `arXiv:2405.04391v1`) ↔
  `cubeDensityPowerDecayConjecture_implies_boundedCard` (relating
  `LinearMap.CubeDensityPowerDecayConjecture` and
  `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`).
* Section 4.1, Conjecture 4.2 (`lines 347–353` of `arXiv:2405.04391v1`) ↔
  `ExpLinearFormSunflowerConjectureAt`, `ExpLinearFormSunflowerConjecture`,
  `exists_sunflower_subset_of_ball_of_sunflowerConjectureAt`,
  `exists_sunflower_of_ball_of_sunflowerConjecture`,
  `cubeDensity_le_of_ball_of_sunflowerConjecture`,
  `cubeDensity_le_of_ball_of_full_sunflowerConjecture`,
  `cubeDensity_le_eps_of_sep_and_k_ge_of_sunflowerConjecture`.
* Section 4.1, Remark on dependence on `r` (`lines 349–356` of `arXiv:2405.04391v1`) ↔
  `two_pow_lt_sunflower_threshold`, `not_exists_uniform_sunflower_constants`.

## Formalization Notes

* `LinearMap.CubeDensityPowerDecayConjecture`
  (`PaperLib.Combinatorics.Additive.LinearFormSunflower`) uses the translation-invariant
  threshold `Finset.transSumsetThreshold` (`L*`).
* In Section 4.1, Conjecture 4.2 (`lines 349–353`), the text restricts core agreement on `X₀`
  to `i, j ∈ I` rather than all `1 ≤ i, j ≤ k` (`not_sunflower_all_k_coincide_on_core` in
  `Papers/arxiv_2405_04391/Errata.lean`), and writes `k ≥ c₁(p) t ^ c₂(p)` without the `r`
  exponent (`not_exists_uniform_sunflower_constants`), whereas allowing `c₁, c₂` to depend on `r`
  (`ZMod.LinearFormSunflowerConjecture`) holds unconditionally by Erdős–Rado
  (`zmod_linearFormSunflowerConjecture_holds`) and fails to eliminate `r!`. The sharp predicate
  `ExpLinearFormSunflowerConjectureAt p` uses `(c₁ * t ^ c₂) ^ r ≤ k` with `c₁, c₂` uniform in
  `r`. See `README.md#formalization-notes`.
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

/-! ### Sharp Conjecture 4.2 Predicate and Conditional Sunflower Bounds -/

section ConditionalSunflower

/-- **Exponential-in-`r` linear-form sunflower conjecture at modulus `p`** (sharp formulation of
`arXiv:2405.04391v1`, Section 4.1, Conjecture 4.2, `lines 347–353`): there exist constants
`c₁, c₂ > 0` depending only on `p` (independent of `r`) such that for every `r ≥ 1`, `n`,
`k ≥ 1`, and `t ≥ 1` satisfying `(c₁ * t ^ c₂) ^ r ≤ k`, any family of `k` vectors in
`Fin n → ZMod p` each with at most `r` nonzero coordinates admits a `t`-element sunflower `I`
with core `X₀` and pairwise disjoint petals `X i` on which all `v i` (`i ∈ I`) coincide on
`X₀`. -/
def ExpLinearFormSunflowerConjectureAt (p : ℕ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (r n k t : ℕ), 1 ≤ r → 1 ≤ k → 1 ≤ t →
      (c₁ * (t : ℝ) ^ c₂) ^ r ≤ (k : ℝ) →
      ∀ (v : Fin k → Fin n → ZMod p),
        (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
        ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
          I.card = t ∧
          (∀ i ∈ I, Disjoint X₀ (X i)) ∧
          (I : Set (Fin k)).PairwiseDisjoint X ∧
          (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
          (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x)

/-- Definitional unfolding of `ExpLinearFormSunflowerConjectureAt`. -/
theorem expLinearFormSunflowerConjectureAt_def (p : ℕ) :
    ExpLinearFormSunflowerConjectureAt p =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (r n k t : ℕ), 1 ≤ r → 1 ≤ k → 1 ≤ t →
          (c₁ * (t : ℝ) ^ c₂) ^ r ≤ (k : ℝ) →
          ∀ (v : Fin k → Fin n → ZMod p),
            (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
            ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
              I.card = t ∧
              (∀ i ∈ I, Disjoint X₀ (X i)) ∧
              (I : Set (Fin k)).PairwiseDisjoint X ∧
              (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
              (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x)) := by rfl

/-- Characterization of `ExpLinearFormSunflowerConjectureAt`. -/
theorem expLinearFormSunflowerConjectureAt_iff (p : ℕ) :
    ExpLinearFormSunflowerConjectureAt p ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (r n k t : ℕ), 1 ≤ r → 1 ≤ k → 1 ≤ t →
          (c₁ * (t : ℝ) ^ c₂) ^ r ≤ (k : ℝ) →
          ∀ (v : Fin k → Fin n → ZMod p),
            (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
            ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
              I.card = t ∧
              (∀ i ∈ I, Disjoint X₀ (X i)) ∧
              (I : Set (Fin k)).PairwiseDisjoint X ∧
              (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
              (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x) := by rfl

/-- **Full exponential-in-`r` linear-form sunflower conjecture** (`arXiv:2405.04391v1`, Section 4.1,
Conjecture 4.2): `ExpLinearFormSunflowerConjectureAt p` holds for every modulus `p ≥ 1`. -/
def ExpLinearFormSunflowerConjecture : Prop :=
  ∀ p : ℕ, 1 ≤ p → ExpLinearFormSunflowerConjectureAt p

/-- Definitional unfolding of `ExpLinearFormSunflowerConjecture`. -/
theorem expLinearFormSunflowerConjecture_def :
    ExpLinearFormSunflowerConjecture =
      (∀ p : ℕ, 1 ≤ p → ExpLinearFormSunflowerConjectureAt p) := by rfl

/-- Characterization of `ExpLinearFormSunflowerConjecture`. -/
@[simp, grind =]
theorem expLinearFormSunflowerConjecture_iff :
    ExpLinearFormSunflowerConjecture ↔
      ∀ p : ℕ, 1 ≤ p → ExpLinearFormSunflowerConjectureAt p := by rfl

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

/-- Bridge from `ExpLinearFormSunflowerConjectureAt p` to `IsLinearFormSunflower`, with constants
`c₁, c₂ > 0` depending only on `p` (independent of `r`). -/
theorem exists_sunflower_subset_of_ball_of_sunflowerConjectureAt {p : ℕ}
    (hconj : ExpLinearFormSunflowerConjectureAt p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (r n k t : ℕ) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
        (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        1 ≤ r → 1 ≤ k → 1 ≤ t → (c₁ * (t : ℝ) ^ c₂) ^ r ≤ (k : ℝ) →
        (∀ i, φ i ∈ supportBall φ₀ r) →
        ∃ (I : Finset (Fin k)) (φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
          I.card = t ∧ IsLinearFormSunflower I φ₀' φ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hsun⟩ := (expLinearFormSunflowerConjectureAt_iff p).mp hconj
  refine ⟨c₁, c₂, hc₁, hc₂, fun r n k t φ₀ φ hr hk ht hkt hball ↦ ?_⟩
  let v : Fin k → Fin n → ZMod p := fun i j ↦ (φ i - φ₀) (Pi.single j 1)
  have hv : ∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r := fun i ↦ by
    have hfilt : Finset.univ.filter (fun j ↦ v i j ≠ 0) = (φ i - φ₀).zmodSupport := by
      ext j; simp [v, mem_zmodSupport_iff]
    rw [hfilt, ← supportDist_def]; exact mem_supportBall_iff.mp (hball i)
  obtain ⟨I, X₀, X, hcard, hdisj, hpair, hsupp, hcoinc⟩ := hsun r n k t hr hk ht hkt v hv
  obtain ⟨φ₀', hsun'⟩ := exists_linearFormSunflower_of_vec ht φ₀ φ hcard hdisj hpair hsupp hcoinc
  exact ⟨I, φ₀', hcard, hsun'⟩

/-- Bridge from `ExpLinearFormSunflowerConjecture` (`1 ≤ p`) to `IsLinearFormSunflower`. -/
theorem exists_sunflower_of_ball_of_sunflowerConjecture
    (hconj : ExpLinearFormSunflowerConjecture) {p : ℕ} (hp : 1 ≤ p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (r n k t : ℕ) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
        (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        1 ≤ r → 1 ≤ k → 1 ≤ t → (c₁ * (t : ℝ) ^ c₂) ^ r ≤ (k : ℝ) →
        (∀ i, φ i ∈ supportBall φ₀ r) →
        ∃ (I : Finset (Fin k)) (φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
          I.card = t ∧ IsLinearFormSunflower I φ₀' φ :=
  exists_sunflower_subset_of_ball_of_sunflowerConjectureAt
    ((expLinearFormSunflowerConjecture_iff.mp hconj) p hp)

private lemma mul_rpow_eq_threshold {c₁ c₂ : ℝ} (t r : ℕ) :
    (c₁ * (t : ℝ) ^ c₂) ^ r = c₁ ^ r * (t : ℝ) ^ (c₂ * (r : ℝ)) := by
  rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ c₂) r, ← Real.rpow_mul (Nat.cast_nonneg t)]

private lemma cubeDensity_le_pow_of_sunflower_data {p n k r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsun : ∀ (r n k t : ℕ) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
      (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      1 ≤ r → 1 ≤ k → 1 ≤ t → (c₁ * (t : ℝ) ^ c₂) ^ r ≤ (k : ℝ) →
      (∀ i, φ i ∈ supportBall φ₀ r) →
      ∃ (I : Finset (Fin k)) (φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        I.card = t ∧ IsLinearFormSunflower I φ₀' φ)
    {E : Fin k → Finset (ZMod p)} {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hE : ∀ i, E i ≠ Finset.univ) (hball : ∀ i, φ i ∈ supportBall φ₀ r)
    (hsep : ∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card) :
    Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
      (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^
        (⌊((k : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ)))⌋₊ - 1) := by
  set t : ℕ := ⌊((k : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ)))⌋₊
  by_cases ht2 : 2 ≤ t
  · have hc₁r : 0 < c₁ ^ r := pow_pos hc₁ r
    have hkc : 0 ≤ (k : ℝ) / c₁ ^ r := div_nonneg (Nat.cast_nonneg k) hc₁r.le
    have hc₂r : 0 < c₂ * (r : ℝ) := mul_pos hc₂ (by exact_mod_cast hr)
    have hkt : (c₁ * (t : ℝ) ^ c₂) ^ r ≤ (k : ℝ) := by
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg t)
        (Nat.floor_le (Real.rpow_nonneg hkc _)) hc₂r.le
      rw [← Real.rpow_mul hkc, one_div_mul_cancel hc₂r.ne', Real.rpow_one] at hrpow
      rw [mul_rpow_eq_threshold t r]
      exact (mul_le_mul_of_nonneg_left hrpow hc₁r.le).trans_eq (mul_div_cancel₀ _ hc₁r.ne')
    obtain ⟨I, φ₀', hI_card, hsun'⟩ := hsun r n k t φ₀ φ hr hk (by omega) hkt hball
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

/-- Conditional improved ball cube-density bound genuinely eliminating `r!` (replacing `p ^ r * r!`
by `c₁ ^ r` with `c₁, c₂ > 0` independent of `r`) under `ExpLinearFormSunflowerConjectureAt p`. -/
theorem cubeDensity_le_of_ball_of_sunflowerConjecture {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) (hconj : ExpLinearFormSunflowerConjectureAt p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (r n k : ℕ) {E : Fin k → Finset (ZMod p)}
        {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
        {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p},
        1 ≤ r → 1 ≤ k → (∀ i, E i ≠ Finset.univ) → (∀ i, φ i ∈ supportBall φ₀ r) →
        (∀ i j, i ≠ j →
          2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
            (φ j - φ i).zmodSupport.card) →
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
          (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^
            (⌊((k : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ)))⌋₊ - 1) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hsun⟩ :=
    exists_sunflower_subset_of_ball_of_sunflowerConjectureAt hconj
  exact ⟨c₁, c₂, hc₁, hc₂, fun r n k E φ₀ φ hr hk hE hball hsep ↦
    cubeDensity_le_pow_of_sunflower_data hS hc₁ hc₂ hsun hr hk hE hball hsep⟩

/-- Conditional improved ball cube-density bound assuming `ExpLinearFormSunflowerConjecture`. -/
theorem cubeDensity_le_of_ball_of_full_sunflowerConjecture {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) (hconj : ExpLinearFormSunflowerConjecture) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (r n k : ℕ) {E : Fin k → Finset (ZMod p)}
        {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
        {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p},
        1 ≤ r → 1 ≤ k → (∀ i, E i ≠ Finset.univ) → (∀ i, φ i ∈ supportBall φ₀ r) →
        (∀ i j, i ≠ j →
          2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
            (φ j - φ i).zmodSupport.card) →
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
          (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^
            (⌊((k : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ)))⌋₊ - 1) :=
  cubeDensity_le_of_ball_of_sunflowerConjecture hS
    ((expLinearFormSunflowerConjecture_iff.mp hconj) p (Fact.out : p.Prime).one_lt.le)

private lemma exp_bound_of_ball_pow {p : ℕ} [Fact p.Prime] {d β x : ℝ}
    (hd : d ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpow : ∀ (_ : 2 ≤ x), d ≤ (p : ℝ) * (1 - β) ^ (⌊x⌋₊ - 1)) :
    d ≤ (p : ℝ) * Real.exp (-β * (x - 2)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hx2 : 2 ≤ x
  · have h1m_nonneg : 0 ≤ 1 - β := by linarith
    have h1m_exp : 1 - β ≤ Real.exp (-β) := by linarith [Real.add_one_le_exp (-β)]
    have hx_sub : x - 2 ≤ ((⌊x⌋₊ - 1 : ℕ) : ℝ) := by
      have h2 : (2 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.lt_floor_add_one x]
    have hmul : -β * ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ -β * (x - 2) := by
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hx_sub hβ0
    calc
      d ≤ (p : ℝ) * (1 - β) ^ (⌊x⌋₊ - 1) := hpow hx2
      _ ≤ (p : ℝ) * (Real.exp (-β)) ^ (⌊x⌋₊ - 1) := by gcongr
      _ = (p : ℝ) * Real.exp (-β * ((⌊x⌋₊ - 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (p : ℝ) * Real.exp (-β * (x - 2)) := by gcongr
  · push Not at hx2
    have h1_le_exp : 1 ≤ Real.exp (-β * (x - 2)) := by
      rw [show -β * (x - 2) = β * (2 - x) by ring]
      exact Real.one_le_exp (mul_nonneg hβ0 (by linarith))
    calc
      d ≤ 1 := hd
      _ ≤ (p : ℝ) * 1 := by linarith
      _ ≤ (p : ℝ) * Real.exp (-β * (x - 2)) := by gcongr

/-- Conditional replacement of `p ^ r * r!` in equation (8) (`arXiv:2405.04391v1`,
Section 4.1, `lines 347–353`) under `ExpLinearFormSunflowerConjectureAt p`: there exist
`c₁, c₂, C, a > 0` depending only on `p` (independent of `ε, r, k, n`) such that for
`0 < ε ≤ 2 / Real.exp 1`, `u = ⌈p * log (2 / ε)⌉₊`, and `r = ⌊5 * p ^ 4 * log (2 / ε)⌋₊`, the
combined factor `p ^ u * c₁ ^ r` is at most `C * ε ^ (-a)`, and for `k ≥ 1`,
`p ^ u * c₁ ^ r * (β⁻¹ * log (p / ε) + 2) ^ (c₂ * r) ≤ k` suffices for cube density `≤ ε`. -/
theorem cubeDensity_le_eps_of_sep_and_k_ge_of_sunflowerConjecture {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) (hconj : ExpLinearFormSunflowerConjectureAt p) :
    ∃ c₁ c₂ C a : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧ 0 < a ∧
      ∀ (n k : ℕ) {E : Fin k → Finset (ZMod p)}
        {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
        {ε : ℝ}, 0 < ε → ε ≤ 2 / Real.exp 1 →
        ∀ {u r : ℕ}, u = Nat.ceil ((p : ℝ) * Real.log (2 / ε)) →
        r = Nat.floor (5 * (p : ℝ) ^ 4 * Real.log (2 / ε)) →
        (p : ℝ) ^ u * c₁ ^ r ≤ C * ε ^ (-a) ∧
        (1 ≤ k →
          ((p : ℝ) ^ u * c₁ ^ r *
            ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) + 2) ^
              (c₂ * (r : ℝ)) ≤ (k : ℝ)) →
          (∀ i, E i ≠ Finset.univ) →
          (∀ i j, i ≠ j →
            2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
              (φ j - φ i).zmodSupport.card) →
          Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ ε) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hsun⟩ :=
    exists_sunflower_subset_of_ball_of_sunflowerConjectureAt hconj
  let a : ℝ := ((p : ℝ) + 1) * Real.log (p : ℝ) + 5 * (p : ℝ) ^ 4 * max 0 (Real.log c₁) + 1
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have ha_pos : 0 < a := by
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    dsimp [a]
    positivity
  let C : ℝ := (2 : ℝ) ^ a
  have hC_pos : 0 < C := Real.rpow_pos_of_pos two_pos a
  refine ⟨c₁, c₂, C, a, hc₁, hc₂, hC_pos, ha_pos, fun n k E φ ε hε0 hε1 u r hu hr ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hL_ge : 1 ≤ Real.log (2 / ε) := by
    have hdiv : Real.exp 1 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by
      simpa [mul_comm] using (le_div_iff₀ (Real.exp_pos 1)).mp hε1)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hdiv
  have hfactor : (p : ℝ) ^ u * c₁ ^ r ≤ C * ε ^ (-a) := by
    have hu_le : (u : ℝ) ≤ ((p : ℝ) + 1) * Real.log (2 / ε) := by
      rw [hu]
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (p : ℝ) * Real.log (2 / ε))).le
      nlinarith
    have hr_le : (r : ℝ) ≤ 5 * (p : ℝ) ^ 4 * Real.log (2 / ε) := by
      rw [hr]
      exact Nat.floor_le (by positivity)
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hlog_sum : (u : ℝ) * Real.log (p : ℝ) + (r : ℝ) * Real.log c₁ ≤
        a * Real.log (2 / ε) := by
      have h1 : (u : ℝ) * Real.log (p : ℝ) ≤ ((p : ℝ) + 1) * Real.log (2 / ε) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hu_le hlogp_nn
      have h2 : (r : ℝ) * Real.log c₁ ≤ (r : ℝ) * max 0 (Real.log c₁) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg r)
      have h3 : (r : ℝ) * max 0 (Real.log c₁) ≤
          5 * (p : ℝ) ^ 4 * Real.log (2 / ε) * max 0 (Real.log c₁) :=
        mul_le_mul_of_nonneg_right hr_le (le_max_left _ _)
      dsimp [a]
      nlinarith
    have hlog_split : a * Real.log (2 / ε) = Real.log C + (-a) * Real.log ε := by
      rw [Real.log_div two_pos.ne' hε0.ne', show C = (2 : ℝ) ^ a by rfl, Real.log_rpow two_pos]
      ring
    calc
      (p : ℝ) ^ u * c₁ ^ r
          = Real.exp ((u : ℝ) * Real.log (p : ℝ)) * Real.exp ((r : ℝ) * Real.log c₁) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast,
              Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos hc₁, mul_comm (Real.log _),
              mul_comm (Real.log _)]
      _ = Real.exp ((u : ℝ) * Real.log (p : ℝ) + (r : ℝ) * Real.log c₁) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (a * Real.log (2 / ε)) := Real.exp_le_exp.mpr hlog_sum
      _ = Real.exp (Real.log C) * Real.exp ((-a) * Real.log ε) := by
          rw [hlog_split, Real.exp_add]
      _ = C * ε ^ (-a) := by
          rw [Real.exp_log hC_pos, Real.rpow_def_of_pos hε0, mul_comm (-a)]
  refine ⟨hfactor, fun hk1 hk_ge hE hsep ↦ ?_⟩
  have hu_ge : 1 ≤ u := by
    rw [hu]
    exact Nat.one_le_cast.mp ((by nlinarith : (1 : ℝ) ≤ (p : ℝ) * Real.log (2 / ε)).trans
      (Nat.le_ceil _))
  have hr_ge : 1 ≤ r := by
    rw [hr]
    have hp4 : (16 : ℝ) ≤ (p : ℝ) ^ 4 := by
      have hp2sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h5p4 : ((1 : ℕ) : ℝ) ≤ 5 * (p : ℝ) ^ 4 * Real.log (2 / ε) := by
      rw [Nat.cast_one]; nlinarith
    exact Nat.le_floor h5p4
  have hlt2 : ε < 2 :=
    hε1.trans_lt (div_lt_self two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hlog_div : 0 < Real.log ((p : ℝ) / ε) :=
    Real.log_pos ((one_lt_div hε0).mpr (hlt2.trans_le hp2))
  have hβ_pos : 0 < Finset.minNonzeroCubeProb p S := Finset.minNonzeroCubeProb_pos hS
  have hβ_le_one : Finset.minNonzeroCubeProb p S ≤ 1 := Finset.minNonzeroCubeProb_le_one p S
  let A : ℝ := (Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) + 2
  rcases exists_separated_sub_or_ball_partition hu_ge hk1 r φ with
    ⟨I, hI_card, hI_sep⟩ | ⟨φ₀, J, hJ_card, hJ_supp⟩
  · exact cubeDensity_le_eps_of_separated_sub hS hE hε0 hε1 hu hr hI_card hI_sep
  · let e : J ≃ Fin J.card := J.equivFin
    let φJ : Fin J.card → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun i ↦ φ (e.symm i).1
    let EJ : Fin J.card → Finset (ZMod p) := fun i ↦ E (e.symm i).1
    have hJ_pos : 0 < J.card := by
      by_contra hJ0
      have hJeq0 : J.card = 0 := by omega
      rw [hJeq0, mul_zero] at hJ_card
      omega
    have hmono : Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
        Finset.cubeDensity S (fun x ↦ ∀ i, φJ i x ∈ EJ i) :=
      Finset.cubeDensity_mono fun _ _ hx i ↦ hx (e.symm i).1
    have hJ_ball : ∀ i, φJ i ∈ supportBall φ₀ r := fun i ↦ by
      rw [mem_supportBall_iff, supportDist_def]
      exact hJ_supp (e.symm i).1 (e.symm i).2
    have hJ_sep : ∀ i j, i ≠ j →
        2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (EJ u)) - 1 ≤
          (φJ j - φJ i).zmodSupport.card := fun i j hij ↦ by
      have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h ↦ hij (e.symm.injective (Subtype.ext h))
      have hsup : (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (EJ u)) ≤
          Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u) :=
        Finset.sup_le fun u _ ↦ Finset.le_sup (f := fun t ↦ Finset.transSumsetThreshold S (E t))
          (Finset.mem_univ (e.symm u).1)
      exact (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hsup) 1).trans
        (hsep (e.symm i).1 (e.symm j).1 hne)
    have hpow_J := cubeDensity_le_pow_of_sunflower_data hS hc₁ hc₂ hsun hr_ge hJ_pos
      (fun i ↦ hE (e.symm i).1) hJ_ball hJ_sep
    have hexp_J : Finset.cubeDensity S (fun x ↦ ∀ i, φJ i x ∈ EJ i) ≤
        (p : ℝ) * Real.exp (-Finset.minNonzeroCubeProb p S *
          (((J.card : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ))) - 2)) :=
      exp_bound_of_ball_pow (Finset.cubeDensity_le_one S _) hβ_pos.le hβ_le_one (fun _ ↦ hpow_J)
    have hpu_pos : (0 : ℝ) < (p : ℝ) ^ u := pow_pos hp_pos u
    have hc₁r_pos : 0 < c₁ ^ r := pow_pos hc₁ r
    have hc₂r_pos : 0 < c₂ * (r : ℝ) := mul_pos hc₂ (by exact_mod_cast hr_ge)
    have hJ_cardR : (p : ℝ) ^ u * c₁ ^ r * A ^ (c₂ * (r : ℝ)) ≤ (p : ℝ) ^ u * (J.card : ℝ) :=
      hk_ge.trans (by exact_mod_cast hJ_card)
    have hA_pow_le : A ^ (c₂ * (r : ℝ)) ≤ (J.card : ℝ) / c₁ ^ r := by
      have h1 : c₁ ^ r * A ^ (c₂ * (r : ℝ)) ≤ (J.card : ℝ) := by
        refine le_of_mul_le_mul_left ?_ hpu_pos
        simpa [mul_assoc] using hJ_cardR
      exact (le_div_iff₀ hc₁r_pos).mpr (by linarith)
    have hA_le : A ≤ ((J.card : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ))) := by
      have hA_nn : 0 ≤ A := by dsimp [A]; positivity
      have hpow_eq : (A ^ (c₂ * (r : ℝ))) ^ (1 / (c₂ * (r : ℝ))) = A := by
        rw [← Real.rpow_mul hA_nn, mul_one_div_cancel hc₂r_pos.ne', Real.rpow_one]
      rw [← hpow_eq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hA_pow_le (by positivity)
    have hexp_le_eps : (p : ℝ) * Real.exp (-Finset.minNonzeroCubeProb p S *
        (((J.card : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ))) - 2)) ≤ ε := by
      have hsub : (Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) ≤
          ((J.card : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ))) - 2 := by
        dsimp only [A] at hA_le; linarith
      have harg : -Finset.minNonzeroCubeProb p S *
          (((J.card : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ))) - 2) ≤ Real.log (ε / (p : ℝ)) := by
        calc
          -Finset.minNonzeroCubeProb p S *
              (((J.card : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ))) - 2)
              ≤ -Finset.minNonzeroCubeProb p S *
                  ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε)) := by
                rw [neg_mul, neg_mul, neg_le_neg_iff]
                exact mul_le_mul_of_nonneg_left hsub hβ_pos.le
          _ = -Real.log ((p : ℝ) / ε) := by
              rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul]
          _ = Real.log (ε / (p : ℝ)) := by rw [← Real.log_inv, inv_div]
      calc
        (p : ℝ) * Real.exp (-Finset.minNonzeroCubeProb p S *
            (((J.card : ℝ) / c₁ ^ r) ^ (1 / (c₂ * (r : ℝ))) - 2))
            ≤ (p : ℝ) * Real.exp (Real.log (ε / (p : ℝ))) := by gcongr
        _ = (p : ℝ) * (ε / (p : ℝ)) := by rw [Real.exp_log (div_pos hε0 hp_pos)]
        _ = ε := mul_div_cancel₀ ε hp_pos.ne'
    exact hmono.trans (hexp_J.trans hexp_le_eps)

end ConditionalSunflower

/-! ### Unconditional Erdős–Rado Proof of the `r`-Dependent Predicate -/

section ErdosRadoWeakPredicate

private lemma mul_card_le_sdiff_erdosRado {p t r z u_card i_card : ℕ}
    (hp2 : 2 ≤ p) (ht : 1 ≤ t) (hz : z ≤ t - 1) (hu : u_card ≤ (t - 1) * (r + 1))
    (hcard : p ^ (r + 1) * (r + 1).factorial * t ^ (r + 2) ≤ i_card + z) :
    let N := p ^ r * r.factorial * t ^ (r + 1)
    u_card * (p - 1) * N ≤ i_card ∧ 0 < N ∧ 0 < i_card := by
  intro N
  have hp_pos : 0 < p := by omega
  have hN_pos : 0 < N :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp_pos) (Nat.factorial_pos r)) (Nat.pow_pos ht)
  have h1 : u_card * (p - 1) + 1 ≤ p * (r + 1) * t := by
    have hle1 : u_card * (p - 1) ≤ (t - 1) * (r + 1) * (p - 1) :=
      Nat.mul_le_mul_right (p - 1) hu
    have hmul_eq : (t - 1) * (r + 1) * (p - 1) + (r + 1) * (t - 1) =
        p * (r + 1) * (t - 1) := by
      have : (p - 1) + 1 = p := by omega
      calc
        (t - 1) * (r + 1) * (p - 1) + (r + 1) * (t - 1)
            = (r + 1) * (t - 1) * ((p - 1) + 1) := by ring
        _ = (r + 1) * (t - 1) * p := by rw [this]
        _ = p * (r + 1) * (t - 1) := by ring
    have hle2 : p * (r + 1) * (t - 1) + 1 ≤ p * (r + 1) * t := by
      have hpr : 1 ≤ p * (r + 1) := Nat.mul_pos hp_pos (Nat.succ_pos r)
      have ht_eq : p * (r + 1) * t = p * (r + 1) * (t - 1) + p * (r + 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, mul_add, mul_one]
      omega
    omega
  have hmul : (u_card * (p - 1) + 1) * N ≤ p ^ (r + 1) * (r + 1).factorial * t ^ (r + 2) := by
    calc
      (u_card * (p - 1) + 1) * N ≤ p * (r + 1) * t * N := Nat.mul_le_mul_right N h1
      _ = p ^ (r + 1) * (r + 1).factorial * t ^ (r + 2) := by
          dsimp [N]
          rw [pow_succ', Nat.factorial_succ, pow_succ]
          ring
  have hle_total : u_card * (p - 1) * N + N ≤ i_card + z := by
    have : u_card * (p - 1) * N + N = (u_card * (p - 1) + 1) * N := by ring
    linarith [hmul, hcard]
  have hz_lt_N : z < N := by
    have hle_pow : t ≤ t ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) t
    have hle_N : t ≤ N := by
      have h1_le : 1 ≤ p ^ r * r.factorial :=
        Nat.mul_pos (Nat.pow_pos hp_pos) (Nat.factorial_pos r)
      simpa [N, one_mul] using Nat.mul_le_mul h1_le hle_pow
    omega
  refine ⟨by omega, hN_pos, ?_⟩
  omega

private lemma erdosRado_vec_sunflower {p n k t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    ∀ (r : ℕ) (I₀ : Finset (Fin k)) (v : Fin k → Fin n → ZMod p),
      I₀.Nonempty →
      (∀ i ∈ I₀, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
      p ^ r * r.factorial * t ^ (r + 1) ≤ I₀.card →
      ∃ I ⊆ I₀, ∃ (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
        I.card = t ∧
        (∀ i ∈ I, Disjoint X₀ (X i)) ∧
        (I : Set (Fin k)).PairwiseDisjoint X ∧
        (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
        (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x) := by
  classical
  intro r
  induction r with
  | zero =>
    intro I₀ v _ hsupp hcard
    have htk : t ≤ I₀.card := by simpa using hcard
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq htk
    refine ⟨I, hIsub, ∅, fun _ ↦ ∅, hIcard, fun _ _ ↦ Finset.disjoint_empty_left _,
      fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _, fun i hi ↦ ?_, fun _ _ _ _ _ hx ↦ ?_⟩
    · simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hsupp i (hIsub hi)))]
    · simp at hx
  | succ r ih =>
    intro I₀ v _ hsupp hcard
    let supp : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ v i j ≠ 0
    let cands : Finset (Finset (Fin k)) :=
      I₀.powerset.filter fun M ↦ (M : Set (Fin k)).PairwiseDisjoint supp
    have hcands : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset I₀), by simp⟩⟩
    obtain ⟨M, hMcands, hM_max⟩ := Finset.exists_max_image cands Finset.card hcands
    obtain ⟨hMI₀_pow, hM_disj⟩ := Finset.mem_filter.mp hMcands
    have hMI₀ : M ⊆ I₀ := Finset.mem_powerset.mp hMI₀_pow
    by_cases hMt : t ≤ M.card
    · obtain ⟨I, hIM, hIcard⟩ := Finset.exists_subset_card_eq hMt
      exact ⟨I, hIM.trans hMI₀, ∅, supp, hIcard, fun _ _ ↦ Finset.disjoint_empty_left _,
        hM_disj.subset (Finset.coe_subset.mpr hIM), fun _ _ ↦ by simp [supp],
        fun _ _ _ _ _ hx ↦ by simp at hx⟩
    · have hM_lt : M.card ≤ t - 1 := by omega
      let U : Finset (Fin n) := M.biUnion supp
      have hU_card : U.card ≤ (t - 1) * (r + 1) := calc
        U.card ≤ ∑ j ∈ M, (supp j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ M, (r + 1) := Finset.sum_le_sum fun j hj ↦ hsupp j (hMI₀ hj)
        _ = M.card * (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (t - 1) * (r + 1) := Nat.mul_le_mul_right (r + 1) hM_lt
      have hcard_sdiff : p ^ (r + 1) * (r + 1).factorial * t ^ (r + 2) ≤
          (I₀ \ M).card + M.card := by
        rwa [Finset.card_sdiff_of_subset hMI₀, Nat.sub_add_cancel (Finset.card_le_card hMI₀)]
      obtain ⟨hbound, hN_pos, hsdiff_pos⟩ :=
        mul_card_le_sdiff_erdosRado hp ht hM_lt hU_card hcard_sdiff
      let N : ℕ := p ^ r * r.factorial * t ^ (r + 1)
      have hint : ∀ i ∈ I₀ \ M, ∃ z ∈ U, v i z ≠ 0 := fun i hi ↦ by
        obtain ⟨hiI₀, hiM⟩ := Finset.mem_sdiff.mp hi
        by_contra hnone
        push Not at hnone
        have hdisj_i : ∀ j ∈ M, Disjoint (supp i) (supp j) := fun j hj ↦
          Finset.disjoint_left.mpr fun z hzi hzj ↦
            (Finset.mem_filter.mp hzi).2 (hnone z (Finset.mem_biUnion.mpr ⟨j, hj, hzj⟩))
        have hM_ins_disj : ((insert i M : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint supp := by
          rw [Finset.coe_insert]
          exact hM_disj.insert fun j hj _ ↦ hdisj_i j hj
        have hins_mem : insert i M ∈ cands := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiI₀, hMI₀⟩), hM_ins_disj⟩
        have hle := hM_max (insert i M) hins_mem
        rw [Finset.card_insert_of_notMem hiM] at hle
        omega
      have hp_ne : NeZero p := ⟨by omega⟩
      let P : Finset (Fin n × ZMod p) := U ×ˢ (Finset.univ.erase (0 : ZMod p))
      have hP_card : P.card = U.card * (p - 1) := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
      let g : Fin k → Fin n × ZMod p := fun i ↦
        if hi : i ∈ I₀ \ M then
          let z := (hint i hi).choose
          (z, v i z)
        else (⟨0, by
          by_contra hn0
          have hne0 : n = 0 := by omega
          subst hne0
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hsdiff_pos
          obtain ⟨z, hzU, _⟩ := hint i₀ hi₀
          exact Fin.elim0 z⟩, 0)
      have hg_maps : ∀ i ∈ I₀ \ M, g i ∈ P := fun i hi ↦ by
        simp only [g, hi, ↓reduceDIte, P, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
          and_true, ne_eq]
        exact ⟨(hint i hi).choose_spec.1, (hint i hi).choose_spec.2⟩
      have hN_le_fib : ∃ y ∈ P, N ≤ ((I₀ \ M).filter fun i ↦ g i = y).card := by
        by_contra hnone
        push Not at hnone
        have hlt_all : ∀ y ∈ P, ((I₀ \ M).filter fun i ↦ g i = y).card ≤ N - 1 := fun y hy ↦
          Nat.le_sub_one_of_lt (hnone y hy)
        have hsum_eq : (I₀ \ M).card = ∑ y ∈ P, ((I₀ \ M).filter fun i ↦ g i = y).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hi ↦ ⟨g i, hg_maps i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ ↦ hi⟩
          · intro y₁ _ y₂ _ hne
            exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
              hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
        have hsum_le : (I₀ \ M).card ≤ P.card * (N - 1) := by
          calc
            (I₀ \ M).card = ∑ y ∈ P, ((I₀ \ M).filter fun i ↦ g i = y).card := hsum_eq
            _ ≤ ∑ _y ∈ P, (N - 1) := Finset.sum_le_sum hlt_all
            _ = P.card * (N - 1) := by rw [Finset.sum_const, smul_eq_mul]
        have hPN : P.card * (N - 1) ≤ P.card * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)
        have hP_mul_le : P.card * N ≤ (I₀ \ M).card := by rw [hP_card]; exact hbound
        have hP_pos : 0 < P.card := by
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hsdiff_pos
          exact Finset.card_pos.mpr ⟨g i₀, hg_maps i₀ hi₀⟩
        have h1 : P.card * N = P.card * (N - 1) + P.card := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
        omega
      obtain ⟨⟨z₀, u₀⟩, hyP, hJ_card⟩ := hN_le_fib
      have hu₀_ne : u₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hyP).2).1
      let J : Finset (Fin k) := (I₀ \ M).filter fun i ↦ g i = (z₀, u₀)
      have hJ_sub : J ⊆ I₀ := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (hN_pos.trans_le hJ_card)
      have hJv : ∀ i ∈ J, v i z₀ = u₀ := fun i hi ↦ by
        obtain ⟨hiM, hgi⟩ := Finset.mem_filter.mp hi
        dsimp only [g] at hgi
        simp only [hiM, ↓reduceDIte] at hgi
        have h1 := congrArg Prod.fst hgi
        have h2 := congrArg Prod.snd hgi
        dsimp at h1 h2
        rw [← h1]
        exact h2
      let v' : Fin k → Fin n → ZMod p := fun i j ↦ if j = z₀ then 0 else v i j
      have hv'_supp : ∀ i ∈ J, (Finset.univ.filter fun j ↦ v' i j ≠ 0).card ≤ r := fun i hi ↦ by
        have hsub : (Finset.univ.filter fun j ↦ v' i j ≠ 0) ⊆ (supp i).erase z₀ := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          by_cases hjz : j = z₀
          · simp [v', hjz] at hj'
          · exact Finset.mem_erase.mpr ⟨hjz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [v', hjz] using hj'⟩⟩
        have hz₀_mem : z₀ ∈ supp i := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hJv i hi).symm ▸ hu₀_ne⟩
        have hcard_erase : ((supp i).erase z₀).card = (supp i).card - 1 :=
          Finset.card_erase_of_mem hz₀_mem
        have hsupp_i : (supp i).card ≤ r + 1 := hsupp i (hJ_sub hi)
        exact (Finset.card_le_card hsub).trans (by rw [hcard_erase]; omega)
      obtain ⟨I, hIJ, X₀', X, hIcard, hdisj', hpair', hsupp', hcoinc'⟩ :=
        ih J v' hJ_ne hv'_supp hJ_card
      have hz₀_not_v' : ∀ i, z₀ ∉ Finset.univ.filter fun j ↦ v' i j ≠ 0 := fun i hz ↦ by
        have := (Finset.mem_filter.mp hz).2
        simp [v'] at this
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      have hz₀_not_X₀' : z₀ ∉ X₀' := fun hz ↦ by
        obtain ⟨i₀, hi₀⟩ := hI_ne
        exact hz₀_not_v' i₀ (hsupp' i₀ hi₀ ▸ Finset.mem_union_left _ hz)
      have hz₀_not_X : ∀ i ∈ I, z₀ ∉ X i := fun i hi hz ↦
        hz₀_not_v' i (hsupp' i hi ▸ Finset.mem_union_right _ hz)
      refine ⟨I, hIJ.trans hJ_sub, insert z₀ X₀', X, hIcard, ?_, hpair', ?_, ?_⟩
      · intro i hi
        exact Finset.disjoint_insert_left.mpr ⟨hz₀_not_X i hi, hdisj' i hi⟩
      · intro i hi
        ext j
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        by_cases hjz : j = z₀
        · subst hjz
          simp [hJv i (hIJ hi), hu₀_ne]
        · have hmem' : j ∈ Finset.univ.filter (fun m ↦ v' i m ≠ 0) ↔ j ∈ X₀' ∪ X i := by
            rw [hsupp' i hi]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, v', hjz,
            ↓reduceIte] at hmem'
          simpa [hjz] using hmem'
      · intro i hi j hj x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (hJv i (hIJ hi)).trans (hJv j (hIJ hj)).symm
        · have hne_z₀ : x ≠ z₀ := fun heq ↦ hz₀_not_X₀' (heq ▸ hx')
          have hco := hcoinc' i hi j hj x hx'
          simpa [v', hne_z₀] using hco

/-- **Unconditional Erdős–Rado proof of `ZMod.LinearFormSunflowerConjecture`**:
because `ZMod.LinearFormSunflowerConjecture` places `∃ c₁ c₂` inside `∀ p r`, the constants
`c₁ = p ^ r * r!` and `c₂ = r + 1` unconditionally satisfy
`ZMod.LinearFormSunflowerConjectureAt p r` for every `p ≥ 1` and `r ≥ 1` (even without assuming
`p` is prime). This demonstrates why `c₁, c₂` must be uniform in `r` with threshold
`(c₁ * t ^ c₂) ^ r` (`ExpLinearFormSunflowerConjecture`) for Conjecture 4.2 to remain genuinely
open and eliminate `r!`. -/
theorem zmod_linearFormSunflowerConjecture_holds : ZMod.LinearFormSunflowerConjecture := by
  rw [ZMod.linearFormSunflowerConjecture_iff]
  intro p r hp _
  rcases Nat.eq_or_lt_of_le hp with rfl | hp2
  · exact ZMod.linearFormSunflowerConjectureAt_one_left r
  · rw [ZMod.linearFormSunflowerConjectureAt_iff]
    refine ⟨(p : ℝ) ^ r * (r.factorial : ℝ), (r + 1 : ℕ), by positivity, by positivity,
      fun n k t hk ht hkt v hv ↦ ?_⟩
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hkt_nat : p ^ r * r.factorial * t ^ (r + 1) ≤ k := by
      rw [Real.rpow_natCast] at hkt
      have hcast : (((p ^ r * r.factorial * t ^ (r + 1) : ℕ) : ℝ)) ≤ (k : ℝ) := by
        push_cast
        simpa [mul_assoc] using hkt
      exact Nat.cast_le.mp hcast
    obtain ⟨I, _, X₀, X, hcard, hdisj, hpair, hsupp, hcoinc⟩ :=
      erdosRado_vec_sunflower hp2 ht r Finset.univ v hk_ne (fun i _ ↦ hv i)
        (by simpa using hkt_nat)
    exact ⟨I, X₀, X, hcard, hdisj, hpair, hsupp, hcoinc⟩

end ErdosRadoWeakPredicate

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
