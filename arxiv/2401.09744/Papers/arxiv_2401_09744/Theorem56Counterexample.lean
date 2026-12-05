module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.InvariantMeasures

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Counterexample to the Unguarded Converse of Theorem 5.6 and Domain Witnesses

This module constructs a compact difference-basis subshift `(DiffBasisSubshift, diffBasisShift)`
refuting the unguarded converse of Theorem 5.6 in Yang and Huang, *A note on weak Banach mean
equicontinuity* (`arXiv:2401.09744v1`, `main.tex:1043-1047`), and provides intended-domain
non-vacuity witnesses for unique ergodicity, weak Banach mean equicontinuity, and Corollary 5.5
(`main.tex:1031-1039`), all under standard Lean axioms:

1. **Difference-basis subshift (`DiffBasisSubshift`, `diffBasisShift`)**: every pair of sequences
   shares a run of `2 * r + 2` consecutive `false` symbols in `[0, P_r)`, forcing
   `zeroLowerBFLocus diffBasisShift = Set.univ`, while `Measure.dirac diffBasisZero` and weak-$*$
   cluster points of `diffBasisOneHeavy` assign integrals `0` and `≥ 3 / 4` to `diffBasisCylTrue`.
2. **Non-vacuity witnesses**: `irrationalCircleRotation` on `AddCircle (1 : ℝ)` and the
   disconnected compact system `id : Bool → Bool` equipped with `boolDiscreteMetric`.

## Main declarations

- `Papers.arxiv_2401_09744.DiffBasisSubshift`, `Papers.arxiv_2401_09744.diffBasisShift`,
  `zeroLowerBFLocus_diffBasisShift_eq_univ`, `not_isUniquelyErgodic_diffBasisShift`,
  `uniformlyGenericSet_diffBasisShift_ne_univ`,
  `exists_ergodic_uniformBasin_diffBasisShift_eq_empty`, `exists_counterexample_theorem56_converse`
- `Papers.arxiv_2401_09744.irrationalCircleRotation`,
  `isStrictlyErgodic_irrationalCircleRotation`, `isUniquelyErgodic_irrationalCircleRotation`,
  `isUpperBFContinuous_irrationalCircleRotation`, `isBFContinuous_irrationalCircleRotation`,
  `zeroBFLocus_irrationalCircleRotation_eq_univ`
- `Papers.arxiv_2401_09744.boolDiscreteMetric`, `isUpperBFContinuous_id_bool`,
  `not_isUniquelyErgodic_id_bool`, `exists_isUpperBFContinuous_not_isUniquelyErgodic`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 5:
- Corollary 5.5 (`main.tex:1031-1039`): `isUpperBFContinuous_id_bool`,
  `not_isUniquelyErgodic_id_bool`, `exists_isUpperBFContinuous_not_isUniquelyErgodic`.
- Theorem 5.6 (`main.tex:1043-1047`): `zeroLowerBFLocus_diffBasisShift_eq_univ`,
  `not_isUniquelyErgodic_diffBasisShift`, `exists_counterexample_theorem56_converse`.

## Formalization Notes

In `main.tex:1043-1047` (`arXiv:2401.09744v1`), the converse proof of Theorem 5.6 cites Kerr and Li
([4], Theorem 4.28, p. 90) to claim that every ergodic Borel probability measure admits a uniformly
generic point ($M_{B,x} = \{\mu\}$), whereas Birkhoff's ergodic theorem yields standard Cesàro
generic points. On `(DiffBasisSubshift, diffBasisShift)`, `zeroLowerBFLocus T = Set.univ` holds
while `IsUniquelyErgodic T` fails and an ergodic measure has empty `uniformBasin`. See
`README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2401_09744

/-! ### 1. Multi-scale difference-basis windows -/

section ScalesAndWindows

private def blockLen (r : ℕ) : ℕ := 2 * r + 2
private def gridSide : ℕ → ℕ
  | 0 => 64
  | r + 1 => 16 * blockLen (r + 1) * 2 ^ (r + 1) * (4 * (gridSide r) ^ 2)

/-- Period `P_r = 4 * B_r^2` at scale `r` of the difference-basis subshift. -/
def diffBasisPeriod (r : ℕ) : ℕ := 4 * (gridSide r) ^ 2

private def anchorSet (r : ℕ) : Finset ℕ :=
  let B := gridSide r
  (Finset.range B).image (fun i ↦ B + i) ∪ (Finset.range (2 * B + 1)).image (fun j ↦ B + j * B)

/-- Forced-zero window `W_r = A_r + [0, 2 * r + 2)` inside `[B_r, P_r)` at scale `r`. -/
def diffBasisZeroWindow (r : ℕ) : Finset ℕ :=
  (anchorSet r).biUnion fun a ↦ (Finset.range (blockLen r)).image (fun t ↦ a + t)

private lemma gridSide_ge_sixty_four (r : ℕ) : 64 ≤ gridSide r := by
  induction r with
  | zero => simp [gridSide]
  | succ r ih =>
    simp only [gridSide, blockLen]
    have h2 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by omega)
    exact (show 64 ≤ 4 * (gridSide r) ^ 2 by nlinarith).trans
      (Nat.le_mul_of_pos_left _ (by nlinarith))

private lemma diffBasisPeriod_pos (r : ℕ) : 0 < diffBasisPeriod r := by
  have : 0 < gridSide r := lt_of_lt_of_le (by omega) (gridSide_ge_sixty_four r)
  dsimp [diffBasisPeriod]; positivity

private lemma sixteen_mul_blockLen_pow_le_gridSide (r : ℕ) :
    16 * blockLen r * 2 ^ r ≤ gridSide r := by
  cases r with
  | zero => simp [gridSide, blockLen]
  | succ r => exact Nat.le_mul_of_pos_right _ (diffBasisPeriod_pos r)

private lemma diffBasisPeriod_lt_gridSide_succ (r : ℕ) :
    diffBasisPeriod r < gridSide (r + 1) := by
  change diffBasisPeriod r < 16 * (2 * (r + 1) + 2) * 2 ^ (r + 1) * diffBasisPeriod r
  have hP := diffBasisPeriod_pos r
  have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by omega)
  have hfac : 2 ≤ 16 * (2 * (r + 1) + 2) * 2 ^ (r + 1) := by nlinarith
  nlinarith

private lemma gridSide_strictMono : StrictMono gridSide := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  have hB := gridSide_ge_sixty_four r
  exact (show gridSide r < diffBasisPeriod r by dsimp [diffBasisPeriod]; nlinarith).trans
    (diffBasisPeriod_lt_gridSide_succ r)

private lemma diffBasisPeriod_dvd_of_le {r N : ℕ} (h : r ≤ N) :
    diffBasisPeriod r ∣ diffBasisPeriod N := by
  induction h with
  | refl => exact dvd_rfl
  | @step m _ ih =>
    have hd2 : gridSide (m + 1) ∣ diffBasisPeriod (m + 1) := by
      dsimp [diffBasisPeriod]; rw [sq, ← mul_assoc]; exact dvd_mul_left _ _
    exact dvd_trans ih (dvd_trans (dvd_mul_left _ _) hd2)

private lemma zeroWindow_bounds {r u : ℕ} (hu : u ∈ diffBasisZeroWindow r) :
    gridSide r ≤ u ∧ u < diffBasisPeriod r := by
  have hB := gridSide_ge_sixty_four r
  have hL : blockLen r < gridSide r := by
    have h1 := sixteen_mul_blockLen_pow_le_gridSide r
    have h2 := Nat.le_mul_of_pos_right (16 * blockLen r) (Nat.one_le_pow r 2 (by omega))
    dsimp [blockLen] at *; omega
  rcases Finset.mem_biUnion.mp hu with ⟨a, ha, ht⟩
  rcases Finset.mem_image.mp ht with ⟨t, ht_mem, rfl⟩
  have ht_lt : t < blockLen r := Finset.mem_range.mp ht_mem
  set B := gridSide r
  have ha_bd : B ≤ a ∧ a ≤ 2 * B ^ 2 + B := by
    rcases Finset.mem_union.mp ha with hfine | hcoarse
    · rcases Finset.mem_image.mp hfine with ⟨i, hi, rfl⟩
      have := Finset.mem_range.mp hi; exact ⟨by omega, by nlinarith⟩
    · rcases Finset.mem_image.mp hcoarse with ⟨j, hj, rfl⟩
      have := Finset.mem_range.mp hj; exact ⟨by omega, by nlinarith⟩
  exact ⟨by omega, by dsimp [diffBasisPeriod]; nlinarith⟩

private lemma anchor_lt_period {r a : ℕ} (ha : a ∈ anchorSet r) : a < diffBasisPeriod r := by
  have hw : a + 0 ∈ diffBasisZeroWindow r := Finset.mem_biUnion.mpr
    ⟨a, ha, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by dsimp [blockLen]; omega), rfl⟩⟩
  simpa using (zeroWindow_bounds hw).2

private lemma card_diffBasisZeroWindow_le (r : ℕ) :
    (diffBasisZeroWindow r).card ≤ 4 * gridSide r * blockLen r := by
  have hanc : (anchorSet r).card ≤ 4 * gridSide r := by
    dsimp [anchorSet]
    set B := gridSide r
    have hB := gridSide_ge_sixty_four r
    have h1 := Finset.card_union_le ((Finset.range B).image (fun i ↦ B + i))
      ((Finset.range (2 * B + 1)).image (fun j ↦ B + j * B))
    have h2 : ((Finset.range B).image (fun i ↦ B + i)).card ≤ B :=
      Finset.card_image_le.trans_eq (Finset.card_range B)
    have h3 : ((Finset.range (2 * B + 1)).image (fun j ↦ B + j * B)).card ≤ 2 * B + 1 :=
      Finset.card_image_le.trans_eq (Finset.card_range (2 * B + 1))
    omega
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ ↦
    Finset.card_image_le.trans_eq (Finset.card_range _)).trans ?_)
  simpa using Nat.mul_le_mul_right (blockLen r) hanc

private lemma exists_anchor_of_le_half_period {r d : ℕ} (hd : d ≤ 2 * (gridSide r) ^ 2) :
    ∃ a₁ ∈ anchorSet r, ∃ a₂ ∈ anchorSet r, a₁ = a₂ + d := by
  set B := gridSide r; set q := d / B; set rem := d % B
  have hB : 0 < B := lt_of_lt_of_le (by omega) (gridSide_ge_sixty_four r)
  have hdiv : B * q + rem = d := Nat.div_add_mod d B
  have hrem_lt : rem < B := Nat.mod_lt d hB
  rcases eq_or_ne rem 0 with hrem0 | hrem_ne
  · exact ⟨B + q * B, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by nlinarith), rfl⟩), B + 0,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hB, rfl⟩),
      by nlinarith⟩
  · have hpos : 0 < rem := Nat.pos_of_ne_zero hrem_ne
    have hsub : B - rem + rem = B := Nat.sub_add_cancel hrem_lt.le
    exact ⟨B + (q + 1) * B, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨q + 1, Finset.mem_range.mpr (by nlinarith), rfl⟩), B + (B - rem),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B - rem, Finset.mem_range.mpr (by omega),
        rfl⟩), by nlinarith⟩

private lemma exists_common_phase_offset_of_le (r : ℕ) {φ₁ φ₂ : ℕ}
    (hφ₁ : φ₁ < diffBasisPeriod r) (hle : φ₂ ≤ φ₁) :
    ∃ m < diffBasisPeriod r, (m + φ₁) % diffBasisPeriod r ∈ anchorSet r ∧
      (m + φ₂) % diffBasisPeriod r ∈ anchorSet r := by
  set B := gridSide r; set P := diffBasisPeriod r
  have hP_pos := diffBasisPeriod_pos r; have hP_eq : P = 4 * B ^ 2 := rfl
  by_cases hδ : φ₁ - φ₂ ≤ 2 * B ^ 2
  · obtain ⟨a₁, ha₁, a₂, ha₂, ha_eq⟩ := exists_anchor_of_le_half_period hδ
    refine ⟨(a₁ + P - φ₁) % P, Nat.mod_lt _ hP_pos, ?_, ?_⟩
    · rw [Nat.mod_add_mod, show a₁ + P - φ₁ + φ₁ = a₁ + P by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (anchor_lt_period ha₁)]; exact ha₁
    · rw [Nat.mod_add_mod, show a₁ + P - φ₁ + φ₂ = a₂ + P by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (anchor_lt_period ha₂)]; exact ha₂
  · obtain ⟨a₂, ha₂, a₁, ha₁, ha_eq⟩ := exists_anchor_of_le_half_period
      (show P + φ₂ - φ₁ ≤ 2 * B ^ 2 by omega)
    refine ⟨(a₁ + P - φ₁) % P, Nat.mod_lt _ hP_pos, ?_, ?_⟩
    · rw [Nat.mod_add_mod, show a₁ + P - φ₁ + φ₁ = a₁ + P by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (anchor_lt_period ha₁)]; exact ha₁
    · rw [Nat.mod_add_mod, show a₁ + P - φ₁ + φ₂ = a₂ by omega,
        Nat.mod_eq_of_lt (anchor_lt_period ha₂)]; exact ha₂

private lemma exists_common_phase_offset (r : ℕ) {φ₁ φ₂ : ℕ}
    (hφ₁ : φ₁ < diffBasisPeriod r) (hφ₂ : φ₂ < diffBasisPeriod r) :
    ∃ m < diffBasisPeriod r, (m + φ₁) % diffBasisPeriod r ∈ anchorSet r ∧
      (m + φ₂) % diffBasisPeriod r ∈ anchorSet r := by
  rcases le_total φ₂ φ₁ with hle | hle
  · exact exists_common_phase_offset_of_le r hφ₁ hle
  · obtain ⟨m, hm, h₂, h₁⟩ := exists_common_phase_offset_of_le r hφ₂ hle; exact ⟨m, hm, h₁, h₂⟩

private lemma mem_zeroWindow_of_mem_anchor {r m φ t : ℕ}
    (ha : (m + φ) % diffBasisPeriod r ∈ anchorSet r) (ht : t < blockLen r) :
    (m + t + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r := by
  have hw : (m + φ) % diffBasisPeriod r + t ∈ diffBasisZeroWindow r :=
    Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩⟩
  rwa [Nat.add_right_comm m t φ, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (zeroWindow_bounds hw).2]

end ScalesAndWindows

/-! ### 2. The compact metric difference-basis subshift -/

section Subshift

/-- Closed shift-invariant subset of `ℕ → Bool` admitting a forced-zero phase at every scale. -/
def diffBasisSet : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ r : ℕ, ∃ φ < diffBasisPeriod r,
    ∀ k : ℕ, (k + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r → x k = false}

/-- Definitional equality for `diffBasisSet`. -/
lemma diffBasisSet_def :
    diffBasisSet = {x : ℕ → Bool | ∀ r : ℕ, ∃ φ < diffBasisPeriod r,
      ∀ k : ℕ, (k + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r → x k = false} := by rfl

/-- Membership characterization for `diffBasisSet`. -/
@[simp, grind =]
lemma mem_diffBasisSet_iff {x : ℕ → Bool} :
    x ∈ diffBasisSet ↔ ∀ r : ℕ, ∃ φ < diffBasisPeriod r,
      ∀ k : ℕ, (k + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r → x k = false := by rfl

private lemma isClosed_diffBasisSet : IsClosed diffBasisSet := by
  rw [show diffBasisSet = ⋂ r : ℕ, ⋃ φ ∈ Finset.range (diffBasisPeriod r),
      ⋂ k : ℕ, {x : ℕ → Bool |
        (k + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r → x k = false} by
    ext x; simp only [mem_diffBasisSet_iff, mem_iInter, mem_iUnion, Finset.mem_range,
      Set.mem_ofPred_eq, exists_prop]]
  refine isClosed_iInter fun r ↦
    (Finset.range (diffBasisPeriod r)).finite_toSet.isClosed_biUnion fun φ _ ↦
      isClosed_iInter fun k ↦ ?_
  by_cases hk : (k + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r
  · rw [show {x : ℕ → Bool |
        (k + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r → x k = false} =
        (fun x : ℕ → Bool ↦ x k) ⁻¹' {false} by ext x; simp [hk]]
    exact (isClosed_discrete {false}).preimage (continuous_apply k)
  · rw [show {x : ℕ → Bool |
        (k + φ) % diffBasisPeriod r ∈ diffBasisZeroWindow r → x k = false} = Set.univ by
        ext x; simp [hk]]
    exact isClosed_univ

/-- Compact difference-basis subshift `X ⊆ {false, true}^ℕ` with the `PiNat` cylinder metric. -/
@[ext]
structure DiffBasisSubshift where
  /-- Underlying binary sequence `ℕ → Bool`. -/
  val : ℕ → Bool
  /-- Scalewise phase admissibility in `diffBasisSet`. -/
  property : val ∈ diffBasisSet

/-- Cylinder metric space structure on `DiffBasisSubshift` induced from `PiNat.metricSpace`. -/
noncomputable instance instMetricSpaceDiffBasisSubshift : MetricSpace DiffBasisSubshift :=
  @MetricSpace.induced DiffBasisSubshift (ℕ → Bool) DiffBasisSubshift.val
    (fun _ _ h ↦ DiffBasisSubshift.ext h) (@PiNat.metricSpace (fun _ : ℕ ↦ Bool) _ _)

/-- Compactness of `DiffBasisSubshift` as a closed subspace of `ℕ → Bool`. -/
instance instCompactSpaceDiffBasisSubshift : CompactSpace DiffBasisSubshift := by
  refine Topology.IsClosedEmbedding.compactSpace ⟨⟨⟨rfl⟩, fun _ _ h ↦ DiffBasisSubshift.ext h⟩, ?_⟩
  rw [show Set.range DiffBasisSubshift.val = diffBasisSet from
    Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩]
  exact isClosed_diffBasisSet

/-- Borel measurable space on `DiffBasisSubshift`. -/
noncomputable instance instMeasurableSpaceDiffBasisSubshift : MeasurableSpace DiffBasisSubshift :=
  borel DiffBasisSubshift

/-- `DiffBasisSubshift` is a `BorelSpace` by construction. -/
instance instBorelSpaceDiffBasisSubshift : BorelSpace DiffBasisSubshift := ⟨rfl⟩

/-- The constant `false` sequence in `DiffBasisSubshift`. -/
def diffBasisZero : DiffBasisSubshift :=
  ⟨fun _ ↦ false, fun r ↦ ⟨0, diffBasisPeriod_pos r, fun _ _ ↦ rfl⟩⟩

@[simp, grind =]
lemma diffBasisZero_val (k : ℕ) : diffBasisZero.val k = false := by rfl

/-- `DiffBasisSubshift` is nonempty, witnessed by `diffBasisZero`. -/
instance instNonemptyDiffBasisSubshift : Nonempty DiffBasisSubshift := ⟨diffBasisZero⟩

/-- Left shift map `T(x)_k = x_{k+1}` on `DiffBasisSubshift`. -/
def diffBasisShift (x : DiffBasisSubshift) : DiffBasisSubshift where
  val := fun k ↦ x.val (k + 1)
  property := fun r ↦ by
    obtain ⟨φ, _, hφ⟩ := x.property r
    refine ⟨(φ + 1) % diffBasisPeriod r, Nat.mod_lt _ (diffBasisPeriod_pos r),
      fun k hk ↦ hφ (k + 1) ?_⟩
    rwa [show k + 1 + φ = k + (φ + 1) by omega, ← Nat.add_mod_mod]

@[simp, grind =]
lemma diffBasisShift_val (x : DiffBasisSubshift) (k : ℕ) :
    (diffBasisShift x).val k = x.val (k + 1) := by rfl

@[simp, grind =]
lemma diffBasisShift_iterate_val (j : ℕ) (x : DiffBasisSubshift) (k : ℕ) :
    (diffBasisShift^[j] x).val k = x.val (j + k) := by
  induction j generalizing x with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply, ih]; simp [Nat.add_right_comm, Nat.add_assoc]

@[simp, grind =]
lemma diffBasisShift_zero : diffBasisShift diffBasisZero = diffBasisZero := by ext k; simp

/-- Continuity of the left shift `diffBasisShift` on `DiffBasisSubshift`. -/
theorem continuous_diffBasisShift : Continuous diffBasisShift := by
  have hind : Topology.IsInducing DiffBasisSubshift.val := ⟨rfl⟩
  exact hind.continuous_iff.mpr
    (continuous_pi fun k ↦ (continuous_apply (k + 1)).comp hind.continuous)

end Subshift

/-! ### 3. Vanishing lower weak Banach mean pseudometric on `DiffBasisSubshift` -/

section LowerBFLocus

/-- Every pair of points in `DiffBasisSubshift` has zero lower weak Banach mean distance under
`diffBasisShift`. -/
theorem lowerBF_diffBasisShift_eq_zero (x y : DiffBasisSubshift) :
    lowerBF diffBasisShift x y = 0 := by
  have hex : ∀ r : ℕ, ∃ m < diffBasisPeriod r,
      orbitMatchAvg diffBasisShift m (m + (r + 1)) x y ≤ (1 / 2 : ℝ) ^ (r + 1) := fun r ↦ by
    obtain ⟨φ₁, hφ₁_lt, hφ₁⟩ := x.property r
    obtain ⟨φ₂, hφ₂_lt, hφ₂⟩ := y.property r
    obtain ⟨m, hm_lt, ha₁, ha₂⟩ := exists_common_phase_offset r hφ₁_lt hφ₂_lt
    refine ⟨m, hm_lt, ?_⟩
    have hdist : ∀ k : Finset.Ico m (m + (r + 1)),
        dist (diffBasisShift^[k.1] x) (diffBasisShift^[k.1] y) ≤ (1 / 2 : ℝ) ^ (r + 1) := by
      rintro ⟨k, hk⟩
      rw [Finset.mem_Ico] at hk
      let _ : MetricSpace (ℕ → Bool) := @PiNat.metricSpace (fun _ : ℕ ↦ Bool) _ _
      change dist (diffBasisShift^[k] x).val (diffBasisShift^[k] y).val ≤ (1 / 2 : ℝ) ^ (r + 1)
      refine PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr fun s hs ↦ ?_)
      rw [diffBasisShift_iterate_val, diffBasisShift_iterate_val]
      have ht : (k - m) + s < blockLen r := by dsimp [blockLen]; omega
      have hks : k + s = m + ((k - m) + s) := by omega
      exact (hφ₁ (k + s) (hks ▸ mem_zeroWindow_of_mem_anchor ha₁ ht)).trans
        (hφ₂ (k + s) (hks ▸ mem_zeroWindow_of_mem_anchor ha₂ ht)).symm
    have hsum : permMatchSum m (m + (r + 1))
        (fun k ↦ diffBasisShift^[k] x) (fun k ↦ diffBasisShift^[k] y) ≤
        ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1) :=
      (permMatchSum_le _ _ _ _ 1).trans ((Finset.sum_le_sum fun k _ ↦ hdist k).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]))
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [orbitMatchAvg_def, permMatchAvg_def, Nat.add_sub_cancel_left, div_le_iff₀ hr_pos]
    linarith
  choose m _ hm_bd using hex
  set n : ℕ → ℕ := fun r ↦ m r + (r + 1)
  have hmn : Tendsto (fun r ↦ n r - m r) atTop atTop := by
    rw [show (fun r ↦ n r - m r) = fun r ↦ r + 1 from
      funext fun r ↦ Nat.add_sub_cancel_left (m r) (r + 1)]
    exact tendsto_add_atTop_nat 1
  have ht_pair := tendsto_pair_banachIntervalFilter hmn
  have ht_zero : Tendsto (fun r ↦ orbitMatchAvg diffBasisShift (m r) (n r) x y) atTop (𝓝 0) :=
    squeeze_zero (fun r ↦ orbitMatchAvg_nonneg diffBasisShift (m r) (n r) x y) hm_bd
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  refine le_antisymm ?_ (lowerBF_nonneg diffBasisShift x y)
  have hle := ht_pair.liminf_le_liminf_comp
    (u := fun p : ℕ × ℕ ↦ orbitMatchAvg diffBasisShift p.1 p.2 x y)
    ht_zero.isCoboundedUnder_ge (isBoundedUnder_orbitMatchAvg diffBasisShift x y).2.1
  simpa [lowerBF_def, Function.comp_def, ht_zero.liminf_eq] using hle

/-- On `(DiffBasisSubshift, diffBasisShift)`, the zero locus of the lower weak Banach mean
pseudometric equals `Set.univ`. -/
theorem zeroLowerBFLocus_diffBasisShift_eq_univ :
    zeroLowerBFLocus diffBasisShift = Set.univ :=
  eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦
    mem_zeroLowerBFLocus_iff.mpr (lowerBF_diffBasisShift_eq_zero x y)

end LowerBFLocus

/-! ### 4. Distinct invariant probability measures and disproof of the unguarded converse -/

section NonUniqueErgodicity

private noncomputable def oneHeavySeq (k : ℕ) : Bool :=
  have := Classical.propDecidable (∃ r : ℕ, k % diffBasisPeriod r ∈ diffBasisZeroWindow r)
  if ∃ r : ℕ, k % diffBasisPeriod r ∈ diffBasisZeroWindow r then false else true

private lemma oneHeavySeq_eq_false_iff {k : ℕ} :
    oneHeavySeq k = false ↔ ∃ r : ℕ, k % diffBasisPeriod r ∈ diffBasisZeroWindow r := by
  unfold oneHeavySeq; split_ifs with h <;> simp [h]

/-- Admissible sequence in `DiffBasisSubshift` whose empirical frequency of `true` along `[0, P_N)`
is at least `3 / 4` for every `N : ℕ`. -/
noncomputable def diffBasisOneHeavy : DiffBasisSubshift where
  val := oneHeavySeq
  property := fun r ↦
    ⟨0, diffBasisPeriod_pos r, fun k hk ↦ oneHeavySeq_eq_false_iff.mpr ⟨r, by simpa using hk⟩⟩

/-- `DiffBasisSubshift` contains distinct points (`diffBasisZero` and `diffBasisOneHeavy`). -/
instance instNontrivialDiffBasisSubshift : Nontrivial DiffBasisSubshift := by
  refine ⟨⟨diffBasisZero, diffBasisOneHeavy, fun h ↦ ?_⟩⟩
  obtain ⟨r, hr⟩ := oneHeavySeq_eq_false_iff.mp (congrArg (fun x ↦ x.val 0) h).symm
  have hlo := (zeroWindow_bounds hr).1; have hB := gridSide_ge_sixty_four r
  simp only [Nat.zero_mod] at hlo; omega

/-- Continuous indicator observable `1_{[x_0 = true]} : C(DiffBasisSubshift, ℝ)`. -/
def diffBasisCylTrue : C(DiffBasisSubshift, ℝ) where
  toFun x := if x.val 0 = true then (1 : ℝ) else 0
  continuous_toFun :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
      ((continuous_apply 0).comp (Topology.IsInducing.continuous ⟨rfl⟩))

@[simp, grind =]
lemma diffBasisCylTrue_apply (x : DiffBasisSubshift) :
    diffBasisCylTrue x = if x.val 0 = true then (1 : ℝ) else 0 := by rfl

private lemma three_quarters_le_banachTimeAvg_diffBasisOneHeavy (N : ℕ) :
    (3 / 4 : ℝ) ≤
      banachTimeAvg diffBasisShift diffBasisCylTrue 0 (diffBasisPeriod N) diffBasisOneHeavy := by
  classical
  have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ r) ≤ 2 := fun m ↦ by
    suffices h : ∑ r ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ r) = 2 - (1 / 2 : ℝ) ^ m by
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
    induction m with
    | zero => norm_num
    | succ _ ih => rw [Finset.sum_range_succ, ih]; ring
  set P := diffBasisPeriod N
  let c : ℕ → ℕ := fun r ↦
    ((Finset.range P).filter (fun k ↦ k % diffBasisPeriod r ∈ diffBasisZeroWindow r)).card
  have hsub : (Finset.range P).filter (fun k ↦ oneHeavySeq k = false) ⊆
      (Finset.range (N + 1)).biUnion (fun r ↦
        (Finset.range P).filter (fun k ↦ k % diffBasisPeriod r ∈ diffBasisZeroWindow r)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨r, hr_mem⟩ := oneHeavySeq_eq_false_iff.mp hk.2
    have hr_le : r ≤ N := by
      by_contra hgt
      have hk_B : k < gridSide r := hk.1.trans
        ((diffBasisPeriod_lt_gridSide_succ N).trans_le
          (gridSide_strictMono.monotone (Nat.lt_of_not_ge hgt)))
      have hk_P : k < diffBasisPeriod r := by
        have := gridSide_ge_sixty_four r; dsimp [diffBasisPeriod]; nlinarith
      rw [Nat.mod_eq_of_lt hk_P] at hr_mem
      have := (zeroWindow_bounds hr_mem).1; omega
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hr_mem⟩⟩
  have hterm : ∀ r ∈ Finset.range (N + 1), (c r : ℝ) ≤ ((P : ℝ) / 16) * ((1 / 2 : ℝ) ^ r) := by
    intro r hr
    have hdvd := diffBasisPeriod_dvd_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    set q := P / diffBasisPeriod r
    have hP_eq : P = q * diffBasisPeriod r := (Nat.div_mul_cancel hdvd).symm
    have hc_le : c r ≤ q * (diffBasisZeroWindow r).card := by
      dsimp only [c]; rw [hP_eq]
      have hmaps : ∀ k ∈ (Finset.range (q * diffBasisPeriod r)).filter
          (fun k ↦ k % diffBasisPeriod r ∈ diffBasisZeroWindow r),
          (k / diffBasisPeriod r, k % diffBasisPeriod r) ∈
            Finset.range q ×ˢ diffBasisZeroWindow r := fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.div_lt_of_lt_mul (mul_comm q (diffBasisPeriod r) ▸ hk.1)), hk.2⟩
      have hinj : Set.InjOn (fun k : ℕ ↦ (k / diffBasisPeriod r, k % diffBasisPeriod r))
          ↑((Finset.range (q * diffBasisPeriod r)).filter
            (fun k ↦ k % diffBasisPeriod r ∈ diffBasisZeroWindow r)) := fun k₁ _ k₂ _ heq ↦ by
        rw [← Nat.div_add_mod k₁ (diffBasisPeriod r), ← Nat.div_add_mod k₂ (diffBasisPeriod r),
          (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (by simp)
    have hnat : 16 * 2 ^ r * c r ≤ P := calc
      16 * 2 ^ r * c r ≤ 16 * 2 ^ r * (q * (diffBasisZeroWindow r).card) :=
        Nat.mul_le_mul_left _ hc_le
      _ ≤ 16 * 2 ^ r * (q * (4 * gridSide r * blockLen r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_diffBasisZeroWindow_le r))
      _ = q * (4 * gridSide r) * (16 * blockLen r * 2 ^ r) := by ring
      _ ≤ q * (4 * gridSide r) * gridSide r :=
        Nat.mul_le_mul_left _ (sixteen_mul_blockLen_pow_le_gridSide r)
      _ = P := by rw [hP_eq]; dsimp [diffBasisPeriod]; ring
    have hreal : (16 : ℝ) * (2 : ℝ) ^ r * (c r : ℝ) ≤ (P : ℝ) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < (16 : ℝ) * (2 : ℝ) ^ r := by positivity
    rw [show ((P : ℝ) / 16) * ((1 / 2 : ℝ) ^ r) = (P : ℝ) / ((16 : ℝ) * (2 : ℝ) ^ r) by
      rw [one_div_pow]; ring]
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have hcast : (((Finset.range P).filter (fun k ↦ oneHeavySeq k = false)).card : ℝ) ≤
      ∑ r ∈ Finset.range (N + 1), (c r : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfalse : (((Finset.range P).filter (fun k ↦ oneHeavySeq k = false)).card : ℝ) ≤
      (P : ℝ) / 4 := calc
    (((Finset.range P).filter (fun k ↦ oneHeavySeq k = false)).card : ℝ)
      ≤ ∑ r ∈ Finset.range (N + 1), ((P : ℝ) / 16) * ((1 / 2 : ℝ) ^ r) :=
        hcast.trans (Finset.sum_le_sum hterm)
    _ = ((P : ℝ) / 16) * ∑ r ∈ Finset.range (N + 1), ((1 / 2 : ℝ) ^ r) := by rw [← Finset.mul_sum]
    _ ≤ ((P : ℝ) / 16) * 2 := mul_le_mul_of_nonneg_left (hgeom N) (by positivity)
    _ ≤ (P : ℝ) / 4 := by have : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _; linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (diffBasisPeriod_pos N)
  have hpart : (∑ k ∈ Finset.range P, diffBasisCylTrue (diffBasisShift^[k] diffBasisOneHeavy)) +
      (((Finset.range P).filter (fun k ↦ oneHeavySeq k = false)).card : ℝ) = (P : ℝ) := by
    rw [show (((Finset.range P).filter (fun k ↦ oneHeavySeq k = false)).card : ℝ) =
        ∑ k ∈ Finset.range P, (if oneHeavySeq k = false then (1 : ℝ) else 0) by
      simp [Finset.sum_boole], ← Finset.sum_add_distrib]
    calc
      ∑ k ∈ Finset.range P, (diffBasisCylTrue (diffBasisShift^[k] diffBasisOneHeavy) +
          if oneHeavySeq k = false then (1 : ℝ) else 0)
        = ∑ _k ∈ Finset.range P, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [diffBasisCylTrue_apply, diffBasisShift_iterate_val, Nat.add_zero]
          change (if oneHeavySeq k = true then (1 : ℝ) else 0) +
            (if oneHeavySeq k = false then (1 : ℝ) else 0) = 1
          cases oneHeavySeq k <;> norm_num
      _ = (P : ℝ) := by simp
  rw [banachTimeAvg_def, Nat.sub_zero, Nat.Ico_zero_eq_range, le_div_iff₀ hP_pos]
  linarith

/-- `(DiffBasisSubshift, diffBasisShift)` is not uniquely ergodic: `Measure.dirac diffBasisZero`
and a weak-$*$ cluster point along `[0, P_N)` of `diffBasisOneHeavy` are invariant probability
measures assigning integrals `0` and `≥ 3 / 4` to `diffBasisCylTrue`. -/
theorem not_isUniquelyErgodic_diffBasisShift : ¬ IsUniquelyErgodic diffBasisShift := by
  intro hue
  let u : ℕ → ProbabilityMeasure DiffBasisSubshift := fun N ↦
    banachEmpiricalMeasure diffBasisShift 0 (diffBasisPeriod N) diffBasisOneHeavy
  obtain ⟨μ, -, hcl⟩ := isCompact_univ.exists_mapClusterPt (u := u) (f := atTop) (by simp)
  have hlen : Tendsto (fun N : ℕ ↦ diffBasisPeriod N - 0) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ ?_) tendsto_id
    have hN : N ≤ gridSide N := gridSide_strictMono.id_le N; have hB := gridSide_ge_sixty_four N
    dsimp only [id_eq, diffBasisPeriod]; rw [Nat.sub_zero]; nlinarith
  have hmem : μ ∈ banachMeasureSet diffBasisShift diffBasisOneHeavy := mem_banachMeasureSet_iff.mpr
    (MapClusterPt.of_comp (tendsto_pair_banachIntervalFilter hlen) hcl)
  have hμ_mp := measurePreserving_of_mem_banachMeasureSet continuous_diffBasisShift hmem
  obtain ⟨U, _, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  let fb : DiffBasisSubshift →ᵇ ℝ :=
    ContinuousMap.equivBoundedOfCompact DiffBasisSubshift ℝ diffBasisCylTrue
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) fb
  have hμ_int : (3 / 4 : ℝ) ≤ ∫ x, fb x ∂(μ : Measure DiffBasisSubshift) :=
    ge_of_tendsto hint (Filter.Eventually.of_forall fun N ↦ by
      rw [integral_banachEmpiricalMeasure diffBasisShift (diffBasisPeriod_pos N)
        diffBasisOneHeavy fb]
      exact three_quarters_le_banachTimeAvg_diffBasisOneHeavy N)
  have hdirac_mp : MeasurePreserving diffBasisShift
      (Measure.dirac diffBasisZero) (Measure.dirac diffBasisZero) :=
    ⟨continuous_diffBasisShift.measurable,
      by rw [Measure.map_dirac' continuous_diffBasisShift.measurable, diffBasisShift_zero]⟩
  have heq := hue.measure_eq hμ_mp μ.prop hdirac_mp inferInstance
  change (3 / 4 : ℝ) ≤ ∫ x, diffBasisCylTrue x ∂(μ : Measure DiffBasisSubshift) at hμ_int
  rw [heq, integral_dirac, diffBasisCylTrue_apply, diffBasisZero_val] at hμ_int; norm_num at hμ_int

/-- Not every point of `DiffBasisSubshift` is uniformly generic under `diffBasisShift`. -/
theorem uniformlyGenericSet_diffBasisShift_ne_univ :
    uniformlyGenericSet diffBasisShift ≠ Set.univ :=
  fun hQ ↦ not_isUniquelyErgodic_diffBasisShift
    ((isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_uniformlyGenericSet_eq_univ
      continuous_diffBasisShift hQ).mpr zeroLowerBFLocus_diffBasisShift_eq_univ)

/-- On `(DiffBasisSubshift, diffBasisShift)`, there exists an ergodic Borel probability measure
whose uniform basin `uniformBasin diffBasisShift μ` is empty. -/
theorem exists_ergodic_uniformBasin_diffBasisShift_eq_empty :
    ∃ μ : ProbabilityMeasure DiffBasisSubshift,
      Ergodic diffBasisShift (μ : Measure DiffBasisSubshift) ∧
      uniformBasin diffBasisShift μ = ∅ := by
  by_contra hno; push Not at hno
  exact not_isUniquelyErgodic_diffBasisShift
    ((isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_ergodic_uniformBasin_nonempty
      continuous_diffBasisShift hno).mpr zeroLowerBFLocus_diffBasisShift_eq_univ)

/-- Existential counterexample showing that on a nonempty compact metric Borel dynamical system
`(X, T)` with `Continuous T`, `zeroLowerBFLocus T = Set.univ` does not imply
`IsUniquelyErgodic T`. -/
theorem exists_counterexample_theorem56_converse :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : Nonempty X) (T : X → X),
      Continuous T ∧ zeroLowerBFLocus T = Set.univ ∧ ¬ IsUniquelyErgodic T :=
  ⟨DiffBasisSubshift, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, diffBasisShift, continuous_diffBasisShift,
    zeroLowerBFLocus_diffBasisShift_eq_univ, not_isUniquelyErgodic_diffBasisShift⟩

end NonUniqueErgodicity

/-! ### 5. Non-vacuity domain sanity witnesses -/

section NonVacuityWitnesses

private lemma isUpperBFContinuous_of_dist_invariant {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hiso : ∀ u v : X, dist (T u) (T v) = dist u v) :
    IsUpperBFContinuous T := by
  have hle : ∀ x y : X, upperBF T x y ≤ dist x y := fun x y ↦ by
    have hiter : ∀ k : ℕ, dist (T^[k] x) (T^[k] y) = dist x y := fun k ↦ by
      induction k with
      | zero => simp
      | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hiso, ih]
    rw [upperBF_def]
    refine limsup_le_of_le (isBoundedUnder_orbitMatchAvg T x y).2.2.1 ?_
    filter_upwards [eventually_fst_lt_snd_banachIntervalFilter] with p hp
    have hpos : (0 : ℝ) < ((p.2 - p.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [orbitMatchAvg_def, permMatchAvg_def, div_le_iff₀ hpos]
    exact (permMatchSum_le p.1 p.2 _ _ 1).trans_eq
      ((Finset.sum_congr rfl fun k _ ↦ hiter k.1).trans
        (by simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_comm]))
  rw [isUpperBFContinuous_iff]; intro x; rw [isUpperBFContinuousAt_iff]
  exact fun ε hε ↦ ⟨ε, hε, fun y hy ↦ (hle x y).trans_lt hy⟩

/-- Irrational rotation `x ↦ √2 + x` on the unit circle `AddCircle (1 : ℝ)`. -/
noncomputable def irrationalCircleRotation (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  (↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + x

/-- Definitional equality for `irrationalCircleRotation`. -/
lemma irrationalCircleRotation_def (x : AddCircle (1 : ℝ)) :
    irrationalCircleRotation x = (↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + x := by rfl

/-- `irrationalCircleRotation` is strictly ergodic on `AddCircle (1 : ℝ)`. -/
theorem isStrictlyErgodic_irrationalCircleRotation :
    IsStrictlyErgodic irrationalCircleRotation := by
  rw [show irrationalCircleRotation = ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·) from rfl,
    AddCircle.isStrictlyErgodic_add_left_iff, ← AddCircle.denseRange_zsmul_iff,
    AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two

/-- `irrationalCircleRotation` is uniquely ergodic on `AddCircle (1 : ℝ)`. -/
theorem isUniquelyErgodic_irrationalCircleRotation :
    IsUniquelyErgodic irrationalCircleRotation :=
  isStrictlyErgodic_irrationalCircleRotation.isUniquelyErgodic

/-- `irrationalCircleRotation` is weak Banach mean equicontinuous (`IsUpperBFContinuous`). -/
theorem isUpperBFContinuous_irrationalCircleRotation :
    IsUpperBFContinuous irrationalCircleRotation :=
  isUpperBFContinuous_of_dist_invariant fun u v ↦ dist_add_left _ u v

/-- On `AddCircle (1 : ℝ)`, `zeroBFLocus irrationalCircleRotation` equals `Set.univ`. -/
theorem zeroBFLocus_irrationalCircleRotation_eq_univ :
    zeroBFLocus irrationalCircleRotation = Set.univ :=
  (isUniquelyErgodic_iff_zeroBFLocus_eq_univ (continuous_const_add _)).mp
    isUniquelyErgodic_irrationalCircleRotation

/-- `irrationalCircleRotation` is $BF$-continuous on `AddCircle (1 : ℝ)`. -/
theorem isBFContinuous_irrationalCircleRotation :
    IsBFContinuous irrationalCircleRotation := by
  rw [isBFContinuous_iff]; intro x; rw [isBFContinuousAt_iff]
  refine fun ε hε ↦ ⟨ε, hε, fun y _ ↦ ?_⟩
  obtain ⟨hbf, hd⟩ :=
    mem_zeroBFLocus_iff.mp (zeroBFLocus_irrationalCircleRotation_eq_univ ▸ mem_univ (x, y))
  exact ⟨hbf, hd.trans_lt hε⟩

/-- Discrete `0`-`1` metric on `Bool` inducing `instTopologicalSpaceBool`. -/
@[instance_reducible]
def boolDiscreteMetric : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1) (fun _ ↦ by simp)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      have hxy : x = y := by by_contra hne; simp [hne] at hy
      rwa [← hxy]⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun a b h ↦ by by_contra hne; simp [hne] at h)

/-- Equipped with `boolDiscreteMetric`, `id : Bool → Bool` is `IsUpperBFContinuous`. -/
theorem isUpperBFContinuous_id_bool :
    let _ : MetricSpace Bool := boolDiscreteMetric
    IsUpperBFContinuous (id : Bool → Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetric
  isUpperBFContinuous_of_dist_invariant fun _ _ ↦ rfl

/-- The disconnected compact system `id : Bool → Bool` is not uniquely ergodic. -/
theorem not_isUniquelyErgodic_id_bool : ¬ IsUniquelyErgodic (id : Bool → Bool) := by
  intro hue
  have heq : (Measure.dirac false : Measure Bool) = Measure.dirac true :=
    hue.measure_eq (MeasurePreserving.id _) inferInstance (MeasurePreserving.id _) inferInstance
  have hval := congrArg (fun μ : Measure Bool ↦ μ {false}) heq
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton false)] at hval

/-- Non-vacuity and sharpness witness: a nonempty compact metric Borel system `(X, T)` that is
`IsUpperBFContinuous` yet not uniquely ergodic. -/
theorem exists_isUpperBFContinuous_not_isUniquelyErgodic :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : Nonempty X) (T : X → X),
      Continuous T ∧ IsUpperBFContinuous T ∧ ¬ IsUniquelyErgodic T :=
  let _ : MetricSpace Bool := boolDiscreteMetric
  ⟨Bool, boolDiscreteMetric, inferInstance, inferInstance, inferInstance, inferInstance,
    id, continuous_id, isUpperBFContinuous_id_bool, not_isUniquelyErgodic_id_bool⟩

end NonVacuityWitnesses

end Papers.arxiv_2401_09744
