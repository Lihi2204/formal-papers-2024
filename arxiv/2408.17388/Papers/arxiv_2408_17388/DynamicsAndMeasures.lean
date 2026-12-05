module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Stoltz, Cliff A. Joslyn,
   "Dynamical Properties of Random Boolean Hypernetworks", arXiv:2408.17388,
   https://arxiv.org/abs/2408.17388. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_17388.BooleanNetworks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trajectory Overlap, Attractors, Entropy, Complexity, and Regime Witnesses

This module formalizes the dynamical observables, periodicity theorems, information-theoretic
measures, and concrete network witnesses from Sections 4–5 of Stoltz and Joslyn,
*Dynamical Properties of Random Boolean Hypernetworks* (`arXiv:2408.17388`):

- **Trajectory overlap (Equation 1) and discrepancy repair**: `rawTrajectoryDiff` (literal
  Equation 1, normalized Hamming distance), repaired similarity `trajectoryOverlap` (`= 1 -
  rawTrajectoryDiff`), `[0, 1]` bounds, exact equality characterization
  `trajectoryOverlap_eq_one_iff`, and `trajectoryOverlap_eq_one_of_l_one` when `l = 1`.
- **Eventual periodicity and attractor period lengths (Section 5)**: finite-state pigeonhole
  entry/period bounds (`exists_attractor_entry_period`), `attractorEntry`, `attractorPeriod`,
  `IsFixedPointAttractor`, `IsCyclicAttractor`, and exact period preservation
  `BooleanNetwork.attractorPeriod_toBipartite_twoStep_eq` under `BN → BBN`.
- **Shannon vertex entropy and network complexity (Equations 2–3)**: `stateProportion`,
  `vertexEntropy` (proved equal to `Real.binEntropy p₁ / Real.log 2`), `meanEntropy`, and
  `networkComplexity`, with sharp `[0, 1]` bounds and extremal characterizations, plus the
  bipartite `E`-fraction law `k / (k + 1)`.
- **Concrete witnesses**: non-degenerate `n = 3, k = 2, l = 2` networks witnessing `BN → BBN`
  equivalence, the Equation 1 counterexample (`rawTrajectoryDiff = 0 ≠ 1`), transient divergence
  with positive complexity (`sampleBH3_transient_and_complexity_witness`), attractor-period
  divergence at `l = 2` (`sampleBH3_attractorPeriod_ne_sampleBBN3`, `1 ≠ 2`), and an
  `n = 50, k = 2, l = 2` experimental-regime witness.

## Main declarations

- `Papers.arxiv_2408_17388.rawTrajectoryDiff`,
  `Papers.arxiv_2408_17388.trajectoryOverlap`,
  `Papers.arxiv_2408_17388.trajectoryOverlap_eq_one_iff`,
  `Papers.arxiv_2408_17388.trajectoryOverlap_eq_one_of_l_one`
- `Papers.arxiv_2408_17388.attractorEntry`,
  `Papers.arxiv_2408_17388.attractorPeriod`,
  `Papers.arxiv_2408_17388.IsFixedPointAttractor`,
  `Papers.arxiv_2408_17388.IsCyclicAttractor`,
  `Papers.arxiv_2408_17388.BooleanNetwork.attractorPeriod_toBipartite_twoStep_eq`
- `Papers.arxiv_2408_17388.stateProportion`,
  `Papers.arxiv_2408_17388.vertexEntropy`,
  `Papers.arxiv_2408_17388.vertexEntropy_eq_binEntropy_div_log_two`,
  `Papers.arxiv_2408_17388.meanEntropy`,
  `Papers.arxiv_2408_17388.networkComplexity`,
  `Papers.arxiv_2408_17388.edgeVertexProportion_eq`
- `Papers.arxiv_2408_17388.sampleBN3`,
  `Papers.arxiv_2408_17388.sampleBH3`,
  `Papers.arxiv_2408_17388.rawTrajectoryDiff_sample_eq_zero_ne_one`,
  `Papers.arxiv_2408_17388.sampleBH3_transient_and_complexity_witness`,
  `Papers.arxiv_2408_17388.sampleBH3_attractorPeriod_ne_sampleBBN3`,
  `Papers.arxiv_2408_17388.sampleBN50`,
  `Papers.arxiv_2408_17388.sampleBH50`

## Source correspondence

- `main.tex` (`arXiv:2408.17388`, Sections 4–5):
  - Equation (1): `rawTrajectoryDiff` (literal) and `trajectoryOverlap` (repaired).
  - Section 5 attractors: `attractorEntry`, `attractorPeriod`, `IsFixedPointAttractor`,
    `IsCyclicAttractor`, `BooleanNetwork.attractorPeriod_toBipartite_twoStep_eq`.
  - Equations (2)–(3) and vertex/edge proportions: `stateProportion`, `vertexEntropy`,
    `meanEntropy`, `networkComplexity`, `edgeVertexProportion_eq`.

## Formalization Notes

- Equation (1) in `main.tex` omits `1 -` from the summand,
  defining `O` as normalized Hamming distance (`rawTrajectoryDiff`, which equals `0` on identical
  trajectories), whereas the surrounding text states `O = 1` for identical trajectories and for
  `l = 1`. See `rawTrajectoryDiff_sample_eq_zero_ne_one` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17388

open Finset Function

/-! ### Trajectory Overlap (Equation 1) and Repair -/

section TrajectoryOverlap

/-- Literal Equation (1) of `arXiv:2408.17388`: normalized Hamming distance
`((|W| * T)⁻¹) * ∑_{t=1}^T ∑_{z ∈ W} |s^{1,t}_z - s^{2,t}_z|`. -/
noncomputable def rawTrajectoryDiff {W : Type*} [Fintype W]
    (traj₁ traj₂ : ℕ → W → Bool) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ∑ z : W, if traj₁ t z = traj₂ t z then (0 : ℝ) else 1) /
    ((Fintype.card W : ℝ) * (T : ℝ))

/-- Definitional unfolding of `rawTrajectoryDiff`. -/
lemma rawTrajectoryDiff_def {W : Type*} [Fintype W]
    (traj₁ traj₂ : ℕ → W → Bool) (T : ℕ) :
    rawTrajectoryDiff traj₁ traj₂ T =
      (∑ t ∈ Finset.Icc 1 T, ∑ z : W, if traj₁ t z = traj₂ t z then (0 : ℝ) else 1) /
        ((Fintype.card W : ℝ) * (T : ℝ)) :=
  rfl

/-- Repaired state-space trajectory overlap (similarity):
`((|W| * T)⁻¹) * ∑_{t=1}^T ∑_{z ∈ W} (1 - |s^{1,t}_z - s^{2,t}_z|)`. -/
noncomputable def trajectoryOverlap {W : Type*} [Fintype W]
    (traj₁ traj₂ : ℕ → W → Bool) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ∑ z : W, if traj₁ t z = traj₂ t z then (1 : ℝ) else 0) /
    ((Fintype.card W : ℝ) * (T : ℝ))

/-- Definitional unfolding of `trajectoryOverlap`. -/
lemma trajectoryOverlap_def {W : Type*} [Fintype W]
    (traj₁ traj₂ : ℕ → W → Bool) (T : ℕ) :
    trajectoryOverlap traj₁ traj₂ T =
      (∑ t ∈ Finset.Icc 1 T, ∑ z : W, if traj₁ t z = traj₂ t z then (1 : ℝ) else 0) /
        ((Fintype.card W : ℝ) * (T : ℝ)) :=
  rfl

/-- `rawTrajectoryDiff` is always nonnegative. -/
theorem rawTrajectoryDiff_nonneg {W : Type*} [Fintype W]
    (traj₁ traj₂ : ℕ → W → Bool) (T : ℕ) :
    0 ≤ rawTrajectoryDiff traj₁ traj₂ T := by
  rw [rawTrajectoryDiff_def]
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_) (by positivity)
  split_ifs <;> norm_num

/-- `trajectoryOverlap` is always nonnegative. -/
theorem trajectoryOverlap_nonneg {W : Type*} [Fintype W]
    (traj₁ traj₂ : ℕ → W → Bool) (T : ℕ) :
    0 ≤ trajectoryOverlap traj₁ traj₂ T := by
  rw [trajectoryOverlap_def]
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_) (by positivity)
  split_ifs <;> norm_num

private lemma sum_diff_add_sum_overlap {W : Type*} [Fintype W]
    (traj₁ traj₂ : ℕ → W → Bool) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, ∑ z : W, if traj₁ t z = traj₂ t z then (0 : ℝ) else 1) +
        (∑ t ∈ Finset.Icc 1 T, ∑ z : W, if traj₁ t z = traj₂ t z then (1 : ℝ) else 0) =
      (Fintype.card W : ℝ) * (T : ℝ) := by
  rw [← Finset.sum_add_distrib]
  have hinner : ∀ t ∈ Finset.Icc 1 T,
      ((∑ z : W, if traj₁ t z = traj₂ t z then (0 : ℝ) else 1) +
        ∑ z : W, if traj₁ t z = traj₂ t z then (1 : ℝ) else 0) = (Fintype.card W : ℝ) := by
    intro t _
    rw [← Finset.sum_add_distrib]
    calc
      ∑ z : W, ((if traj₁ t z = traj₂ t z then (0 : ℝ) else 1) +
          if traj₁ t z = traj₂ t z then (1 : ℝ) else 0) = ∑ _z : W, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> norm_num
      _ = (Fintype.card W : ℝ) := by simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_one_sub_one, nsmul_eq_mul]
  ring

/-- For `[Nonempty W]` and `0 < T`, `trajectoryOverlap = 1 - rawTrajectoryDiff`. -/
theorem trajectoryOverlap_eq_one_sub_rawTrajectoryDiff {W : Type*} [Fintype W] [Nonempty W]
    (traj₁ traj₂ : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) :
    trajectoryOverlap traj₁ traj₂ T = 1 - rawTrajectoryDiff traj₁ traj₂ T := by
  have hden : (Fintype.card W : ℝ) * (T : ℝ) ≠ 0 := by positivity
  rw [trajectoryOverlap_def, rawTrajectoryDiff_def]
  have hsum := sum_diff_add_sum_overlap traj₁ traj₂ T
  field_simp
  linarith

/-- `rawTrajectoryDiff ≤ 1`. -/
theorem rawTrajectoryDiff_le_one {W : Type*} [Fintype W] [Nonempty W]
    (traj₁ traj₂ : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) :
    rawTrajectoryDiff traj₁ traj₂ T ≤ 1 := by
  have h := trajectoryOverlap_nonneg traj₁ traj₂ T
  rw [trajectoryOverlap_eq_one_sub_rawTrajectoryDiff traj₁ traj₂ hT] at h
  linarith

/-- `trajectoryOverlap ≤ 1`. -/
theorem trajectoryOverlap_le_one {W : Type*} [Fintype W] [Nonempty W]
    (traj₁ traj₂ : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) :
    trajectoryOverlap traj₁ traj₂ T ≤ 1 := by
  have h := rawTrajectoryDiff_nonneg traj₁ traj₂ T
  rw [trajectoryOverlap_eq_one_sub_rawTrajectoryDiff traj₁ traj₂ hT]
  linarith

/-- For `[Nonempty W]` and `0 < T`, `rawTrajectoryDiff = 0` iff the trajectories agree everywhere
on `1 ≤ t ≤ T`. -/
theorem rawTrajectoryDiff_eq_zero_iff {W : Type*} [Fintype W] [Nonempty W]
    (traj₁ traj₂ : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) :
    rawTrajectoryDiff traj₁ traj₂ T = 0 ↔ ∀ t ∈ Finset.Icc 1 T, traj₁ t = traj₂ t := by
  have hden : (0 : ℝ) < (Fintype.card W : ℝ) * (T : ℝ) := by positivity
  rw [rawTrajectoryDiff_def, div_eq_zero_iff]
  constructor
  · rintro (hsum | hzero)
    · have hnonneg : ∀ t ∈ Finset.Icc 1 T,
          (0 : ℝ) ≤ ∑ z : W, if traj₁ t z = traj₂ t z then (0 : ℝ) else 1 := fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum
      intro t ht
      funext z
      have hz := hsum t ht
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)] at hz
      have hite := hz z (Finset.mem_univ z)
      by_contra hne
      simp [hne] at hite
    · linarith
  · intro hall
    left
    refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    simp [hall t ht]

/-- For `[Nonempty W]` and `0 < T`, `trajectoryOverlap = 1` iff the trajectories agree everywhere
on `1 ≤ t ≤ T`. -/
theorem trajectoryOverlap_eq_one_iff {W : Type*} [Fintype W] [Nonempty W]
    (traj₁ traj₂ : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) :
    trajectoryOverlap traj₁ traj₂ T = 1 ↔ ∀ t ∈ Finset.Icc 1 T, traj₁ t = traj₂ t := by
  rw [trajectoryOverlap_eq_one_sub_rawTrajectoryDiff traj₁ traj₂ hT, sub_eq_self,
    rawTrajectoryDiff_eq_zero_iff traj₁ traj₂ hT]

/-- For `l = 1`, any `BH` extending `BBN` with matching edge rules achieves `trajectoryOverlap =
1` against `BBN` (Section 4). -/
theorem trajectoryOverlap_eq_one_of_l_one {V E : Type*} [Fintype V] [Fintype E]
    [Nonempty V] {k : ℕ} {BH : BipartiteBooleanHypernetwork V E k 1}
    {BBN : BipartiteBooleanNetwork V E k} (hext : BH.IsExtensionOf BBN)
    (hE : ∀ e (x : Fin 1 → Bool), BH.updateE e x = BBN.updateE e x)
    (s₀ : (V → Bool) × (E → Bool)) {T : ℕ} (hT : 0 < T) :
    trajectoryOverlap
        (fun t ↦ BipartiteBooleanNetwork.toCombinedState (BBN.altTrajectory s₀ t))
        (fun t ↦ BipartiteBooleanNetwork.toCombinedState (BH.altTrajectory s₀ t)) T = 1 := by
  rw [trajectoryOverlap_eq_one_iff _ _ hT]
  intro t _
  rw [hext.altTrajectory_eq_of_l_one hE s₀ t]

end TrajectoryOverlap

/-! ### Attractors and Period Lengths (Section 5) -/

section Attractors

private lemma exists_iterate_eq_of_finite {S : Type*} [Fintype S] (step : S → S) (s₀ : S) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ Fintype.card S ∧ (step^[m + p]) s₀ = (step^[m]) s₀ := by
  classical
  have hnot : ¬ Function.Injective (fun i : Fin (Fintype.card S + 1) ↦ (step^[i.1]) s₀) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨i, j, hij, hne⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · refine ⟨i.1, j.1 - i.1, by omega, by omega, ?_⟩
    have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
    rw [hadd, hij]
  · refine ⟨j.1, i.1 - j.1, by omega, by omega, ?_⟩
    have hadd : j.1 + (i.1 - j.1) = i.1 := by omega
    rw [hadd, hij]

/-- Every finite-state deterministic map enters a periodic attractor within `≤ Fintype.card S`
steps. -/
theorem exists_attractor_entry_period {S : Type*} [Fintype S] (step : S → S) (s₀ : S) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ Fintype.card S ∧
      Function.IsPeriodicPt step p ((step^[m]) s₀) := by
  rcases exists_iterate_eq_of_finite step s₀ with ⟨m, p, hp, hle, heq⟩
  refine ⟨m, p, hp, hle, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm, heq]

/-- Every Boolean network trajectory enters a periodic attractor within `≤ 2 ^ |V|` steps. -/
theorem BooleanNetwork.exists_attractor_entry_period {V : Type*} [Fintype V] {k : ℕ}
    (BN : BooleanNetwork V k) (s₀ : V → Bool) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ 2 ^ Fintype.card V ∧
      Function.IsPeriodicPt BN.step p (BN.trajectory s₀ m) := by
  classical
  have h := Papers.arxiv_2408_17388.exists_attractor_entry_period BN.step s₀
  simpa [Fintype.card_fun, Fintype.card_bool, BooleanNetwork.trajectory_def] using h

/-- Every `BipartiteBooleanNetwork` two-step trajectory enters a periodic attractor within
`≤ 2 ^ (|V| + |E|)` steps. -/
theorem BipartiteBooleanNetwork.exists_attractor_entry_period {V E : Type*} [Fintype V]
    [Fintype E] {k : ℕ} (BBN : BipartiteBooleanNetwork V E k)
    (s₀ : (V → Bool) × (E → Bool)) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ 2 ^ (Fintype.card V + Fintype.card E) ∧
      Function.IsPeriodicPt BBN.twoStep p ((BBN.twoStep^[m]) s₀) := by
  classical
  have h := Papers.arxiv_2408_17388.exists_attractor_entry_period BBN.twoStep s₀
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← pow_add] using h

/-- Every `BipartiteBooleanHypernetwork` two-step trajectory enters a periodic attractor within
`≤ 2 ^ (|V| + |E|)` steps. -/
theorem BipartiteBooleanHypernetwork.exists_attractor_entry_period {V E : Type*} [Fintype V]
    [Fintype E] {k l : ℕ} (BH : BipartiteBooleanHypernetwork V E k l)
    (s₀ : (V → Bool) × (E → Bool)) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ 2 ^ (Fintype.card V + Fintype.card E) ∧
      Function.IsPeriodicPt BH.twoStep p ((BH.twoStep^[m]) s₀) := by
  classical
  have h := Papers.arxiv_2408_17388.exists_attractor_entry_period BH.twoStep s₀
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← pow_add] using h

/-- Every finite-state map eventually enters `Function.periodicPts step`. -/
lemma exists_iterate_mem_periodicPts_of_finite {S : Type*} [Finite S] (step : S → S)
    (s₀ : S) : ∃ m : ℕ, (step^[m]) s₀ ∈ Function.periodicPts step := by
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨m, p, hp, _, hper⟩ := exists_attractor_entry_period step s₀
  exact ⟨m, p, hp, hper⟩

/-- The first time step `m` at which `(step^[m]) s₀` belongs to `Function.periodicPts step`. -/
noncomputable def attractorEntry {S : Type*} [Finite S] (step : S → S) (s₀ : S) : ℕ := by
  classical
  exact Nat.find (exists_iterate_mem_periodicPts_of_finite step s₀)

/-- Definitional unfolding of `attractorEntry`. -/
lemma attractorEntry_def {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    attractorEntry step s₀ =
      by classical exact Nat.find (exists_iterate_mem_periodicPts_of_finite step s₀) :=
  rfl

/-- At `attractorEntry step s₀`, the iterate enters `Function.periodicPts step`. -/
theorem iterate_attractorEntry_mem_periodicPts {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    (step^[attractorEntry step s₀]) s₀ ∈ Function.periodicPts step := by
  classical
  rw [attractorEntry_def]
  exact Nat.find_spec (exists_iterate_mem_periodicPts_of_finite step s₀)

/-- The attractor period length of the trajectory of `s₀` under `step` (the minimal positive
period of the periodic attractor entered by `s₀`). -/
noncomputable def attractorPeriod {S : Type*} [Finite S] (step : S → S) (s₀ : S) : ℕ :=
  Function.minimalPeriod step ((step^[attractorEntry step s₀]) s₀)

/-- Definitional unfolding of `attractorPeriod`. -/
lemma attractorPeriod_def {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    attractorPeriod step s₀ = Function.minimalPeriod step ((step^[attractorEntry step s₀]) s₀) :=
  rfl

/-- Every finite-state trajectory has positive attractor period length. -/
theorem attractorPeriod_pos {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    0 < attractorPeriod step s₀ :=
  Function.minimalPeriod_pos_of_mem_periodicPts (iterate_attractorEntry_mem_periodicPts step s₀)

/-- `(step^[attractorEntry step s₀]) s₀` is periodic of period `attractorPeriod step s₀`. -/
theorem isPeriodicPt_attractorPeriod {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    Function.IsPeriodicPt step (attractorPeriod step s₀)
      ((step^[attractorEntry step s₀]) s₀) :=
  Function.isPeriodicPt_minimalPeriod step _

/-- Any iterate at time `m ≥ attractorEntry step s₀` has minimal period `attractorPeriod step s₀`.
-/
theorem minimalPeriod_iterate_of_ge {S : Type*} [Finite S] (step : S → S) (s₀ : S) {m : ℕ}
    (hm : attractorEntry step s₀ ≤ m) :
    Function.minimalPeriod step ((step^[m]) s₀) = attractorPeriod step s₀ := by
  have heq : m = (m - attractorEntry step s₀) + attractorEntry step s₀ :=
    (Nat.sub_add_cancel hm).symm
  rw [heq, Function.iterate_add_apply]
  exact Function.minimalPeriod_apply_iterate (iterate_attractorEntry_mem_periodicPts step s₀) _

/-- Predicate for a fixed-point (steady-state) attractor, i.e. period length `1`. -/
def IsFixedPointAttractor {S : Type*} [Finite S] (step : S → S) (s₀ : S) : Prop :=
  attractorPeriod step s₀ = 1

/-- Definitional unfolding of `IsFixedPointAttractor`. -/
lemma isFixedPointAttractor_def {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    IsFixedPointAttractor step s₀ = (attractorPeriod step s₀ = 1) :=
  rfl

/-- Predicate for a cyclic attractor, i.e. period length strictly greater than `1`. -/
def IsCyclicAttractor {S : Type*} [Finite S] (step : S → S) (s₀ : S) : Prop :=
  1 < attractorPeriod step s₀

/-- Definitional unfolding of `IsCyclicAttractor`. -/
lemma isCyclicAttractor_def {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    IsCyclicAttractor step s₀ = (1 < attractorPeriod step s₀) :=
  rfl

/-- Characterization of `IsCyclicAttractor`. -/
@[simp, grind =]
theorem isCyclicAttractor_iff {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    IsCyclicAttractor step s₀ ↔ 1 < attractorPeriod step s₀ :=
  Iff.rfl

/-- A trajectory reaches a fixed-point attractor iff some iterate is a fixed point of `step`. -/
theorem isFixedPointAttractor_iff {S : Type*} [Finite S] (step : S → S) (s₀ : S) :
    IsFixedPointAttractor step s₀ ↔ ∃ m : ℕ, Function.IsFixedPt step ((step^[m]) s₀) := by
  constructor
  · intro h
    refine ⟨attractorEntry step s₀, ?_⟩
    have hper := isPeriodicPt_attractorPeriod step s₀
    rw [isFixedPointAttractor_def] at h
    rw [h] at hper
    simpa [Function.IsPeriodicPt] using hper
  · rintro ⟨m, hm⟩
    have hm_le : Function.minimalPeriod step ((step^[m]) s₀) = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hm
    rw [isFixedPointAttractor_def]
    rcases le_total (attractorEntry step s₀) m with hge | hle
    · rw [← minimalPeriod_iterate_of_ge step s₀ hge, hm_le]
    · have heq : attractorEntry step s₀ = (attractorEntry step s₀ - m) + m :=
        (Nat.sub_add_cancel hle).symm
      rw [attractorPeriod_def, heq, Function.iterate_add_apply]
      have hfix : Function.IsFixedPt step
          ((step^[attractorEntry step s₀ - m]) ((step^[m]) s₀)) := by
        rw [(hm.iterate (attractorEntry step s₀ - m)).eq]
        exact hm
      exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix

/-- **Exact Attractor Period Preservation (`BN → BBN`)**: for every Boolean network `BN`, initial
vertex state `sV₀`, and initial edge state `sE₀`, the two-step attractor period length of
`BN.toBipartite` equals the attractor period length of `BN`. -/
theorem BooleanNetwork.attractorPeriod_toBipartite_twoStep_eq {V : Type*} [Finite V] {k : ℕ}
    (BN : BooleanNetwork V k) (sV₀ : V → Bool) (sE₀ : BN.Arc → Bool) :
    attractorPeriod BN.toBipartite.twoStep (sV₀, sE₀) = attractorPeriod BN.step sV₀ := by
  let m := max (attractorEntry BN.step sV₀) (attractorEntry BN.toBipartite.twoStep (sV₀, sE₀))
  have hm_bn : attractorEntry BN.step sV₀ ≤ m := le_max_left _ _
  have hm_bbn : attractorEntry BN.toBipartite.twoStep (sV₀, sE₀) ≤ m := le_max_right _ _
  have hm1_bbn : attractorEntry BN.toBipartite.twoStep (sV₀, sE₀) ≤ m + 1 :=
    hm_bbn.trans (Nat.le_succ m)
  have hp_bn : Function.minimalPeriod BN.step ((BN.step^[m]) sV₀) = attractorPeriod BN.step sV₀ :=
    minimalPeriod_iterate_of_ge BN.step sV₀ hm_bn
  have hp_bbn : Function.minimalPeriod BN.toBipartite.twoStep
      ((BN.toBipartite.twoStep^[m + 1]) (sV₀, sE₀)) =
      attractorPeriod BN.toBipartite.twoStep (sV₀, sE₀) :=
    minimalPeriod_iterate_of_ge BN.toBipartite.twoStep (sV₀, sE₀) hm1_bbn
  have htwo_eq : ∀ n : ℕ,
      (BN.toBipartite.twoStep^[n + 1]) (sV₀, sE₀) =
        (BN.step^[n + 1] sV₀, fun e ↦ (BN.step^[n] sV₀) e.src) := by
    intro n
    induction n with
    | zero => exact BN.toBipartite_twoStep (sV₀, sE₀)
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, BN.toBipartite_twoStep]
      simp only [Function.iterate_succ_apply']
  have hdvd₁ : attractorPeriod BN.toBipartite.twoStep (sV₀, sE₀) ∣
      attractorPeriod BN.step sV₀ := by
    rw [← hp_bbn, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
      Function.IsFixedPt, ← Function.iterate_add_apply]
    have heq_m : (BN.step^[attractorPeriod BN.step sV₀ + m]) sV₀ = (BN.step^[m]) sV₀ := by
      rw [Function.iterate_add_apply, ← hp_bn]
      exact (Function.isPeriodicPt_minimalPeriod BN.step _).eq
    have heq_m1 : (BN.step^[attractorPeriod BN.step sV₀ + m + 1]) sV₀ =
        (BN.step^[m + 1]) sV₀ := by
      rw [Function.iterate_succ_apply', heq_m, Function.iterate_succ_apply']
    have hadd : attractorPeriod BN.step sV₀ + (m + 1) =
        (attractorPeriod BN.step sV₀ + m) + 1 := by omega
    rw [hadd, htwo_eq, htwo_eq, heq_m, heq_m1]
  have hdvd₂ : attractorPeriod BN.step sV₀ ∣
      attractorPeriod BN.toBipartite.twoStep (sV₀, sE₀) := by
    have hm1_bn : attractorEntry BN.step sV₀ ≤ m + 1 := hm_bn.trans (Nat.le_succ m)
    have hp1_bn : Function.minimalPeriod BN.step ((BN.step^[m + 1]) sV₀) =
        attractorPeriod BN.step sV₀ :=
      minimalPeriod_iterate_of_ge BN.step sV₀ hm1_bn
    rw [← hp1_bn, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
      Function.IsFixedPt, ← Function.iterate_add_apply]
    have hper_bbn := Function.isPeriodicPt_minimalPeriod BN.toBipartite.twoStep
      ((BN.toBipartite.twoStep^[m + 1]) (sV₀, sE₀))
    rw [hp_bbn] at hper_bbn
    have hfst := congrArg Prod.fst hper_bbn.eq
    rw [← Function.iterate_add_apply] at hfst
    have hproj : ∀ r : ℕ, ((BN.toBipartite.twoStep^[r]) (sV₀, sE₀)).1 = BN.step^[r] sV₀ := by
      intro r
      have h := BN.toBipartite_altTrajectory_two_mul sV₀ sE₀ r
      rw [BipartiteBooleanNetwork.altTrajectory_two_mul] at h
      rwa [BooleanNetwork.trajectory_def] at h
    rwa [hproj, hproj] at hfst
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-- `BN` enters a fixed-point attractor from `sV₀` if and only if `BN.toBipartite.twoStep` enters
a fixed-point attractor from `(sV₀, sE₀)`. -/
theorem BooleanNetwork.isFixedPointAttractor_toBipartite_iff {V : Type*} [Finite V] {k : ℕ}
    (BN : BooleanNetwork V k) (sV₀ : V → Bool) (sE₀ : BN.Arc → Bool) :
    IsFixedPointAttractor BN.toBipartite.twoStep (sV₀, sE₀) ↔
      IsFixedPointAttractor BN.step sV₀ := by
  simp [IsFixedPointAttractor, BN.attractorPeriod_toBipartite_twoStep_eq sV₀ sE₀]

end Attractors

/-! ### Shannon Information Entropy, Network Complexity, and Proportions (Equations 2–3) -/

section EntropyAndComplexity

/-- Count of time steps `t < T` at which vertex `w` is in state `b`. -/
def stateCount {W : Type*} (traj : ℕ → W → Bool) (T : ℕ) (b : Bool) (w : W) : ℕ :=
  ((Finset.range T).filter fun t ↦ traj t w = b).card

/-- Definitional unfolding of `stateCount`. -/
lemma stateCount_def {W : Type*} (traj : ℕ → W → Bool) (T : ℕ) (b : Bool) (w : W) :
    stateCount traj T b w = ((Finset.range T).filter fun t ↦ traj t w = b).card :=
  rfl

/-- Proportion of time steps `t < T` spent by vertex `w` in state `b`. -/
noncomputable def stateProportion {W : Type*} (traj : ℕ → W → Bool) (T : ℕ) (b : Bool)
    (w : W) : ℝ :=
  (stateCount traj T b w : ℝ) / (T : ℝ)

/-- Definitional unfolding of `stateProportion`. -/
lemma stateProportion_def {W : Type*} (traj : ℕ → W → Bool) (T : ℕ) (b : Bool) (w : W) :
    stateProportion traj T b w = (stateCount traj T b w : ℝ) / (T : ℝ) :=
  rfl

/-- `stateProportion` is nonnegative. -/
theorem stateProportion_nonneg {W : Type*} (traj : ℕ → W → Bool) (T : ℕ) (b : Bool) (w : W) :
    0 ≤ stateProportion traj T b w := by
  rw [stateProportion_def]
  positivity

/-- `stateProportion` is at most `1`. -/
theorem stateProportion_le_one {W : Type*} (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T)
    (b : Bool) (w : W) :
    stateProportion traj T b w ≤ 1 := by
  rw [stateProportion_def, div_le_one (by positivity)]
  have hle : stateCount traj T b w ≤ T := by
    rw [stateCount_def]
    calc
      ((Finset.range T).filter fun t ↦ traj t w = b).card ≤ (Finset.range T).card :=
        Finset.card_filter_le _ _
      _ = T := Finset.card_range T
  exact_mod_cast hle

/-- For `0 < T`, `p₀ + p₁ = 1`. -/
theorem stateProportion_false_add_true {W : Type*} (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T)
    (w : W) :
    stateProportion traj T false w + stateProportion traj T true w = 1 := by
  rw [stateProportion_def, stateProportion_def, ← add_div]
  have hcount : stateCount traj T false w + stateCount traj T true w = T := by
    rw [stateCount_def, stateCount_def]
    have hcard := (Finset.range T).card_filter_add_card_filter_not (fun t ↦ traj t w = false)
    have hnot :
        ((Finset.range T).filter fun t ↦ traj t w = true) =
          (Finset.range T).filter fun t ↦ ¬ (traj t w = false) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Bool.eq_true_eq_not_eq_false]
    rw [hnot, hcard, Finset.card_range]
  have hden : (T : ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_add, hcount, div_self hden]

/-- For `0 < T`, `p₀ = 1 - p₁`. -/
theorem stateProportion_false_eq_one_sub_true {W : Type*} (traj : ℕ → W → Bool) {T : ℕ}
    (hT : 0 < T) (w : W) :
    stateProportion traj T false w = 1 - stateProportion traj T true w := by
  linarith [stateProportion_false_add_true traj hT w]

/-- Shannon information entropy (Equation 2) of vertex `w` over `T` steps (in bits, `log₂`):
`E_w = -(p₀ log₂ p₀ + p₁ log₂ p₁)`. -/
noncomputable def vertexEntropy {W : Type*} (traj : ℕ → W → Bool) (T : ℕ) (w : W) : ℝ :=
  -(stateProportion traj T false w * Real.logb 2 (stateProportion traj T false w) +
    stateProportion traj T true w * Real.logb 2 (stateProportion traj T true w))

/-- Definitional unfolding of `vertexEntropy`. -/
lemma vertexEntropy_def {W : Type*} (traj : ℕ → W → Bool) (T : ℕ) (w : W) :
    vertexEntropy traj T w =
      -(stateProportion traj T false w * Real.logb 2 (stateProportion traj T false w) +
        stateProportion traj T true w * Real.logb 2 (stateProportion traj T true w)) :=
  rfl

/-- `vertexEntropy` in bits equals `Real.binEntropy p₁ / Real.log 2` for `0 < T`. -/
theorem vertexEntropy_eq_binEntropy_div_log_two {W : Type*} (traj : ℕ → W → Bool) {T : ℕ}
    (hT : 0 < T) (w : W) :
    vertexEntropy traj T w = Real.binEntropy (stateProportion traj T true w) / Real.log 2 := by
  rw [vertexEntropy_def, stateProportion_false_eq_one_sub_true traj hT w,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  simp only [Real.logb]
  ring

/-- `0 ≤ vertexEntropy traj T w` for `0 < T`. -/
theorem vertexEntropy_nonneg {W : Type*} (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) (w : W) :
    0 ≤ vertexEntropy traj T w := by
  rw [vertexEntropy_eq_binEntropy_div_log_two traj hT w]
  exact div_nonneg
    (Real.binEntropy_nonneg (stateProportion_nonneg traj T true w)
      (stateProportion_le_one traj hT true w))
    (Real.log_pos (by norm_num)).le

/-- `vertexEntropy traj T w ≤ 1` for `0 < T`. -/
theorem vertexEntropy_le_one {W : Type*} (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) (w : W) :
    vertexEntropy traj T w ≤ 1 := by
  rw [vertexEntropy_eq_binEntropy_div_log_two traj hT w,
    div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- `vertexEntropy = 0` iff vertex `w` stays constant across all `t < T`. -/
theorem vertexEntropy_eq_zero_iff {W : Type*} (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T)
    (w : W) :
    vertexEntropy traj T w = 0 ↔
      stateProportion traj T true w = 0 ∨ stateProportion traj T true w = 1 := by
  rw [vertexEntropy_eq_binEntropy_div_log_two traj hT w, div_eq_zero_iff,
    Real.binEntropy_eq_zero]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp [hlog]

/-- `vertexEntropy = 1` iff vertex `w` spends half its time in state `1`. -/
theorem vertexEntropy_eq_one_iff {W : Type*} (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) (w : W) :
    vertexEntropy traj T w = 1 ↔ stateProportion traj T true w = 1 / 2 := by
  rw [vertexEntropy_eq_binEntropy_div_log_two traj hT w]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [div_eq_one_iff_eq hlog, Real.binEntropy_eq_log_two, one_div]

/-- Mean vertex entropy `Ē = (|W|⁻¹) * ∑ w, E_w`. -/
noncomputable def meanEntropy {W : Type*} [Fintype W] (traj : ℕ → W → Bool) (T : ℕ) : ℝ :=
  (∑ w : W, vertexEntropy traj T w) / (Fintype.card W : ℝ)

/-- Definitional unfolding of `meanEntropy`. -/
lemma meanEntropy_def {W : Type*} [Fintype W] (traj : ℕ → W → Bool) (T : ℕ) :
    meanEntropy traj T = (∑ w : W, vertexEntropy traj T w) / (Fintype.card W : ℝ) :=
  rfl

/-- `0 ≤ meanEntropy traj T` for `0 < T`. -/
theorem meanEntropy_nonneg {W : Type*} [Fintype W] (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) :
    0 ≤ meanEntropy traj T :=
  div_nonneg (Finset.sum_nonneg fun w _ ↦ vertexEntropy_nonneg traj hT w) (by positivity)

/-- `meanEntropy traj T ≤ 1` for `[Nonempty W]` and `0 < T`. -/
theorem meanEntropy_le_one {W : Type*} [Fintype W] [Nonempty W] (traj : ℕ → W → Bool)
    {T : ℕ} (hT : 0 < T) :
    meanEntropy traj T ≤ 1 := by
  rw [meanEntropy_def, div_le_one (by positivity)]
  calc
    ∑ w : W, vertexEntropy traj T w ≤ ∑ _w : W, (1 : ℝ) :=
      Finset.sum_le_sum fun w _ ↦ vertexEntropy_le_one traj hT w
    _ = (Fintype.card W : ℝ) := by simp

/-- Network complexity (Equation 3): `C = 4 * Ē * (1 - Ē)`. -/
noncomputable def networkComplexity {W : Type*} [Fintype W]
    (traj : ℕ → W → Bool) (T : ℕ) : ℝ :=
  4 * meanEntropy traj T * (1 - meanEntropy traj T)

/-- Definitional unfolding of `networkComplexity`. -/
lemma networkComplexity_def {W : Type*} [Fintype W] (traj : ℕ → W → Bool) (T : ℕ) :
    networkComplexity traj T = 4 * meanEntropy traj T * (1 - meanEntropy traj T) :=
  rfl

/-- `0 ≤ networkComplexity traj T` for `[Nonempty W]` and `0 < T`. -/
theorem networkComplexity_nonneg {W : Type*} [Fintype W] [Nonempty W]
    (traj : ℕ → W → Bool) {T : ℕ} (hT : 0 < T) :
    0 ≤ networkComplexity traj T := by
  rw [networkComplexity_def]
  have h0 := meanEntropy_nonneg traj hT
  have h1 := meanEntropy_le_one traj hT
  nlinarith

/-- `networkComplexity traj T ≤ 1` unconditionally. -/
theorem networkComplexity_le_one {W : Type*} [Fintype W] (traj : ℕ → W → Bool) (T : ℕ) :
    networkComplexity traj T ≤ 1 := by
  rw [networkComplexity_def]
  have hsq : 0 ≤ (2 * meanEntropy traj T - 1) ^ 2 := sq_nonneg _
  linarith

/-- `networkComplexity = 1` iff `meanEntropy = 1 / 2`. -/
theorem networkComplexity_eq_one_iff {W : Type*} [Fintype W] (traj : ℕ → W → Bool) (T : ℕ) :
    networkComplexity traj T = 1 ↔ meanEntropy traj T = 1 / 2 := by
  rw [networkComplexity_def]
  constructor
  · intro h
    have hsq : (2 * meanEntropy traj T - 1) ^ 2 = 0 := by linarith
    have hlin := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    rw [h]
    norm_num

/-- `networkComplexity = 0` iff `meanEntropy = 0` or `meanEntropy = 1`. -/
theorem networkComplexity_eq_zero_iff {W : Type*} [Fintype W] (traj : ℕ → W → Bool) (T : ℕ) :
    networkComplexity traj T = 0 ↔ meanEntropy traj T = 0 ∨ meanEntropy traj T = 1 := by
  rw [networkComplexity_def, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · norm_num at h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (by linarith)

/-- In any `BipartiteBooleanHypernetwork V E k l` on nonempty `V`, the fraction of `E`-vertices
among all vertices `V ⊕ E` equals `k / (k + 1)` (Section 5: `1/2` at `k = 1`, strictly greater
than `1/2` for `k ≥ 2`). -/
theorem edgeVertexProportion_eq {V E : Type*} [Fintype V] [Fintype E] [Nonempty V] {k l : ℕ}
    (BH : BipartiteBooleanHypernetwork V E k l) :
    (Fintype.card E : ℝ) / (Fintype.card (V ⊕ E) : ℝ) = (k : ℝ) / ((k : ℝ) + 1) := by
  rw [Fintype.card_sum, BH.card_edge_eq_mul]
  have hV : (Fintype.card V : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- For `k ≥ 2`, `E`-vertices form strictly more than half of `V ⊕ E` in any `BH`. -/
theorem one_half_lt_edgeVertexProportion {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
    {k l : ℕ} (hk : 2 ≤ k) (BH : BipartiteBooleanHypernetwork V E k l) :
    (1 / 2 : ℝ) < (Fintype.card E : ℝ) / (Fintype.card (V ⊕ E) : ℝ) := by
  rw [edgeVertexProportion_eq BH]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

end EntropyAndComplexity

/-! ### Non-Degenerate Regime Witnesses (`n = 3, k = 2` and `n = 50, k = 2, l = 2`) -/

section Witnesses

/-- Incoming-neighbor table for `sampleBN3`. -/
def sampleBN3InVert (v : Fin 3) : Fin 2 → Fin 3
  | 0 => if v = 0 then 1 else if v = 1 then 0 else 0
  | 1 => if v = 0 then 2 else if v = 1 then 2 else 1

/-- Directed interaction graph of `sampleBN3`: complete irreflexive digraph on `Fin 3`. -/
def sampleBN3Digraph : Digraph (Fin 3) where
  Adj u v := u ≠ v

/-- Incoming-neighbor ordering for `sampleBN3`. -/
def sampleBN3InOrder (v : Fin 3) : Fin 2 ≃ sampleBN3Digraph.inNeighborSet v where
  toFun j := ⟨sampleBN3InVert v j, by
    fin_cases v <;> fin_cases j <;> simp [sampleBN3Digraph, sampleBN3InVert]⟩
  invFun w :=
    if v = 0 then (if w.1 = 1 then 0 else 1)
    else if v = 1 then (if w.1 = 0 then 0 else 1)
    else (if w.1 = 0 then 0 else 1)
  left_inv j := by fin_cases v <;> fin_cases j <;> rfl
  right_inv w := by
    rcases w with ⟨u, hu⟩
    dsimp [sampleBN3Digraph] at hu
    fin_cases v <;> fin_cases u <;> simp at hu <;> rfl

/-- Concrete non-degenerate `n = 3, k = 2` Boolean network (Figure 2 parameter regime):
vertex `0` takes `xor` of `(1, 2)`, vertex `1` takes `and` of `(0, 2)`, vertex `2` takes
`or` of `(0, 1)`. -/
def sampleBN3 : BooleanNetwork (Fin 3) 2 where
  digraph := sampleBN3Digraph
  inOrder := sampleBN3InOrder
  updateFun
    | 0 => fun x ↦ xor (x 0) (x 1)
    | 1 => fun x ↦ x 0 && x 1
    | 2 => fun x ↦ x 0 || x 1

/-- Derived bipartite Boolean network `sampleBBN3 := sampleBN3.toBipartite` (`3` `V`-vertices and
`6` `E`-vertices). -/
def sampleBBN3 : BipartiteBooleanNetwork (Fin 3) sampleBN3.Arc 2 :=
  sampleBN3.toBipartite

/-- `sampleBBN3` has `6 = 2 * 3` edge-nodes. -/
theorem card_sampleBN3_arc : Fintype.card sampleBN3.Arc = 6 := by
  rw [sampleBN3.card_arc_eq, Fintype.card_fin]

/-- **Erratum Counterexample (Equation 1)**: on the genuine `n = 3, k = 2` network `sampleBBN3`
and its `l = 1` hypernetwork counterpart `bhOneEquivBbn.symm sampleBBN3`, literal Equation (1)
(`rawTrajectoryDiff`) evaluates to `0 ≠ 1` over `T = 5` steps, whereas `trajectoryOverlap = 1`.
-/
theorem rawTrajectoryDiff_sample_eq_zero_ne_one :
    let BH₁ := (bhOneEquivBbn (Fin 3) sampleBN3.Arc 2).symm sampleBBN3
    let s₀ : (Fin 3 → Bool) × (sampleBN3.Arc → Bool) := (fun i ↦ i = 0, fun _ ↦ false)
    let trajB := fun t ↦ BipartiteBooleanNetwork.toCombinedState (sampleBBN3.altTrajectory s₀ t)
    let trajH := fun t ↦ BipartiteBooleanNetwork.toCombinedState (BH₁.altTrajectory s₀ t)
    rawTrajectoryDiff trajB trajH 5 = 0 ∧
      rawTrajectoryDiff trajB trajH 5 ≠ 1 ∧
      trajectoryOverlap trajB trajH 5 = 1 := by
  intro BH₁ s₀ trajB trajH
  have heq : ∀ t ∈ Finset.Icc 1 5, trajB t = trajH t := fun t _ ↦ by
    dsimp only [trajB, trajH]
    rw [← bhOneEquivBbn_altTrajectory BH₁ s₀ t]
    rfl
  have hraw : rawTrajectoryDiff trajB trajH 5 = 0 :=
    (rawTrajectoryDiff_eq_zero_iff trajB trajH (by omega)).mpr heq
  have hov : trajectoryOverlap trajB trajH 5 = 1 :=
    (trajectoryOverlap_eq_one_iff trajB trajH (by omega)).mpr heq
  exact ⟨hraw, by rw [hraw]; norm_num, hov⟩

/-- Extra vertex input added to each edge-node of `sampleBBN3` to construct `sampleBH3`. -/
def sampleBH3ExtraIn (e : sampleBN3.Arc) : Fin 3 :=
  if e.src = 0 then 1 else 0

private lemma sampleBH3ExtraIn_ne_src (e : sampleBN3.Arc) : sampleBH3ExtraIn e ≠ e.src := by
  rcases e with ⟨s, d, hsd⟩
  fin_cases s <;> simp [sampleBH3ExtraIn]

/-- Directed bipartite graph of the `l = 2` hypernetwork extension `sampleBH3`. -/
def sampleBH3Digraph : Digraph (Fin 3 ⊕ sampleBN3.Arc) where
  Adj
    | Sum.inl p, Sum.inr e => p = e.src ∨ p = sampleBH3ExtraIn e
    | Sum.inr e, Sum.inl q => q = e.dst
    | _, _ => False

/-- Incoming-neighbor ordering at `V`-nodes of `sampleBH3`. -/
def sampleBH3VInOrder (v : Fin 3) :
    Fin 2 ≃ sampleBH3Digraph.inNeighborSet (Sum.inl v) where
  toFun j := ⟨Sum.inr ⟨(sampleBN3.inOrder v j).1, v, (sampleBN3.inOrder v j).2⟩, rfl⟩
  invFun w := match w with
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr a, h⟩ => (sampleBN3.inOrder v).symm ⟨a.src, by
        change v = a.dst at h
        rw [h]
        exact a.adj⟩
  left_inv j := (sampleBN3.inOrder v).symm_apply_apply j
  right_inv w := by
    rcases w with ⟨u, hu⟩
    cases u with
    | inl _ => exact False.elim hu
    | inr a =>
      change v = a.dst at hu
      ext
      simp only [Equiv.apply_symm_apply, Sum.inr.injEq]
      cases a
      cases hu
      rfl

/-- Incoming-neighbor ordering at `E`-nodes of `sampleBH3`. -/
def sampleBH3EInOrder (e : sampleBN3.Arc) :
    Fin 2 ≃ sampleBH3Digraph.inNeighborSet (Sum.inr e) where
  toFun
    | 0 => ⟨Sum.inl e.src, Or.inl rfl⟩
    | 1 => ⟨Sum.inl (sampleBH3ExtraIn e), Or.inr rfl⟩
  invFun w := match w with
    | ⟨Sum.inl p, h⟩ => if p = e.src then 0 else 1
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv j := by
    fin_cases j
    · simp
    · simp [(sampleBH3ExtraIn_ne_src e)]
  right_inv w := by
    rcases w with ⟨u, hu⟩
    cases u with
    | inr _ => exact False.elim hu
    | inl p =>
      change p = e.src ∨ p = sampleBH3ExtraIn e at hu
      rcases hu with rfl | rfl
      · simp
      · have hne : sampleBH3ExtraIn e ≠ e.src := sampleBH3ExtraIn_ne_src e
        simp [hne]

/-- Concrete `l = 2` hypernetwork extension `sampleBH3` of `sampleBBN3` (`n = 3, k = 2, l = 2`):
each hyperedge gains an extra vertex input and applies logical NAND `!(x 0 && x 1)`. -/
def sampleBH3 : BipartiteBooleanHypernetwork (Fin 3) sampleBN3.Arc 2 2 where
  l_pos := by omega
  digraph := sampleBH3Digraph
  isBipartite := by
    rw [isBipartiteDigraph_iff]
    exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  vInOrder := sampleBH3VInOrder
  eInOrder := sampleBH3EInOrder
  eOutUnique e := ⟨e.dst, rfl, fun _ h ↦ h⟩
  updateV := sampleBN3.updateFun
  updateE _ x := !(x 0 && x 1)

/-- `sampleBH3` is a genuine extension of `sampleBBN3` (`IsExtensionOf`). -/
theorem sampleBH3_isExtensionOf : sampleBH3.IsExtensionOf sampleBBN3 := by
  refine ⟨?_, fun v j ↦ rfl, fun e v ↦ Iff.rfl, rfl, fun e ↦ ?_⟩
  · intro u w huw
    cases u <;> cases w
    · exact False.elim huw
    · exact Or.inl huw
    · exact huw
    · exact False.elim huw
  · rfl

/-- Witness of transient divergence and positive complexity at `l = 2`: from
`s₀ = (fun _ ↦ false, fun _ ↦ false)`, `sampleBN3` (and `sampleBBN3`) is already at a fixed
point, whereas `sampleBH3` moves away from `s₀` on its first two-step cycle and exhibits
`0 < networkComplexity` over `T = 4` steps. -/
theorem sampleBH3_transient_and_complexity_witness :
    let sV₀ : Fin 3 → Bool := fun _ ↦ false
    let sE₀ : sampleBN3.Arc → Bool := fun _ ↦ false
    IsFixedPointAttractor sampleBN3.step sV₀ ∧
      IsFixedPointAttractor sampleBBN3.twoStep (sV₀, sE₀) ∧
      sampleBH3.twoStep (sV₀, sE₀) ≠ (sV₀, sE₀) ∧
      0 < networkComplexity
        (fun t ↦ BipartiteBooleanNetwork.toCombinedState (sampleBH3.altTrajectory (sV₀, sE₀) t))
        4 := by
  classical
  intro sV₀ sE₀
  have hfix : Function.IsFixedPt sampleBN3.step sV₀ := by
    funext v
    fin_cases v <;> rfl
  have hfp_bn : IsFixedPointAttractor sampleBN3.step sV₀ :=
    (isFixedPointAttractor_iff sampleBN3.step sV₀).mpr ⟨0, hfix⟩
  have hfp_bbn : IsFixedPointAttractor sampleBBN3.twoStep (sV₀, sE₀) :=
    (sampleBN3.isFixedPointAttractor_toBipartite_iff sV₀ sE₀).mpr hfp_bn
  have hbh_ne : sampleBH3.twoStep (sV₀, sE₀) ≠ (sV₀, sE₀) := by
    intro heq
    have h1 := congrFun (congrArg Prod.fst heq) 1
    rw [BipartiteBooleanHypernetwork.twoStep_def, BipartiteBooleanHypernetwork.updateVState_def,
      BipartiteBooleanHypernetwork.updateEState_def] at h1
    change (true && true) = false at h1
    cases h1
  let traj :=
    fun t ↦ BipartiteBooleanNetwork.toCombinedState (sampleBH3.altTrajectory (sV₀, sE₀) t)
  have ht0_v : traj 0 (Sum.inl 1) = false := rfl
  have ht2_v : traj 2 (Sum.inl 1) = true := by
    change (sampleBH3.twoStep (sV₀, sE₀)).1 1 = true
    rfl
  have hE0_pos : 0 < meanEntropy traj 4 := by
    have hmem : (Sum.inl 1 : Fin 3 ⊕ sampleBN3.Arc) ∈ Finset.univ := Finset.mem_univ _
    have hv_pos : 0 < vertexEntropy traj 4 (Sum.inl 1) := by
      have hp0 : stateProportion traj 4 true (Sum.inl 1) ≠ 0 := by
        intro hzero
        have hc : stateCount traj 4 true (Sum.inl 1) = 0 := by
          simpa [stateProportion_def] using hzero
        have hmem2 : 2 ∈ ((Finset.range 4).filter fun t ↦ traj t (Sum.inl 1) = true) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ht2_v⟩
        have hpos := Finset.card_pos.mpr ⟨2, hmem2⟩
        rw [← stateCount_def] at hpos
        omega
      have hp1 : stateProportion traj 4 true (Sum.inl 1) ≠ 1 := by
        intro hone
        have hle : stateCount traj 4 true (Sum.inl 1) ≤ 3 := by
          have hsub :
              ((Finset.range 4).filter fun t ↦ traj t (Sum.inl 1) = true) ⊆
                (Finset.range 4).erase 0 := by
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_range] at ht
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_range.mpr ht.1⟩
            rintro rfl
            rw [ht0_v] at ht
            cases ht.2
          have hc := Finset.card_le_card hsub
          have hcard3 : ((Finset.range 4).erase 0).card = 3 := by decide
          rw [hcard3, ← stateCount_def] at hc
          exact hc
        have hc4 : (stateCount traj 4 true (Sum.inl 1) : ℝ) = 4 := by
          rw [stateProportion_def, div_eq_one_iff_eq (by norm_num)] at hone
          exact hone
        have hc4' : stateCount traj 4 true (Sum.inl 1) = 4 := by exact_mod_cast hc4
        omega
      have hge := vertexEntropy_nonneg traj (by omega : 0 < 4) (Sum.inl 1)
      have hne0 : vertexEntropy traj 4 (Sum.inl 1) ≠ 0 := by
        rw [ne_eq, vertexEntropy_eq_zero_iff traj (by omega : 0 < 4)]
        exact not_or.mpr ⟨hp0, hp1⟩
      exact lt_of_le_of_ne hge hne0.symm
    rw [meanEntropy_def]
    refine div_pos ?_ (by positivity)
    exact Finset.sum_pos' (fun w _ ↦ vertexEntropy_nonneg traj (by omega : 0 < 4) w)
      ⟨_, hmem, hv_pos⟩
  have hE0_lt : meanEntropy traj 4 < 1 := by
    let e01 : sampleBN3.Arc := ⟨0, 1, by simp [sampleBN3, sampleBN3Digraph]⟩
    have hmem : (Sum.inr e01 : Fin 3 ⊕ sampleBN3.Arc) ∈ Finset.univ := Finset.mem_univ _
    have ht1_e : traj 1 (Sum.inr e01) = true := rfl
    have ht2_e : traj 2 (Sum.inr e01) = true := rfl
    have ht3_e : traj 3 (Sum.inr e01) = true := by
      change (sampleBH3.updateEState (sampleBH3.twoStep (sV₀, sE₀))).2 e01 = true
      rfl
    have he_lt : vertexEntropy traj 4 (Sum.inr e01) < 1 := by
      have hp_half : stateProportion traj 4 true (Sum.inr e01) ≠ 1 / 2 := by
        intro hhalf
        have hc2 : stateCount traj 4 true (Sum.inr e01) = 2 := by
          rw [stateProportion_def] at hhalf
          have hreal : (stateCount traj 4 true (Sum.inr e01) : ℝ) = 2 := by linarith
          exact_mod_cast hreal
        have hsub :
            ({1, 2, 3} : Finset ℕ) ⊆
              ((Finset.range 4).filter fun t ↦ traj t (Sum.inr e01) = true) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          simp only [Finset.mem_filter, Finset.mem_range]
          rcases ht with rfl | rfl | rfl
          · exact ⟨by omega, ht1_e⟩
          · exact ⟨by omega, ht2_e⟩
          · exact ⟨by omega, ht3_e⟩
        have h3 := Finset.card_le_card hsub
        have hcard3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
        rw [hcard3, ← stateCount_def] at h3
        omega
      have hle := vertexEntropy_le_one traj (by omega : 0 < 4) (Sum.inr e01)
      have hne1 : vertexEntropy traj 4 (Sum.inr e01) ≠ 1 := by
        rw [ne_eq, vertexEntropy_eq_one_iff traj (by omega : 0 < 4)]
        exact hp_half
      exact lt_of_le_of_ne hle hne1
    rw [meanEntropy_def, div_lt_one (by positivity)]
    calc
      ∑ w : Fin 3 ⊕ sampleBN3.Arc, vertexEntropy traj 4 w <
          ∑ _w : Fin 3 ⊕ sampleBN3.Arc, (1 : ℝ) :=
        Finset.sum_lt_sum (fun w _ ↦ vertexEntropy_le_one traj (by omega : 0 < 4) w)
          ⟨_, hmem, he_lt⟩
      _ = (Fintype.card (Fin 3 ⊕ sampleBN3.Arc) : ℝ) := by simp
  have hc_pos : 0 < networkComplexity traj 4 := by
    rw [networkComplexity_def]
    nlinarith
  exact ⟨hfp_bn, hfp_bbn, hbh_ne, hc_pos⟩

/-- Genuine attractor-period divergence witness between `sampleBBN3` and its `l = 2` extension
`sampleBH3`: starting from `sV₀' := fun i ↦ decide (i = 0)` and `sE₀ := fun _ ↦ false`,
`sampleBN3` (and `sampleBBN3`) enters a period-`2` cyclic attractor (`IsCyclicAttractor`), while
`sampleBH3` reaches a fixed-point attractor of period `1`, so `1 ≠ 2`. -/
theorem sampleBH3_attractorPeriod_ne_sampleBBN3 :
    let sV₀' : Fin 3 → Bool := fun i ↦ decide (i = 0)
    let sE₀ : sampleBN3.Arc → Bool := fun _ ↦ false
    attractorPeriod sampleBN3.step sV₀' = 2 ∧
      IsCyclicAttractor sampleBN3.step sV₀' ∧
      attractorPeriod sampleBBN3.twoStep (sV₀', sE₀) = 2 ∧
      attractorPeriod sampleBH3.twoStep (sV₀', sE₀) = 1 ∧
      attractorPeriod sampleBH3.twoStep (sV₀', sE₀) ≠
        attractorPeriod sampleBBN3.twoStep (sV₀', sE₀) := by
  intro sV₀' sE₀
  have hbn_s1 : sampleBN3.step sV₀' = fun i ↦ decide (i = 2) := by
    funext v
    fin_cases v <;> rfl
  have hbn_s2 : (sampleBN3.step^[2]) sV₀' = sV₀' := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hbn_s1]
    funext v
    fin_cases v <;> rfl
  have hbn_per2 : Function.IsPeriodicPt sampleBN3.step 2 sV₀' := hbn_s2
  have hbn_min2 : Function.minimalPeriod sampleBN3.step sV₀' = 2 := by
    have hdvd : Function.minimalPeriod sampleBN3.step sV₀' ∣ 2 :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hbn_per2
    have hpos : 0 < Function.minimalPeriod sampleBN3.step sV₀' :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by omega, hbn_per2⟩
    have hne1 : Function.minimalPeriod sampleBN3.step sV₀' ≠ 1 := by
      intro h1
      rw [Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt, hbn_s1] at h1
      have h0 : decide ((0 : Fin 3) = 2) = decide ((0 : Fin 3) = 0) := congrFun h1 0
      revert h0
      decide
    have hle : Function.minimalPeriod sampleBN3.step sV₀' ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hentry0 : attractorEntry sampleBN3.step sV₀' = 0 := by
    classical
    rw [attractorEntry_def]
    exact Nat.le_zero.mp (Nat.find_le ⟨2, by omega, hbn_per2⟩)
  have hbn_period : attractorPeriod sampleBN3.step sV₀' = 2 := by
    rw [attractorPeriod_def, hentry0, Function.iterate_zero_apply, hbn_min2]
  have hbn_cyc : IsCyclicAttractor sampleBN3.step sV₀' := by
    rw [isCyclicAttractor_iff, hbn_period]
    omega
  have hbbn_period : attractorPeriod sampleBBN3.twoStep (sV₀', sE₀) = 2 := by
    simpa [sampleBBN3] using
      (sampleBN3.attractorPeriod_toBipartite_twoStep_eq sV₀' sE₀).trans hbn_period
  have hbh_s1V : (sampleBH3.twoStep (sV₀', sE₀)).1 = fun i ↦ decide (i = 1 ∨ i = 2) := by
    funext v
    fin_cases v <;> rfl
  have hbh_s1E : (sampleBH3.twoStep (sV₀', sE₀)).2 = fun _ ↦ true := by
    funext e
    rcases e with ⟨s, d, hsd⟩
    fin_cases s <;> rfl
  have hbh_fix : Function.IsFixedPt sampleBH3.twoStep (sampleBH3.twoStep (sV₀', sE₀)) := by
    have h2E : (sampleBH3.updateEState (sampleBH3.twoStep (sV₀', sE₀))).2 = fun _ ↦ true := by
      funext e
      change !((sampleBH3.twoStep (sV₀', sE₀)).1 e.src &&
        (sampleBH3.twoStep (sV₀', sE₀)).1 (sampleBH3ExtraIn e)) = true
      rw [hbh_s1V]
      rcases e with ⟨s, d, hsd⟩
      fin_cases s <;> rfl
    have h2V : (sampleBH3.twoStep (sampleBH3.twoStep (sV₀', sE₀))).1 =
        (sampleBH3.twoStep (sV₀', sE₀)).1 := by
      rw [BipartiteBooleanHypernetwork.twoStep_def, BipartiteBooleanHypernetwork.updateVState_def,
        hbh_s1V]
      funext v
      change sampleBN3.updateFun v (fun j ↦
        (sampleBH3.updateEState (sampleBH3.twoStep (sV₀', sE₀))).2
          ⟨(sampleBN3.inOrder v j).1, v, (sampleBN3.inOrder v j).2⟩) = decide (v = 1 ∨ v = 2)
      rw [h2E]
      fin_cases v <;> rfl
    ext1
    · exact h2V
    · rw [BipartiteBooleanHypernetwork.twoStep_def, BipartiteBooleanHypernetwork.updateVState_def]
      exact h2E.trans hbh_s1E.symm
  have hbh_fp : IsFixedPointAttractor sampleBH3.twoStep (sV₀', sE₀) :=
    (isFixedPointAttractor_iff sampleBH3.twoStep (sV₀', sE₀)).mpr ⟨1, hbh_fix⟩
  have hbh_period : attractorPeriod sampleBH3.twoStep (sV₀', sE₀) = 1 :=
    hbh_fp
  refine ⟨hbn_period, hbn_cyc, hbbn_period, hbh_period, ?_⟩
  rw [hbh_period, hbbn_period]
  omega

/-- Directed interaction graph of `sampleBN50`: each vertex `v` receives edges from `v - 1` and
`v - 2` modulo `50`. -/
def sampleBN50Digraph : Digraph (Fin 50) where
  Adj u v := v = u + 1 ∨ v = u + 2

/-- Incoming-neighbor ordering for `sampleBN50`. -/
def sampleBN50InOrder (v : Fin 50) : Fin 2 ≃ sampleBN50Digraph.inNeighborSet v where
  toFun
    | 0 => ⟨v - 1, Or.inl (sub_add_cancel v 1).symm⟩
    | 1 => ⟨v - 2, Or.inr (sub_add_cancel v 2).symm⟩
  invFun w := if w.1 = v - 1 then 0 else 1
  left_inv j := by
    fin_cases j
    · simp
    · have hne : v - 2 ≠ v - 1 := by
        intro h
        have h' : (v - 2) + 2 = (v - 1) + 2 := congrArg (· + 2) h
        rw [sub_add_cancel] at h'
        have h1 : (v - 1) + 2 = v + 1 := by
          calc
            (v - 1) + 2 = (v - 1) + (1 + 1) := rfl
            _ = ((v - 1) + 1) + 1 := (add_assoc _ _ _).symm
            _ = v + 1 := by rw [sub_add_cancel]
        rw [h1] at h'
        have h0 : (0 : Fin 50) = 1 := by simpa using congrArg (· - v) h'
        exact absurd h0 (by decide)
      simp [hne]
  right_inv w := by
    rcases w with ⟨u, hu⟩
    rcases hu with rfl | rfl
    · have hu1 : u = u + 1 - 1 := (add_sub_cancel_right u 1).symm
      simp [← hu1]
    · have hu2 : u = u + 2 - 2 := (add_sub_cancel_right u 2).symm
      have hne : u ≠ u + 2 - 1 := by
        intro h
        have h1 : u + 2 - 1 = u + 1 := by
          have htwo : (2 : Fin 50) = 1 + 1 := rfl
          rw [htwo, ← add_assoc, add_sub_cancel_right]
        rw [h1] at h
        have h0 : (0 : Fin 50) = 1 := by
          have hs := congrArg (· - u) h
          simp [add_sub_cancel_left] at hs
        exact absurd h0 (by decide)
      simp [hne, ← hu2]

/-- Concrete `n = 50, k = 2` Boolean network witnessing the exact parameter regime of the
paper's ensemble experiments (`50` `V`-nodes, `100` `E`-nodes). -/
def sampleBN50 : BooleanNetwork (Fin 50) 2 where
  digraph := sampleBN50Digraph
  inOrder := sampleBN50InOrder
  updateFun _ x := xor (x 0) (x 1)

/-- Extra input vertex `e.src + 3` added to each `E`-node in `sampleBH50`. -/
def sampleBH50ExtraIn (e : sampleBN50.Arc) : Fin 50 :=
  e.src + 3

private lemma sampleBH50ExtraIn_ne_src (e : sampleBN50.Arc) : sampleBH50ExtraIn e ≠ e.src := by
  intro h
  have h0 : (3 : Fin 50) = 0 := by
    have hs := congrArg (· - e.src) h
    simp [sampleBH50ExtraIn, add_sub_cancel_left] at hs
  exact absurd h0 (by decide)

/-- Directed bipartite graph of `sampleBH50`. -/
def sampleBH50Digraph : Digraph (Fin 50 ⊕ sampleBN50.Arc) where
  Adj
    | Sum.inl p, Sum.inr e => p = e.src ∨ p = sampleBH50ExtraIn e
    | Sum.inr e, Sum.inl q => q = e.dst
    | _, _ => False

/-- Incoming-neighbor ordering at `V`-nodes of `sampleBH50`. -/
def sampleBH50VInOrder (v : Fin 50) :
    Fin 2 ≃ sampleBH50Digraph.inNeighborSet (Sum.inl v) where
  toFun j := ⟨Sum.inr ⟨(sampleBN50.inOrder v j).1, v, (sampleBN50.inOrder v j).2⟩, rfl⟩
  invFun w := match w with
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr a, h⟩ => (sampleBN50.inOrder v).symm ⟨a.src, by
        change v = a.dst at h
        rw [h]
        exact a.adj⟩
  left_inv j := (sampleBN50.inOrder v).symm_apply_apply j
  right_inv w := by
    rcases w with ⟨u, hu⟩
    cases u with
    | inl _ => exact False.elim hu
    | inr a =>
      change v = a.dst at hu
      ext
      simp only [Equiv.apply_symm_apply, Sum.inr.injEq]
      cases a
      cases hu
      rfl

/-- Incoming-neighbor ordering at `E`-nodes of `sampleBH50`. -/
def sampleBH50EInOrder (e : sampleBN50.Arc) :
    Fin 2 ≃ sampleBH50Digraph.inNeighborSet (Sum.inr e) where
  toFun
    | 0 => ⟨Sum.inl e.src, Or.inl rfl⟩
    | 1 => ⟨Sum.inl (sampleBH50ExtraIn e), Or.inr rfl⟩
  invFun w := match w with
    | ⟨Sum.inl p, h⟩ => if p = e.src then 0 else 1
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv j := by
    fin_cases j
    · simp
    · simp [sampleBH50ExtraIn_ne_src e]
  right_inv w := by
    rcases w with ⟨u, hu⟩
    cases u with
    | inr _ => exact False.elim hu
    | inl p =>
      change p = e.src ∨ p = sampleBH50ExtraIn e at hu
      rcases hu with rfl | rfl
      · simp
      · simp [sampleBH50ExtraIn_ne_src e]

/-- Concrete `n = 50, k = 2, l = 2` hypernetwork extension `sampleBH50` of
`sampleBN50.toBipartite` (`50` `V`-nodes, `100` `E`-nodes). -/
def sampleBH50 : BipartiteBooleanHypernetwork (Fin 50) sampleBN50.Arc 2 2 where
  l_pos := by omega
  digraph := sampleBH50Digraph
  isBipartite := by
    rw [isBipartiteDigraph_iff]
    exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  vInOrder := sampleBH50VInOrder
  eInOrder := sampleBH50EInOrder
  eOutUnique e := ⟨e.dst, rfl, fun _ h ↦ h⟩
  updateV := sampleBN50.updateFun
  updateE _ x := x 0 && x 1

/-- Joint intended-domain witness in the `n = 50, k = 2, l = 2` regime: `sampleBH50` has `100`
hyperedge nodes (`2 * 50`), is a B-network, extends `sampleBN50.toBipartite`, and
`sampleBN50.toBipartite` preserves trajectories and attractor periods. -/
theorem sampleBH50_regime_witness (sV₀ : Fin 50 → Bool) (sE₀ : sampleBN50.Arc → Bool) :
    Fintype.card sampleBN50.Arc = 100 ∧
      sampleBH50.IsExtensionOf sampleBN50.toBipartite ∧
      sampleBH50.toDirectedHypergraph.IsBNetwork ∧
      (∀ t, (sampleBN50.toBipartite.altTrajectory (sV₀, sE₀) (2 * t)).1 =
        sampleBN50.trajectory sV₀ t) ∧
      attractorPeriod sampleBN50.toBipartite.twoStep (sV₀, sE₀) =
        attractorPeriod sampleBN50.step sV₀ := by
  refine ⟨by rw [sampleBN50.card_arc_eq, Fintype.card_fin], ?_,
    sampleBH50.isBNetwork_toDirectedHypergraph,
    fun t ↦ sampleBN50.toBipartite_altTrajectory_two_mul sV₀ sE₀ t,
    sampleBN50.attractorPeriod_toBipartite_twoStep_eq sV₀ sE₀⟩
  refine ⟨?_, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl, rfl, fun _ ↦ rfl⟩
  intro u w huw
  cases u <;> cases w
  · exact False.elim huw
  · exact Or.inl huw
  · exact huw
  · exact False.elim huw

end Witnesses

end Papers.arxiv_2408_17388
