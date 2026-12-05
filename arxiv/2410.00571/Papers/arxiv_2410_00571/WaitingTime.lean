module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Savita Chaturvedi and Amit N. Kumar,
"Distribution of a Unified (k_1,k_2,...,k_m)-run", arXiv:2410.00571v1 (2024),
https://arxiv.org/abs/2410.00571. Original paper copyright (c) 2024 Savita Chaturvedi and
Amit N. Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_00571.WordGFSeries

/-!
# Waiting-Time Distribution and Survival-Difference Generating Functions for Unified Runs

This module formalizes Section 3 (`\label{11:sec3}`) of `arXiv:2410.00571v1` on the waiting-time
distribution of unified $(k_1, k_2, \ldots, k_m)$-runs in independent multi-state trials.

## Main declarations

* `Papers.«arxiv-2410.00571».generalWaitingTime`, `Papers.«arxiv-2410.00571».unifiedWaitingTime`,
  `Papers.«arxiv-2410.00571».unboundedLastWaitingTime`,
  `Papers.«arxiv-2410.00571».atLeastWaitingTime`, `Papers.«arxiv-2410.00571».interArrivalTime`:
  pathwise waiting times and inter-arrival times in `ℕ∞`.
* `Papers.«arxiv-2410.00571».generalWaitingPMF`,
  `Papers.«arxiv-2410.00571».generalWaitingPGFSeries`,
  `Papers.«arxiv-2410.00571».generalWaitingPGF`,
  `Papers.«arxiv-2410.00571».unboundedLastWaitingMoment`,
  `Papers.«arxiv-2410.00571».atLeastWaitingMoment`: waiting-time PMFs, PGFs, and raw moments.
* `Papers.«arxiv-2410.00571».survivalDiffGFSeries`,
  `Papers.«arxiv-2410.00571».survivalDiffPowGFSeries`, `Papers.«arxiv-2410.00571».survivalDiffGF`,
  `Papers.«arxiv-2410.00571».survivalDiffPowGF`,
  `Papers.«arxiv-2410.00571».exactSurvivalDiffPowGF_eq`,
  `Papers.«arxiv-2410.00571».atMostSurvivalDiffPowGF_eq`: formal and analytic survival-difference
  generating functions $\psi_1(z)$ and $\psi_r(z)$.
* `Papers.«arxiv-2410.00571».exists_unifiedRunRV_gt_succ`,
  `Papers.«arxiv-2410.00571».unifiedWaitingTime_gt_three_ne_unifiedRunRV_lt_one`,
  `Papers.«arxiv-2410.00571».unifiedWaitingPMF_three_ne_survivalDiffGFCoeff`: counterexamples when
  `k (Fin.last (m - 1)) < ∞`.
* `Papers.«arxiv-2410.00571».generalRunWordCount_append_singleton_le_of_none`,
  `Papers.«arxiv-2410.00571».generalWaitingPGF_eq_of_none`,
  `Papers.«arxiv-2410.00571».unboundedLastWaitingPGF_eq`,
  `Papers.«arxiv-2410.00571».atLeastWaitingPGF_eq`,
  `Papers.«arxiv-2410.00571».unifiedWaitingPGF_one_eq`: sharp repaired waiting-time PGF theorems
  when the final block is unbounded and for $T_1$ of unified runs.

## Source correspondence

* Section 3 (`\label{11:sec3}`, Eq. `\label{11:eq31}`, `\label{11:th4}`, Eq. `\label{11:eq42}` of
  `arXiv:2410.00571v1`).
-/

public section

namespace Papers.arxiv_2410_00571

open MeasureTheory ProbabilityTheory

/-! ### Part 1: Pathwise Waiting Times in `ℕ∞`, Inter-Arrival Times, PMFs, PGFs, and Moments -/

section PathwiseWaiting
variable {Ω : Type*}

/-- Pathwise waiting time in `ℕ∞` for the `r`-th occurrence of a general `(ℓ, kOpt)`-run in `ξ`. -/
noncomputable def generalWaitingTime (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : r ≤ generalRunRV m ℓ kOpt ξ n ω), (n : ℕ∞)
theorem generalWaitingTime_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) : generalWaitingTime m ℓ kOpt ξ r ω =
      ⨅ (n : ℕ) (_ : r ≤ generalRunRV m ℓ kOpt ξ n ω), (n : ℕ∞) := by rfl
/-- Pathwise waiting time in `ℕ∞` for the `r`-th occurrence of a unified `(ℓ, k)`-run in `ξ`. -/
noncomputable def unifiedWaitingTime (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) : ℕ∞ := generalWaitingTime m ℓ (fun i ↦ some (k i)) ξ r ω
theorem unifiedWaitingTime_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) :
    unifiedWaitingTime m ℓ k ξ r ω = generalWaitingTime m ℓ (fun i ↦ some (k i)) ξ r ω := by rfl
/-- Pathwise waiting time in `ℕ∞` for the `r`-th occurrence with unbounded final block. -/
noncomputable def unboundedLastWaitingTime (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) : ℕ∞ := generalWaitingTime m ℓ (unboundedLastOpt k) ξ r ω
theorem unboundedLastWaitingTime_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    (r : ℕ) (ω : Ω) : unboundedLastWaitingTime m ℓ k ξ r ω =
      generalWaitingTime m ℓ (unboundedLastOpt k) ξ r ω := by rfl
/-- Pathwise waiting time in `ℕ∞` for the `r`-th occurrence of an at-least `(ℓ_1, ..., ℓ_m)`-run. -/
noncomputable def atLeastWaitingTime (m : ℕ) (ℓ : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) : ℕ∞ := generalWaitingTime m ℓ (fun _ ↦ none) ξ r ω
theorem atLeastWaitingTime_def (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) :
    atLeastWaitingTime m ℓ ξ r ω = generalWaitingTime m ℓ (fun _ ↦ none) ξ r ω := by rfl

@[simp, grind =] theorem generalWaitingTime_zero (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (ω : Ω) :
    generalWaitingTime m ℓ kOpt ξ 0 ω = 0 := by
  rw [generalWaitingTime_def]; exact nonpos_iff_eq_zero.mp (iInf₂_le
    (f := fun (n : ℕ) (_ : 0 ≤ generalRunRV m ℓ kOpt ξ n ω) ↦ (n : ℕ∞)) 0 (Nat.zero_le _))
@[simp, grind =] theorem unifiedWaitingTime_zero (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (ω : Ω) : unifiedWaitingTime m ℓ k ξ 0 ω = 0 :=
  generalWaitingTime_zero m ℓ (fun i ↦ some (k i)) ξ ω
@[simp, grind =] theorem unboundedLastWaitingTime_zero (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (ω : Ω) : unboundedLastWaitingTime m ℓ k ξ 0 ω = 0 :=
  generalWaitingTime_zero m ℓ (unboundedLastOpt k) ξ ω
@[simp, grind =] theorem atLeastWaitingTime_zero (m : ℕ) (ℓ : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (ω : Ω) : atLeastWaitingTime m ℓ ξ 0 ω = 0 :=
  generalWaitingTime_zero m ℓ (fun _ ↦ none) ξ ω
/-- Pathwise monotonicity of `generalWaitingTime` in `r`. -/
theorem generalWaitingTime_mono {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (ω : Ω) :
    generalWaitingTime m ℓ kOpt ξ r₁ ω ≤ generalWaitingTime m ℓ kOpt ξ r₂ ω := by
  rw [generalWaitingTime_def, generalWaitingTime_def]; exact le_iInf₂ fun n hn ↦
    iInf₂_le (f := fun (j : ℕ) (_ : r₁ ≤ generalRunRV m ℓ kOpt ξ j ω) ↦ (j : ℕ∞)) n (hr.trans hn)
/-- Deterministic pathwise lower bound `r * ∑ i, ℓ i ≤ generalWaitingTime m ℓ kOpt ξ r ω`. -/
theorem le_generalWaitingTime {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) :
    ((r * ∑ i : Fin m, ℓ i : ℕ) : ℕ∞) ≤ generalWaitingTime m ℓ kOpt ξ r ω := by
  rw [generalWaitingTime_def]; refine le_iInf₂ fun n hn ↦ Nat.cast_le.mpr ?_
  calc r * ∑ i : Fin m, ℓ i = (∑ i : Fin m, ℓ i) * r := Nat.mul_comm _ _
    _ ≤ (∑ i : Fin m, ℓ i) * generalRunRV m ℓ kOpt ξ n ω := Nat.mul_le_mul_left _ hn
    _ ≤ n := by rw [generalRunRV_def]; exact (mul_generalRunWordCount_le_length ℓ kOpt
        (prefixWord ξ n ω)).trans_eq (length_prefixWord ξ n ω)
/-- `generalWaitingTime` is at most `(n : ℕ∞)` iff at least `r` runs appear by time `n`. -/
theorem generalWaitingTime_le_coe_iff {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r n : ℕ) (ω : Ω) : generalWaitingTime m ℓ kOpt ξ r ω ≤ (n : ℕ∞) ↔
      ∃ j ≤ n, r ≤ generalRunRV m ℓ kOpt ξ j ω := by
  rw [generalWaitingTime_def]; refine ⟨fun h ↦ ?_, fun ⟨j, hjn, hjr⟩ ↦ (iInf₂_le
    (f := fun (t : ℕ) (_ : r ≤ generalRunRV m ℓ kOpt ξ t ω) ↦ (t : ℕ∞)) j hjr).trans
      (Nat.cast_le.mpr hjn)⟩
  by_contra hnot; push Not at hnot
  have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (j : ℕ) (_ : r ≤ generalRunRV m ℓ kOpt ξ j ω), (j : ℕ∞) :=
    le_iInf₂ fun j hjr ↦ Nat.cast_le.mpr (by
      by_contra hle; exact absurd hjr (not_le.mpr (hnot j (by omega))))
  exact absurd (Nat.cast_le.mp (hgt.trans h)) (by omega)
/-- Strict tail event characterization `(n : ℕ∞) < generalWaitingTime ↔ ∀ j ≤ n, X^(j) < r`. -/
theorem lt_generalWaitingTime_iff {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r n : ℕ) (ω : Ω) :
    (n : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω ↔ ∀ j ≤ n, generalRunRV m ℓ kOpt ξ j ω < r := by
  rw [← not_le, generalWaitingTime_le_coe_iff]; push Not; rfl
/-- Exact hitting-time event characterization for `generalWaitingTime = (s : ℕ∞)`. -/
theorem generalWaitingTime_eq_coe_iff {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r s : ℕ) (ω : Ω) : generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞) ↔
      r ≤ generalRunRV m ℓ kOpt ξ s ω ∧ ∀ j < s, generalRunRV m ℓ kOpt ξ j ω < r := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hlt⟩ ↦ le_antisymm ?_ ?_⟩
  · have hprev : ∀ j < s, generalRunRV m ℓ kOpt ξ j ω < r := fun j hj ↦
      (lt_generalWaitingTime_iff ℓ kOpt ξ r j ω).mp (h ▸ Nat.cast_lt.mpr hj) j le_rfl
    obtain ⟨j, hjs, hjr⟩ := (generalWaitingTime_le_coe_iff ℓ kOpt ξ r s ω).mp h.le
    exact eq_or_lt_of_le hjs |>.elim (fun heq ↦ ⟨heq ▸ hjr, hprev⟩)
      (fun hjlt ↦ absurd hjr (not_le.mpr (hprev j hjlt)))
  · rw [generalWaitingTime_def]
    exact iInf₂_le (f := fun (j : ℕ) (_ : r ≤ generalRunRV m ℓ kOpt ξ j ω) ↦ (j : ℕ∞)) s hs
  · rw [generalWaitingTime_def]; exact le_iInf₂ fun j hjr ↦ Nat.cast_le.mpr
      (by by_contra hjs; exact absurd hjr (not_le.mpr (hlt j (Nat.lt_of_not_ge hjs))))
/-- `generalWaitingTime` equals `⊤` iff fewer than `r` occurrences appear at all finite times. -/
theorem generalWaitingTime_eq_top_iff {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) :
    generalWaitingTime m ℓ kOpt ξ r ω = ⊤ ↔ ∀ n : ℕ, generalRunRV m ℓ kOpt ξ n ω < r := by
  rw [generalWaitingTime_def, iInf_eq_top]
  refine ⟨fun h n ↦ ?_, fun h n ↦ iInf_eq_top.mpr fun hn ↦ absurd hn (not_le.mpr (h n))⟩
  by_contra hge; exact ENat.natCast_ne_top n (iInf_eq_top.mp (h n) (Nat.not_lt.mp hge))
/-- `generalWaitingTime` is finite iff at least `r` occurrences appear at some finite time. -/
theorem generalWaitingTime_lt_top_iff {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) :
    generalWaitingTime m ℓ kOpt ξ r ω < ⊤ ↔ ∃ n : ℕ, r ≤ generalRunRV m ℓ kOpt ξ n ω := by
  rw [lt_top_iff_ne_top, Ne, generalWaitingTime_eq_top_iff]; push Not; rfl
/-- Inter-arrival time `W_i` in `ℕ∞` between consecutive occurrences of a general `(ℓ, kOpt)`-run.
-/
noncomputable def interArrivalTime (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) : ℕ → Ω → ℕ∞
  | 0, _ => 0
  | i + 1, ω => generalWaitingTime m ℓ kOpt ξ (i + 1) ω - generalWaitingTime m ℓ kOpt ξ i ω
theorem interArrivalTime_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (i : ℕ) (ω : Ω) : interArrivalTime m ℓ kOpt ξ i ω = match i with
      | 0 => 0
      | j + 1 => generalWaitingTime m ℓ kOpt ξ (j + 1) ω - generalWaitingTime m ℓ kOpt ξ j ω := by
  cases i <;> rfl
@[simp, grind =] theorem interArrivalTime_zero (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (ω : Ω) :
    interArrivalTime m ℓ kOpt ξ 0 ω = 0 := by rfl
@[simp, grind =] theorem interArrivalTime_one (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (ω : Ω) :
    interArrivalTime m ℓ kOpt ξ 1 ω = generalWaitingTime m ℓ kOpt ξ 1 ω := by
  simp [interArrivalTime_def]
theorem interArrivalTime_succ (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (i : ℕ) (ω : Ω) : interArrivalTime m ℓ kOpt ξ (i + 1) ω =
      generalWaitingTime m ℓ kOpt ξ (i + 1) ω - generalWaitingTime m ℓ kOpt ξ i ω := by rfl
private lemma enat_add_sub_of_le {a b : ℕ∞} (hab : a ≤ b) : a + (b - a) = b := by
  cases a with
  | top => have hb : b = ⊤ := top_le_iff.mp hab; subst hb; simp
  | coe m => cases b with | top => simp | coe n =>
      exact_mod_cast Nat.add_sub_of_le (Nat.cast_le.mp hab)
/-- Telescoping decomposition `∑ i ∈ Finset.Icc 1 r, interArrivalTime m ℓ kOpt ξ i ω =
generalWaitingTime m ℓ kOpt ξ r ω`. -/
theorem sum_Icc_interArrivalTime (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.Icc 1 r, interArrivalTime m ℓ kOpt ξ i ω = generalWaitingTime m ℓ kOpt ξ r ω := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm, ih, interArrivalTime_succ]
    exact enat_add_sub_of_le (generalWaitingTime_mono ℓ kOpt ξ (Nat.le_succ r) ω)

end PathwiseWaiting

section WaitingMeasure
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of `{ω | (n : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω}`. -/
theorem measurableSet_lt_generalWaitingTime {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (r n : ℕ) :
    MeasurableSet ({ω : Ω | (n : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω} : Set Ω) := by
  have heq : ({ω : Ω | (n : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω} : Set Ω) =
      ⋂ j ∈ Finset.range (n + 1), (generalRunRV m ℓ kOpt ξ j) ⁻¹' {k : ℕ | k < r} := by
    ext ω; simp [lt_generalWaitingTime_iff]
  rw [heq]; exact Finset.measurableSet_biInter _ fun j _ ↦
    measurable_generalRunRV ℓ kOpt hmeas j MeasurableSet.of_discrete
/-- Measurability of `{ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)}`. -/
theorem measurableSet_generalWaitingTime_eq_coe {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (r s : ℕ) :
    MeasurableSet ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)} : Set Ω) := by
  have heq : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)} : Set Ω) =
      ((generalRunRV m ℓ kOpt ξ s) ⁻¹' {k : ℕ | r ≤ k}) ∩
        ⋂ j ∈ Finset.range s, (generalRunRV m ℓ kOpt ξ j) ⁻¹' {k : ℕ | k < r} := by
    ext ω; simp [generalWaitingTime_eq_coe_iff]
  rw [heq]; exact (measurable_generalRunRV ℓ kOpt hmeas s MeasurableSet.of_discrete).inter
    (Finset.measurableSet_biInter _ fun j _ ↦
      measurable_generalRunRV ℓ kOpt hmeas j MeasurableSet.of_discrete)
/-- Measurability of `{ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤}`. -/
theorem measurableSet_generalWaitingTime_lt_top {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (r : ℕ) :
    MeasurableSet ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤} : Set Ω) := by
  have heq : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤} : Set Ω) =
      ⋃ s : ℕ, {ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases generalWaitingTime m ℓ kOpt ξ r ω with
    | top => simp
    | coe s => exact ⟨fun _ ↦ ⟨s, rfl⟩, fun _ ↦ ENat.natCast_lt_top s⟩
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦ measurableSet_generalWaitingTime_eq_coe ℓ kOpt hmeas r s
/-- Measurability of `{ω | generalWaitingTime m ℓ kOpt ξ r ω = ⊤}`. -/
theorem measurableSet_generalWaitingTime_eq_top {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (r : ℕ) :
    MeasurableSet ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω = ⊤} : Set Ω) := by
  have heq : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω = ⊤} : Set Ω) =
      ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤} : Set Ω)ᶜ := by
    ext ω; simp [not_lt, top_le_iff]
  rw [heq]; exact (measurableSet_generalWaitingTime_lt_top ℓ kOpt hmeas r).compl

variable (μ : Measure Ω)

/-- Real-valued probability mass function `μ.real {ω | generalWaitingTime m ℓ kOpt ξ r ω = s}`. -/
noncomputable def generalWaitingPMF (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r s : ℕ) : ℝ := μ.real {ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)}
theorem generalWaitingPMF_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r s : ℕ) : generalWaitingPMF μ m ℓ kOpt ξ r s =
      μ.real {ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)} := by rfl
/-- Real-valued probability mass function of `unifiedWaitingTime`. -/
noncomputable def unifiedWaitingPMF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) : ℝ :=
  generalWaitingPMF μ m ℓ (fun i ↦ some (k i)) ξ r s
theorem unifiedWaitingPMF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) :
    unifiedWaitingPMF μ m ℓ k ξ r s = generalWaitingPMF μ m ℓ (fun i ↦ some (k i)) ξ r s := by rfl
/-- Real-valued probability mass function of `unboundedLastWaitingTime`. -/
noncomputable def unboundedLastWaitingPMF (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r s : ℕ) : ℝ := generalWaitingPMF μ m ℓ (unboundedLastOpt k) ξ r s
theorem unboundedLastWaitingPMF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) :
    unboundedLastWaitingPMF μ m ℓ k ξ r s =
      generalWaitingPMF μ m ℓ (unboundedLastOpt k) ξ r s := by rfl
/-- Real-valued probability mass function of `atLeastWaitingTime`. -/
noncomputable def atLeastWaitingPMF (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) : ℝ :=
  generalWaitingPMF μ m ℓ (fun _ ↦ none) ξ r s
theorem atLeastWaitingPMF_def (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) :
    atLeastWaitingPMF μ m ℓ ξ r s = generalWaitingPMF μ m ℓ (fun _ ↦ none) ξ r s := by rfl
/-- Nonnegativity of `generalWaitingPMF`. -/
theorem generalWaitingPMF_nonneg (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r s : ℕ) : 0 ≤ generalWaitingPMF μ m ℓ kOpt ξ r s := by
  rw [generalWaitingPMF_def]; exact measureReal_nonneg
/-- Upper bound `generalWaitingPMF ≤ 1` on any probability space. -/
theorem generalWaitingPMF_le_one [IsProbabilityMeasure μ] (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) :
    generalWaitingPMF μ m ℓ kOpt ξ r s ≤ 1 := by
  rw [generalWaitingPMF_def]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

@[simp, grind =] theorem generalWaitingPMF_zero [IsProbabilityMeasure μ] (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (s : ℕ) :
    generalWaitingPMF μ m ℓ kOpt ξ 0 s = if s = 0 then 1 else 0 := by
  rw [generalWaitingPMF_def]; rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hemp : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ 0 ω = (s : ℕ∞)} : Set Ω) = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, generalWaitingTime_zero, Set.mem_empty_iff_false,
        iff_false]; exact fun h ↦ hs (Nat.cast_eq_zero.mp h.symm)
    rw [hemp, measureReal_empty, ite_eq_right hs]
/-- `generalWaitingPMF` vanishes whenever `s < r * ∑ i, ℓ i`. -/
theorem generalWaitingPMF_eq_zero_of_lt {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) {r s : ℕ} (hs : s < r * ∑ i : Fin m, ℓ i) :
    generalWaitingPMF μ m ℓ kOpt ξ r s = 0 := by
  have hemp : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)} : Set Ω) = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro heq
    have hle := le_generalWaitingTime ℓ kOpt ξ r ω; rw [heq, Nat.cast_le] at hle; omega
  rw [generalWaitingPMF_def, hemp, measureReal_empty]
/-- On a finite measure space with measurable trials, `generalWaitingPMF` sums to
`μ.real {ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤}`. -/
theorem hasSum_generalWaitingPMF [IsFiniteMeasure μ] {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (r : ℕ) :
    HasSum (generalWaitingPMF μ m ℓ kOpt ξ r)
      (μ.real {ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤}) := by
  let S : ℕ → Set Ω := fun s ↦ {ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)}
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ (hi : generalWaitingTime m ℓ kOpt ξ r _ = (i : ℕ∞))
      (hj : generalWaitingTime m ℓ kOpt ξ r _ = (j : ℕ∞)) ↦ hij (Nat.cast_inj.mp (hi.symm.trans hj))
  have hunion : (⋃ s : ℕ, S s) = {ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤} := by
    ext ω; simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq]
    cases generalWaitingTime m ℓ kOpt ξ r ω with
    | top => simp
    | coe s => exact ⟨fun _ ↦ ENat.natCast_lt_top s, fun _ ↦ ⟨s, rfl⟩⟩
  have hm : μ (⋃ s : ℕ, S s) = ∑' s : ℕ, μ (S s) :=
    measure_iUnion hdisj fun s ↦ measurableSet_generalWaitingTime_eq_coe ℓ kOpt hmeas r s
  have htsum : (∑' s, (μ (S s)).toReal) = (μ (⋃ s, S s)).toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun s ↦ measure_ne_top μ (S s)), ← hm]
  rw [← hunion, measureReal_def, ← htsum]
  exact (ENNReal.summable_toReal (hm ▸ measure_ne_top μ _)).hasSum
/-- Summability of `generalWaitingPMF` on any finite measure space with measurable trials. -/
theorem summable_generalWaitingPMF [IsFiniteMeasure μ] {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (r : ℕ) :
    Summable (generalWaitingPMF μ m ℓ kOpt ξ r) :=
  (hasSum_generalWaitingPMF μ ℓ kOpt hmeas r).summable

/-- Formal probability generating series `∑_{s ≥ 0} generalWaitingPMF μ m ℓ kOpt ξ r s · X^s`. -/
noncomputable def generalWaitingPGFSeries (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun s ↦ generalWaitingPMF μ m ℓ kOpt ξ r s)
theorem generalWaitingPGFSeries_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) : generalWaitingPGFSeries μ m ℓ kOpt ξ r =
      PowerSeries.mk (fun s ↦ generalWaitingPMF μ m ℓ kOpt ξ r s) := by rfl
@[simp, grind =] theorem coeff_generalWaitingPGFSeries (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) :
    PowerSeries.coeff s (generalWaitingPGFSeries μ m ℓ kOpt ξ r) =
      generalWaitingPMF μ m ℓ kOpt ξ r s := by simp [generalWaitingPGFSeries]
/-- Analytic probability generating function `∑' s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ r s * z ^ s`.
-/
noncomputable def generalWaitingPGF (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) : ℝ := ∑' s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ r s * z ^ s
theorem generalWaitingPGF_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) : generalWaitingPGF μ m ℓ kOpt ξ r z =
      ∑' s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ r s * z ^ s := by rfl
/-- Analytic probability generating function of `unifiedWaitingTime`. -/
noncomputable def unifiedWaitingPGF (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) : ℝ := generalWaitingPGF μ m ℓ (fun i ↦ some (k i)) ξ r z
theorem unifiedWaitingPGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) :
    unifiedWaitingPGF μ m ℓ k ξ r z = generalWaitingPGF μ m ℓ (fun i ↦ some (k i)) ξ r z := by rfl
/-- Analytic probability generating function of `unboundedLastWaitingTime`. -/
noncomputable def unboundedLastWaitingPGF (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) : ℝ := generalWaitingPGF μ m ℓ (unboundedLastOpt k) ξ r z
theorem unboundedLastWaitingPGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) :
    unboundedLastWaitingPGF μ m ℓ k ξ r z =
      generalWaitingPGF μ m ℓ (unboundedLastOpt k) ξ r z := by rfl
/-- Analytic probability generating function of `atLeastWaitingTime`. -/
noncomputable def atLeastWaitingPGF (m : ℕ) (ℓ : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) : ℝ := generalWaitingPGF μ m ℓ (fun _ ↦ none) ξ r z
theorem atLeastWaitingPGF_def (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) :
    atLeastWaitingPGF μ m ℓ ξ r z = generalWaitingPGF μ m ℓ (fun _ ↦ none) ξ r z := by rfl
/-- Raw `n`-th waiting-time moment series `∑' s : ℕ, s ^ n * generalWaitingPMF μ m ℓ kOpt ξ r s`. -/
noncomputable def generalWaitingMoment (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r n : ℕ) : ℝ := ∑' s : ℕ, (s : ℝ) ^ n * generalWaitingPMF μ m ℓ kOpt ξ r s
theorem generalWaitingMoment_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (r n : ℕ) : generalWaitingMoment μ m ℓ kOpt ξ r n =
      ∑' s : ℕ, (s : ℝ) ^ n * generalWaitingPMF μ m ℓ kOpt ξ r s := by rfl
/-- Raw `n`-th moment `∑' s : ℕ, s ^ n * unboundedLastWaitingPMF μ m ℓ k ξ r s`. -/
noncomputable def unboundedLastWaitingMoment (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r n : ℕ) : ℝ :=
  ∑' s : ℕ, (s : ℝ) ^ n * unboundedLastWaitingPMF μ m ℓ k ξ r s
theorem unboundedLastWaitingMoment_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r n : ℕ) :
    unboundedLastWaitingMoment μ m ℓ k ξ r n =
      ∑' s : ℕ, (s : ℝ) ^ n * unboundedLastWaitingPMF μ m ℓ k ξ r s := by rfl
/-- Raw `n`-th moment `∑' s : ℕ, s ^ n * atLeastWaitingPMF μ m ℓ ξ r s`. -/
noncomputable def atLeastWaitingMoment (m : ℕ) (ℓ : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r n : ℕ) : ℝ := ∑' s : ℕ, (s : ℝ) ^ n * atLeastWaitingPMF μ m ℓ ξ r s
theorem atLeastWaitingMoment_def (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r n : ℕ) :
    atLeastWaitingMoment μ m ℓ ξ r n =
      ∑' s : ℕ, (s : ℝ) ^ n * atLeastWaitingPMF μ m ℓ ξ r s := by rfl

@[simp, grind =] theorem generalWaitingMoment_zero_left [IsProbabilityMeasure μ] (m : ℕ)
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    generalWaitingMoment μ m ℓ kOpt ξ 0 n = if n = 0 then 1 else 0 := by
  rw [generalWaitingMoment_def, tsum_eq_single 0]
  · rcases eq_or_ne n 0 with rfl | hn; · simp
    · simp [hn, zero_pow hn]
  · intro s hs; simp [hs]
@[simp, grind =] theorem unboundedLastWaitingMoment_zero_left [IsProbabilityMeasure μ] (m : ℕ)
    (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    unboundedLastWaitingMoment μ m ℓ k ξ 0 n = if n = 0 then 1 else 0 := by
  simpa [unboundedLastWaitingMoment_def, unboundedLastWaitingPMF_def, generalWaitingMoment_def]
    using generalWaitingMoment_zero_left μ m ℓ (unboundedLastOpt k) ξ n
@[simp, grind =] theorem atLeastWaitingMoment_zero_left [IsProbabilityMeasure μ] (m : ℕ)
    (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    atLeastWaitingMoment μ m ℓ ξ 0 n = if n = 0 then 1 else 0 := by
  simpa [atLeastWaitingMoment_def, atLeastWaitingPMF_def, generalWaitingMoment_def]
    using generalWaitingMoment_zero_left μ m ℓ (fun _ ↦ none) ξ n

end WaitingMeasure

/-! ### Part 2: Survival-Difference Generating Functions $\psi_1(z)$ and $\psi_r(z)$ -/

private lemma summable_and_tsum_coeff_mul {F G : PowerSeries ℝ} {z : ℝ}
    (hF : Summable (fun s ↦ PowerSeries.coeff s F * z ^ s))
    (hG : Summable (fun s ↦ PowerSeries.coeff s G * z ^ s)) :
    Summable (fun s ↦ PowerSeries.coeff s (F * G) * z ^ s) ∧
      (∑' s, PowerSeries.coeff s (F * G) * z ^ s) =
        (∑' s, PowerSeries.coeff s F * z ^ s) * (∑' s, PowerSeries.coeff s G * z ^ s) := by
  let f : ℕ → ℝ := fun n ↦ PowerSeries.coeff n F * z ^ n
  let g : ℕ → ℝ := fun n ↦ PowerSeries.coeff n G * z ^ n
  have hf_norm := summable_norm_iff.mpr hF; have hg_norm := summable_norm_iff.mpr hG
  have hterm : ∀ s : ℕ, PowerSeries.coeff s (F * G) * z ^ s =
      ∑ kl ∈ Finset.antidiagonal s, f kl.1 * g kl.2 := fun s ↦ by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    dsimp only [f, g]; rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  simp_rw [hterm]
  exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm).of_norm,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm).symm⟩

private lemma summable_and_tsum_coeff_pow {F : PowerSeries ℝ} {z : ℝ}
    (hF : Summable (fun s ↦ PowerSeries.coeff s F * z ^ s)) (r : ℕ) :
    Summable (fun s ↦ PowerSeries.coeff s (F ^ r) * z ^ s) ∧
      (∑' s, PowerSeries.coeff s (F ^ r) * z ^ s) = (∑' s, PowerSeries.coeff s F * z ^ s) ^ r := by
  induction r with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun s hs ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hs; simp [PowerSeries.coeff_one, hs]
    · rw [pow_zero, pow_zero, tsum_eq_single 0]; · simp
      · intro s hs; simp [PowerSeries.coeff_one, hs]
  | succ r ih =>
    rw [pow_succ, pow_succ]; obtain ⟨hsum, htsum⟩ := summable_and_tsum_coeff_mul ih.1 hF
    exact ⟨hsum, htsum.trans (by rw [ih.2])⟩

private lemma generalRunPGF_zero_eq_pmf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    generalRunPGF μ m ℓ kOpt ξ n 0 = generalRunPMF μ m ℓ kOpt ξ n 0 := by
  rw [generalRunPGF_eq_sum_range, Finset.sum_eq_single 0]; · simp
  · intro r _ hr; simp [zero_pow hr]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hnot

private lemma one_sub_one_sub_X_mul_generalDoubleGFDenPoly_zero_inv {m : ℕ} (p : Fin m → ℝ)
    {ℓ : Fin m → ℕ} (kOpt : Fin m → Option ℕ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    1 - (1 - PowerSeries.X) * ((internalFactorPoly m p).toPowerSeries *
        (generalDoubleGFDenPoly m p ℓ kOpt 0).toPowerSeries⁻¹) =
      (generalRunProdPoly m p ℓ kOpt).toPowerSeries *
        (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries⁻¹ := by
  rw [← generalWaitingDenPoly_eq_generalDoubleGFDenPoly_zero]
  have hW := constantCoeff_toPowerSeries_generalWaitingDenPoly_ne_zero p kOpt hm hℓ
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hW, sub_mul, one_mul, mul_assoc, mul_assoc,
    PowerSeries.inv_mul_cancel _ hW, mul_one]
  have hdef : (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries =
      (1 - PowerSeries.X) * (internalFactorPoly m p).toPowerSeries +
        (generalRunProdPoly m p ℓ kOpt).toPowerSeries := by
    rw [generalWaitingDenPoly_def]; push_cast; rfl
  rw [hdef]; ring

section SurvivalDiff
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Formal survival-difference generating series
`ψ_1(X) = 1 - (1 - X) * unifiedRunDoubleGFSeries μ m ℓ k ξ 0` in `PowerSeries ℝ`. -/
noncomputable def survivalDiffGFSeries (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) : PowerSeries ℝ :=
  1 - (1 - PowerSeries.X) * unifiedRunDoubleGFSeries μ m ℓ k ξ 0
theorem survivalDiffGFSeries_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) :
    survivalDiffGFSeries μ m ℓ k ξ =
      1 - (1 - PowerSeries.X) * unifiedRunDoubleGFSeries μ m ℓ k ξ 0 := by rfl
/-- `r`-th formal power `ψ_r(X) = (survivalDiffGFSeries μ m ℓ k ξ) ^ r` in `PowerSeries ℝ`. -/
noncomputable def survivalDiffPowGFSeries (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (r : ℕ) : PowerSeries ℝ := survivalDiffGFSeries μ m ℓ k ξ ^ r
theorem survivalDiffPowGFSeries_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r : ℕ) :
    survivalDiffPowGFSeries μ m ℓ k ξ r = survivalDiffGFSeries μ m ℓ k ξ ^ r := by rfl
/-- Analytic evaluation `ψ_1(z) = ∑' s : ℕ, coeff s (survivalDiffGFSeries μ m ℓ k ξ) * z ^ s`. -/
noncomputable def survivalDiffGF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (z : ℝ) : ℝ :=
  ∑' s : ℕ, PowerSeries.coeff s (survivalDiffGFSeries μ m ℓ k ξ) * z ^ s
theorem survivalDiffGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (z : ℝ) :
    survivalDiffGF μ m ℓ k ξ z =
      ∑' s : ℕ, PowerSeries.coeff s (survivalDiffGFSeries μ m ℓ k ξ) * z ^ s := by rfl
/-- Analytic evaluation `ψ_r(z) = ∑' s : ℕ, coeff s (survivalDiffPowGFSeries μ m ℓ k ξ r) * z ^ s`.
-/
noncomputable def survivalDiffPowGF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    (r : ℕ) (z : ℝ) : ℝ :=
  ∑' s : ℕ, PowerSeries.coeff s (survivalDiffPowGFSeries μ m ℓ k ξ r) * z ^ s
theorem survivalDiffPowGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (r : ℕ) (z : ℝ) :
    survivalDiffPowGF μ m ℓ k ξ r z =
      ∑' s : ℕ, PowerSeries.coeff s (survivalDiffPowGFSeries μ m ℓ k ξ r) * z ^ s := by rfl
end SurvivalDiff

section SurvivalDiffIID
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma abs_generalRunPGF_zero_le_one {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) : |generalRunPGF μ m ℓ kOpt ξ n 0| ≤ 1 := by
  rw [generalRunPGF_zero_eq_pmf, generalRunPMF_def, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma coeff_survivalDiffGFSeries {m : ℕ} (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (s : ℕ) :
    PowerSeries.coeff s (survivalDiffGFSeries μ m ℓ k ξ) =
      if s = 0 then 0 else unifiedRunPMF μ m ℓ k ξ (s - 1) 0 - unifiedRunPMF μ m ℓ k ξ s 0 := by
  have h1 : (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 := (pow_one _).symm
  rw [survivalDiffGFSeries_def, sub_mul, one_mul, map_sub, map_sub]
  nth_rw 1 [h1]; rw [PowerSeries.coeff_X_pow_mul']
  rcases s with _ | s'
  · have huniv : ({ω : Ω | generalRunRV m ℓ (fun i ↦ some (k i)) ξ 0 ω = 0} : Set Ω) =
        Set.univ := by ext ω; simp [generalRunRV_def]
    simp [unifiedRunPGF_def, generalRunPGF_zero_eq_pmf, generalRunPMF_def, huniv]
  · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, coeff_unifiedRunDoubleGFSeries,
      unifiedRunPGF_def, generalRunPGF_zero_eq_pmf, unifiedRunPMF_def, PowerSeries.coeff_one,
      Nat.add_one_ne_zero]; ring

private lemma abs_coeff_survivalDiffGFSeries_le_two {m : ℕ} (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (s : ℕ) : |PowerSeries.coeff s (survivalDiffGFSeries μ m ℓ k ξ)| ≤ 2 := by
  rw [coeff_survivalDiffGFSeries]; split_ifs
  · norm_num
  · have h1 := abs_generalRunPGF_zero_le_one μ ℓ (fun i ↦ some (k i)) ξ (s - 1)
    have h2 := abs_generalRunPGF_zero_le_one μ ℓ (fun i ↦ some (k i)) ξ s
    rw [generalRunPGF_zero_eq_pmf, ← unifiedRunPMF_def] at h1 h2
    linarith [abs_sub (unifiedRunPMF μ m ℓ k ξ (s - 1) 0) (unifiedRunPMF μ m ℓ k ξ s 0)]

variable {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
  (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
  (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j)
include hm hmeas hindep hprob

/-- Under IID multi-state trials with `2 ≤ m`, `∀ i, 1 ≤ ℓ i`, and valid optional upper bounds,
`(generalWaitingDenPoly m p ℓ kOpt).eval z` never vanishes on `|z| < 1`. -/
theorem eval_generalWaitingDenPoly_ne_zero {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) {z : ℝ} (hz : |z| < 1) :
    (generalWaitingDenPoly m p ℓ kOpt).eval z ≠ 0 := by
  have hint_pos : 0 < (internalFactorPoly m p).eval z := by
    rw [eval_internalFactorPoly]; refine Finset.prod_pos fun i _ ↦ ?_
    have hp0 := prob_nonneg_of_iid μ hprob i; have hp1 := prob_le_one_of_iid μ hprob i
    have hlt : |p i * z| < 1 := by
      rw [abs_mul, abs_of_nonneg hp0]; nlinarith [abs_nonneg z, (abs_lt.mp hz).1, (abs_lt.mp hz).2]
    linarith [(abs_lt.mp hlt).2]
  have hser : (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries *
        generalRunDoubleGFSeries μ m ℓ kOpt ξ 0 = (internalFactorPoly m p).toPowerSeries := by
    rw [generalWaitingDenPoly_eq_generalDoubleGFDenPoly_zero,
      generalRunDoubleGFSeries_eq_wordDoubleGFSeries μ hmeas hindep hprob, mul_comm]
    exact wordDoubleGFSeries_mul_den_eq hm (sum_prob_eq_one_of_iid μ hmeas hprob) hℓ hℓk 0
  have hsum := summable_coeff_mul_pow_of_le_const (F := generalRunDoubleGFSeries μ m ℓ kOpt ξ 0)
    ⟨1, fun n ↦ by
      rw [coeff_generalRunDoubleGFSeries]; exact abs_generalRunPGF_zero_le_one μ ℓ kOpt ξ n⟩ hz
  have hprod := tsum_coeff_mul_eval_eq_of_poly_mul hser hsum
  intro hzero; rw [hzero, mul_zero] at hprod; linarith
/-- Under IID multi-state trials with `2 ≤ m`, `∀ i, 1 ≤ ℓ i`, and `∀ i, ℓ i ≤ k i`,
`(waitingDenPoly m p ℓ k).eval z` never vanishes on `|z| < 1`. -/
theorem eval_waitingDenPoly_ne_zero {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {z : ℝ} (hz : |z| < 1) :
    (waitingDenPoly m p ℓ k).eval z ≠ 0 := by
  rw [← generalWaitingDenPoly_some]; exact eval_generalWaitingDenPoly_ne_zero μ hm hmeas hindep
    hprob hℓ (fun i k' hk' ↦ by cases hk'; exact hℓk i) hz
/-- Formal rational identity for `survivalDiffGFSeries`. -/
theorem survivalDiffGFSeries_eq {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) :
    survivalDiffGFSeries μ m ℓ k ξ =
      (runProdPoly m p ℓ k).toPowerSeries * (waitingDenPoly m p ℓ k).toPowerSeries⁻¹ := by
  rw [survivalDiffGFSeries_def, unifiedRunDoubleGFSeries_def,
    generalRunDoubleGFSeries_eq_wordDoubleGFSeries μ hmeas hindep hprob,
    wordDoubleGFSeries_unified_eq hm (sum_prob_eq_one_of_iid μ hmeas hprob) hℓ hℓk 0]
  exact one_sub_one_sub_X_mul_doubleGFDenPoly_zero_inv p (by omega) hℓ
/-- Analytic evaluation of `survivalDiffGF` on `|z| < 1`. -/
theorem survivalDiffGF_eq {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i)
    {z : ℝ} (hz : |z| < 1) : survivalDiffGF μ m ℓ k ξ z =
      (runProdPoly m p ℓ k).eval z / (waitingDenPoly m p ℓ k).eval z := by
  have hmul : (waitingDenPoly m p ℓ k).toPowerSeries * survivalDiffGFSeries μ m ℓ k ξ =
      (runProdPoly m p ℓ k).toPowerSeries := by
    rw [survivalDiffGFSeries_eq μ hm hmeas hindep hprob hℓ hℓk, mul_comm, mul_assoc,
      PowerSeries.inv_mul_cancel _
        (constantCoeff_toPowerSeries_waitingDenPoly_ne_zero p (by omega) hℓ), mul_one]
  rw [survivalDiffGF_def]; exact tsum_coeff_eq_div_of_poly_mul hmul
    (summable_coeff_mul_pow_of_le_const ⟨2, abs_coeff_survivalDiffGFSeries_le_two μ ℓ k ξ⟩ hz)
    (eval_waitingDenPoly_ne_zero μ hm hmeas hindep hprob hℓ hℓk hz)
/-- Formal rational identity for `survivalDiffPowGFSeries` for all `r : ℕ`. -/
theorem survivalDiffPowGFSeries_eq {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i, ℓ i ≤ k i) (r : ℕ) : survivalDiffPowGFSeries μ m ℓ k ξ r =
      ((runProdPoly m p ℓ k).toPowerSeries * (waitingDenPoly m p ℓ k).toPowerSeries⁻¹) ^ r := by
  rw [survivalDiffPowGFSeries_def, survivalDiffGFSeries_eq μ hm hmeas hindep hprob hℓ hℓk]
/-- Analytic evaluation of `survivalDiffPowGF` on `|z| < 1`. -/
theorem survivalDiffPowGF_eq {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i)
    (r : ℕ) {z : ℝ} (hz : |z| < 1) : survivalDiffPowGF μ m ℓ k ξ r z =
      ((runProdPoly m p ℓ k).eval z / (waitingDenPoly m p ℓ k).eval z) ^ r := by
  have hsum := summable_coeff_mul_pow_of_le_const
    ⟨2, abs_coeff_survivalDiffGFSeries_le_two μ ℓ k ξ⟩ hz
  rw [survivalDiffPowGF_def, survivalDiffPowGFSeries_def,
    (summable_and_tsum_coeff_pow hsum r).2, ← survivalDiffGF_def,
    survivalDiffGF_eq μ hm hmeas hindep hprob hℓ hℓk hz]
/-- Exact-run specialization (`ℓ = k`) of `survivalDiffPowGF_eq` on `|z| < 1`. -/
theorem exactSurvivalDiffPowGF_eq {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) (r : ℕ)
    {z : ℝ} (hz : |z| < 1) : survivalDiffPowGF μ m k k ξ r z =
      ((∏ i : Fin m, (p i * z) ^ k i * (1 - p i * z)) /
        ((1 - z) * (internalFactorPoly m p).eval z +
          ∏ i : Fin m, (p i * z) ^ k i * (1 - p i * z))) ^ r := by
  have hprod : ∏ i : Fin m, ((p i * z) ^ k i - (p i * z) ^ (k i + 1)) =
      ∏ i : Fin m, (p i * z) ^ k i * (1 - p i * z) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ]; ring
  rw [survivalDiffPowGF_eq μ hm hmeas hindep hprob hk (fun _ ↦ le_rfl) r hz]; congr 1
  rw [waitingDenPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, eval_runProdPoly, hprod]
/-- At-most-run specialization (`ℓ ≡ 1`) of `survivalDiffPowGF_eq` on `|z| < 1`. -/
theorem atMostSurvivalDiffPowGF_eq {k : Fin m → ℕ} (hk : ∀ i, 1 ≤ k i) (r : ℕ)
    {z : ℝ} (hz : |z| < 1) : survivalDiffPowGF μ m (fun _ ↦ 1) k ξ r z =
      ((∏ i : Fin m, (p i * z) * (1 - (p i * z) ^ k i)) /
        ((1 - z) * (internalFactorPoly m p).eval z +
          ∏ i : Fin m, (p i * z) * (1 - (p i * z) ^ k i))) ^ r := by
  have hprod : ∏ i : Fin m, ((p i * z) ^ 1 - (p i * z) ^ (k i + 1)) =
      ∏ i : Fin m, (p i * z) * (1 - (p i * z) ^ k i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [pow_one, pow_succ']; ring
  rw [survivalDiffPowGF_eq μ hm hmeas hindep hprob (fun _ ↦ le_rfl) hk r hz]; congr 1
  rw [waitingDenPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, eval_runProdPoly, hprod]

end SurvivalDiffIID

/-! ### Part 3: Finite-`k_m` Non-Monotonicity and Waiting-Time Discrepancy Witnesses -/

private lemma prefixWord_take {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) {j n : ℕ}
    (hjn : j ≤ n) (ω : Ω) : (prefixWord ξ n ω).take j = prefixWord ξ j ω := by
  rw [prefixWord_def, prefixWord_def]; exact List.ext_getElem (by simp [hjn]) fun _ _ _ ↦ by simp

private lemma prefixWord_add {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (s d : ℕ) (ω : Ω) :
    prefixWord ξ (s + d) ω = prefixWord ξ s ω ++ prefixWord (fun t ω' ↦ ξ (s + t) ω') d ω := by
  rw [prefixWord_def, prefixWord_def, prefixWord_def, List.ofFn_add]; rfl

private lemma prefixWord_succ {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    prefixWord ξ (n + 1) ω = prefixWord ξ n ω ++ [ξ n ω] := by
  simpa [prefixWord_def] using prefixWord_add ξ n 1 ω

private lemma fairTwoState_nonneg : ∀ i : Fin 2, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num
private lemma fairTwoState_sum : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
  rw [Fin.sum_univ_two]; norm_num

private lemma prod_map_fairTwoState (w : List (Fin 2)) :
    (w.map (![1 / 2, 1 / 2] : Fin 2 → ℝ)).prod = (1 / 2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    have ha : (![1 / 2, 1 / 2] : Fin 2 → ℝ) a = 1 / 2 := by fin_cases a <;> rfl
    rw [List.map_cons, List.prod_cons, ha, ih, List.length_cons, pow_succ']

private lemma measureReal_fairTwoState_pred (n : ℕ) (P : List (Fin 2) → Prop) [DecidablePred P] :
    (multiStateIIDMeasure (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        fairTwoState_nonneg fairTwoState_sum).real
      {ω | P (prefixWord (fun t ω' ↦ ω' t) n ω)} =
      (((Finset.univ : Finset (Fin n → Fin 2)).filter (fun f ↦ P (List.ofFn f))).card : ℝ) *
        (1 / 2 : ℝ) ^ n := by
  rw [measureReal_prefixWord_pred
    (multiStateIIDMeasure (![1 / 2, 1 / 2] : Fin 2 → ℝ) fairTwoState_nonneg fairTwoState_sum)
    measurable_multiStateCoord (iIndepFun_multiStateCoord _ fairTwoState_nonneg fairTwoState_sum)
    (measureReal_multiStateCoord_eq _ fairTwoState_nonneg fairTwoState_sum) n P]
  have hconst : ∀ w ∈ (wordsOfLength 2 n).filter P,
      (w.map (![1 / 2, 1 / 2] : Fin 2 → ℝ)).prod = (1 / 2 : ℝ) ^ n := fun w hw ↦ by
    rw [Finset.mem_filter, mem_wordsOfLength_iff] at hw; rw [prod_map_fairTwoState, hw.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, wordsOfLength_def,
    Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ List.ofFn_inj.mp h)]

private def rawRunBlocks {m : ℕ} (w : List (Fin m)) : List (Fin m × ℕ) :=
  w.foldr (fun a acc ↦ match acc with
    | [] => [(a, 1)]
    | (b, r) :: rest => if a = b then (b, r + 1) :: rest else (a, 1) :: (b, r) :: rest) []

private lemma runBlocks_eq_rawRunBlocks {m : ℕ} (w : List (Fin m)) :
    runBlocks w = rawRunBlocks w := by
  induction w with
  | nil => simp [rawRunBlocks]
  | cons a ws ih =>
    rw [runBlocks_cons, rawRunBlocks, List.foldr_cons, ← rawRunBlocks, ih]
    rcases rawRunBlocks ws with _ | ⟨⟨b, r⟩, rest⟩ <;> rfl

private def rawRunCount11 (w : List (Fin 2)) : ℕ :=
  ((List.range (rawRunBlocks w).length).filter fun b ↦
    decide (b + 2 ≤ (rawRunBlocks w).length) &&
      (decide ((((rawRunBlocks w).drop b).take 2).length = 2) &&
        (List.finRange 2).all fun q ↦
          match (((rawRunBlocks w).drop b).take 2)[q.1]? with
          | some (c, r) => decide (c = q) && (decide (1 ≤ r) && decide (r ≤ 1))
          | none => false)).length

private lemma unifiedRunWordCount_two_one_one_eq (w : List (Fin 2)) :
    unifiedRunWordCount 2 ![1, 1] ![1, 1] w = rawRunCount11 w := by
  rw [unifiedRunWordCount_def, generalRunWordCount_def, runBlocks_eq_rawRunBlocks w, rawRunCount11]
  refine congrArg List.length (List.filter_congr fun b _ ↦ ?_)
  congr 1; rw [isGeneralRunWindow_def]; congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun q ↦ imp_congr_right fun _ ↦ ?_
  have hℓq : (![1, 1] : Fin 2 → ℕ) q = 1 := by fin_cases q <;> rfl
  cases (((rawRunBlocks w).drop b).take 2)[q.1]? <;> simp [hℓq]

private lemma generalRunRV_two_one_one_eq (j : ℕ) (ω : ℕ → Fin 2) :
    generalRunRV 2 ![1, 1] (fun i ↦ some (![1, 1] i)) (fun t ω' ↦ ω' t) j ω =
      rawRunCount11 (prefixWord (fun t ω' ↦ ω' t) j ω) := by
  rw [generalRunRV_def, ← unifiedRunWordCount_def, unifiedRunWordCount_two_one_one_eq]

/-- Explicit sample path `ω₀ = (0, 1, 1, 1, ...)` for `m = 2, ℓ = k = ![1, 1]` along which
`unifiedRunRV` strictly decreases from `1` at `n = 2` (`[0, 1]`) to `0` at `n = 3` (`[0, 1, 1]`). -/
theorem exists_unifiedRunRV_gt_succ :
    let ω₀ : ℕ → Fin 2 := fun t ↦ if t = 0 then 0 else 1
    unifiedRunRV 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 2 ω₀ = 1 ∧
      unifiedRunRV 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 3 ω₀ = 0 := by
  intro ω₀
  have hp2 : prefixWord (fun t (ω : ℕ → Fin 2) ↦ ω t) 2 ω₀ = [0, 1] := by
    simp [prefixWord_def, ω₀, List.ofFn_succ]
  have hp3 : prefixWord (fun t (ω : ℕ → Fin 2) ↦ ω t) 3 ω₀ = [0, 1, 1] := by
    simp [prefixWord_def, ω₀, List.ofFn_succ]
  rw [unifiedRunRV_def, unifiedRunRV_def, hp2, hp3,
    unifiedRunWordCount_two_one_one_eq, unifiedRunWordCount_two_one_one_eq]; decide

/-- Under fair two-state IID trials with `ℓ = k = ![1, 1]`, the tail probability
`P(T_1 > 3) = 5 / 8` differs from `P(X^(3) < 1) = 3 / 4`. -/
theorem unifiedWaitingTime_gt_three_ne_unifiedRunRV_lt_one :
    let μ₂ := multiStateIIDMeasure (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      (by intro i; fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    μ₂.real {ω | ((3 : ℕ) : ℕ∞) < unifiedWaitingTime 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 ω} =
        5 / 8 ∧
      μ₂.real {ω | unifiedRunRV 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 3 ω < 1} = 3 / 4 ∧
      (5 / 8 : ℝ) ≠ 3 / 4 := by
  intro μ₂
  have hset1 : ({ω | ((3 : ℕ) : ℕ∞) < unifiedWaitingTime 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 ω} :
      Set (ℕ → Fin 2)) = {ω | ∀ j ∈ Finset.range 4,
        rawRunCount11 ((prefixWord (fun t ω' ↦ ω' t) 3 ω).take j) < 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, unifiedWaitingTime_def, lt_generalWaitingTime_iff,
      Finset.mem_range, Nat.lt_succ_iff, generalRunRV_two_one_one_eq]
    exact forall₂_congr fun j hj ↦ by rw [prefixWord_take _ hj]
  have hset2 : ({ω | unifiedRunRV 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 3 ω < 1} :
      Set (ℕ → Fin 2)) = {ω | rawRunCount11 (prefixWord (fun t ω' ↦ ω' t) 3 ω) < 1} := by
    ext ω; simp [unifiedRunRV_def, unifiedRunWordCount_two_one_one_eq]
  have hc1 : ((Finset.univ : Finset (Fin 3 → Fin 2)).filter (fun f ↦
      ∀ j ∈ Finset.range 4, rawRunCount11 ((List.ofFn f).take j) < 1)).card = 5 := by decide
  have hc2 : ((Finset.univ : Finset (Fin 3 → Fin 2)).filter (fun f ↦
      rawRunCount11 (List.ofFn f) < 1)).card = 6 := by decide
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hset1, measureReal_fairTwoState_pred 3
      (fun w ↦ ∀ j ∈ Finset.range 4, rawRunCount11 (w.take j) < 1), hc1]; norm_num
  · rw [hset2, measureReal_fairTwoState_pred 3 (fun w ↦ rawRunCount11 w < 1), hc2]; norm_num

/-- Under fair two-state IID trials with `ℓ = k = ![1, 1]`, the true waiting-time mass
`P(T_1 = 3) = 1 / 8` differs from the degree-`3` coefficient `0` of `survivalDiffGFSeries`. -/
theorem unifiedWaitingPMF_three_ne_survivalDiffGFCoeff :
    let μ₂ := multiStateIIDMeasure (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      (by intro i; fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    unifiedWaitingPMF μ₂ 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 3 = 1 / 8 ∧
      PowerSeries.coeff 3 (survivalDiffGFSeries μ₂ 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t)) = 0 ∧
      (1 / 8 : ℝ) ≠ 0 := by
  intro μ₂
  have hset3 : ({ω | generalWaitingTime 2 ![1, 1] (fun i ↦ some (![1, 1] i))
        (fun t ω ↦ ω t) 1 ω = ((3 : ℕ) : ℕ∞)} : Set (ℕ → Fin 2)) =
      {ω | 1 ≤ rawRunCount11 (prefixWord (fun t ω' ↦ ω' t) 3 ω) ∧
        ∀ j ∈ Finset.range 3, rawRunCount11 ((prefixWord (fun t ω' ↦ ω' t) 3 ω).take j) < 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, generalWaitingTime_eq_coe_iff, Finset.mem_range,
      generalRunRV_two_one_one_eq]
    exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by rw [prefixWord_take _ hj.le]
  have hc_pmf : ((Finset.univ : Finset (Fin 3 → Fin 2)).filter (fun f ↦
      1 ≤ rawRunCount11 (List.ofFn f) ∧
        ∀ j ∈ Finset.range 3, rawRunCount11 ((List.ofFn f).take j) < 1)).card = 1 := by decide
  have hc_p2 : ((Finset.univ : Finset (Fin 2 → Fin 2)).filter (fun f ↦
      rawRunCount11 (List.ofFn f) = 0)).card = 3 := by decide
  have hc_p3 : ((Finset.univ : Finset (Fin 3 → Fin 2)).filter (fun f ↦
      rawRunCount11 (List.ofFn f) = 0)).card = 6 := by decide
  have hp : ∀ n, unifiedRunPMF μ₂ 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) n 0 =
      (((Finset.univ : Finset (Fin n → Fin 2)).filter (fun f ↦
        rawRunCount11 (List.ofFn f) = 0)).card : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [unifiedRunPMF_def, generalRunPMF_def]
    have hs : ({ω : ℕ → Fin 2 | generalRunRV 2 ![1, 1] (fun i ↦ some (![1, 1] i))
          (fun t ω ↦ ω t) n ω = 0} : Set (ℕ → Fin 2)) =
        {ω | rawRunCount11 (prefixWord (fun t ω' ↦ ω' t) n ω) = 0} := by
      ext ω; simp [generalRunRV_two_one_one_eq]
    rw [hs]; exact measureReal_fairTwoState_pred n (fun w ↦ rawRunCount11 w = 0)
  refine ⟨?_, ?_, by norm_num⟩
  · rw [unifiedWaitingPMF_def, generalWaitingPMF_def, hset3,
      measureReal_fairTwoState_pred 3
        (fun w ↦ 1 ≤ rawRunCount11 w ∧ ∀ j ∈ Finset.range 3, rawRunCount11 (w.take j) < 1),
      hc_pmf]; norm_num
  · rw [coeff_survivalDiffGFSeries, ite_eq_right (by decide : (3 : ℕ) ≠ 0),
      show 3 - 1 = 2 from rfl, hp 2, hp 3, hc_p2, hc_p3]; norm_num

/-! ### Part 4: Sharp Repaired Waiting-Time Theorems (Unbounded Final Block & $T_1$ of Unified Runs)
-/

section UnboundedLastTheory

private lemma length_filter_range_eq_card' (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ((Finset.range n).filter (fun b ↦ f b = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]; cases hf : f n <;> simp [hf, add_comm]

private def blockWinSet (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (bs : List (Fin m × ℕ)) : Finset ℕ :=
  (Finset.range bs.length).filter fun b ↦
    b + m ≤ bs.length ∧ isGeneralRunWindow m ℓ kOpt ((bs.drop b).take m) = true

private lemma generalRunWordCount_eq_card_blockWinSet {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (w : List (Fin m)) :
    generalRunWordCount m ℓ kOpt w = (blockWinSet m ℓ kOpt (runBlocks w)).card := by
  rw [generalRunWordCount_def, length_filter_range_eq_card']; rfl

private lemma take_drop_append_of_le {α : Type*} {bs₁ bs₂ : List α} {m b : ℕ}
    (hb : b + m ≤ bs₁.length) : (((bs₁ ++ bs₂).drop b).take m) = (bs₁.drop b).take m := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private lemma card_blockWinSet_append_singleton {m : ℕ} (hm : 1 ≤ m) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (bs : List (Fin m × ℕ)) (a : Fin m) (s : ℕ) :
    (blockWinSet m ℓ kOpt (bs ++ [(a, s)])).card = (blockWinSet m ℓ kOpt bs).card +
      if m ≤ bs.length + 1 ∧ isGeneralRunWindow m ℓ kOpt
        (((bs ++ [(a, s)]).drop (bs.length + 1 - m)).take m) = true then 1 else 0 := by
  have hsub : ∀ b, b < bs.length + 1 - m → (b ∈ blockWinSet m ℓ kOpt (bs ++ [(a, s)]) ↔
      b ∈ blockWinSet m ℓ kOpt bs) := fun b hb ↦ by
    simp only [blockWinSet, Finset.mem_filter, Finset.mem_range, List.length_append,
      List.length_singleton]
    have hle : b + m ≤ bs.length := by omega
    rw [take_drop_append_of_le hle]; exact ⟨fun ⟨_, _, hw⟩ ↦ ⟨by omega, hle, hw⟩,
      fun ⟨_, _, hw⟩ ↦ ⟨by omega, by omega, hw⟩⟩
  by_cases hcond : m ≤ bs.length + 1 ∧ isGeneralRunWindow m ℓ kOpt
      (((bs ++ [(a, s)]).drop (bs.length + 1 - m)).take m) = true
  · simp only [hcond, and_self, ↓reduceIte]
    have hnot : bs.length + 1 - m ∉ blockWinSet m ℓ kOpt bs := by
      simp only [blockWinSet, Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.card_insert_of_notMem hnot]; congr 1; ext b
    rw [Finset.mem_insert]
    rcases lt_trichotomy b (bs.length + 1 - m) with hlt | rfl | hgt
    · rw [hsub b hlt]; exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ by omega) id⟩
    · simp only [true_or, iff_true, blockWinSet, Finset.mem_filter, Finset.mem_range,
        List.length_append, List.length_singleton]; exact ⟨by omega, by omega, hcond.2⟩
    · simp only [blockWinSet, Finset.mem_filter, Finset.mem_range, List.length_append,
        List.length_singleton]
      exact ⟨fun ⟨_, _, _⟩ ↦ Or.inl (by omega), fun hh ↦ hh.elim (fun heq ↦ by omega)
        (fun ⟨_, _, _⟩ ↦ by omega)⟩
  · rw [ite_eq_right hcond, add_zero]; congr 1; ext b
    by_cases hlt : b < bs.length + 1 - m
    · exact hsub b hlt
    · simp only [blockWinSet, Finset.mem_filter, Finset.mem_range, List.length_append,
        List.length_singleton]
      exact ⟨fun ⟨_, hb2, hw⟩ ↦ by
        have : b = bs.length + 1 - m := by omega
        subst this; exact absurd ⟨by omega, hw⟩ hcond, fun ⟨_, _, _⟩ ↦ by omega⟩

private lemma isGeneralRunWindow_append_singleton_iff {m : ℕ} (hm : 2 ≤ m)
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (bs : List (Fin m × ℕ))
    (a : Fin m) (s : ℕ) {b : ℕ} (hbm : b + m = bs.length + 1) :
    isGeneralRunWindow m ℓ kOpt (((bs ++ [(a, s)]).drop b).take m) = true ↔
      (∀ i : Fin m, i.1 + 1 < m → ∃ ri, bs[b + i.1]? = some (i, ri) ∧
        inRunBounds (ℓ i) (kOpt i) ri = true) ∧
        a = ⟨m - 1, by omega⟩ ∧
        inRunBounds (ℓ ⟨m - 1, by omega⟩) (kOpt ⟨m - 1, by omega⟩) s = true := by
  let a0 : Fin m := ⟨m - 1, by omega⟩
  rw [isGeneralRunWindow_eq_true_iff]
  have hlen : (((bs ++ [(a, s)]).drop b).take m).length = m := by simp; omega
  refine ⟨fun ⟨_, hall⟩ ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hinit, ha, hs⟩ ↦ ⟨hlen, fun q ↦ ?_⟩⟩
  · rcases hall i with ⟨ri, hri, hbi⟩
    rw [List.getElem?_take_of_lt i.isLt, List.getElem?_drop,
      List.getElem?_append_left (by omega)] at hri; exact ⟨ri, hri, hbi⟩
  · rcases hall a0 with ⟨rl, hrl, hbl⟩
    rw [List.getElem?_take_of_lt a0.isLt, List.getElem?_drop,
      show b + a0.1 = bs.length by simp [a0]; omega, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hrl
    exact ⟨hrl.1, hrl.2 ▸ hbl⟩
  · by_cases hq : q.1 + 1 < m
    · rcases hinit q hq with ⟨rq, hrq, hbq⟩; refine ⟨rq, ?_, hbq⟩
      rw [List.getElem?_take_of_lt q.isLt, List.getElem?_drop,
        List.getElem?_append_left (by omega)]; exact hrq
    · have hq_eq : q = a0 := Fin.ext (by simp [a0]; omega); rw [hq_eq]; refine ⟨s, ?_, hs⟩
      rw [List.getElem?_take_of_lt a0.isLt, List.getElem?_drop,
        show b + a0.1 = bs.length by simp [a0]; omega,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, ha]

private lemma runBlocks_append_merge {m : ℕ} {u v : List (Fin m)}
    {bs₁ bs₂ : List (Fin m × ℕ)} {a : Fin m} {r s : ℕ}
    (hu : runBlocks u = bs₁ ++ [(a, r)]) (hv : runBlocks v = (a, s) :: bs₂) :
    runBlocks (u ++ v) = (bs₁ ++ [(a, r + s)]) ++ bs₂ := by
  have hr : 1 ≤ r := pos_snd_of_mem_runBlocks (p := (a, r))
    (by rw [hu]; exact List.mem_append_right _ (List.mem_singleton_self _))
  symm; refine eq_runBlocks_of_isChain_pos ?_ ?_ ?_
  · intro p hp; rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact pos_snd_of_mem_runBlocks (by rw [hu]; exact List.mem_append_left _ hp)
      · rw [List.mem_singleton] at hp; subst hp; omega
    · exact pos_snd_of_mem_runBlocks (by rw [hv]; exact List.mem_cons_of_mem _ hp)
  · have hc_u := isChain_ne_fst_runBlocks u
    rw [hu, ← List.isChain_map Prod.fst, List.map_append, List.map_singleton] at hc_u
    have hc_v := isChain_ne_fst_runBlocks v
    rw [hv, ← List.isChain_map Prod.fst, List.map_cons, List.isChain_cons] at hc_v
    rw [← List.isChain_map Prod.fst, List.map_append, List.map_append, List.map_singleton]
    exact List.IsChain.append hc_u hc_v.2 fun x hx y hy ↦ by
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      subst hx; exact hc_v.1 y hy
  · have hfu := flatMap_runBlocks u; have hfv := flatMap_runBlocks v
    rw [hu, List.flatMap_append, List.flatMap_singleton] at hfu; rw [hv, List.flatMap_cons] at hfv
    simp only [List.flatMap_append, List.flatMap_singleton, List.replicate_add,
      List.append_assoc] at hfu hfv ⊢
    rw [hfv, ← List.append_assoc, hfu]

private lemma runBlocks_append_singleton_cases {m : ℕ} (u : List (Fin m)) (a : Fin m) :
    (u.getLast? ≠ some a ∧ runBlocks (u ++ [a]) = runBlocks u ++ [(a, 1)]) ∨
      ∃ (bs_init : List (Fin m × ℕ)) (r : ℕ),
        1 ≤ r ∧ runBlocks u = bs_init ++ [(a, r)] ∧
          runBlocks (u ++ [a]) = bs_init ++ [(a, r + 1)] := by
  by_cases hget : u.getLast? = some a
  · right
    have hne : runBlocks u ≠ [] := fun hnil ↦ by
      rw [runBlocks_eq_nil_iff] at hnil; simp [hnil] at hget
    set bs_init := (runBlocks u).dropLast; set p_last := (runBlocks u).getLast hne
    have hbs_u : runBlocks u = bs_init ++ [p_last] := (List.dropLast_append_getLast hne).symm
    have hg := getLast?_map_fst_runBlocks u
    rw [List.getLast?_eq_some_getLast hne, Option.map_some, hget, Option.some.injEq] at hg
    have hp_eq : p_last = (a, p_last.2) := Prod.ext hg rfl
    have hbu : runBlocks u = bs_init ++ [(a, p_last.2)] := by rw [hbs_u, hp_eq]
    exact ⟨bs_init, p_last.2, pos_snd_of_mem_runBlocks (List.getLast_mem hne), hbu,
      by simpa using runBlocks_append_merge hbu (runBlocks_singleton a)⟩
  · exact Or.inl ⟨hget, runBlocks_append_replicate le_rfl (fun _ hx hxa ↦ hget (hxa ▸ hx))⟩

private lemma step_generalRunWordCount_of_none {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (u : List (Fin m)) (a : Fin m) :
    generalRunWordCount m ℓ kOpt u ≤ generalRunWordCount m ℓ kOpt (u ++ [a]) ∧
      generalRunWordCount m ℓ kOpt (u ++ [a]) ≤ generalRunWordCount m ℓ kOpt u + 1 ∧
      ((∀ i, 1 ≤ ℓ i) →
        generalRunWordCount m ℓ kOpt u < generalRunWordCount m ℓ kOpt (u ++ [a]) →
          ∃ bs_init : List (Fin m × ℕ),
            runBlocks (u ++ [a]) =
              bs_init ++ [((⟨m - 1, by omega⟩ : Fin m), ℓ ⟨m - 1, by omega⟩)] ∧
              m ≤ bs_init.length + 1 ∧
              isGeneralRunWindow m ℓ kOpt
                (((bs_init ++ [((⟨m - 1, by omega⟩ : Fin m), ℓ ⟨m - 1, by omega⟩)]).drop
                  (bs_init.length + 1 - m)).take m) = true) := by
  let a0 : Fin m := ⟨m - 1, by omega⟩; have hm1 : 1 ≤ m := by omega
  have ha0_none : kOpt a0 = none := hlast
  rw [generalRunWordCount_eq_card_blockWinSet, generalRunWordCount_eq_card_blockWinSet]
  rcases runBlocks_append_singleton_cases u a with ⟨_, hrb⟩ | ⟨bs_init, r, _, hbu, hbua⟩
  · rw [hrb, card_blockWinSet_append_singleton hm1]
    by_cases hcond : m ≤ (runBlocks u).length + 1 ∧ isGeneralRunWindow m ℓ kOpt
        (((runBlocks u ++ [(a, 1)]).drop ((runBlocks u).length + 1 - m)).take m) = true
    · simp only [hcond, and_self, ↓reduceIte]; refine ⟨by omega, by omega, fun hℓ _ ↦ ?_⟩
      obtain ⟨_, ha_eq, hb1⟩ := (isGeneralRunWindow_append_singleton_iff hm ℓ kOpt
        (runBlocks u) a 1 (by omega)).mp hcond.2
      change a = a0 at ha_eq; subst ha_eq
      change inRunBounds (ℓ a0) (kOpt a0) 1 = true at hb1
      rw [ha0_none, inRunBounds_none, decide_eq_true_eq] at hb1
      have hℓ1 : ℓ a0 = 1 := le_antisymm hb1 (hℓ a0)
      exact ⟨runBlocks u, congrArg (runBlocks u ++ ·) (by simp [a0, hℓ1]), hcond.1,
        by change isGeneralRunWindow m ℓ kOpt (((runBlocks u ++ [(a0, ℓ a0)]).drop _).take m) = true
           rw [hℓ1]; exact hcond.2⟩
    · rw [ite_eq_right hcond]; exact ⟨by omega, by omega, fun _ hlt ↦ by omega⟩
  · rw [hbu, hbua, card_blockWinSet_append_singleton hm1, card_blockWinSet_append_singleton hm1]
    by_cases hc0 : m ≤ bs_init.length + 1 ∧ isGeneralRunWindow m ℓ kOpt
        (((bs_init ++ [(a, r)]).drop (bs_init.length + 1 - m)).take m) = true
    · have hc1 : m ≤ bs_init.length + 1 ∧ isGeneralRunWindow m ℓ kOpt
          (((bs_init ++ [(a, r + 1)]).drop (bs_init.length + 1 - m)).take m) = true := by
        obtain ⟨hinit, ha_eq, hbr⟩ :=
          (isGeneralRunWindow_append_singleton_iff hm ℓ kOpt bs_init a r (by omega)).mp hc0.2
        refine ⟨hc0.1, (isGeneralRunWindow_append_singleton_iff hm ℓ kOpt bs_init a (r + 1)
          (by omega)).mpr ⟨hinit, ha_eq, ?_⟩⟩
        change inRunBounds (ℓ a0) (kOpt a0) r = true at hbr
        change inRunBounds (ℓ a0) (kOpt a0) (r + 1) = true
        rw [ha0_none, inRunBounds_none, decide_eq_true_eq] at hbr ⊢; omega
      simp only [hc0, hc1, and_self, ↓reduceIte]; exact ⟨by omega, by omega, fun _ hlt ↦ by omega⟩
    · rw [ite_eq_right hc0]
      by_cases hc1 : m ≤ bs_init.length + 1 ∧ isGeneralRunWindow m ℓ kOpt
          (((bs_init ++ [(a, r + 1)]).drop (bs_init.length + 1 - m)).take m) = true
      · simp only [hc1, and_self, ↓reduceIte]; refine ⟨by omega, by omega, fun _ _ ↦ ?_⟩
        obtain ⟨hinit, ha_eq, hbr1⟩ :=
          (isGeneralRunWindow_append_singleton_iff hm ℓ kOpt bs_init a (r + 1) (by omega)).mp hc1.2
        change a = a0 at ha_eq; subst ha_eq
        change inRunBounds (ℓ a0) (kOpt a0) (r + 1) = true at hbr1
        rw [ha0_none, inRunBounds_none, decide_eq_true_eq] at hbr1
        have hnot_r : ¬ ℓ a0 ≤ r := fun hler ↦ hc0 ⟨hc1.1,
          (isGeneralRunWindow_append_singleton_iff hm ℓ kOpt bs_init a0 r (by omega)).mpr
            ⟨hinit, rfl, by change inRunBounds (ℓ a0) (kOpt a0) r = true; simp [ha0_none, hler]⟩⟩
        have hr_eq : r + 1 = ℓ a0 := by omega
        exact ⟨bs_init, congrArg (bs_init ++ ·) (by simp [a0, hr_eq]), hc1.1,
          by change isGeneralRunWindow m ℓ kOpt (((bs_init ++ [(a0, ℓ a0)]).drop _).take m) = true
             rw [← hr_eq]; exact hc1.2⟩
      · rw [ite_eq_right hc1]; exact ⟨by omega, by omega, fun _ hlt ↦ by omega⟩

/-- Word-level monotonicity when the final state has no upper bound (`kOpt ⟨m - 1, _⟩ = none`). -/
theorem generalRunWordCount_append_singleton_le_of_none {m : ℕ} (hm : 2 ≤ m)
    {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ} (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (u : List (Fin m)) (a : Fin m) :
    generalRunWordCount m ℓ kOpt u ≤ generalRunWordCount m ℓ kOpt (u ++ [a]) :=
  (step_generalRunWordCount_of_none hm hlast u a).1
/-- Pathwise monotonicity of `generalRunRV` in `n` whenever `kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalRunRV_mono_of_none {Ω : Type*} {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} (hlast : kOpt ⟨m - 1, by omega⟩ = none) (ξ : ℕ → Ω → Fin m)
    {j n : ℕ} (hjn : j ≤ n) (ω : Ω) :
    generalRunRV m ℓ kOpt ξ j ω ≤ generalRunRV m ℓ kOpt ξ n ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (Nat.le_add_right j d)).trans ?_
    rw [← add_assoc, generalRunRV_def, generalRunRV_def, prefixWord_succ]
    exact generalRunWordCount_append_singleton_le_of_none hm hlast _ _
/-- Pathwise monotonicity of `unboundedLastRunRV` in `n`. -/
theorem unboundedLastRunRV_mono {Ω : Type*} {m : ℕ} (hm : 2 ≤ m) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) {j n : ℕ} (hjn : j ≤ n) (ω : Ω) :
    unboundedLastRunRV m ℓ k ξ j ω ≤ unboundedLastRunRV m ℓ k ξ n ω := by
  rw [unboundedLastRunRV_def, unboundedLastRunWordCount_def, ← generalRunRV_def,
    unboundedLastRunRV_def, unboundedLastRunWordCount_def, ← generalRunRV_def]
  exact generalRunRV_mono_of_none hm
    (unboundedLastOpt_of_not_lt k (by omega : ¬ (m - 1) + 1 < m)) ξ hjn ω
/-- Pathwise monotonicity of `atLeastRunRV` in `n`. -/
theorem atLeastRunRV_mono {Ω : Type*} {m : ℕ} (hm : 2 ≤ m) (ℓ : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) {j n : ℕ} (hjn : j ≤ n) (ω : Ω) :
    atLeastRunRV m ℓ ξ j ω ≤ atLeastRunRV m ℓ ξ n ω := by
  rw [atLeastRunRV_def, atLeastRunWordCount_def, ← generalRunRV_def,
    atLeastRunRV_def, atLeastRunWordCount_def, ← generalRunRV_def]
  exact generalRunRV_mono_of_none hm rfl ξ hjn ω
/-- Exact tail-event equivalence `(n : ℕ∞) < generalWaitingTime ↔ generalRunRV < r` when
`kOpt ⟨m - 1, _⟩ = none`. -/
theorem lt_generalWaitingTime_iff_of_none {Ω : Type*} {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (ξ : ℕ → Ω → Fin m) (r n : ℕ) (ω : Ω) :
    (n : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω ↔ generalRunRV m ℓ kOpt ξ n ω < r := by
  rw [lt_generalWaitingTime_iff]
  exact ⟨fun h ↦ h n le_rfl,
    fun hn j hjn ↦ lt_of_le_of_lt (generalRunRV_mono_of_none hm hlast ξ hjn ω) hn⟩
/-- Exact tail-event probability identity `μ.real {T_r > n} = μ.real {X^(n) < r}` when
`kOpt ⟨m - 1, _⟩ = none`. -/
theorem measureReal_lt_generalWaitingTime_of_none {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hlast : kOpt ⟨m - 1, by omega⟩ = none) (ξ : ℕ → Ω → Fin m) (r n : ℕ) :
    μ.real {ω | (n : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω} =
      μ.real {ω | generalRunRV m ℓ kOpt ξ n ω < r} := by
  congr 1; ext ω; exact lt_generalWaitingTime_iff_of_none hm hlast ξ r n ω
/-- Exact CDF-difference identity for `generalWaitingPMF` when `kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingPMF_eq_sub_of_none {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hlast : kOpt ⟨m - 1, by omega⟩ = none) {ξ : ℕ → Ω → Fin m}
    (hmeas : ∀ t, Measurable (ξ t)) (r : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    generalWaitingPMF μ m ℓ kOpt ξ r s =
      μ.real {ω | generalRunRV m ℓ kOpt ξ (s - 1) ω < r} -
        μ.real {ω | generalRunRV m ℓ kOpt ξ s ω < r} := by
  have hle : ({ω : Ω | (s : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω} : Set Ω) ⊆
      {ω | ((s - 1 : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω} :=
    fun ω (hω : (s : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω) ↦
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le s 1)) hω
  have hdiff : ({ω : Ω | ((s - 1 : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω} : Set Ω) \
      {ω | (s : ℕ∞) < generalWaitingTime m ℓ kOpt ξ r ω} =
      {ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)} := by
    ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    cases generalWaitingTime m ℓ kOpt ξ r ω with
    | top => simp
    | coe t => simp only [Nat.cast_lt, Nat.cast_le, Nat.cast_inj]; omega
  rw [generalWaitingPMF_def, ← hdiff,
    measureReal_sdiff hle (measurableSet_lt_generalWaitingTime ℓ kOpt hmeas r s),
    measureReal_lt_generalWaitingTime_of_none μ hm hlast ξ r (s - 1),
    measureReal_lt_generalWaitingTime_of_none μ hm hlast ξ r s]
/-- Formal PGF series identity for `T_1` when `kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingPGFSeries_one_eq_of_none {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hlast : kOpt ⟨m - 1, by omega⟩ = none) {ξ : ℕ → Ω → Fin m}
    (hmeas : ∀ t, Measurable (ξ t)) (hℓ : ∀ i, 1 ≤ ℓ i) :
    generalWaitingPGFSeries μ m ℓ kOpt ξ 1 =
      1 - (1 - PowerSeries.X) * generalRunDoubleGFSeries μ m ℓ kOpt ξ 0 := by
  ext s; have h1 : (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 := (pow_one _).symm
  rw [coeff_generalWaitingPGFSeries, sub_mul, one_mul, map_sub, map_sub]
  nth_rw 1 [h1]; rw [PowerSeries.coeff_X_pow_mul']
  rcases eq_or_ne s 0 with rfl | hs0
  · have hsum_pos : 0 < 1 * ∑ i : Fin m, ℓ i := by
      have hle := Finset.single_le_sum (f := ℓ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
      have h0 := hℓ ⟨0, by omega⟩; omega
    have hpmf0 := generalWaitingPMF_eq_zero_of_lt μ ℓ kOpt ξ hsum_pos
    have huniv : ({ω : Ω | generalRunRV m ℓ kOpt ξ 0 ω = 0} : Set Ω) = Set.univ := by
      ext ω; simp [generalRunRV_def]
    simp [hpmf0, generalRunPGF_zero_eq_pmf, generalRunPMF_def, huniv]
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    simp only [PowerSeries.coeff_one, hs0, ↓reduceIte, hs1, coeff_generalRunDoubleGFSeries,
      generalRunPGF_zero_eq_pmf, generalRunPMF_def]
    rw [generalWaitingPMF_eq_sub_of_none μ hm hlast hmeas 1 hs1]
    have heq_lt : ∀ t, ({ω : Ω | generalRunRV m ℓ kOpt ξ t ω < 1} : Set Ω) =
        {ω | generalRunRV m ℓ kOpt ξ t ω = 0} := fun t ↦ by ext ω; simp
    rw [heq_lt (s - 1), heq_lt s]; ring

/-- Pathwise equality `unifiedWaitingTime m ℓ k ξ 1 ω = unboundedLastWaitingTime m ℓ k ξ 1 ω`
for the first occurrence time `T_1`, valid for every `ω` under `2 ≤ m`, `∀ i, 1 ≤ ℓ i`, and
`∀ i, ℓ i ≤ k i`. -/
theorem unifiedWaitingTime_one_eq_unboundedLastWaitingTime_one {Ω : Type*} {m : ℕ} (hm : 2 ≤ m)
    {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i)
    (ξ : ℕ → Ω → Fin m) (ω : Ω) :
    unifiedWaitingTime m ℓ k ξ 1 ω = unboundedLastWaitingTime m ℓ k ξ 1 ω := by
  let a0 : Fin m := ⟨m - 1, by omega⟩
  have hle_count : ∀ n, generalRunRV m ℓ (fun i ↦ some (k i)) ξ n ω ≤
      generalRunRV m ℓ (unboundedLastOpt k) ξ n ω := fun n ↦ by
    rw [generalRunRV_def, generalRunRV_def, generalRunWordCount_eq_card_blockWinSet,
      generalRunWordCount_eq_card_blockWinSet]
    refine Finset.card_le_card fun b hb ↦ ?_
    simp only [blockWinSet, Finset.mem_filter, Finset.mem_range,
      isGeneralRunWindow_eq_true_iff] at hb ⊢
    refine ⟨hb.1, hb.2.1, hb.2.2.1, fun q ↦ ?_⟩
    rcases hb.2.2.2 q with ⟨r, hr, hbq⟩; refine ⟨r, hr, ?_⟩
    by_cases hq : q.1 + 1 < m
    · rwa [unboundedLastOpt_of_lt k hq]
    · rw [unboundedLastOpt_of_not_lt k hq, inRunBounds_none, decide_eq_true_eq]
      rw [inRunBounds_some, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbq
      exact hbq.1
  have hge_one : unboundedLastWaitingTime m ℓ k ξ 1 ω ≤ unifiedWaitingTime m ℓ k ξ 1 ω := by
    rw [unifiedWaitingTime_def, unboundedLastWaitingTime_def, generalWaitingTime_def,
      generalWaitingTime_def]
    exact le_iInf₂ fun n hn ↦ iInf₂_le
      (f := fun (j : ℕ) (_ : 1 ≤ generalRunRV m ℓ (unboundedLastOpt k) ξ j ω) ↦ (j : ℕ∞))
      n (hn.trans (hle_count n))
  refine le_antisymm ?_ hge_one
  cases hT : unboundedLastWaitingTime m ℓ k ξ 1 ω with
  | top => exact le_top
  | coe s =>
    have hs_pos : 1 ≤ s := by
      have hlb := le_generalWaitingTime ℓ (unboundedLastOpt k) ξ 1 ω
      rw [← unboundedLastWaitingTime_def, hT, Nat.cast_le, one_mul] at hlb
      exact ((hℓ a0).trans (Finset.single_le_sum (f := ℓ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ a0))).trans hlb
    have hs_ne0 : s ≠ 0 := Nat.pos_iff_ne_zero.mp hs_pos
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_ne0
    rw [unboundedLastWaitingTime_def, generalWaitingTime_eq_coe_iff] at hT
    have hs'_lt := Nat.lt_one_iff.mp (hT.2 s' (Nat.lt_succ_self s'))
    have hlt_wc : generalRunWordCount m ℓ (unboundedLastOpt k) (prefixWord ξ s' ω) <
        generalRunWordCount m ℓ (unboundedLastOpt k) (prefixWord ξ s' ω ++ [ξ s' ω]) := by
      have hrv_succ : 1 ≤ generalRunWordCount m ℓ (unboundedLastOpt k)
          (prefixWord ξ s' ω ++ [ξ s' ω]) := by simpa [prefixWord_succ, generalRunRV_def] using hT.1
      rw [← generalRunRV_def]; omega
    obtain ⟨bs_init, hrb, hlen, hwin⟩ := (step_generalRunWordCount_of_none hm
      (unboundedLastOpt_of_not_lt k (by omega : ¬ (m - 1) + 1 < m))
      (prefixWord ξ s' ω) (ξ s' ω)).2.2 hℓ hlt_wc
    rw [← prefixWord_succ] at hrb; set b0 := bs_init.length + 1 - m
    have hb0_m : b0 + m = bs_init.length + 1 := by omega
    obtain ⟨hinit, -, -⟩ := (isGeneralRunWindow_append_singleton_iff hm ℓ (unboundedLastOpt k)
      bs_init a0 (ℓ a0) hb0_m).mp hwin
    have hwin_unif : isGeneralRunWindow m ℓ (fun i ↦ some (k i))
        (((bs_init ++ [(a0, ℓ a0)]).drop b0).take m) = true :=
      (isGeneralRunWindow_append_singleton_iff hm ℓ (fun i ↦ some (k i))
        bs_init a0 (ℓ a0) hb0_m).mpr ⟨fun i hi ↦ by
          rcases hinit i hi with ⟨ri, hri, hbi⟩
          rw [unboundedLastOpt_of_lt k hi] at hbi; exact ⟨ri, hri, hbi⟩, rfl, by
        change inRunBounds (ℓ a0) (some (k a0)) (ℓ a0) = true
        rw [inRunBounds_some, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨le_rfl, hℓk a0⟩⟩
    have hunif1 : 1 ≤ generalRunRV m ℓ (fun i ↦ some (k i)) ξ (s' + 1) ω := by
      rw [generalRunRV_def, generalRunWordCount_eq_card_blockWinSet, hrb,
        card_blockWinSet_append_singleton (by omega)]
      have hc : m ≤ bs_init.length + 1 ∧ isGeneralRunWindow m ℓ (fun i ↦ some (k i))
          (((bs_init ++ [(a0, ℓ a0)]).drop (bs_init.length + 1 - m)).take m) = true :=
        ⟨hlen, hwin_unif⟩
      change 1 ≤ (blockWinSet m ℓ (fun i ↦ some (k i)) bs_init).card + if m ≤ bs_init.length + 1 ∧
        isGeneralRunWindow m ℓ (fun i ↦ some (k i))
          (((bs_init ++ [(a0, ℓ a0)]).drop (bs_init.length + 1 - m)).take m) = true then 1 else 0
      simp only [hc, and_self, ↓reduceIte]; omega
    rw [unifiedWaitingTime_def, generalWaitingTime_def]; exact iInf₂_le (f := fun (n : ℕ)
      (_ : 1 ≤ generalRunRV m ℓ (fun i ↦ some (k i)) ξ n ω) ↦ (n : ℕ∞)) (s' + 1) hunif1

private lemma not_isGeneralRunWindow_of_last_at_lt {m : ℕ} (hm : 2 ≤ m)
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (bs : List (Fin m × ℕ))
    {b idx : ℕ} (hidx : idx < m - 1) {rl : ℕ}
    (hget : bs[b + idx]? = some (⟨m - 1, by omega⟩, rl)) :
    isGeneralRunWindow m ℓ kOpt ((bs.drop b).take m) = false := by
  rw [Bool.eq_false_iff, Ne, isGeneralRunWindow_eq_true_iff]; intro ⟨_, hall⟩
  rcases hall ⟨idx, by omega⟩ with ⟨rq, hrq, -⟩
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hrq
  change bs[b + idx]? = some (⟨idx, by omega⟩, rq) at hrq
  rw [hget, Option.some.injEq, Prod.mk.injEq] at hrq
  have hval : m - 1 = idx := congrArg Fin.val hrq.1; omega

private lemma card_blockWinSet_append_after_last {m : ℕ} (hm : 2 ≤ m)
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (bs₁ : List (Fin m × ℕ)) (R : ℕ) (bsv : List (Fin m × ℕ)) :
    (blockWinSet m ℓ kOpt ((bs₁ ++ [(⟨m - 1, by omega⟩, R)]) ++ bsv)).card =
      (blockWinSet m ℓ kOpt (bs₁ ++ [(⟨m - 1, by omega⟩, R)])).card +
        (blockWinSet m ℓ kOpt bsv).card := by
  let a0 : Fin m := ⟨m - 1, by omega⟩; set L₁ := bs₁.length + 1
  have hlen_l : (bs₁ ++ [(a0, R)]).length = L₁ := by simp [L₁]
  let S_left := (blockWinSet m ℓ kOpt ((bs₁ ++ [(a0, R)]) ++ bsv)).filter (· < L₁)
  let S_right := (blockWinSet m ℓ kOpt ((bs₁ ++ [(a0, R)]) ++ bsv)).filter (L₁ ≤ ·)
  have hpart : blockWinSet m ℓ kOpt ((bs₁ ++ [(a0, R)]) ++ bsv) = S_left ∪ S_right := by
    ext b; simp only [S_left, S_right, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ (lt_or_ge b L₁).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S_left S_right := Finset.disjoint_left.mpr fun b h1 h2 ↦ by
    simp only [S_left, S_right, Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]; refine congrArg₂ (· + ·) ?_ ?_
  · congr 1; ext b; simp only [S_left, blockWinSet, Finset.mem_filter, Finset.mem_range,
      List.length_append, List.length_singleton]
    refine ⟨fun ⟨⟨_, _, hwin⟩, hbL⟩ ↦ ?_, fun ⟨hbL, hb_le, hwin⟩ ↦ ?_⟩
    · have hb_le : b + m ≤ L₁ := by
        by_contra hgt; have hidx : bs₁.length - b < m - 1 := by omega
        have hget : ((bs₁ ++ [(a0, R)]) ++ bsv)[b + (bs₁.length - b)]? = some (a0, R) := by
          rw [show b + (bs₁.length - b) = bs₁.length by omega, List.append_assoc,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hf := not_isGeneralRunWindow_of_last_at_lt hm ℓ kOpt
          ((bs₁ ++ [(a0, R)]) ++ bsv) hidx hget; rw [hwin] at hf; cases hf
      rw [take_drop_append_of_le (by rw [hlen_l]; exact hb_le)] at hwin; exact ⟨hbL, hb_le, hwin⟩
    · refine ⟨⟨by omega, by omega, ?_⟩, hbL⟩
      rw [take_drop_append_of_le (by rw [hlen_l]; exact hb_le)]; exact hwin
  · refine Finset.card_bij (fun b _ ↦ b - L₁) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
        fun b' hb' ↦ ?_
    · simp only [S_right, blockWinSet, Finset.mem_filter, Finset.mem_range, List.length_append,
        List.length_singleton] at hb ⊢
      have hdrop : (((bs₁ ++ [(a0, R)]) ++ bsv).drop b).take m = (bsv.drop (b - L₁)).take m := by
        rw [show b = L₁ + (b - L₁) by omega, ← hlen_l, List.drop_append,
          List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      rw [← hdrop]; exact ⟨by omega, by omega, hb.1.2.2⟩
    · simp only [S_right, Finset.mem_filter] at hb₁ hb₂; omega
    · simp only [blockWinSet, Finset.mem_filter, Finset.mem_range] at hb'
      refine ⟨L₁ + b', ?_, by omega⟩
      simp only [S_right, blockWinSet, Finset.mem_filter, Finset.mem_range, List.length_append,
        List.length_singleton]
      rw [show (((bs₁ ++ [(a0, R)]) ++ bsv).drop (L₁ + b')).take m = (bsv.drop b').take m by
        rw [← hlen_l, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]]
      exact ⟨⟨by omega, by omega, hb'.2.2⟩, by omega⟩

/-- Deterministic word concatenation additivity when `u` ends with a block of state `m - 1` of
length at least `ℓ (m - 1)` and `kOpt ⟨m - 1, _⟩ = none` (`2 ≤ m`). -/
theorem generalRunWordCount_append_of_getLast_last {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    {u : List (Fin m)} {bs₁ : List (Fin m × ℕ)} {rl : ℕ}
    (hu : runBlocks u = bs₁ ++ [(⟨m - 1, by omega⟩, rl)])
    (hrl : ℓ ⟨m - 1, by omega⟩ ≤ rl) (v : List (Fin m)) : generalRunWordCount m ℓ kOpt (u ++ v) =
      generalRunWordCount m ℓ kOpt u + generalRunWordCount m ℓ kOpt v := by
  let a0 : Fin m := ⟨m - 1, by omega⟩; have hm1 : 1 ≤ m := by omega
  have ha0_none : kOpt a0 = none := hlast
  cases hbv : runBlocks v with
  | nil => have hv : v = [] := runBlocks_eq_nil_iff.mp hbv; subst hv; simp
  | cons pv bs₂ =>
    rcases pv with ⟨c, s0⟩
    rw [generalRunWordCount_eq_card_blockWinSet, generalRunWordCount_eq_card_blockWinSet,
      generalRunWordCount_eq_card_blockWinSet, hu, hbv]
    by_cases hca : c = a0
    · rw [hca] at hbv ⊢
      rw [runBlocks_append_merge hu hbv,
        card_blockWinSet_append_after_last hm ℓ kOpt bs₁ (rl + s0) bs₂]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [card_blockWinSet_append_singleton hm1, card_blockWinSet_append_singleton hm1]
        congr 1; refine if_congr (and_congr_right fun _ ↦ ?_) rfl rfl
        have hbm : bs₁.length + 1 - m + m = bs₁.length + 1 := by omega
        rw [isGeneralRunWindow_append_singleton_iff hm ℓ kOpt bs₁ a0 (rl + s0) hbm,
          isGeneralRunWindow_append_singleton_iff hm ℓ kOpt bs₁ a0 rl hbm]
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
          change inRunBounds (ℓ a0) (kOpt a0) (rl + s0) = true ↔
            inRunBounds (ℓ a0) (kOpt a0) rl = true
          simp only [ha0_none, inRunBounds_none, decide_eq_true_eq]
          exact ⟨fun _ ↦ hrl, fun h ↦ h.trans (Nat.le_add_right _ _)⟩
      · have hzero : blockWinSet m ℓ kOpt [(a0, s0)] = ∅ := by
          ext b; simp only [blockWinSet, Finset.mem_filter, Finset.mem_range, List.length_singleton,
            Finset.notMem_empty, iff_false]; omega
        have h := card_blockWinSet_append_after_last hm ℓ kOpt [] s0 bs₂
        change (blockWinSet m ℓ kOpt ((a0, s0) :: bs₂)).card =
          (blockWinSet m ℓ kOpt [(a0, s0)]).card + (blockWinSet m ℓ kOpt bs₂).card at h
        rw [h, hzero, Finset.card_empty, zero_add]
    · have hrb_uv : runBlocks (u ++ v) = (bs₁ ++ [(a0, rl)]) ++ ((c, s0) :: bs₂) := by
        rw [← hu, ← hbv]; refine runBlocks_append_of_ne fun x y hx hy ↦ ?_
        have hux := getLast?_map_fst_runBlocks u
        rw [hu, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.map_some, hx, Option.some.injEq] at hux
        have hvy := head?_map_fst_runBlocks v
        rw [hbv, List.head?_cons, Option.map_some, hy, Option.some.injEq] at hvy
        rw [← hux, ← hvy]; exact Ne.symm hca
      rw [hrb_uv, card_blockWinSet_append_after_last hm ℓ kOpt bs₁ rl ((c, s0) :: bs₂)]

/-- Pathwise stopping-time renewal identity when `kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingTime_succ_eq_add_of_eq_coe {Ω : Type*} {m : ℕ} (hm : 2 ≤ m)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hlast : kOpt ⟨m - 1, by omega⟩ = none) (ξ : ℕ → Ω → Fin m) {r s : ℕ} {ω : Ω}
    (hTr : generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞)) :
    generalWaitingTime m ℓ kOpt ξ (r + 1) ω =
      (s : ℕ∞) + generalWaitingTime m ℓ kOpt (fun t ω' ↦ ξ (s + t) ω') 1 ω := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have hs0 : s = 0 :=
      Nat.cast_eq_zero.mp ((generalWaitingTime_zero m ℓ kOpt ξ ω).symm.trans hTr).symm
    subst hs0; simp
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hs_pos : 1 ≤ s := by
      have hlb := le_generalWaitingTime ℓ kOpt ξ (r' + 1) ω; rw [hTr, Nat.cast_le] at hlb
      have hsum : 1 ≤ ∑ i : Fin m, ℓ i := (hℓ ⟨0, by omega⟩).trans
        (Finset.single_le_sum (f := ℓ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
      exact hsum.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos r')).trans hlb)
    have hs_ne0 : s ≠ 0 := Nat.pos_iff_ne_zero.mp hs_pos
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_ne0
    rw [generalWaitingTime_eq_coe_iff] at hTr; rcases hTr with ⟨hs_ge, hprev⟩
    have hs'_lt := hprev s' (Nat.lt_succ_self s')
    have hstep := step_generalRunWordCount_of_none (ℓ := ℓ) hm hlast (prefixWord ξ s' ω) (ξ s' ω)
    have hrv_succ_le : generalRunRV m ℓ kOpt ξ (s' + 1) ω ≤ generalRunRV m ℓ kOpt ξ s' ω + 1 := by
      rw [generalRunRV_def, generalRunRV_def, prefixWord_succ]; exact hstep.2.1
    have hrv_eq_r : generalRunRV m ℓ kOpt ξ (s' + 1) ω = r' + 1 :=
      le_antisymm (hrv_succ_le.trans hs'_lt) hs_ge
    have hlt_wc : generalRunWordCount m ℓ kOpt (prefixWord ξ s' ω) <
        generalRunWordCount m ℓ kOpt (prefixWord ξ s' ω ++ [ξ s' ω]) := by
      have h1 : generalRunWordCount m ℓ kOpt (prefixWord ξ s' ω) < r' + 1 := by
        simpa [generalRunRV_def] using hs'_lt
      have h2 : generalRunWordCount m ℓ kOpt (prefixWord ξ s' ω ++ [ξ s' ω]) = r' + 1 := by
        rwa [← prefixWord_succ, ← generalRunRV_def]
      omega
    obtain ⟨bs₁, hrb, -, -⟩ := hstep.2.2 hℓ hlt_wc; rw [← prefixWord_succ] at hrb
    let ξs : ℕ → Ω → Fin m := fun t ω' ↦ ξ ((s' + 1) + t) ω'
    have hadd_rv : ∀ d : ℕ, generalRunRV m ℓ kOpt ξ ((s' + 1) + d) ω =
        (r' + 1) + generalRunRV m ℓ kOpt ξs d ω := fun d ↦ by
      rw [generalRunRV_def, prefixWord_add ξ (s' + 1) d ω,
        generalRunWordCount_append_of_getLast_last hm hlast hrb le_rfl,
        ← generalRunRV_def, hrv_eq_r, ← generalRunRV_def]
    cases hT1 : generalWaitingTime m ℓ kOpt ξs 1 ω with
    | top =>
      change _ = ((s' + 1 : ℕ) : ℕ∞) + ⊤; rw [add_top, generalWaitingTime_eq_top_iff]
      rw [generalWaitingTime_eq_top_iff] at hT1; intro n; by_cases hns : n ≤ s' + 1
      · exact lt_of_le_of_lt (generalRunRV_mono_of_none hm hlast ξ hns ω) (by omega)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : s' + 1 ≤ n)
        rw [hadd_rv d]; have := hT1 d; omega
    | coe d =>
      change _ = ((s' + 1 : ℕ) : ℕ∞) + (d : ℕ∞)
      rw [← Nat.cast_add, generalWaitingTime_eq_coe_iff]; rw [generalWaitingTime_eq_coe_iff] at hT1
      refine ⟨by rw [hadd_rv d]; omega, fun j hj ↦ ?_⟩
      by_cases hjs : j ≤ s' + 1
      · exact lt_of_le_of_lt (generalRunRV_mono_of_none hm hlast ξ hjs ω) (by omega)
      · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (by omega : s' + 1 ≤ j)
        rw [hadd_rv d']; have := hT1.2 d' (by omega); omega
private def isHittingWord (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (r s : ℕ) (u : List (Fin m)) : Prop :=
  r ≤ generalRunWordCount m ℓ kOpt u ∧ ∀ j ∈ Finset.range s,
    generalRunWordCount m ℓ kOpt (u.take j) < r
private instance instDecidablePredIsHittingWord (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (r s : ℕ) : DecidablePred (isHittingWord m ℓ kOpt r s) :=
  fun u ↦ by unfold isHittingWord; infer_instance
private lemma generalWaitingTime_eq_coe_iff_isHittingWord {Ω : Type*} {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (r s : ℕ) (ω : Ω) :
    generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞) ↔
      isHittingWord m ℓ kOpt r s (prefixWord ξ s ω) := by
  simp only [generalWaitingTime_eq_coe_iff, isHittingWord, generalRunRV_def, Finset.mem_range]
  exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by rw [prefixWord_take ξ hj.le ω]
section RenewalIID
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
private lemma measureReal_prefixWord_and_shift {m : ℕ} {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (s d : ℕ) (P Q : List (Fin m) → Prop) :
    μ.real {ω | P (prefixWord ξ s ω) ∧ Q (prefixWord (fun t ω' ↦ ξ (s + t) ω') d ω)} =
      μ.real {ω | P (prefixWord ξ s ω)} * μ.real {ω | Q (prefixWord ξ d ω)} := by
  classical
  let A := (wordsOfLength m s).filter P; let B := (wordsOfLength m d).filter Q
  have hE : ({ω : Ω | P (prefixWord ξ s ω) ∧ Q (prefixWord (fun t ω' ↦ ξ (s + t) ω') d ω)} :
      Set Ω) = ⋃ uv ∈ A ×ˢ B, {ω | prefixWord ξ (s + d) ω = uv.1 ++ uv.2} := by
    ext ω; simp only [A, B, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_filter, mem_wordsOfLength_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(prefixWord ξ s ω, prefixWord (fun t ω' ↦ ξ (s + t) ω') d ω),
      ⟨⟨length_prefixWord _ _ _, h1⟩, ⟨length_prefixWord _ _ _, h2⟩⟩, prefixWord_add ξ s d ω⟩,
      fun ⟨⟨u, v⟩, ⟨⟨hu_len, huP⟩, ⟨_, hvQ⟩⟩, hp_eq⟩ ↦ ?_⟩
    rw [prefixWord_add ξ s d ω] at hp_eq
    have huv := List.append_inj hp_eq ((length_prefixWord ξ s ω).trans hu_len.symm)
    exact ⟨huv.1 ▸ huP, huv.2 ▸ hvQ⟩
  have hdisj : ∀ x ∈ A ×ˢ B, ∀ y ∈ A ×ˢ B, x ≠ y →
      Disjoint {ω : Ω | prefixWord ξ (s + d) ω = x.1 ++ x.2}
        {ω : Ω | prefixWord ξ (s + d) ω = y.1 ++ y.2} := by
    intro ⟨u₁, v₁⟩ hx ⟨u₂, v₂⟩ hy hne
    simp only [A, B, Finset.mem_product, Finset.mem_filter, mem_wordsOfLength_iff] at hx hy
    refine Set.disjoint_left.mpr fun _ h1 h2 ↦ hne ?_
    have hinj := List.append_inj (h1.symm.trans h2) (hx.1.1.trans hy.1.1.symm)
    exact Prod.ext hinj.1 hinj.2
  rw [hE, measureReal_biUnion_finset hdisj
      (fun uv _ ↦ measurableSet_prefixWord_eq hmeas (s + d) (uv.1 ++ uv.2)),
    measureReal_prefixWord_pred μ hmeas hindep hprob s P,
    measureReal_prefixWord_pred μ hmeas hindep hprob d Q, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
  rw [Finset.mem_product, Finset.mem_filter, mem_wordsOfLength_iff, Finset.mem_filter,
    mem_wordsOfLength_iff] at huv
  rw [measureReal_prefixWord_eq_prod μ hindep hprob
    (by rw [List.length_append, huv.1.1, huv.2.1]), List.map_append, List.prod_append]
variable {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
  (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
  (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j)
include hm hmeas hindep hprob
/-- Discrete convolution recurrence for `generalWaitingPMF` whenever `kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingPMF_succ_eq_sum_of_none {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {kOpt : Fin m → Option ℕ} (hlast : kOpt ⟨m - 1, by omega⟩ = none) (r n : ℕ) :
    generalWaitingPMF μ m ℓ kOpt ξ (r + 1) n = ∑ s ∈ Finset.range (n + 1),
      generalWaitingPMF μ m ℓ kOpt ξ r s * generalWaitingPMF μ m ℓ kOpt ξ 1 (n - s) := by
  let E : ℕ → Set Ω := fun s ↦ {ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞) ∧
    generalWaitingTime m ℓ kOpt (fun t ω' ↦ ξ (s + t) ω') 1 ω = ((n - s : ℕ) : ℕ∞)}
  have hunion : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ (r + 1) ω = (n : ℕ∞)} : Set Ω) =
      ⋃ s ∈ Finset.range (n + 1), E s := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, E]
    refine ⟨fun h ↦ ?_, fun ⟨s, hsn, hs, hd⟩ ↦ ?_⟩
    · have hle := (generalWaitingTime_mono ℓ kOpt ξ (Nat.le_succ r) ω).trans_eq h
      cases hTr : generalWaitingTime m ℓ kOpt ξ r ω with
      | top => rw [hTr] at hle; exact absurd hle (not_le.mpr (ENat.natCast_lt_top n))
      | coe s =>
        rw [hTr, Nat.cast_le] at hle; refine ⟨s, hle, rfl, ?_⟩
        have hren := generalWaitingTime_succ_eq_add_of_eq_coe hm hℓ hlast ξ hTr; rw [h] at hren
        cases hT1 : generalWaitingTime m ℓ kOpt (fun t ω' ↦ ξ (s + t) ω') 1 ω with
        | top => rw [hT1, add_top] at hren; exact absurd hren (ENat.natCast_ne_top n)
        | coe d => rw [hT1, ← Nat.cast_add, Nat.cast_inj] at hren; exact Nat.cast_inj.mpr (by omega)
    · rw [generalWaitingTime_succ_eq_add_of_eq_coe hm hℓ hlast ξ hs, hd, ← Nat.cast_add,
        Nat.add_sub_of_le hsn]
  have hdisj : ∀ s₁ ∈ Finset.range (n + 1), ∀ s₂ ∈ Finset.range (n + 1), s₁ ≠ s₂ →
      Disjoint (E s₁) (E s₂) := fun s₁ _ s₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Nat.cast_inj.mp (h1.1.symm.trans h2.1))
  have hmeasE : ∀ s ∈ Finset.range (n + 1), MeasurableSet (E s) := fun s _ ↦
    (measurableSet_generalWaitingTime_eq_coe ℓ kOpt hmeas r s).inter
      (measurableSet_generalWaitingTime_eq_coe ℓ kOpt (fun t ↦ hmeas (s + t)) 1 (n - s))
  rw [generalWaitingPMF_def, hunion, measureReal_biUnion_finset hdisj hmeasE]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [E, generalWaitingTime_eq_coe_iff_isHittingWord, generalWaitingPMF_def]
  exact measureReal_prefixWord_and_shift μ hmeas hindep hprob s (n - s)
    (isHittingWord m ℓ kOpt r s) (isHittingWord m ℓ kOpt 1 (n - s))

/-- Convolution recurrence for `unboundedLastWaitingPMF`. -/
theorem unboundedLastWaitingPMF_succ_eq_sum {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (r n : ℕ) :
    unboundedLastWaitingPMF μ m ℓ k ξ (r + 1) n =
      ∑ s ∈ Finset.range (n + 1),
        unboundedLastWaitingPMF μ m ℓ k ξ r s * unboundedLastWaitingPMF μ m ℓ k ξ 1 (n - s) := by
  simp only [unboundedLastWaitingPMF_def]; exact generalWaitingPMF_succ_eq_sum_of_none μ hm hmeas
    hindep hprob hℓ (unboundedLastOpt_of_not_lt k (by omega : ¬ (m - 1) + 1 < m)) r n
/-- Formal PGF power identity `generalWaitingPGFSeries ... r = (generalWaitingPGFSeries ... 1) ^ r`
when `kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingPGFSeries_eq_pow_of_none {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {kOpt : Fin m → Option ℕ} (hlast : kOpt ⟨m - 1, by omega⟩ = none) (r : ℕ) :
    generalWaitingPGFSeries μ m ℓ kOpt ξ r = generalWaitingPGFSeries μ m ℓ kOpt ξ 1 ^ r := by
  induction r with
  | zero =>
    ext s; rw [pow_zero, coeff_generalWaitingPGFSeries, generalWaitingPMF_zero,
      PowerSeries.coeff_one]
  | succ r ih =>
    rw [pow_succ, ← ih]; ext n; rw [coeff_generalWaitingPGFSeries,
      generalWaitingPMF_succ_eq_sum_of_none μ hm hmeas hindep hprob hℓ hlast r n,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun s d ↦ PowerSeries.coeff s (generalWaitingPGFSeries μ m ℓ kOpt ξ r) *
          PowerSeries.coeff d (generalWaitingPGFSeries μ m ℓ kOpt ξ 1))]; simp
/-- Rational formal power series identity for `generalWaitingPGFSeries` when
`kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingPGFSeries_rational_of_none {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k)
    (hlast : kOpt ⟨m - 1, by omega⟩ = none) (r : ℕ) :
    generalWaitingPGFSeries μ m ℓ kOpt ξ r = ((generalRunProdPoly m p ℓ kOpt).toPowerSeries *
        (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries⁻¹) ^ r := by
  rw [generalWaitingPGFSeries_eq_pow_of_none μ hm hmeas hindep hprob hℓ hlast r,
    generalWaitingPGFSeries_one_eq_of_none μ hm hlast hmeas hℓ,
    generalRunDoubleGFSeries_eq_wordDoubleGFSeries μ hmeas hindep hprob,
    wordDoubleGFSeries_eq hm (sum_prob_eq_one_of_iid μ hmeas hprob) hℓ hℓk 0,
    one_sub_one_sub_X_mul_generalDoubleGFDenPoly_zero_inv p kOpt (by omega) hℓ]
/-- Analytic PGF formula for `generalWaitingPGF` on `|z| < 1` whenever `kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingPGF_eq_of_none {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k)
    (hlast : kOpt ⟨m - 1, by omega⟩ = none) (r : ℕ) {z : ℝ} (hz : |z| < 1) :
    generalWaitingPGF μ m ℓ kOpt ξ r z = ((generalRunProdPoly m p ℓ kOpt).eval z /
        (generalWaitingDenPoly m p ℓ kOpt).eval z) ^ r := by
  have hsum1 := summable_coeff_mul_pow_of_le_const (F := generalWaitingPGFSeries μ m ℓ kOpt ξ 1)
    ⟨1, fun s ↦ by rw [coeff_generalWaitingPGFSeries, abs_of_nonneg
      (generalWaitingPMF_nonneg _ _ _ _ _ _ _)]; exact generalWaitingPMF_le_one μ m ℓ kOpt ξ 1 s⟩ hz
  have hmul1 : (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries *
        generalWaitingPGFSeries μ m ℓ kOpt ξ 1 = (generalRunProdPoly m p ℓ kOpt).toPowerSeries := by
    have hr1 := generalWaitingPGFSeries_rational_of_none μ hm hmeas hindep hprob hℓ hℓk hlast 1
    rw [pow_one] at hr1; rw [hr1, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _
      (constantCoeff_toPowerSeries_generalWaitingDenPoly_ne_zero p kOpt (by omega) hℓ), mul_one]
  have heval1 := tsum_coeff_eq_div_of_poly_mul hmul1 hsum1
    (eval_generalWaitingDenPoly_ne_zero μ hm hmeas hindep hprob hℓ hℓk hz)
  have hpow := (summable_and_tsum_coeff_pow hsum1 r).2
  rw [← generalWaitingPGFSeries_eq_pow_of_none μ hm hmeas hindep hprob hℓ hlast r] at hpow
  have hcoeff : generalWaitingPGF μ m ℓ kOpt ξ r z =
      ∑' s, PowerSeries.coeff s (generalWaitingPGFSeries μ m ℓ kOpt ξ r) * z ^ s := by
    simp [generalWaitingPGF_def]
  rw [hcoeff, hpow, heval1]
/-- Sharp waiting-time PGF identity on `|z| < 1` for `unboundedLastWaitingPGF` (`r : ℕ`). -/
theorem unboundedLastWaitingPGF_eq {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i, ℓ i ≤ k i) (r : ℕ) {z : ℝ} (hz : |z| < 1) : unboundedLastWaitingPGF μ m ℓ k ξ r z =
      ((generalRunProdPoly m p ℓ (unboundedLastOpt k)).eval z /
        (generalWaitingDenPoly m p ℓ (unboundedLastOpt k)).eval z) ^ r := by
  rw [unboundedLastWaitingPGF_def]; exact generalWaitingPGF_eq_of_none μ hm hmeas hindep hprob hℓ
    (fun (i : Fin m) k' hk' ↦ by
      by_cases hi : i.1 + 1 < m
      · rw [unboundedLastOpt_of_lt k hi, Option.some.injEq] at hk'; exact hk' ▸ hℓk i
      · simp [unboundedLastOpt_of_not_lt k hi] at hk')
    (unboundedLastOpt_of_not_lt k (by omega : ¬ (m - 1) + 1 < m)) r hz
/-- Exact waiting-time PGF identity on `|z| < 1` for the at-least `(ℓ_1, ..., ℓ_m)`-run. -/
theorem atLeastWaitingPGF_eq {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (r : ℕ) {z : ℝ} (hz : |z| < 1) :
    atLeastWaitingPGF μ m ℓ ξ r z = ((∏ i : Fin m, (p i * z) ^ ℓ i) /
        ((1 - z) * (internalFactorPoly m p).eval z + ∏ i : Fin m, (p i * z) ^ ℓ i)) ^ r := by
  rw [atLeastWaitingPGF_def, generalWaitingPGF_eq_of_none μ hm hmeas hindep hprob hℓ
    (fun _ _ h ↦ by simp at h) rfl r hz]; congr 1; simp [generalWaitingDenPoly_def]
/-- Exact waiting-time PGF on `|z| < 1` for the first occurrence time `T_1` (`r = 1`) of a
unified `(ℓ, k)`-run, matching `unboundedLastWaitingPGF` at `r = 1`. -/
theorem unifiedWaitingPGF_one_eq {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i, ℓ i ≤ k i) {z : ℝ} (hz : |z| < 1) : unifiedWaitingPGF μ m ℓ k ξ 1 z =
      (generalRunProdPoly m p ℓ (unboundedLastOpt k)).eval z /
        (generalWaitingDenPoly m p ℓ (unboundedLastOpt k)).eval z := by
  have hpmf : ∀ s, unifiedWaitingPMF μ m ℓ k ξ 1 s = unboundedLastWaitingPMF μ m ℓ k ξ 1 s :=
    fun s ↦ by
      rw [unifiedWaitingPMF_def, unboundedLastWaitingPMF_def, generalWaitingPMF_def,
        generalWaitingPMF_def]; congr 1; ext ω
      simp only [Set.mem_ofPred_eq, ← unifiedWaitingTime_def, ← unboundedLastWaitingTime_def,
        unifiedWaitingTime_one_eq_unboundedLastWaitingTime_one hm hℓ hℓk ξ ω]
  have hpgf : unifiedWaitingPGF μ m ℓ k ξ 1 z = unboundedLastWaitingPGF μ m ℓ k ξ 1 z := by
    simp only [unifiedWaitingPGF_def, unboundedLastWaitingPGF_def, generalWaitingPGF_def,
      ← unifiedWaitingPMF_def, ← unboundedLastWaitingPMF_def, hpmf]
  rw [hpgf, unboundedLastWaitingPGF_eq μ hm hmeas hindep hprob hℓ hℓk 1 hz, pow_one]
end RenewalIID
end UnboundedLastTheory
end Papers.arxiv_2410_00571

