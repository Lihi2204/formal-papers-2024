module
/- Source paper attribution (adapted work):
   Adapted from: Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling,
   Xilin Zhou, and Marco Pavone, "Realistic Extreme Behavior Generation for Improved AV Testing",
   arXiv:2409.10669 (v1), https://arxiv.org/abs/2409.10669v1. Copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Behavioral Crash Feature Extraction and Constrained Silhouette Clustering

This module formalizes the pre-crash vehicle dynamics features, categorical impact-angle crash
classification, minimum-cluster-size constrained finite partitions, and Silhouette cluster-quality
evaluation used to extract representative critical collision scenarios in Robert Dyro,
Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling, Xilin Zhou, and Marco Pavone,
*Realistic Extreme Behavior Generation for Improved AV Testing* (`arXiv:2409.10669v1`).

## Main declarations

- **Pre-crash kinematic features in `EuclideanSpace ℝ (Fin 2)`**:
  - `advSpeed`: Euclidean speed `‖vAdv‖` of the adversarial vehicle prior to impact,
    with `Papers.arxiv_2409_10669.advSpeed_nonneg`, `Papers.arxiv_2409_10669.advSpeed_zero`, and
    `Papers.arxiv_2409_10669.advSpeed_eq_zero_iff`.
  - `perpUnitVec`: counterclockwise ninety-degree rotation `!₂[-eLong 1, eLong 0]`
    giving the lateral frame axis orthogonal to `eLong`, with
    `inner_eLong_perpUnitVec` and `norm_perpUnitVec`.
  - `longRelSpeed` and `latRelSpeed`: magnitudes of the longitudinal and
    lateral components of the pre-crash relative velocity `vAdv - vTarget`, together with symmetry
    and the frame-invariant Pythagorean identity `sq_longRelSpeed_add_sq_latRelSpeed`.
  - `CrashType` and `classifyImpactAngle`: categorical collision geometry
    (`chasing`, `contrasting`, `sideLeft`, `sideRight`) partitioning impact angles into four
    quadrant sectors, with benchmark evaluations at `0`, `Real.pi / 2`, `-(Real.pi / 2)`, and
    `Real.pi`.
- **Minimum-cluster-size constrained partitions**:
  - `Papers.arxiv_2409_10669.clusterMembers`, `Papers.arxiv_2409_10669.HasMinClusterSize`, and
    `minClusterCard`: fiberwise cluster cells of a finite dataset `S : Finset ι` under
    an assignment `c : ι → Fin k`, lower bounds on cluster cardinality, pairwise disjointness
    (`pairwiseDisjoint_clusterMembers`), exact fiberwise cardinality conservation
    (`Papers.arxiv_2409_10669.sum_card_clusterMembers`), and the sharp cluster-count capacity bounds
    `mul_le_card_of_hasMinClusterSize` and `minClusterCard_le_div`.
- **Silhouette score and cluster separation**:
  - `intraClusterMeanDist`, `interClusterMinMeanDist`,
    `silhouettePoint`, and `averageSilhouette`: Rousseeuw's pointwise and
    dataset-average Silhouette scores over any `[PseudoMetricSpace X]`.
  - `silhouettePoint_mem_Icc` and `averageSilhouette_mem_Icc`: universal
    `[-1, 1]` range bounds for every point and every finite dataset.
  - `Papers.arxiv_2409_10669.silhouettePoint_eq_one_of_zero_intra_pos_inter`,
    `Papers.arxiv_2409_10669.averageSilhouette_eq_one_of_wellSeparated`, and
    `averageSilhouette_pos_of_strictlySeparated`: exact unit-score attainment and
    strict positivity criteria under `Papers.arxiv_2409_10669.HasMinClusterSize S c 2`.
  - `exists_crashClustering_witness`: concrete four-point injective configuration in
    `EuclideanSpace ℝ (Fin 2)` partitioned into two clusters of size at least `2` with strictly
    positive average Silhouette score.

## Source correspondence

- Problem Formulation, representative scenario clustering objective (`03_problem.tex`, lines 52–55):
  `Papers.arxiv_2409_10669.HasMinClusterSize`, `Papers.arxiv_2409_10669.averageSilhouette`.
- Approach, Clustering-based Representative Critical Scenarios (`04_approach.tex`, lines 126–135):
  `advSpeed`, `longRelSpeed`, `latRelSpeed`,
  `CrashType`, `classifyImpactAngle`, `HasMinClusterSize`,
  `Papers.arxiv_2409_10669.silhouettePoint`, `Papers.arxiv_2409_10669.averageSilhouette`.
- Results, minimum-cluster-size threshold and cluster count selection (`07_results.tex`,
  lines 38–39, `fig:k-choice-mtr`, `fig:cluster_des_srr_mtr`):
  `minClusterCard`, `mul_le_card_of_hasMinClusterSize`,
  `Papers.arxiv_2409_10669.minClusterCard_le_div`.
- Appendix, quantifiable dynamics features and behavioral clustering (`20_appendix.tex`,
  lines 175–219, `tab:descriptive-features`, `sec:appendix-features`,
  `sec:appendix-trajectron++`, `fig:k-choice-trajectron`):
  `advSpeed`, `perpUnitVec`, `longRelSpeed`,
  `latRelSpeed`, `sq_longRelSpeed_add_sq_latRelSpeed`,
  `Papers.arxiv_2409_10669.CrashType`, `Papers.arxiv_2409_10669.classifyImpactAngle`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_10669

/-! ### Pre-crash kinematic features -/

/-- Magnitude `‖vAdv‖` of the adversarial vehicle's planar velocity vector right before impact. -/
noncomputable def advSpeed (vAdv : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖vAdv‖

/-- Definitional unfolding of `advSpeed` as the Euclidean norm. -/
lemma advSpeed_def (vAdv : EuclideanSpace ℝ (Fin 2)) : advSpeed vAdv = ‖vAdv‖ :=
  rfl

/-- The adversarial vehicle speed is always nonnegative. -/
lemma advSpeed_nonneg (vAdv : EuclideanSpace ℝ (Fin 2)) : 0 ≤ advSpeed vAdv :=
  norm_nonneg vAdv

/-- A stationary adversarial vehicle has zero speed. -/
@[simp, grind =]
lemma advSpeed_zero : advSpeed 0 = 0 :=
  norm_zero

/-- Reversing the adversarial velocity vector preserves `advSpeed`. -/
@[simp, grind =]
lemma advSpeed_neg (vAdv : EuclideanSpace ℝ (Fin 2)) : advSpeed (-vAdv) = advSpeed vAdv :=
  norm_neg vAdv

/-- The adversarial vehicle speed vanishes if and only if its velocity vector is zero. -/
@[simp, grind =]
lemma advSpeed_eq_zero_iff {vAdv : EuclideanSpace ℝ (Fin 2)} :
    advSpeed vAdv = 0 ↔ vAdv = 0 :=
  norm_eq_zero

/-- Counterclockwise orthogonal vector `!₂[-eLong 1, eLong 0]` in `EuclideanSpace ℝ (Fin 2)`
representing the lateral axis paired with a longitudinal direction vector `eLong`. -/
noncomputable def perpUnitVec (eLong : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-eLong 1, eLong 0]

/-- Definitional unfolding of `perpUnitVec`. -/
lemma perpUnitVec_def (eLong : EuclideanSpace ℝ (Fin 2)) :
    perpUnitVec eLong = !₂[-eLong 1, eLong 0] :=
  rfl

/-- First coordinate of `perpUnitVec eLong`. -/
@[simp, grind =]
lemma perpUnitVec_apply_zero (eLong : EuclideanSpace ℝ (Fin 2)) :
    perpUnitVec eLong 0 = -eLong 1 :=
  rfl

/-- Second coordinate of `perpUnitVec eLong`. -/
@[simp, grind =]
lemma perpUnitVec_apply_one (eLong : EuclideanSpace ℝ (Fin 2)) :
    perpUnitVec eLong 1 = eLong 0 :=
  rfl

/-- The orthogonal lateral vector of `0` is `0`. -/
@[simp, grind =]
lemma perpUnitVec_zero : perpUnitVec 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Every planar direction vector `eLong` is orthogonal to `perpUnitVec eLong`. -/
@[simp, grind =]
theorem inner_eLong_perpUnitVec (eLong : EuclideanSpace ℝ (Fin 2)) :
    ⟪eLong, perpUnitVec eLong⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [perpUnitVec_apply_zero, perpUnitVec_apply_one]
  change -eLong 1 * eLong 0 + eLong 0 * eLong 1 = 0
  ring

/-- `perpUnitVec eLong` is orthogonal to `eLong` with arguments in the reverse order. -/
@[simp, grind =]
lemma inner_perpUnitVec_eLong (eLong : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnitVec eLong, eLong⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_eLong_perpUnitVec]

/-- Rotating a planar vector by ninety degrees via `perpUnitVec` preserves its Euclidean norm. -/
@[simp, grind =]
theorem norm_perpUnitVec (eLong : EuclideanSpace ℝ (Fin 2)) :
    ‖perpUnitVec eLong‖ = ‖eLong‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perpUnitVec_apply_zero, perpUnitVec_apply_one, Real.norm_eq_abs, sq_abs]
  exact congrArg Real.sqrt (by ring)

/-- Magnitude `|⟪vAdv - vTarget, eLong⟫_ℝ|` of the relative velocity between the adversarial and
tested vehicles projected onto the longitudinal direction `eLong`. -/
noncomputable def longRelSpeed (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |⟪vAdv - vTarget, eLong⟫_ℝ|

/-- Definitional unfolding of `longRelSpeed`. -/
lemma longRelSpeed_def (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) :
    longRelSpeed vAdv vTarget eLong = |⟪vAdv - vTarget, eLong⟫_ℝ| :=
  rfl

/-- Longitudinal relative speed is always nonnegative. -/
lemma longRelSpeed_nonneg (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ longRelSpeed vAdv vTarget eLong :=
  abs_nonneg _

/-- Longitudinal relative speed is symmetric in the two vehicles' velocity vectors. -/
theorem longRelSpeed_symm (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) :
    longRelSpeed vAdv vTarget eLong = longRelSpeed vTarget vAdv eLong := by
  rw [longRelSpeed_def, longRelSpeed_def, ← neg_sub vAdv vTarget, inner_neg_left, abs_neg]

/-- Identical velocity vectors have zero longitudinal relative speed. -/
@[simp, grind =]
lemma longRelSpeed_self (v eLong : EuclideanSpace ℝ (Fin 2)) :
    longRelSpeed v v eLong = 0 := by
  simp [longRelSpeed_def]

/-- Magnitude `|⟪vAdv - vTarget, perpUnitVec eLong⟫_ℝ|` of the relative velocity between the
adversarial and tested vehicles projected onto the orthogonal lateral axis `perpUnitVec eLong`. -/
noncomputable def latRelSpeed (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |⟪vAdv - vTarget, perpUnitVec eLong⟫_ℝ|

/-- Definitional unfolding of `latRelSpeed`. -/
lemma latRelSpeed_def (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) :
    latRelSpeed vAdv vTarget eLong = |⟪vAdv - vTarget, perpUnitVec eLong⟫_ℝ| :=
  rfl

/-- Lateral relative speed is always nonnegative. -/
lemma latRelSpeed_nonneg (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ latRelSpeed vAdv vTarget eLong :=
  abs_nonneg _

/-- Lateral relative speed is symmetric in the two vehicles' velocity vectors. -/
theorem latRelSpeed_symm (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) :
    latRelSpeed vAdv vTarget eLong = latRelSpeed vTarget vAdv eLong := by
  rw [latRelSpeed_def, latRelSpeed_def, ← neg_sub vAdv vTarget, inner_neg_left, abs_neg]

/-- Identical velocity vectors have zero lateral relative speed. -/
@[simp, grind =]
lemma latRelSpeed_self (v eLong : EuclideanSpace ℝ (Fin 2)) :
    latRelSpeed v v eLong = 0 := by
  simp [latRelSpeed_def]

/-- Frame-invariant Pythagorean decomposition of pre-crash relative speed: for any unit
longitudinal direction vector `eLong` (`‖eLong‖ = 1`), the squared longitudinal and lateral
relative speeds sum to the squared Euclidean relative speed `‖vAdv - vTarget‖ ^ 2`. -/
theorem sq_longRelSpeed_add_sq_latRelSpeed
    (vAdv vTarget eLong : EuclideanSpace ℝ (Fin 2)) (he : ‖eLong‖ = 1) :
    longRelSpeed vAdv vTarget eLong ^ 2 + latRelSpeed vAdv vTarget eLong ^ 2 =
      ‖vAdv - vTarget‖ ^ 2 := by
  have he_sq : eLong 0 ^ 2 + eLong 1 ^ 2 = 1 := by
    have hnorm : ‖eLong‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  rw [longRelSpeed_def, latRelSpeed_def, sq_abs, sq_abs,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, perpUnitVec_apply_zero, perpUnitVec_apply_one, Real.norm_eq_abs,
    sq_abs]
  change (eLong 0 * (vAdv 0 - vTarget 0) + eLong 1 * (vAdv 1 - vTarget 1)) ^ 2 +
      (-eLong 1 * (vAdv 0 - vTarget 0) + eLong 0 * (vAdv 1 - vTarget 1)) ^ 2 =
    (vAdv 0 - vTarget 0) ^ 2 + (vAdv 1 - vTarget 1) ^ 2
  calc
    (eLong 0 * (vAdv 0 - vTarget 0) + eLong 1 * (vAdv 1 - vTarget 1)) ^ 2 +
        (-eLong 1 * (vAdv 0 - vTarget 0) + eLong 0 * (vAdv 1 - vTarget 1)) ^ 2
      = ((vAdv 0 - vTarget 0) ^ 2 + (vAdv 1 - vTarget 1) ^ 2) *
          (eLong 0 ^ 2 + eLong 1 ^ 2) := by ring
    _ = (vAdv 0 - vTarget 0) ^ 2 + (vAdv 1 - vTarget 1) ^ 2 := by rw [he_sq, mul_one]

/-- Categorical crash types classifying pre-crash collision geometry by impact angle:
trailing (`chasing`), oncoming (`contrasting`), left-side (`sideLeft`), and right-side
(`sideRight`). -/
inductive CrashType
  /-- Trailing collision in which the adversary approaches from behind (`|γ| ≤ π / 4`). -/
  | chasing
  /-- Oncoming collision in which the adversary approaches head-on (`|γ| > 3π / 4`). -/
  | contrasting
  /-- Left-side collision (`π / 4 < γ ≤ 3π / 4`). -/
  | sideLeft
  /-- Right-side collision (`-3π / 4 ≤ γ < -π / 4`). -/
  | sideRight
  deriving DecidableEq, Repr

/-- Finite enumeration of the four categorical crash types. -/
instance instFintypeCrashType : Fintype CrashType :=
  ⟨{.chasing, .contrasting, .sideLeft, .sideRight}, fun x ↦ by cases x <;> simp⟩

/-- There are exactly four categorical crash types. -/
@[simp, grind =]
lemma card_crashType : Fintype.card CrashType = 4 :=
  rfl

/-- Quadrant-sector classifier mapping an impact angle `γ : ℝ` (canonically in `(-π, π]`) to its
categorical `CrashType`: `chasing` on `[-π / 4, π / 4]`, `sideLeft` on `(π / 4, 3π / 4]`,
`sideRight` on `[-3π / 4, -π / 4)`, and `contrasting` outside `[-3π / 4, 3π / 4]`. -/
noncomputable def classifyImpactAngle (γ : ℝ) : CrashType :=
  if |γ| ≤ Real.pi / 4 then
    .chasing
  else if Real.pi / 4 < γ ∧ γ ≤ 3 * Real.pi / 4 then
    .sideLeft
  else if -3 * Real.pi / 4 ≤ γ ∧ γ < -Real.pi / 4 then
    .sideRight
  else
    .contrasting

/-- Definitional unfolding of `classifyImpactAngle`. -/
lemma classifyImpactAngle_def (γ : ℝ) :
    classifyImpactAngle γ =
      if |γ| ≤ Real.pi / 4 then .chasing
      else if Real.pi / 4 < γ ∧ γ ≤ 3 * Real.pi / 4 then .sideLeft
      else if -3 * Real.pi / 4 ≤ γ ∧ γ < -Real.pi / 4 then .sideRight
      else .contrasting :=
  rfl

/-- `classifyImpactAngle γ` equals `CrashType.chasing` if and only if `|γ| ≤ π / 4`. -/
theorem classifyImpactAngle_eq_chasing_iff {γ : ℝ} :
    classifyImpactAngle γ = .chasing ↔ |γ| ≤ Real.pi / 4 := by
  rw [classifyImpactAngle_def]
  split_ifs with h₁ h₂ h₃ <;> simp_all

/-- `classifyImpactAngle γ` equals `CrashType.sideLeft` if and only if `π / 4 < γ ≤ 3π / 4`. -/
theorem classifyImpactAngle_eq_sideLeft_iff {γ : ℝ} :
    classifyImpactAngle γ = .sideLeft ↔ Real.pi / 4 < γ ∧ γ ≤ 3 * Real.pi / 4 := by
  rw [classifyImpactAngle_def]
  split_ifs with h₁ h₂ h₃
  · constructor
    · intro h; cases h
    · intro h; linarith [le_abs_self γ, h.1]
  · exact ⟨fun _ ↦ h₂, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact absurd h h₂
  · constructor
    · intro h; cases h
    · intro h; exact absurd h h₂

/-- `classifyImpactAngle γ` equals `CrashType.sideRight` if and only if `-3π / 4 ≤ γ < -π / 4`. -/
theorem classifyImpactAngle_eq_sideRight_iff {γ : ℝ} :
    classifyImpactAngle γ = .sideRight ↔ -3 * Real.pi / 4 ≤ γ ∧ γ < -Real.pi / 4 := by
  rw [classifyImpactAngle_def]
  split_ifs with h₁ h₂ h₃
  · constructor
    · intro h; cases h
    · intro h; linarith [neg_le_abs γ, h.2]
  · constructor
    · intro h; cases h
    · intro h; linarith [Real.pi_pos, h₂.1, h.2]
  · exact ⟨fun _ ↦ h₃, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact absurd h h₃

/-- `classifyImpactAngle γ` equals `CrashType.contrasting` if and only if `|γ| > 3π / 4`. -/
theorem classifyImpactAngle_eq_contrasting_iff {γ : ℝ} :
    classifyImpactAngle γ = .contrasting ↔ 3 * Real.pi / 4 < |γ| := by
  rw [classifyImpactAngle_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with h₁ h₂ h₃
  · constructor
    · intro h; cases h
    · intro h; linarith
  · constructor
    · intro h; cases h
    · intro h
      rw [abs_of_pos (by linarith [h₂.1])] at h
      linarith [h₂.2]
  · constructor
    · intro h; cases h
    · intro h
      rw [abs_of_neg (by linarith [h₃.2])] at h
      linarith [h₃.1]
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases le_or_gt 0 γ with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at h₁ ⊢
      push Not at h₁ h₂
      exact h₂ h₁
    · rw [abs_of_neg hneg] at h₁ ⊢
      push Not at h₁ h₃
      have hlt : γ < -Real.pi / 4 := by linarith
      have hlt' : γ < -3 * Real.pi / 4 := by
        by_contra hge
        push Not at hge
        exact lt_irrefl _ (lt_of_lt_of_le hlt (h₃ hge))
      linarith

/-- Zero impact angle is classified as a `chasing` crash. -/
@[simp, grind =]
lemma classifyImpactAngle_zero : classifyImpactAngle 0 = .chasing := by
  rw [classifyImpactAngle_eq_chasing_iff, abs_zero]
  linarith [Real.pi_pos]

/-- Impact angle `π / 2` is classified as a `sideLeft` crash. -/
@[simp, grind =]
lemma classifyImpactAngle_pi_div_two : classifyImpactAngle (Real.pi / 2) = .sideLeft := by
  rw [classifyImpactAngle_eq_sideLeft_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> linarith

/-- Impact angle `-π / 2` is classified as a `sideRight` crash. -/
@[simp, grind =]
lemma classifyImpactAngle_neg_pi_div_two : classifyImpactAngle (-Real.pi / 2) = .sideRight := by
  rw [classifyImpactAngle_eq_sideRight_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> linarith

/-- Impact angle `-(π / 2)` is classified as a `sideRight` crash. -/
@[simp, grind =]
lemma classifyImpactAngle_neg_pi_div_two' : classifyImpactAngle (-(Real.pi / 2)) = .sideRight := by
  rw [← neg_div]
  exact classifyImpactAngle_neg_pi_div_two

/-- Impact angle `π` is classified as a `contrasting` (oncoming) crash. -/
@[simp, grind =]
lemma classifyImpactAngle_pi : classifyImpactAngle Real.pi = .contrasting := by
  rw [classifyImpactAngle_eq_contrasting_iff, abs_of_pos Real.pi_pos]
  linarith [Real.pi_pos]

/-! ### Minimum-cluster-size constrained partitions -/

/-- The subset of dataset elements in `S` assigned by `c : ι → Fin k` to cluster `j : Fin k`. -/
def clusterMembers {ι : Type*} {k : ℕ}
    (S : Finset ι) (c : ι → Fin k) (j : Fin k) : Finset ι :=
  S.filter (fun i ↦ c i = j)

/-- Definitional unfolding of `clusterMembers`. -/
lemma clusterMembers_def {ι : Type*} {k : ℕ}
    (S : Finset ι) (c : ι → Fin k) (j : Fin k) :
    clusterMembers S c j = S.filter (fun i ↦ c i = j) :=
  rfl

/-- Membership in `clusterMembers S c j` holds if and only if the element belongs to `S` and is
assigned label `j`. -/
@[simp, grind =]
lemma mem_clusterMembers_iff {ι : Type*} {k : ℕ}
    {S : Finset ι} {c : ι → Fin k} {j : Fin k} {i : ι} :
    i ∈ clusterMembers S c j ↔ i ∈ S ∧ c i = j :=
  Finset.mem_filter

/-- Every cluster cell `clusterMembers S c j` is a subset of `S`. -/
lemma clusterMembers_subset {ι : Type*} {k : ℕ}
    (S : Finset ι) (c : ι → Fin k) (j : Fin k) :
    clusterMembers S c j ⊆ S :=
  Finset.filter_subset _ S

/-- Distinct cluster indices have disjoint member sets in `S`. -/
theorem pairwiseDisjoint_clusterMembers {ι : Type*} {k : ℕ}
    (S : Finset ι) (c : ι → Fin k) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (clusterMembers S c) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (clusterMembers S c j₁) (clusterMembers S c j₂)
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_clusterMembers_iff] at hi₁ hi₂
  exact hne (hi₁.2.symm.trans hi₂.2)

/-- The cluster cardinalities `(clusterMembers S c j).card` sum over `j : Fin k` to `S.card`. -/
theorem sum_card_clusterMembers {ι : Type*} {k : ℕ}
    (S : Finset ι) (c : ι → Fin k) :
    ∑ j : Fin k, (clusterMembers S c j).card = S.card := by
  simpa [clusterMembers_def] using
    (Finset.card_eq_sum_card_fiberwise (f := c) (s := S) (t := Finset.univ)
      (fun i _ ↦ Finset.mem_univ (c i))).symm

/-- Predicate asserting that every cluster `j : Fin k` contains at least `mMin` elements of `S`. -/
def HasMinClusterSize {ι : Type*} {k : ℕ}
    (S : Finset ι) (c : ι → Fin k) (mMin : ℕ) : Prop :=
  ∀ j : Fin k, mMin ≤ (clusterMembers S c j).card

/-- Definitional unfolding of `HasMinClusterSize`. -/
lemma hasMinClusterSize_def {ι : Type*} {k : ℕ}
    (S : Finset ι) (c : ι → Fin k) (mMin : ℕ) :
    HasMinClusterSize S c mMin = (∀ j : Fin k, mMin ≤ (clusterMembers S c j).card) :=
  rfl

/-- Logical characterization of `HasMinClusterSize`. -/
@[simp, grind =]
lemma hasMinClusterSize_iff {ι : Type*} {k : ℕ}
    {S : Finset ι} {c : ι → Fin k} {mMin : ℕ} :
    HasMinClusterSize S c mMin ↔ ∀ j : Fin k, mMin ≤ (clusterMembers S c j).card :=
  Iff.rfl

/-- Minimum cluster cardinality across all `k` clusters (`[NeZero k]`). -/
def minClusterCard {ι : Type*} {k : ℕ} [NeZero k]
    (S : Finset ι) (c : ι → Fin k) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ (clusterMembers S c j).card)

/-- Definitional unfolding of `minClusterCard`. -/
lemma minClusterCard_def {ι : Type*} {k : ℕ} [NeZero k]
    (S : Finset ι) (c : ι → Fin k) :
    minClusterCard S c =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ (clusterMembers S c j).card) :=
  rfl

/-- `minClusterCard S c` is a lower bound on the cardinality of every cluster `j`. -/
lemma minClusterCard_le {ι : Type*} {k : ℕ} [NeZero k]
    (S : Finset ι) (c : ι → Fin k) (j : Fin k) :
    minClusterCard S c ≤ (clusterMembers S c j).card :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- A lower bound `mMin ≤ minClusterCard S c` holds if and only if `HasMinClusterSize S c mMin`. -/
theorem le_minClusterCard_iff_hasMinClusterSize {ι : Type*} {k : ℕ} [NeZero k]
    (S : Finset ι) (c : ι → Fin k) (mMin : ℕ) :
    mMin ≤ minClusterCard S c ↔ HasMinClusterSize S c mMin := by
  rw [minClusterCard_def, Finset.le_inf'_iff, hasMinClusterSize_iff]
  simp

/-- Every `k`-clustering with `[NeZero k]` satisfies `HasMinClusterSize` at `minClusterCard S c`. -/
lemma hasMinClusterSize_minClusterCard {ι : Type*} {k : ℕ} [NeZero k]
    (S : Finset ι) (c : ι → Fin k) :
    HasMinClusterSize S c (minClusterCard S c) :=
  (le_minClusterCard_iff_hasMinClusterSize S c (minClusterCard S c)).mp le_rfl

/-- Cluster-count capacity bound: if a `k`-clustering of `S` has minimum cluster size `mMin`, then
`k * mMin ≤ S.card`. -/
theorem mul_le_card_of_hasMinClusterSize {ι : Type*} {k : ℕ}
    {S : Finset ι} {c : ι → Fin k} {mMin : ℕ}
    (h : HasMinClusterSize S c mMin) :
    k * mMin ≤ S.card := by
  calc
    k * mMin = ∑ _j : Fin k, mMin := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ j : Fin k, (clusterMembers S c j).card :=
      Finset.sum_le_sum (fun j _ ↦ h j)
    _ = S.card := sum_card_clusterMembers S c

/-- Sharp upper bound on the minimum cluster cardinality: for `[NeZero k]`,
`minClusterCard S c ≤ S.card / k`. -/
theorem minClusterCard_le_div {ι : Type*} {k : ℕ} [NeZero k]
    (S : Finset ι) (c : ι → Fin k) :
    minClusterCard S c ≤ S.card / k := by
  rw [Nat.le_div_iff_mul_le (NeZero.pos k), Nat.mul_comm]
  exact mul_le_card_of_hasMinClusterSize (hasMinClusterSize_minClusterCard S c)

/-! ### Silhouette score and cluster separation -/

/-- Mean distance `a(i)` from `i` to all other members of its own cluster
`(clusterMembers S c (c i)).erase i`, returning `0` when no other member exists. -/
noncomputable def intraClusterMeanDist {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) : ℝ :=
  let C := (clusterMembers S c (c i)).erase i
  if C.Nonempty then (∑ j ∈ C, dist (f i) (f j)) / (C.card : ℝ) else 0

/-- Definitional unfolding of `intraClusterMeanDist`. -/
lemma intraClusterMeanDist_def {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    intraClusterMeanDist S f c i =
      let C := (clusterMembers S c (c i)).erase i
      if C.Nonempty then (∑ j ∈ C, dist (f i) (f j)) / (C.card : ℝ) else 0 :=
  rfl

/-- The intra-cluster mean distance `intraClusterMeanDist S f c i` is always nonnegative. -/
theorem intraClusterMeanDist_nonneg {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    0 ≤ intraClusterMeanDist S f c i := by
  rw [intraClusterMeanDist_def]
  dsimp only
  split_ifs with hC
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Minimum mean distance `b(i)` from `i` to any nonempty cluster `l ≠ c i`, returning `0` if no
other nonempty cluster exists. -/
noncomputable def interClusterMinMeanDist {ι X : Type*} {k : ℕ}
    [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) : ℝ :=
  let others := Finset.univ.filter (fun l : Fin k ↦ l ≠ c i ∧ (clusterMembers S c l).Nonempty)
  if h : others.Nonempty then
    others.inf' h (fun l ↦
      (∑ j ∈ clusterMembers S c l, dist (f i) (f j)) / ((clusterMembers S c l).card : ℝ))
  else 0

/-- Definitional unfolding of `interClusterMinMeanDist`. -/
lemma interClusterMinMeanDist_def {ι X : Type*} {k : ℕ}
    [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    interClusterMinMeanDist S f c i =
      let others := Finset.univ.filter (fun l : Fin k ↦ l ≠ c i ∧ (clusterMembers S c l).Nonempty)
      if h : others.Nonempty then
        others.inf' h (fun l ↦
          (∑ j ∈ clusterMembers S c l, dist (f i) (f j)) / ((clusterMembers S c l).card : ℝ))
      else 0 :=
  rfl

/-- The inter-cluster minimum mean distance `interClusterMinMeanDist S f c i` is always
nonnegative. -/
theorem interClusterMinMeanDist_nonneg {ι X : Type*} {k : ℕ}
    [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    0 ≤ interClusterMinMeanDist S f c i := by
  rw [interClusterMinMeanDist_def]
  dsimp only
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro l _
    exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Rousseeuw's pointwise Silhouette value `s(i) = (b(i) - a(i)) / max(a(i), b(i))` for clusters of
size at least `2` when another nonempty cluster exists, and `0` in degenerate cases. -/
noncomputable def silhouettePoint {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) : ℝ :=
  if 2 ≤ (clusterMembers S c (c i)).card ∧
      (Finset.univ.filter (fun l : Fin k ↦ l ≠ c i ∧ (clusterMembers S c l).Nonempty)).Nonempty
  then
    let a := intraClusterMeanDist S f c i
    let b := interClusterMinMeanDist S f c i
    if 0 < max a b then (b - a) / max a b else 0
  else 0

/-- Definitional unfolding of `silhouettePoint`. -/
lemma silhouettePoint_def {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    silhouettePoint S f c i =
      if 2 ≤ (clusterMembers S c (c i)).card ∧
          (Finset.univ.filter (fun l : Fin k ↦ l ≠ c i ∧ (clusterMembers S c l).Nonempty)).Nonempty
      then
        let a := intraClusterMeanDist S f c i
        let b := interClusterMinMeanDist S f c i
        if 0 < max a b then (b - a) / max a b else 0
      else 0 :=
  rfl

/-- Average Silhouette score across a finite dataset `S`, returning `0` when `S` is empty. -/
noncomputable def averageSilhouette {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) : ℝ :=
  if S.Nonempty then (∑ i ∈ S, silhouettePoint S f c i) / (S.card : ℝ) else 0

/-- Definitional unfolding of `averageSilhouette`. -/
lemma averageSilhouette_def {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) :
    averageSilhouette S f c =
      if S.Nonempty then (∑ i ∈ S, silhouettePoint S f c i) / (S.card : ℝ) else 0 :=
  rfl

/-- The average Silhouette score of the empty dataset is `0`. -/
@[simp, grind =]
lemma averageSilhouette_empty {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (f : ι → X) (c : ι → Fin k) :
    averageSilhouette (∅ : Finset ι) f c = 0 := by
  simp [averageSilhouette_def]

/-- Every pointwise Silhouette value lies in `[-1, 1]`. -/
theorem silhouettePoint_mem_Icc {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    silhouettePoint S f c i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [silhouettePoint_def, Set.mem_Icc]
  split_ifs with hcond
  · dsimp only
    set a := intraClusterMeanDist S f c i
    set b := interClusterMinMeanDist S f c i
    split_ifs with hmax
    · have ha : 0 ≤ a := intraClusterMeanDist_nonneg S f c i
      have hb : 0 ≤ b := interClusterMinMeanDist_nonneg S f c i
      have ha_le : a ≤ max a b := le_max_left a b
      have hb_le : b ≤ max a b := le_max_right a b
      exact ⟨(le_div_iff₀ hmax).mpr (by linarith), (div_le_iff₀ hmax).mpr (by linarith)⟩
    · constructor <;> norm_num
  · constructor <;> norm_num

/-- Lower bound `-1 ≤ silhouettePoint S f c i`. -/
lemma neg_one_le_silhouettePoint {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    -1 ≤ silhouettePoint S f c i :=
  (silhouettePoint_mem_Icc S f c i).1

/-- Upper bound `silhouettePoint S f c i ≤ 1`. -/
lemma silhouettePoint_le_one {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) (i : ι) :
    silhouettePoint S f c i ≤ 1 :=
  (silhouettePoint_mem_Icc S f c i).2

/-- The average Silhouette score of any finite dataset lies in `[-1, 1]`. -/
theorem averageSilhouette_mem_Icc {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) :
    averageSilhouette S f c ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [averageSilhouette_def, Set.mem_Icc]
  split_ifs with hS
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    constructor
    · rw [le_div_iff₀ hcard_pos]
      calc
        (-1 : ℝ) * (S.card : ℝ) = ∑ _i ∈ S, (-1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ S, silhouettePoint S f c i :=
          Finset.sum_le_sum (fun i _ ↦ neg_one_le_silhouettePoint S f c i)
    · rw [div_le_iff₀ hcard_pos]
      calc
        ∑ i ∈ S, silhouettePoint S f c i ≤ ∑ _i ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ ↦ silhouettePoint_le_one S f c i)
        _ = 1 * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · constructor <;> norm_num

/-- Lower bound `-1 ≤ averageSilhouette S f c`. -/
lemma neg_one_le_averageSilhouette {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) :
    -1 ≤ averageSilhouette S f c :=
  (averageSilhouette_mem_Icc S f c).1

/-- Upper bound `averageSilhouette S f c ≤ 1`. -/
lemma averageSilhouette_le_one {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    (S : Finset ι) (f : ι → X) (c : ι → Fin k) :
    averageSilhouette S f c ≤ 1 :=
  (averageSilhouette_mem_Icc S f c).2

/-- When `i`'s cluster has at least `2` points, another nonempty cluster exists, `a(i) = 0`, and
`b(i) > 0`, the pointwise Silhouette score attains its maximum value `1`. -/
theorem silhouettePoint_eq_one_of_zero_intra_pos_inter {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    {S : Finset ι} {f : ι → X} {c : ι → Fin k} {i : ι}
    (hCard : 2 ≤ (clusterMembers S c (c i)).card)
    (hOther : (Finset.univ.filter
      (fun l : Fin k ↦ l ≠ c i ∧ (clusterMembers S c l).Nonempty)).Nonempty)
    (hIntra : intraClusterMeanDist S f c i = 0)
    (hInter : 0 < interClusterMinMeanDist S f c i) :
    silhouettePoint S f c i = 1 := by
  rw [silhouettePoint_def]
  simp only [hCard, hOther, and_self, ↓reduceIte, hIntra, max_eq_right hInter.le, hInter, sub_zero,
    div_self hInter.ne']

private lemma exists_other_nonempty_cluster {ι : Type*} {k : ℕ}
    {S : Finset ι} {c : ι → Fin k} (hk : 2 ≤ k) (hMin : HasMinClusterSize S c 2) (j : Fin k) :
    (Finset.univ.filter (fun l : Fin k ↦ l ≠ j ∧ (clusterMembers S c l).Nonempty)).Nonempty := by
  by_cases hj : j.val = 0
  · let l : Fin k := ⟨1, by omega⟩
    have hne : l ≠ j := fun h ↦ by
      have hval := congrArg Fin.val h
      dsimp [l] at hval
      omega
    have hl_nonempty : (clusterMembers S c l).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hMin l))
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne, hl_nonempty⟩⟩
  · let l : Fin k := ⟨0, by omega⟩
    have hne : l ≠ j := fun h ↦ by
      have hval := congrArg Fin.val h
      dsimp [l] at hval
      omega
    have hl_nonempty : (clusterMembers S c l).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hMin l))
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne, hl_nonempty⟩⟩

/-- If `k ≥ 2`, every cluster has size at least `2`, all intra-cluster pairwise distances are `0`,
and all inter-cluster pairwise distances are strictly positive, then `averageSilhouette S f c = 1`.
-/
theorem averageSilhouette_eq_one_of_wellSeparated {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    {S : Finset ι} {f : ι → X} {c : ι → Fin k}
    (hk : 2 ≤ k)
    (hMin : HasMinClusterSize S c 2)
    (hIntra : ∀ i ∈ S, ∀ j ∈ S, c i = c j → dist (f i) (f j) = 0)
    (hInter : ∀ i ∈ S, ∀ j ∈ S, c i ≠ c j → 0 < dist (f i) (f j)) :
    averageSilhouette S f c = 1 := by
  have hS_card : 4 ≤ S.card := by
    have hmul := mul_le_card_of_hasMinClusterSize hMin
    omega
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpt : ∀ i ∈ S, silhouettePoint S f c i = 1 := by
    intro i hi
    have hOther := exists_other_nonempty_cluster hk hMin (c i)
    have ha : intraClusterMeanDist S f c i = 0 := by
      rw [intraClusterMeanDist_def]
      dsimp only
      split_ifs with hC
      · have hsum : ∑ j ∈ (clusterMembers S c (c i)).erase i, dist (f i) (f j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj_mem := (Finset.mem_erase.mp hj).2
          rw [mem_clusterMembers_iff] at hj_mem
          exact hIntra i hi j hj_mem.1 hj_mem.2.symm
        rw [hsum, zero_div]
      · rfl
    have hb : 0 < interClusterMinMeanDist S f c i := by
      rw [interClusterMinMeanDist_def]
      simp only [hOther, ↓reduceDIte, Finset.lt_inf'_iff]
      intro l hl
      rcases (Finset.mem_filter.mp hl).2 with ⟨hl_ne, hl_nonempty⟩
      have hsum_pos : 0 < ∑ j ∈ clusterMembers S c l, dist (f i) (f j) := by
        apply Finset.sum_pos _ hl_nonempty
        intro j hj
        rw [mem_clusterMembers_iff] at hj
        exact hInter i hi j hj.1 (by rw [hj.2]; exact hl_ne.symm)
      have hcard_pos : (0 : ℝ) < ((clusterMembers S c l).card : ℝ) :=
        Nat.cast_pos.mpr hl_nonempty.card_pos
      exact div_pos hsum_pos hcard_pos
    exact silhouettePoint_eq_one_of_zero_intra_pos_inter (hMin (c i)) hOther ha hb
  rw [averageSilhouette_def]
  simp only [hS, ↓reduceIte]
  have hsum : ∑ i ∈ S, silhouettePoint S f c i = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, div_self hcard_ne]

/-- If `k ≥ 2`, every cluster has size at least `2`, and every intra-cluster distance is strictly
smaller than every inter-cluster distance from the same point, then the average Silhouette score is
strictly positive. -/
theorem averageSilhouette_pos_of_strictlySeparated {ι X : Type*} {k : ℕ}
    [DecidableEq ι] [PseudoMetricSpace X]
    {S : Finset ι} {f : ι → X} {c : ι → Fin k}
    (hk : 2 ≤ k)
    (hMin : HasMinClusterSize S c 2)
    (hSep : ∀ i ∈ S, ∀ j ∈ S, ∀ m ∈ S, c i = c j → c i ≠ c m →
      dist (f i) (f j) < dist (f i) (f m)) :
    0 < averageSilhouette S f c := by
  have hS_card : 4 ≤ S.card := by
    have hmul := mul_le_card_of_hasMinClusterSize hMin
    omega
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpt : ∀ i ∈ S, 0 < silhouettePoint S f c i := by
    intro i hi
    have hOther := exists_other_nonempty_cluster hk hMin (c i)
    set C := (clusterMembers S c (c i)).erase i
    have hi_mem : i ∈ clusterMembers S c (c i) := mem_clusterMembers_iff.mpr ⟨hi, rfl⟩
    have hC : C.Nonempty := by
      have hcard : 2 ≤ (clusterMembers S c (c i)).card := hMin (c i)
      have herase : C.card = (clusterMembers S c (c i)).card - 1 :=
        Finset.card_erase_of_mem hi_mem
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀C, hj₀_max⟩ := C.exists_mem_eq_sup' hC (fun j ↦ dist (f i) (f j))
    have hj₀_mem : j₀ ∈ clusterMembers S c (c i) := (Finset.mem_erase.mp hj₀C).2
    rw [mem_clusterMembers_iff] at hj₀_mem
    have ha_le : intraClusterMeanDist S f c i ≤ dist (f i) (f j₀) := by
      rw [intraClusterMeanDist_def]
      simp only [C, hC, ↓reduceIte]
      have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
      rw [div_le_iff₀ hcard_pos]
      calc
        ∑ j ∈ C, dist (f i) (f j) ≤ ∑ _j ∈ C, dist (f i) (f j₀) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← hj₀_max]
          exact Finset.le_sup' (fun j ↦ dist (f i) (f j)) hj
        _ = dist (f i) (f j₀) * (C.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hb_gt : dist (f i) (f j₀) < interClusterMinMeanDist S f c i := by
      rw [interClusterMinMeanDist_def]
      simp only [hOther, ↓reduceDIte, Finset.lt_inf'_iff]
      intro l hl
      rcases (Finset.mem_filter.mp hl).2 with ⟨hl_ne, hl_nonempty⟩
      obtain ⟨m₀, hm₀L, hm₀_min⟩ :=
        (clusterMembers S c l).exists_mem_eq_inf' hl_nonempty (fun m ↦ dist (f i) (f m))
      have hm₀_mem := mem_clusterMembers_iff.mp hm₀L
      have hlt_m₀ : dist (f i) (f j₀) < dist (f i) (f m₀) :=
        hSep i hi j₀ hj₀_mem.1 m₀ hm₀_mem.1 hj₀_mem.2.symm (by rw [hm₀_mem.2]; exact hl_ne.symm)
      have hcard_pos : (0 : ℝ) < ((clusterMembers S c l).card : ℝ) :=
        Nat.cast_pos.mpr hl_nonempty.card_pos
      rw [lt_div_iff₀ hcard_pos]
      calc
        dist (f i) (f j₀) * ((clusterMembers S c l).card : ℝ)
          < dist (f i) (f m₀) * ((clusterMembers S c l).card : ℝ) :=
            mul_lt_mul_of_pos_right hlt_m₀ hcard_pos
        _ = ∑ _m ∈ clusterMembers S c l, dist (f i) (f m₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ clusterMembers S c l, dist (f i) (f m) := by
            apply Finset.sum_le_sum
            intro m hm
            rw [← hm₀_min]
            exact Finset.inf'_le (fun m ↦ dist (f i) (f m)) hm
    have ha_nonneg : 0 ≤ intraClusterMeanDist S f c i := intraClusterMeanDist_nonneg S f c i
    have hb_pos : 0 < interClusterMinMeanDist S f c i :=
      lt_of_le_of_lt (le_trans ha_nonneg ha_le) hb_gt
    have hmax_pos : 0 < max (intraClusterMeanDist S f c i) (interClusterMinMeanDist S f c i) :=
      lt_of_lt_of_le hb_pos (le_max_right _ _)
    have hcard_ci : 2 ≤ (clusterMembers S c (c i)).card := hMin (c i)
    rw [silhouettePoint_def]
    simp only [hcard_ci, hOther, and_self, ↓reduceIte, hmax_pos]
    exact div_pos (sub_pos.mpr (lt_of_le_of_lt ha_le hb_gt)) hmax_pos
  rw [averageSilhouette_def]
  simp only [hS, ↓reduceIte]
  exact div_pos (Finset.sum_pos hpt hS) (Nat.cast_pos.mpr hS.card_pos)

/-- Concrete four-point planar crash-feature configuration `Fin 4 → EuclideanSpace ℝ (Fin 2)`
partitioned into two clusters of size `2` whose feature vectors are pairwise distinct and achieve a
strictly positive average Silhouette score. -/
theorem exists_crashClustering_witness :
    ∃ (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) (c : Fin 4 → Fin 2),
      Function.Injective f ∧
      HasMinClusterSize Finset.univ c 2 ∧
      0 < averageSilhouette Finset.univ f c := by
  let t : Fin 4 → ℝ := ![0, 1, 10, 11]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
  let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ t i • u
  let c : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hu_pos : 0 < ‖u‖ := by
    rw [norm_pos_iff]
    intro hu0
    have h0 : u 0 = 0 := by simp [hu0]
    norm_num [u] at h0
  have hdist : ∀ i j : Fin 4, dist (f i) (f j) = |t i - t j| * ‖u‖ := by
    intro i j
    rw [dist_eq_norm]
    change ‖t i • u - t j • u‖ = |t i - t j| * ‖u‖
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hinj : Function.Injective f := by
    intro i j hij
    have hd : dist (f i) (f j) = 0 := by rw [hij, dist_self]
    rw [hdist, mul_eq_zero] at hd
    have hsub : |t i - t j| = 0 := hd.resolve_right hu_pos.ne'
    have hteq : t i = t j := sub_eq_zero.mp (abs_eq_zero.mp hsub)
    fin_cases i <;> fin_cases j <;> simp [t] at hteq ⊢
  have hMin : HasMinClusterSize Finset.univ c 2 := by
    rw [hasMinClusterSize_iff]
    intro j
    fin_cases j <;> decide
  have hPos : 0 < averageSilhouette Finset.univ f c := by
    apply averageSilhouette_pos_of_strictlySeparated (by decide : 2 ≤ 2) hMin
    intro i _ j _ m _ hij him
    rw [hdist, hdist]
    apply mul_lt_mul_of_pos_right _ hu_pos
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [c] at hij him <;> norm_num [t]
  exact ⟨f, c, hinj, hMin, hPos⟩

end Papers.arxiv_2409_10669
