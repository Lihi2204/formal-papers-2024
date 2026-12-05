module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhakim Abdellaoui, Loubna Benabbou,
   Issmail El Hallaoui, "Towards a connection between the capacitated vehicle routing problem
   and the constrained centroid-based clustering", arXiv:2403.14013,
   https://arxiv.org/abs/2403.14013. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_14013.StrictCentroid

/-!
# Strict Centroid Counterexamples and Benchmark Instance `I*` Optimality

Formalizes the concrete geometric witnesses, counterexamples, and global CVRP optimality results
for Sections 4.1–4.2 of *Towards a connection between the capacitated vehicle routing problem and
the constrained centroid-based clustering* (`arXiv:2403.14013v1`, 2024-03-20) under standard Lean
axioms:

1. **Three-cluster equidistance and squared-margin counterexamples**:
   - `exists_strictCentroid_equidistant_third`: 3-cluster configuration where `IsStrictCentroid`
     holds at `0` while a customer in `S 1` is equidistant from `μ 0` and `μ 2`.
   - `exists_squared_beta_counterexample`: well-posed 2-customer CVRP instance showing that
     bounding Euclidean perturbation distance by the squared gap
     $\beta_{\mathrm{sq}} = F_2(\mu_0) - F_2(\mu_1)$ reverses nearest-centroid assignment.
2. **Instance $I^*$ exploration rectangles, strict centroids, and global SPP optimality**:
   - `iStarCVRPCentroids`, `iStarCCBCCentroids`, `iStarDepotCVRPCentroids`,
     `iStarDepotCCBCCentroids`, `iStar_explorationRect_violates_customer2`, and
     `iStar_depotExplorationRect_contains_strict_optimal`.
   - `iStar_shifted_centroids_strict` and `iStar_nearestCentroid_closer_than_shifted`.
   - `iStarCVRPClusters_isOptimalCVRPClusters`: global SPP optimality of `iStarCVRPClusters` on
     `iStarInstance` via sublist walk-cost monotonicity and Set-Partitioning LP duality.
   - `iStar_theorem1_witness`: intended-domain instantiation of
     `theorem1_infinite_nonneg_optimal_centroids` on `iStarInstance`.

## Main declarations

- `Papers.arxiv_2403_14013.exists_strictCentroid_equidistant_third`,
  `exists_squared_beta_counterexample`
- `Papers.arxiv_2403_14013.iStarCVRPCentroids`, `iStarCCBCCentroids`,
  `iStarDepotCVRPCentroids`, `iStarDepotCCBCCentroids`,
  `iStar_explorationRect_violates_customer2`,
  `iStar_depotExplorationRect_contains_strict_optimal`
- `Papers.arxiv_2403_14013.iStar_shifted_centroids_strict`,
  `iStar_nearestCentroid_closer_than_shifted`
- `Papers.arxiv_2403_14013.iStarCVRPClusters_isOptimalCVRPClusters`, `iStar_theorem1_witness`

## Source correspondence

- `paper.tex`:
  - Section 4.1, Table 5, $\mathcal{RC}_0, \mathcal{RC}_1$, and Eqs. (21)–(25):
    `iStar_explorationRect_violates_customer2`,
    `iStar_depotExplorationRect_contains_strict_optimal`,
    `iStar_shifted_centroids_strict`, `iStar_nearestCentroid_closer_than_shifted`.
  - Section 4.2, Definition 1 (Eq. (29)) and Theorem 1:
    `exists_strictCentroid_equidistant_third`, `exists_squared_beta_counterexample`,
    `iStarCVRPClusters_isOptimalCVRPClusters`, `iStar_theorem1_witness`.
-/

public section

open Finset Function
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_14013

private lemma dist_lt_of_coord_sq_lt {p q r : EuclideanSpace ℝ (Fin 2)}
    (h : (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 <
         (xCoord p - xCoord r) ^ 2 + (yCoord p - yCoord r) ^ 2) :
    dist p q < dist p r := by
  rw [← dist_sq_eq_sq_add_sq, ← dist_sq_eq_sq_add_sq] at h
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := p) (y := r)]

private lemma dist_le_of_coord_sq_le {p q r : EuclideanSpace ℝ (Fin 2)}
    (h : (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 ≤
         (xCoord p - xCoord r) ^ 2 + (yCoord p - yCoord r) ^ 2) :
    dist p q ≤ dist p r := by
  rw [← dist_sq_eq_sq_add_sq, ← dist_sq_eq_sq_add_sq] at h
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := p) (y := r)]

/-! ### Counterexamples on Strict Centroids and Squared Perturbation Margins -/

section Counterexamples

/-- Three-cluster witness where `IsStrictCentroid` holds at `0` while a customer in `S 1` is
equidistant from `μ 0` and a third centroid `μ 2`. -/
theorem exists_strictCentroid_equidistant_third :
    ∃ (coords : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (S : Fin 3 → Finset (Fin 3)) (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      IsClusteringFeasible 3 3 S ∧
      IsCentroidAssignmentFeasible coords S μ ∧
      IsStrictCentroid coords S μ 0 ∧
      dist (coords 2) (μ 0) = dist (coords 2) (μ 2) := by
  let coords : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![mkPoint 0 0, mkPoint (-2) 0, mkPoint 0 1, mkPoint 2 0]
  let S : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {2}]
  let μ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![mkPoint (-2) 0, mkPoint 0 1, mkPoint 2 0]
  refine ⟨coords, S, μ, (isClusteringFeasible_iff 3 3 S).mpr ⟨by ext i; fin_cases i <;> decide,
      fun a _ b _ hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide⟩,
    (isCentroidAssignmentFeasible_iff coords S μ).mpr fun k j hj k' ↦ ?_,
    (isStrictCentroid_iff coords S μ 0).mpr ⟨fun i hi k hk ↦ ?_, fun k hk j hj ↦ ?_⟩, ?_⟩
  · fin_cases k <;> fin_cases j <;> simp [S] at hj <;> fin_cases k' <;>
      apply dist_le_of_coord_sq_le <;> simp [coords, μ] <;> norm_num
  · fin_cases i <;> simp [S] at hi
    fin_cases k
    · exact absurd rfl hk
    · apply dist_lt_of_coord_sq_lt; simp [coords, μ]; norm_num
    · apply dist_lt_of_coord_sq_lt; simp [coords, μ]; norm_num
  · fin_cases k
    · exact absurd rfl hk
    · fin_cases j <;> simp [S] at hj
      apply dist_lt_of_coord_sq_lt; simp [coords, μ]; norm_num
    · fin_cases j <;> simp [S] at hj
      apply dist_lt_of_coord_sq_lt; simp [coords, μ]
  · simp [coords, μ]

/-- Well-posed counterexample showing that $d(\mu^\alpha, \mu_0) < \beta_{\mathrm{sq}}$ with
squared gap $\beta_{\mathrm{sq}} = d(c_2, \mu_0)^2 - d(c_2, \mu_1)^2$ can reverse customer $c_2$'s
nearest-centroid assignment. -/
theorem exists_squared_beta_counterexample :
    ∃ (inst : CVRPInstance 2) (S : Fin 2 → Finset (Fin 2))
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α : ℝ),
      IsWellPosed inst ∧
      IsCCBCFeasible inst 2 S ∧
      IsStrictCentroid inst.coords S μ 0 ∧
      0 < α ∧ α < 1 ∧
      let βSq : ℝ := dist (inst.coords 2) (μ 0) ^ 2 - dist (inst.coords 2) (μ 1) ^ 2
      let μAlpha : EuclideanSpace ℝ (Fin 2) := α • μ 0 + (1 - α) • μ 1
      dist μAlpha (μ 0) < βSq ∧
      dist (inst.coords 2) μAlpha ^ 2 < dist (inst.coords 2) (μ 1) ^ 2 := by
  let inst : CVRPInstance 2 :=
    { coords := ![mkPoint 0 1, mkPoint 0 0, mkPoint 8 0]
      demand := ![0, 1, 1], capacity := 2, numVehicles := 2 }
  let S : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![mkPoint 0 0, mkPoint 10 0]
  have hwp : IsWellPosed inst := by
    rw [isWellPosed_iff]
    refine ⟨rfl, fun i ↦ by fin_cases i <;> norm_num [inst], by norm_num [inst],
      fun i ↦ by fin_cases i <;> norm_num [inst]⟩
  have hccbc : IsCCBCFeasible inst 2 S := by
    rw [isCCBCFeasible_iff, isClusteringFeasible_iff]
    refine ⟨⟨by ext i; fin_cases i <;> decide,
      fun a _ b _ hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide⟩,
      fun k ↦ by rw [clusterDemand_def]; fin_cases k <;> norm_num [S, inst]⟩
  have hμa : (1 / 4 : ℝ) • μ 0 + (1 - 1 / 4 : ℝ) • μ 1 = mkPoint (15 / 2) 0 := by
    rw [eq_iff_xCoord_yCoord]; simp [μ]; norm_num
  refine ⟨inst, S, μ, 1 / 4, hwp, hccbc,
    (isStrictCentroid_iff inst.coords S μ 0).mpr ⟨fun i hi k hk ↦ ?_, fun k hk j hj ↦ ?_⟩,
    by norm_num, by norm_num, ?_, ?_⟩
  · fin_cases i <;> simp [S] at hi
    fin_cases k
    · exact absurd rfl hk
    · apply dist_lt_of_coord_sq_lt; simp [inst, μ]
  · fin_cases k
    · exact absurd rfl hk
    · fin_cases j <;> simp [S] at hj
      apply dist_lt_of_coord_sq_lt; simp [inst, μ]; norm_num
  · rw [hμa, show μ 0 = mkPoint 0 0 from rfl, dist_mkPoint, dist_sq_eq_sq_add_sq,
      dist_sq_eq_sq_add_sq]
    simp only [inst, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      xCoord_mkPoint, yCoord_mkPoint]
    rw [show (15 / 2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = (15 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hμa, dist_sq_eq_sq_add_sq, dist_sq_eq_sq_add_sq]
    simp [inst, μ]; norm_num

end Counterexamples

/-! ### Instance `I*` Optimality, Exploration Rectangles, and Strict-Centroid Witnesses -/

section IStarStrictCentroid

/-- Arithmetic centroids $\mu_0^v = (2, 3)$ and $\mu_1^v = (2, 5)$ of `iStarCVRPClusters`. -/
noncomputable def iStarCVRPCentroids : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ clusterCentroid iStarInstance.coords (iStarCVRPClusters k)

lemma iStarCVRPCentroids_def :
    iStarCVRPCentroids = fun k ↦ clusterCentroid iStarInstance.coords (iStarCVRPClusters k) := by
  unfold iStarCVRPCentroids; exact Eq.refl _

/-- Arithmetic centroids $\mu_0^c = (5/2, 3)$ and $\mu_1^c = (3/2, 6)$ of `iStarCCBCClusters`. -/
noncomputable def iStarCCBCCentroids : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ clusterCentroid iStarInstance.coords (iStarCCBCClusters k)

lemma iStarCCBCCentroids_def :
    iStarCCBCCentroids = fun k ↦ clusterCentroid iStarInstance.coords (iStarCCBCClusters k) := by
  unfold iStarCCBCCentroids; exact Eq.refl _

lemma iStarCVRPCentroids_zero : iStarCVRPCentroids 0 = mkPoint 2 3 := by
  have h := iStarCVRPClusters_centroids_and_withinss
  rw [iStarCVRPCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  exact ⟨h.1, h.2.1⟩

lemma iStarCVRPCentroids_one : iStarCVRPCentroids 1 = mkPoint 2 5 := by
  have h := iStarCVRPClusters_centroids_and_withinss
  rw [iStarCVRPCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  exact ⟨h.2.2.1, h.2.2.2.1⟩

lemma iStarCCBCCentroids_zero : iStarCCBCCentroids 0 = mkPoint (5 / 2) 3 := by
  have h := iStarCCBCClusters_centroids_and_withinss
  rw [iStarCCBCCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  exact ⟨h.1, h.2.1⟩

lemma iStarCCBCCentroids_one : iStarCCBCCentroids 1 = mkPoint (3 / 2) 6 := by
  have h := iStarCCBCClusters_centroids_and_withinss
  rw [iStarCCBCCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- Every pair $(\mu_0, \mu_1)$ drawn from the bounding exploration rectangles between
`iStarCVRPCentroids` and `iStarCCBCCentroids` places customer `coords 2 = (3, 3)` strictly closer
to $\mu_0$ than to $\mu_1$, so `![μ₀, μ₁]` cannot induce `iStarCVRPClusters`. -/
theorem iStar_explorationRect_violates_customer2
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)}
    (h₀ : μ₀ ∈ explorationRect (iStarCVRPCentroids 0) (iStarCCBCCentroids 0))
    (h₁ : μ₁ ∈ explorationRect (iStarCVRPCentroids 1) (iStarCCBCCentroids 1)) :
    dist (iStarInstance.coords 2) μ₀ < dist (iStarInstance.coords 2) μ₁ ∧
    ¬ IsCentroidAssignmentFeasible iStarInstance.coords iStarCVRPClusters ![μ₀, μ₁] := by
  rw [mem_explorationRect_iff, iStarCVRPCentroids_zero, iStarCCBCCentroids_zero] at h₀
  rw [mem_explorationRect_iff, iStarCVRPCentroids_one, iStarCCBCCentroids_one] at h₁
  simp only [xCoord_mkPoint, yCoord_mkPoint] at h₀ h₁
  have hx0_lo : (2 : ℝ) ≤ xCoord μ₀ := by linarith [min_eq_left (by norm_num : (2 : ℝ) ≤ 5 / 2)]
  have hx0_hi : xCoord μ₀ ≤ 5 / 2 := by linarith [max_eq_right (by norm_num : (2 : ℝ) ≤ 5 / 2)]
  have hy0_eq : yCoord μ₀ = 3 := by linarith [min_self (3 : ℝ), max_self (3 : ℝ)]
  have hx1_hi : xCoord μ₁ ≤ 2 := by linarith [max_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 2)]
  have hy1_lo : (5 : ℝ) ≤ yCoord μ₁ := by linarith [min_eq_left (by norm_num : (5 : ℝ) ≤ 6)]
  have hlt : dist (iStarInstance.coords 2) μ₀ < dist (iStarInstance.coords 2) μ₁ := by
    apply dist_lt_of_coord_sq_lt
    rw [iStarInstance_coords_eq]; simp; nlinarith
  refine ⟨hlt, fun hfeas ↦ ?_⟩
  rw [isCentroidAssignmentFeasible_iff] at hfeas
  have hle := hfeas 1 1 (by simp [iStarCVRPClusters_one]) 0
  have hj2 : (1 : Fin 4).succ = 2 := rfl
  rw [hj2] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

private lemma strict_fin2_on_iStar (μ : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (d1 : dist (iStarInstance.coords 1) (μ 0) < dist (iStarInstance.coords 1) (μ 1))
    (d2 : dist (iStarInstance.coords 2) (μ 1) < dist (iStarInstance.coords 2) (μ 0))
    (d3 : dist (iStarInstance.coords 3) (μ 1) < dist (iStarInstance.coords 3) (μ 0))
    (d4 : dist (iStarInstance.coords 4) (μ 1) < dist (iStarInstance.coords 4) (μ 0)) :
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μ 0 ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μ 1 ∧
    IsCentroidAssignmentFeasible iStarInstance.coords iStarCVRPClusters μ := by
  have hs0 : IsStrictCentroid iStarInstance.coords iStarCVRPClusters μ 0 := by
    rw [isStrictCentroid_iff]
    refine ⟨fun i hi k hk ↦ ?_, fun k hk j hj ↦ ?_⟩
    · fin_cases k
      · exact absurd rfl hk
      · fin_cases i <;> simp [iStarCVRPClusters_zero] at hi; exact d1
    · fin_cases k
      · exact absurd rfl hk
      · fin_cases j <;> simp [iStarCVRPClusters_one] at hj
        · exact d2
        · exact d3
        · exact d4
  have hs1 : IsStrictCentroid iStarInstance.coords iStarCVRPClusters μ 1 := by
    rw [isStrictCentroid_iff]
    refine ⟨fun i hi k hk ↦ ?_, fun k hk j hj ↦ ?_⟩
    · fin_cases k
      · fin_cases i <;> simp [iStarCVRPClusters_one] at hi
        · exact d2
        · exact d3
        · exact d4
      · exact absurd rfl hk
    · fin_cases k
      · fin_cases j <;> simp [iStarCVRPClusters_zero] at hj; exact d1
      · exact absurd rfl hk
  refine ⟨hs0, hs1, (isCentroidAssignmentFeasible_iff _ _ _).mpr fun k j hj k' ↦ ?_⟩
  by_cases heq : k' = k
  · subst heq; exact le_rfl
  · fin_cases k
    · exact ((isStrictCentroid_iff _ _ _ _).mp hs0).1 j hj k' heq |>.le
    · exact ((isStrictCentroid_iff _ _ _ _).mp hs1).1 j hj k' heq |>.le

/-- Depot-inclusive arithmetic centroid of `insert 0 (S.image Fin.succ)` on `Fin (n + 1)`,
modeling Section 4.1's convention (`paper.tex`, line 644) that every cluster contains depot `0`. -/
noncomputable def depotClusterCentroid {n : ℕ} (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  (insert (0 : Fin (n + 1)) (S.image Fin.succ)).centroid ℝ coords

lemma depotClusterCentroid_def {n : ℕ} (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Finset (Fin n)) :
    depotClusterCentroid coords S =
      (insert (0 : Fin (n + 1)) (S.image Fin.succ)).centroid ℝ coords := by
  unfold depotClusterCentroid; exact Eq.refl _

private lemma depotClusterCentroid_coords_eq {n : ℕ}
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin n)) :
    let T : Finset (Fin (n + 1)) := insert 0 (S.image Fin.succ)
    xCoord (depotClusterCentroid coords S) = (∑ p ∈ T, xCoord (coords p)) / (T.card : ℝ) ∧
    yCoord (depotClusterCentroid coords S) = (∑ p ∈ T, yCoord (coords p)) / (T.card : ℝ) := by
  intro T
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have h := T.centroid_vsub_eq_smul_sum_vsub ℝ hT (p := coords) 0
  simp only [vsub_eq_sub, sub_zero] at h
  rw [← depotClusterCentroid_def] at h
  have hx := congrArg xCoord h
  have hy := congrArg yCoord h
  simp only [xCoord_def, yCoord_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, div_eq_inv_mul] at hx hy ⊢
  exact ⟨hx, hy⟩

/-- Depot-inclusive arithmetic centroids $\tilde{\mu}_0^v = (3/2, 2)$ and
$\tilde{\mu}_1^v = (7/4, 4)$ of `iStarCVRPClusters` when depot $P_0 = (1, 1)$ is included in each
cluster. -/
noncomputable def iStarDepotCVRPCentroids : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ depotClusterCentroid iStarInstance.coords (iStarCVRPClusters k)

lemma iStarDepotCVRPCentroids_def :
    iStarDepotCVRPCentroids =
      fun k ↦ depotClusterCentroid iStarInstance.coords (iStarCVRPClusters k) := by
  unfold iStarDepotCVRPCentroids; exact Eq.refl _

/-- Depot-inclusive arithmetic centroids $\tilde{\mu}_0^c = (2, 7/3)$ and
$\tilde{\mu}_1^c = (4/3, 13/3)$ of `iStarCCBCClusters` when depot $P_0 = (1, 1)$ is included in each
cluster. -/
noncomputable def iStarDepotCCBCCentroids : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ depotClusterCentroid iStarInstance.coords (iStarCCBCClusters k)

lemma iStarDepotCCBCCentroids_def :
    iStarDepotCCBCCentroids =
      fun k ↦ depotClusterCentroid iStarInstance.coords (iStarCCBCClusters k) := by
  unfold iStarDepotCCBCCentroids; exact Eq.refl _

lemma iStarDepotCVRPCentroids_zero : iStarDepotCVRPCentroids 0 = mkPoint (3 / 2) 2 := by
  have ⟨hx, hy⟩ := depotClusterCentroid_coords_eq iStarInstance.coords (iStarCVRPClusters 0)
  have hset : insert (0 : Fin 5) ((iStarCVRPClusters 0).image Fin.succ) = {0, 1} := by
    rw [iStarCVRPClusters_zero]; decide
  rw [iStarDepotCVRPCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  dsimp only at hx hy ⊢
  rw [hx, hy, hset, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1),
    Finset.card_pair (by decide : (0 : Fin 5) ≠ 1), iStarInstance_coords_eq]
  norm_num

lemma iStarDepotCVRPCentroids_one : iStarDepotCVRPCentroids 1 = mkPoint (7 / 4) 4 := by
  have ⟨hx, hy⟩ := depotClusterCentroid_coords_eq iStarInstance.coords (iStarCVRPClusters 1)
  have hset : insert (0 : Fin 5) ((iStarCVRPClusters 1).image Fin.succ) = {0, 2, 3, 4} := by
    rw [iStarCVRPClusters_one]; decide
  have hcard : ({0, 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide
  rw [iStarDepotCVRPCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  dsimp only at hx hy ⊢
  rw [hx, hy, hset, hcard,
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4),
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), iStarInstance_coords_eq]
  norm_num

lemma iStarDepotCCBCCentroids_zero : iStarDepotCCBCCentroids 0 = mkPoint 2 (7 / 3) := by
  have ⟨hx, hy⟩ := depotClusterCentroid_coords_eq iStarInstance.coords (iStarCCBCClusters 0)
  have hset : insert (0 : Fin 5) ((iStarCCBCClusters 0).image Fin.succ) = {0, 1, 2} := by
    rw [iStarCCBCClusters_zero]; decide
  have hcard : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  rw [iStarDepotCCBCCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  dsimp only at hx hy ⊢
  rw [hx, hy, hset, hcard,
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2),
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2), iStarInstance_coords_eq]
  norm_num

lemma iStarDepotCCBCCentroids_one : iStarDepotCCBCCentroids 1 = mkPoint (4 / 3) (13 / 3) := by
  have ⟨hx, hy⟩ := depotClusterCentroid_coords_eq iStarInstance.coords (iStarCCBCClusters 1)
  have hset : insert (0 : Fin 5) ((iStarCCBCClusters 1).image Fin.succ) = {0, 3, 4} := by
    rw [iStarCCBCClusters_one]; decide
  have hcard : ({0, 3, 4} : Finset (Fin 5)).card = 3 := by decide
  rw [iStarDepotCCBCCentroids_def, eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]
  dsimp only at hx hy ⊢
  rw [hx, hy, hset, hcard,
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4),
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), iStarInstance_coords_eq]
  norm_num

/-- Whereas the arithmetic centroids `iStarCVRPCentroids` place customer `coords 2` closer to
`iStarCVRPCentroids 0` than to `iStarCVRPCentroids 1`, the shifted centroids
`((1, 2), (3, 5))` in $\mathbb{R}_{\ge 0}^2$ are strict at both clusters `0` and `1`. -/
theorem iStar_shifted_centroids_strict :
    let μStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![mkPoint 1 2, mkPoint 3 5]
    IsNonnegCentroidAssignmentFeasible iStarInstance.coords iStarCVRPClusters μStar ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μStar 0 ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μStar 1 ∧
    dist (iStarInstance.coords 2) (iStarCVRPCentroids 0) <
      dist (iStarInstance.coords 2) (iStarCVRPCentroids 1) := by
  intro μStar
  have ⟨hs0, hs1, hfeas⟩ := strict_fin2_on_iStar μStar
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μStar]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μStar]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μStar]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μStar]; norm_num))
  refine ⟨(isNonnegCentroidAssignmentFeasible_iff _ _ _).mpr ⟨hfeas, fun k ↦ ?_⟩, hs0, hs1,
    dist_lt_of_coord_sq_lt ?_⟩
  · fin_cases k <;> norm_num [μStar, xCoord_mkPoint, yCoord_mkPoint]
  · rw [iStarCVRPCentroids_zero, iStarCVRPCentroids_one, iStarInstance_coords_eq]
    simp; norm_num

/-- On instance $I^*$, the nonnegative strict centroid pair `((7/4, 5/2), (9/4, 4))` induces
`iStarCVRPClusters` while achieving strictly smaller `nearestCentroidObj` to
`iStarCCBCCentroids` than `((1, 2), (3, 5))`. -/
theorem iStar_nearestCentroid_closer_than_shifted :
    let μNear : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![mkPoint (7 / 4) (5 / 2), mkPoint (9 / 4) 4]
    let μStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![mkPoint 1 2, mkPoint 3 5]
    IsNonnegCentroidAssignmentFeasible iStarInstance.coords iStarCVRPClusters μNear ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μNear 0 ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μNear 1 ∧
    nearestCentroidObj μNear iStarCCBCCentroids <
      nearestCentroidObj μStar iStarCCBCCentroids := by
  intro μNear μStar
  have ⟨hs0, hs1, hfeas⟩ := strict_fin2_on_iStar μNear
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μNear]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μNear]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μNear]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μNear]; norm_num))
  refine ⟨(isNonnegCentroidAssignmentFeasible_iff _ _ _).mpr ⟨hfeas, fun k ↦ ?_⟩, hs0, hs1, ?_⟩
  · fin_cases k <;> norm_num [μNear, xCoord_mkPoint, yCoord_mkPoint]
  · simp only [nearestCentroidObj_eq_coord_sum, Fin.sum_univ_two, iStarCCBCCentroids_zero,
      iStarCCBCCentroids_one, μNear, μStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      xCoord_mkPoint, yCoord_mkPoint]
    norm_num

/-! #### Sublist Walk Monotonicity and Global SPP Optimality on `I*` -/

private lemma dist_add_walkListCost_cons_le {n : ℕ}
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ∀ (m' : List (Fin (n + 1))) (c a b : Fin (n + 1)) (t : List (Fin (n + 1))),
      List.Sublist (b :: t) (c :: m') →
      dist (coords a) (coords b) + walkListCost coords (b :: t) ≤
        dist (coords a) (coords c) + walkListCost coords (c :: m')
  | [], c, a, b, t, h => by
    rcases h with _ | ⟨_, h'⟩ | ⟨_, h'⟩
    · cases h'
    · cases h'; exact le_rfl
  | d :: m'', c, a, b, t, h => by
    rw [walkListCost_cons_cons]
    rcases h with _ | ⟨_, h'⟩ | ⟨_, h'⟩
    · linarith [dist_add_walkListCost_cons_le coords m'' d c b t h',
        dist_triangle (coords a) (coords c) (coords b)]
    · cases t with
      | nil =>
        rw [walkListCost_singleton, add_zero]
        linarith [dist_nonneg (x := coords c) (y := coords d),
          walkListCost_nonneg coords (d :: m'')]
      | cons b' t' =>
        rw [walkListCost_cons_cons]
        linarith [dist_add_walkListCost_cons_le coords m'' d c b' t' h']

private lemma walkListCost_le_of_sublist {n : ℕ}
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {s m : List (Fin (n + 1))} (h : List.Sublist s m) :
    walkListCost coords s ≤ walkListCost coords m := by
  induction h with
  | slnil => exact le_rfl
  | @cons s m' c _ ih =>
    refine ih.trans ?_
    cases m' with
    | nil => simp
    | cons d m'' =>
      rw [walkListCost_cons_cons]
      linarith [dist_nonneg (x := coords c) (y := coords d)]
  | @cons_cons s' m' c h' _ =>
    cases s' with
    | nil => simp [walkListCost_nonneg]
    | cons b t =>
      cases m' with
      | nil => cases h'
      | cons d m'' =>
        rw [walkListCost_cons_cons, walkListCost_cons_cons]
        exact dist_add_walkListCost_cons_le coords m'' d c b t h'

private lemma routeCost_le_of_sublist {n : ℕ} (inst : CVRPInstance n)
    {s : List (Fin n)} {r : Route n} (h : List.Sublist s r.customers) :
    routeCost inst ⟨s⟩ ≤ routeCost inst r := by
  rw [routeCost_def, routeCost_def, Route.toFullWalk_def, Route.toFullWalk_def]
  exact walkListCost_le_of_sublist inst.coords
    (List.Sublist.cons_cons 0 ((h.map Fin.succ).append_right [0]))

private lemma routeDemand_le_of_sublist {n : ℕ} {inst : CVRPInstance n} (hwp : IsWellPosed inst)
    {s : List (Fin n)} {r : Route n} (h : List.Sublist s r.customers) :
    routeDemand inst ⟨s⟩ ≤ routeDemand inst r := by
  rw [isWellPosed_iff] at hwp
  rw [routeDemand_def, routeDemand_def]
  suffices ∀ {l₁ l₂ : List (Fin n)}, List.Sublist l₁ l₂ →
      (l₁.map fun i ↦ inst.demand i.succ).sum ≤ (l₂.map fun i ↦ inst.demand i.succ).sum from
    this h
  intro l₁ l₂ hsub
  induction hsub with
  | slnil => exact le_rfl
  | @cons l₁ l₂ c _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hwp.2.1 c.succ, ih]
  | @cons_cons l₁ l₂ c _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih]

private lemma pair_sublist_of_mem {α : Type*} :
    ∀ {l : List α} {u v : α}, u ∈ l → v ∈ l → u ≠ v →
      List.Sublist [u, v] l ∨ List.Sublist [v, u] l
  | [], _, _, hu, _, _ => nomatch hu
  | x :: t, u, v, hu, hv, hne => by
    rcases List.mem_cons.mp hu with rfl | hut
    · rcases List.mem_cons.mp hv with rfl | hvt
      · exact absurd rfl hne
      · exact Or.inl (List.Sublist.cons_cons u (List.singleton_sublist.mpr hvt))
    · rcases List.mem_cons.mp hv with rfl | hvt
      · exact Or.inr (List.Sublist.cons_cons v (List.singleton_sublist.mpr hut))
      · exact (pair_sublist_of_mem hut hvt hne).imp (List.Sublist.cons x) (List.Sublist.cons x)

private lemma triple_sublist_of_mem {α : Type*} :
    ∀ {l : List α} {u v w : α}, u ∈ l → v ∈ l → w ∈ l → u ≠ v → u ≠ w → v ≠ w →
      ∃ s ∈ ([[u, v, w], [u, w, v], [v, u, w], [v, w, u], [w, u, v], [w, v, u]] : List (List α)),
        List.Sublist s l
  | [], _, _, _, hu, _, _, _, _, _ => nomatch hu
  | x :: t, u, v, w, hu, hv, hw, huv, huw, hvw => by
    rcases List.mem_cons.mp hu with rfl | hut
    · rcases pair_sublist_of_mem ((List.mem_cons.mp hv).resolve_left huv.symm)
          ((List.mem_cons.mp hw).resolve_left huw.symm) hvw with h | h
      · exact ⟨[u, v, w], by simp, List.Sublist.cons_cons u h⟩
      · exact ⟨[u, w, v], by simp, List.Sublist.cons_cons u h⟩
    · rcases List.mem_cons.mp hv with rfl | hvt
      · have hwt : w ∈ t := (List.mem_cons.mp hw).resolve_left hvw.symm
        rcases pair_sublist_of_mem hut hwt huw with h | h
        · exact ⟨[v, u, w], by simp, List.Sublist.cons_cons v h⟩
        · exact ⟨[v, w, u], by simp, List.Sublist.cons_cons v h⟩
      · rcases List.mem_cons.mp hw with rfl | hwt
        · rcases pair_sublist_of_mem hut hvt huv with h | h
          · exact ⟨[w, u, v], by simp, List.Sublist.cons_cons w h⟩
          · exact ⟨[w, v, u], by simp, List.Sublist.cons_cons w h⟩
        · obtain ⟨s, hs, hsub⟩ := triple_sublist_of_mem hut hvt hwt huv huw hvw
          exact ⟨s, hs, List.Sublist.cons x hsub⟩

private lemma iStar_dual_le_routeCost {r : Route 4} (hval : r.IsValid)
    (hcap : IsCapFeasibleRoute iStarInstance r) :
    let y : Fin 4 → ℝ :=
      ![routeCost iStarInstance ⟨[0]⟩, 6 / 5, 9 / 5, routeCost iStarInstance ⟨[1, 2, 3]⟩ - 3]
    ∑ i : Fin 4, y i * routeIncidence i r ≤ routeCost iStarInstance r := by
  intro y
  rw [Route.isValid_iff] at hval
  rw [isCapFeasibleRoute_iff, iStarInstance_capacity_eq] at hcap
  have hno03 : ¬ ((0 : Fin 4) ∈ r.customers ∧ (3 : Fin 4) ∈ r.customers) := by
    rintro ⟨h0, h3⟩
    rcases pair_sublist_of_mem h0 h3 (by decide) with hsub | hsub <;>
    · have hle := routeDemand_le_of_sublist iStarInstance_isWellPosed hsub
      rw [routeDemand_def, iStarInstance_demand_eq] at hle; norm_num at hle; linarith
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil r.customers hval.1
  have hsome : (0 : Fin 4) ∈ r.customers ∨ (1 : Fin 4) ∈ r.customers ∨
      (2 : Fin 4) ∈ r.customers ∨ (3 : Fin 4) ∈ r.customers := by fin_cases a <;> tauto
  have hs5_lo : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < 2.237 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs8_lo : (2.828 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs8_hi : Real.sqrt 8 < 2.829 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs17_lo : (4.123 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs20_lo : (4.472 : ℝ) < Real.sqrt 20 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt36 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc0 : routeCost iStarInstance ⟨[0]⟩ = 2 * Real.sqrt 5 := by
    rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]; simp; norm_num; ring
  have hc123 : routeCost iStarInstance ⟨[1, 2, 3]⟩ = 6 + Real.sqrt 8 + 2 * Real.sqrt 5 := by
    rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
    simp; norm_num [hsqrt36]; ring
  have hb1 : ∀ c : Fin 4, c ∈ r.customers →
      routeCost iStarInstance ⟨[c]⟩ ≤ routeCost iStarInstance r := fun c hc ↦
    routeCost_le_of_sublist iStarInstance (List.singleton_sublist.mpr hc)
  have hb2 : ∀ (u v : Fin 4) (val : ℝ), u ∈ r.customers → v ∈ r.customers → u ≠ v →
      val ≤ routeCost iStarInstance ⟨[u, v]⟩ → val ≤ routeCost iStarInstance ⟨[v, u]⟩ →
        val ≤ routeCost iStarInstance r := fun u v _ hu hv hne h1 h2 ↦ by
    rcases pair_sublist_of_mem hu hv hne with h | h
    · exact h1.trans (routeCost_le_of_sublist iStarInstance h)
    · exact h2.trans (routeCost_le_of_sublist iStarInstance h)
  have e1 : routeCost iStarInstance ⟨[1]⟩ = 2 * Real.sqrt 8 := by
    rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]; simp; norm_num; ring
  have e2 : routeCost iStarInstance ⟨[2]⟩ = 2 * Real.sqrt 17 := by
    rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]; simp; norm_num; ring
  have e3 : routeCost iStarInstance ⟨[3]⟩ = 12 := by
    rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]; simp; norm_num [hsqrt36]
  have e01 : (0 : Fin 4) ∈ r.customers → (1 : Fin 4) ∈ r.customers →
      1 + Real.sqrt 5 + Real.sqrt 8 ≤ routeCost iStarInstance r := fun h0 h1 ↦
    hb2 0 1 _ h0 h1 (by decide)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num; linarith)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num; linarith)
  have e02 : (0 : Fin 4) ∈ r.customers → (2 : Fin 4) ∈ r.customers →
      2 + Real.sqrt 5 + Real.sqrt 17 ≤ routeCost iStarInstance r := fun h0 h2 ↦
    hb2 0 2 _ h0 h2 (by decide)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num [hsqrt4]; linarith)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num [hsqrt4]; linarith)
  have e13 : (1 : Fin 4) ∈ r.customers → (3 : Fin 4) ∈ r.customers →
      6 + Real.sqrt 8 + Real.sqrt 20 ≤ routeCost iStarInstance r := fun h1 h3 ↦
    hb2 1 3 _ h1 h3 (by decide)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num [hsqrt36]; linarith)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num [hsqrt36]; linarith)
  have e23 : (2 : Fin 4) ∈ r.customers → (3 : Fin 4) ∈ r.customers →
      6 + Real.sqrt 5 + Real.sqrt 17 ≤ routeCost iStarInstance r := fun h2 h3 ↦
    hb2 2 3 _ h2 h3 (by decide)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num [hsqrt36]; linarith)
      (by rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq]
          simp; norm_num [hsqrt36]; linarith)
  rw [Fin.sum_univ_four]
  simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc0, hc123,
    routeIncidence_def]
  by_cases h0 : (0 : Fin 4) ∈ r.customers <;>
    by_cases h1 : (1 : Fin 4) ∈ r.customers <;>
    by_cases h2 : (2 : Fin 4) ∈ r.customers <;>
    by_cases h3 : (3 : Fin 4) ∈ r.customers <;>
    simp only [h0, h1, h2, h3, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  · exact absurd ⟨h0, h3⟩ hno03
  · linarith [e02 h0 h2]
  · exact absurd ⟨h0, h3⟩ hno03
  · linarith [e01 h0 h1]
  · exact absurd ⟨h0, h3⟩ hno03
  · linarith [e02 h0 h2]
  · exact absurd ⟨h0, h3⟩ hno03
  · linarith [hb1 0 h0, hc0]
  · obtain ⟨s, hs, hsub⟩ := triple_sublist_of_mem h1 h2 h3 (by decide) (by decide) (by decide)
    have hle := routeCost_le_of_sublist iStarInstance hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq] at hle
      simp at hle; norm_num [hsqrt36] at hle; linarith
  · linarith [hb1 2 h2, e2]
  · linarith [e13 h1 h3]
  · linarith [hb1 1 h1, e1]
  · linarith [e23 h2 h3]
  · linarith [hb1 2 h2, e2]
  · linarith [hb1 3 h3, e3]
  · exact absurd hsome (by tauto)

/-- The partition `iStarCVRPClusters = ({0}, {1, 2, 3})` is globally optimal among all
SPP-feasible CVRP solutions on `iStarInstance`. -/
theorem iStarCVRPClusters_isOptimalCVRPClusters :
    IsOptimalCVRPClusters iStarInstance 2 iStarCVRPClusters := by
  rw [isOptimalCVRPClusters_iff]
  let v0 : Fin iStarInstance.numVehicles := ⟨0, by rw [iStarInstance_numVehicles_eq]; decide⟩
  let v1 : Fin iStarInstance.numVehicles := ⟨1, by rw [iStarInstance_numVehicles_eq]; decide⟩
  have hv01_ne : v0 ≠ v1 := fun h ↦ by injection h with h'; omega
  have hsum_v : ∀ g : Fin iStarInstance.numVehicles → ℝ,
      ∑ v : Fin iStarInstance.numVehicles, g v = g v0 + g v1 := fun g ↦ by
    have huniv : (Finset.univ : Finset (Fin iStarInstance.numVehicles)) = {v0, v1} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      let m : ℕ := v.1
      have hm : m < iStarInstance.numVehicles := v.isLt
      rw [iStarInstance_numVehicles_eq] at hm
      rcases (by omega : m = 0 ∨ m = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rw [huniv, Finset.sum_pair hv01_ne]
  let r0 : Route 4 := ⟨[0]⟩
  let r1 : Route 4 := ⟨[1, 2, 3]⟩
  have hr01_ne : r0 ≠ r1 := fun h ↦ by injection h with h'; exact absurd h' (by decide)
  let R : Finset (Route 4) := {r0, r1}
  let θ : Fin iStarInstance.numVehicles → Route 4 → ℝ := fun v r ↦
    if (v = v0 ∧ r = r0) ∨ (v = v1 ∧ r = r1) then 1 else 0
  have hspp : IsSPPFeasible iStarInstance R θ := by
    rw [isSPPFeasible_iff]
    refine ⟨?_, fun i ↦ ?_, ?_, fun v r _ ↦ by simp only [θ]; split_ifs <;> simp⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · refine ⟨(Route.isValid_iff r0).mpr ⟨by decide, by decide⟩, ?_⟩
        rw [isCapFeasibleRoute_iff, routeDemand_def, iStarInstance_demand_eq,
          iStarInstance_capacity_eq]; norm_num [r0]
      · rw [Finset.mem_singleton.mp hr']
        refine ⟨(Route.isValid_iff r1).mpr ⟨by decide, by decide⟩, ?_⟩
        rw [isCapFeasibleRoute_iff, routeDemand_def, iStarInstance_demand_eq,
          iStarInstance_capacity_eq]; norm_num [r1]
    · rw [hsum_v, Finset.sum_pair hr01_ne, Finset.sum_pair hr01_ne]
      fin_cases i <;> simp [θ, hv01_ne, hv01_ne.symm, hr01_ne, hr01_ne.symm, r0, r1]
    · rw [hsum_v, Finset.sum_pair hr01_ne, Finset.sum_pair hr01_ne, iStarInstance_numVehicles_eq]
      simp [θ, hv01_ne, hv01_ne.symm, hr01_ne, hr01_ne.symm]; norm_num
  have hobj_R : sppObjective iStarInstance R θ =
      routeCost iStarInstance r0 + routeCost iStarInstance r1 := by
    rw [sppObjective_def, hsum_v, Finset.sum_pair hr01_ne, Finset.sum_pair hr01_ne]
    simp [θ, hv01_ne, hv01_ne.symm, hr01_ne, hr01_ne.symm]
  refine ⟨iStarCVRPClusters_isCCBCFeasible, R, θ, hspp, ?_, ?_⟩
  · intro _ r hr _
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact ⟨0, by ext x; simp [r0, iStarCVRPClusters_zero]⟩
    · rw [Finset.mem_singleton.mp hr']; exact ⟨1, by ext x; simp [r1, iStarCVRPClusters_one]⟩
  · intro R' θ' hθ'
    rw [isSPPFeasible_iff] at hθ'
    rw [hobj_R, sppObjective_def]
    let y : Fin 4 → ℝ :=
      ![routeCost iStarInstance r0, 6 / 5, 9 / 5, routeCost iStarInstance r1 - 3]
    have hy_sum : ∑ i : Fin 4, y i * 1 =
        routeCost iStarInstance r0 + routeCost iStarInstance r1 := by
      rw [Fin.sum_univ_four]; simp [y]; ring
    calc routeCost iStarInstance r0 + routeCost iStarInstance r1
        = ∑ i : Fin 4, y i *
            (∑ v : Fin iStarInstance.numVehicles, ∑ r ∈ R', routeIncidence i r * θ' v r) := by
          rw [← hy_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hθ'.2.1 i]
      _ = ∑ i : Fin 4, ∑ v : Fin iStarInstance.numVehicles, ∑ r ∈ R',
            y i * routeIncidence i r * θ' v r := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ v : Fin iStarInstance.numVehicles, ∑ r ∈ R',
            (∑ i : Fin 4, y i * routeIncidence i r) * θ' v r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ v : Fin iStarInstance.numVehicles, ∑ r ∈ R', routeCost iStarInstance r * θ' v r := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun r hr' ↦ ?_
          have hnn : 0 ≤ θ' v r := by rcases hθ'.2.2.2 v r hr' with h0 | h1 <;> linarith
          exact mul_le_mul_of_nonneg_right
            (iStar_dual_le_routeCost (hθ'.1 r hr').1 (hθ'.1 r hr').2) hnn

/-- Under Section 4.1's depot-inclusive cluster convention (`paper.tex`, line 644), the bounding
exploration rectangles $\widetilde{\mathcal{RC}}_0 = [3/2, 2] \times [2, 7/3]$ and
$\widetilde{\mathcal{RC}}_1 = [4/3, 7/4] \times [4, 13/3]$ between `iStarDepotCVRPCentroids` and
`iStarDepotCCBCCentroids` contain strict nonnegative CVRP-optimal centroid pairs (such as
`((151/100, 233/100), (174/100, 401/100))`). -/
theorem iStar_depotExplorationRect_contains_strict_optimal :
    let μRect : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![mkPoint (151 / 100) (233 / 100), mkPoint (174 / 100) (401 / 100)]
    μRect 0 ∈ explorationRect (iStarDepotCVRPCentroids 0) (iStarDepotCCBCCentroids 0) ∧
    μRect 1 ∈ explorationRect (iStarDepotCVRPCentroids 1) (iStarDepotCCBCCentroids 1) ∧
    IsNonnegCentroidAssignmentFeasible iStarInstance.coords iStarCVRPClusters μRect ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μRect 0 ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μRect 1 ∧
    YieldsOptimalCVRP iStarInstance 2 iStarCVRPClusters μRect := by
  intro μRect
  have ⟨hs0, hs1, hfeas⟩ := strict_fin2_on_iStar μRect
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μRect]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μRect]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μRect]; norm_num))
    (dist_lt_of_coord_sq_lt (by simp [iStarInstance_coords_eq, μRect]; norm_num))
  refine ⟨?_, ?_, (isNonnegCentroidAssignmentFeasible_iff _ _ _).mpr ⟨hfeas, fun k ↦ ?_⟩,
    hs0, hs1, (yieldsOptimalCVRP_iff _ _ _ _).mpr ⟨iStarCVRPClusters_isOptimalCVRPClusters, hfeas⟩⟩
  · rw [mem_explorationRect_iff, iStarDepotCVRPCentroids_zero, iStarDepotCCBCCentroids_zero]
    simp [μRect]; norm_num
  · rw [mem_explorationRect_iff, iStarDepotCVRPCentroids_one, iStarDepotCCBCCentroids_one]
    simp [μRect]; norm_num
  · fin_cases k <;> norm_num [μRect, xCoord_mkPoint, yCoord_mkPoint]

/-- Intended-domain witness on benchmark instance $I^*$: `iStarInstance` is well-posed,
`iStarCVRPClusters` is globally CVRP-optimal (`IsOptimalCVRPClusters`), the shifted centroids
`((1, 2), (3, 5))` lie in $\mathbb{R}_{\ge 0}^2$ and are strict at both clusters, and
infinitely many distinct nonnegative-quadrant centroid pairs yield the same optimal CVRP solution.
-/
theorem iStar_theorem1_witness :
    let μStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![mkPoint 1 2, mkPoint 3 5]
    IsWellPosed iStarInstance ∧
    IsOptimalCVRPClusters iStarInstance 2 iStarCVRPClusters ∧
    IsNonnegCentroidAssignmentFeasible iStarInstance.coords iStarCVRPClusters μStar ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μStar 0 ∧
    IsStrictCentroid iStarInstance.coords iStarCVRPClusters μStar 1 ∧
    Set.Infinite {μ' : Fin 2 → EuclideanSpace ℝ (Fin 2) |
      YieldsOptimalCVRP iStarInstance 2 iStarCVRPClusters μ' ∧
      IsNonnegCentroidAssignmentFeasible iStarInstance.coords iStarCVRPClusters μ' ∧
      IsStrictCentroid iStarInstance.coords iStarCVRPClusters μ' 0} := by
  intro μStar
  obtain ⟨hnn, hs0, hs1, _⟩ := iStar_shifted_centroids_strict
  exact ⟨iStarInstance_isWellPosed, iStarCVRPClusters_isOptimalCVRPClusters, hnn, hs0, hs1,
    theorem1_infinite_nonneg_optimal_centroids iStarCVRPClusters_isOptimalCVRPClusters hnn hs0⟩

end IStarStrictCentroid

end Papers.arxiv_2403_14013
