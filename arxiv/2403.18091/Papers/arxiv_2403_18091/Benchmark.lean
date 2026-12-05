module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Schaumann, Abhishake Kundu, Juan
   C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis,
   "The flying sidekick traveling salesman problem with multiple drops: A simple and effective
   heuristic approach", arXiv:2403.18091 (v1), https://arxiv.org/abs/2403.18091. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18091.SplitAlgorithm
public import Papers.arxiv_2403_18091.RouteBridge
public import Papers.arxiv_2403_18091.TourSearch

/-!
# Euclidean Benchmarks, Partition-Node Decomposition, and Errata Counterexamples

Exact planar Euclidean witnesses and kernel-verified counterexamples for the Flying Sidekick
Traveling Salesman Problem with Multiple Drops (FSTSP-MD) and Multi-Drop Shortest Path Problem
(MD-SPP), from Schaumann et al. (`arXiv:2403.18091v1`), proved under standard Lean axioms.

## Main declarations

- **Eight-customer Euclidean benchmark**:
  - `Papers.«arxiv-2403.18091».pt2`, `Papers.«arxiv-2403.18091».fig1Locations`,
    `Papers.«arxiv-2403.18091».fig1Partition`: planar point constructor, eight-customer coordinates,
    and four-segment synchronized tour partition.
  - `Papers.«arxiv-2403.18091».isTourPartition_fig1Partition`,
    `Papers.«arxiv-2403.18091».partitionCompletionTime_fig1Partition_lt_tspTourCompletionTime`,
    `Papers.«arxiv-2403.18091».relativeSavingsPct_fig1Partition_pos`,
    `Papers.«arxiv-2403.18091».relativeSavingsPct_tourSplitObjective_fig1Locations_pos`,
    `Papers.«arxiv-2403.18091».tourSplitObjective_bsfTour_runTourSearch_fig1Locations_lt_tsp`:
    feasibility, strict completion-time improvement, positive percentage savings, and end-to-end
    MD-SPP-H guarantee on `fig1Locations`.
- **Subsequence `(4, 5, 6, 7, 8)` partition-node decomposition**:
  - `Papers.«arxiv-2403.18091».coordArcTime_subseq_four_six_eight`,
    `Papers.«arxiv-2403.18091».isPartitionNode_fig1Locations_four_six_eight`,
    `Papers.«arxiv-2403.18091».forall_examined_isPartitionNode_fig1Locations_four_eight`: exact
    drone/truck subroute formulas at partition node `6` and Euclidean feasibility of all four
    partition nodes `{4, 5, 6, 7}` on `(4, 5, 6, 7, 8)`.
- **Planar Euclidean counterexamples for source boundary conditions**:
  - `Papers.«arxiv-2403.18091».longEdgeLocations`,
    `Papers.«arxiv-2403.18091».literalEq2_empty_on_singleCustomer_longEdge`: single-customer
    Euclidean instance where `t 0 1 = 10 > 2 = E` leaves `IsLiteralEq2PartitionNode` empty on
    `(0, 1)` even for carried transit `k = 0`, whereas `IsPartitionNode` holds and
    `mdSppOptimalCompletionTime = 20`.
  - `Papers.«arxiv-2403.18091».unitEdgeLocations`,
    `Papers.«arxiv-2403.18091».depot_roundtrip_sortie_optimal_on_singleCustomer`: single-customer
    Euclidean instance where `[⟨0, 1, 2⟩]` is an optimal tour partition with completion time
    `1 < 2 = tspTourCompletionTime`, launching and recovering at depot `0`.

## Source correspondence

- `\label{fig:example}` (`02_Mainmatter/2_Literature_Review.tex`, lines 66–101, and
  `02_Mainmatter/3_Heuristic.tex`, line 134): `pt2`, `fig1Locations`, `fig1Partition`,
  `isTourPartition_fig1Partition`,
  `partitionCompletionTime_fig1Partition_lt_tspTourCompletionTime`,
  `relativeSavingsPct_fig1Partition_pos`,
  `relativeSavingsPct_tourSplitObjective_fig1Locations_pos`,
  `tourSplitObjective_bsfTour_runTourSearch_fig1Locations_lt_tsp`.
- `\label{fig:example_partition_node}` and `\label{tab:example_partition_node}`
  (`02_Mainmatter/3_Heuristic.tex`, lines 70–132): `coordArcTime_subseq_four_six_eight`,
  `isPartitionNode_fig1Locations_four_six_eight`,
  `forall_examined_isPartitionNode_fig1Locations_four_eight`.
- `\label{c_ij}` (`02_Mainmatter/3_Heuristic.tex`, line 214): `longEdgeLocations`,
  `literalEq2_empty_on_singleCustomer_longEdge`.
- `\label{sec:problem_definition}` and `\label{alg:1}` (`02_Mainmatter/2_Literature_Review.tex`,
  lines 61–63, and `02_Mainmatter/3_Heuristic.tex`, lines 172–204): `unitEdgeLocations`,
  `depot_roundtrip_sortie_optimal_on_singleCustomer`.

## Formalization notes

- **Carried transit $k = i$ in `\label{c_ij}` (`arXiv:2403.18091v1`)**:
  `literalEq2_empty_on_singleCustomer_longEdge` exhibits a planar Euclidean instance (`n = 1`,
  depot `(0, 0)`, customer `(10, 0)`, truck speed `1`, drone speed `2`, `D = 1`, `E = 2`) where no
  `k : Fin 3` satisfies `IsLiteralEq2PartitionNode` on `(0, 1)`, whereas `IsPartitionNode`
  includes the carried transit `k = 0` and yields `mdSppOptimalCompletionTime = 20`.
- **Depot-to-depot sortie endpoints in `\label{sec:problem_definition}` vs. `\label{alg:1}`
  (`arXiv:2403.18091v1`)**: `depot_roundtrip_sortie_optimal_on_singleCustomer` exhibits a planar
  Euclidean instance (`n = 1`, depot `(0, 0)`, customer `(1, 0)`, truck speed `1`, drone speed `2`,
  `D = 1`, `E = 10`) where `[⟨0, 1, 2⟩]` is a shortest tour partition achieving completion time
  `1 < 2`, while both `tspTourLoc 1 0` and `tspTourLoc 1 2` denote depot `0`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18091

/-! ### Eight-Customer Euclidean Benchmark (`n = 8`) -/

/-- Planar point constructor `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

theorem pt2_def (x y : ℝ) : pt2 x y = !₂[x, y] := rfl

/-- Exact planar coordinates for the illustrative eight-customer Euclidean instance (`0` is the
depot `(-1, 0)` and `1..8` are customers `1..8`). -/
noncomputable def fig1Locations : Fin 9 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 (-1) 0
  | 1 => pt2 1 (7 / 2)
  | 2 => pt2 2 2
  | 3 => pt2 6 2
  | 4 => pt2 7 0
  | 5 => pt2 (15 / 2) (-3 / 2)
  | 6 => pt2 5 (-3)
  | 7 => pt2 (5 / 2) (-5 / 2)
  | 8 => pt2 1 (-1)

/-- Four-segment synchronized tour partition `[⟨0, 1, 3⟩, ⟨3, 3, 4⟩, ⟨4, 7, 8⟩, ⟨8, 8, 9⟩]` for the
eight-customer Euclidean benchmark. -/
def fig1Partition : List (PartitionSegment 8) :=
  [⟨0, 1, 3⟩, ⟨3, 3, 4⟩, ⟨4, 7, 8⟩, ⟨8, 8, 9⟩]

theorem fig1Partition_def :
    fig1Partition = [⟨0, 1, 3⟩, ⟨3, 3, 4⟩, ⟨4, 7, 8⟩, ⟨8, 8, 9⟩] := rfl

private lemma dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pt2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs]

private lemma dist_pt2_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = r := by
  rw [dist_pt2, hsq, Real.sqrt_sq hr]

private lemma fig1_dist_upper {x₁ y₁ x₂ y₂ b : ℝ} (hb : 0 ≤ b)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ b ^ 2) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ≤ b := by
  rw [dist_pt2]
  exact Real.sqrt_le_iff.mpr ⟨hb, hsq⟩

private lemma fig1_dist_lower {x₁ y₁ x₂ y₂ a : ℝ}
    (hsq : a ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    a ≤ dist (pt2 x₁ y₁) (pt2 x₂ y₂) := by
  rw [dist_pt2]
  exact Real.le_sqrt_of_sq_le hsq

private lemma fig1_loc0 : fig1Locations 0 = pt2 (-1) 0 := rfl
private lemma fig1_loc1 : fig1Locations 1 = pt2 1 (7 / 2) := rfl
private lemma fig1_loc2 : fig1Locations 2 = pt2 2 2 := rfl
private lemma fig1_loc3 : fig1Locations 3 = pt2 6 2 := rfl
private lemma fig1_loc4 : fig1Locations 4 = pt2 7 0 := rfl
private lemma fig1_loc5 : fig1Locations 5 = pt2 (15 / 2) (-3 / 2) := rfl
private lemma fig1_loc6 : fig1Locations 6 = pt2 5 (-3) := rfl
private lemma fig1_loc7 : fig1Locations 7 = pt2 (5 / 2) (-5 / 2) := rfl
private lemma fig1_loc8 : fig1Locations 8 = pt2 1 (-1) := rfl

private lemma fig1_tspTourLoc_0 : tspTourLoc (Equiv.refl (Fin 8)) 0 = 0 := by simp
private lemma fig1_tspTourLoc_1 : tspTourLoc (Equiv.refl (Fin 8)) 1 = 1 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 0
private lemma fig1_tspTourLoc_2 : tspTourLoc (Equiv.refl (Fin 8)) 2 = 2 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 1
private lemma fig1_tspTourLoc_3 : tspTourLoc (Equiv.refl (Fin 8)) 3 = 3 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 2
private lemma fig1_tspTourLoc_4 : tspTourLoc (Equiv.refl (Fin 8)) 4 = 4 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 3
private lemma fig1_tspTourLoc_5 : tspTourLoc (Equiv.refl (Fin 8)) 5 = 5 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 4
private lemma fig1_tspTourLoc_6 : tspTourLoc (Equiv.refl (Fin 8)) 6 = 6 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 5
private lemma fig1_tspTourLoc_7 : tspTourLoc (Equiv.refl (Fin 8)) 7 = 7 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 6
private lemma fig1_tspTourLoc_8 : tspTourLoc (Equiv.refl (Fin 8)) 8 = 8 := by
  simpa using tspTourLoc_succ_castSucc (Equiv.refl (Fin 8)) 7
private lemma fig1_tspTourLoc_9 : tspTourLoc (Equiv.refl (Fin 8)) 9 = 0 :=
  tspTourLoc_last (Equiv.refl (Fin 8))

private lemma fig1_subseq_0_1 (w : Fin 10 → Fin 10 → ℝ) : subseqEdgeSum w 0 1 = w 0 1 :=
  subseqEdgeSum_succ w rfl

private lemma fig1_subseq_2_3 (w : Fin 10 → Fin 10 → ℝ) : subseqEdgeSum w 2 3 = w 2 3 :=
  subseqEdgeSum_succ w rfl

private lemma fig1_subseq_4_6 (w : Fin 10 → Fin 10 → ℝ) :
    subseqEdgeSum w 4 6 = w 4 5 + w 5 6 := by
  rw [subseqEdgeSum_add_split w (a := 4) (b := 5) (c := 6) (by decide) (by decide),
    subseqEdgeSum_succ w (a := 4) (b := 5) rfl,
    subseqEdgeSum_succ w (a := 5) (b := 6) rfl]

private lemma fig1_subseq_4_7 (w : Fin 10 → Fin 10 → ℝ) :
    subseqEdgeSum w 4 7 = w 4 5 + w 5 6 + w 6 7 := by
  rw [subseqEdgeSum_add_split w (a := 4) (b := 6) (c := 7) (by decide) (by decide),
    fig1_subseq_4_6 w, subseqEdgeSum_succ w (a := 6) (b := 7) rfl]

private lemma fig1_subseq_6_8 (w : Fin 10 → Fin 10 → ℝ) :
    subseqEdgeSum w 6 8 = w 6 7 + w 7 8 := by
  rw [subseqEdgeSum_add_split w (a := 6) (b := 7) (c := 8) (by decide) (by decide),
    subseqEdgeSum_succ w (a := 6) (b := 7) rfl,
    subseqEdgeSum_succ w (a := 7) (b := 8) rfl]

private lemma fig1_arc1_le :
    coordArcTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
      (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
      0 1 3 ≤ 8 := by
  rw [coordArcTime_of_lt_of_gt_succ _ _ (by decide) (by decide)]
  change max
      (subseqEdgeSum (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8))) 0 1 +
        tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)) 1 3)
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)) 0 2 +
        subseqEdgeSum (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) 2 3) ≤ 8
  rw [fig1_subseq_0_1, fig1_subseq_2_3]
  simp only [tourTime_apply, fig1_tspTourLoc_0, fig1_tspTourLoc_1, fig1_tspTourLoc_2,
    fig1_tspTourLoc_3, euclideanTravelTime_apply, div_eq_mul_inv]
  rw [fig1_loc0, fig1_loc1, fig1_loc2, fig1_loc3]
  have h01 := fig1_dist_upper (x₁ := -1) (y₁ := 0) (x₂ := 1) (y₂ := 7 / 2) (b := 5)
    (by norm_num) (by norm_num)
  have h13 := fig1_dist_upper (x₁ := 1) (y₁ := 7 / 2) (x₂ := 6) (y₂ := 2) (b := 6)
    (by norm_num) (by norm_num)
  have h02 := fig1_dist_upper (x₁ := -1) (y₁ := 0) (x₂ := 2) (y₂ := 2) (b := 4)
    (by norm_num) (by norm_num)
  have h23 := fig1_dist_upper (x₁ := 2) (y₁ := 2) (x₂ := 6) (y₂ := 2) (b := 4)
    (by norm_num) (by norm_num)
  exact max_le (by linarith) (by linarith)

private lemma fig1_arc2_le :
    coordArcTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
      (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
      3 3 4 ≤ 5 / 2 := by
  rw [coordArcTime_self, subseqEdgeSum_succ _ rfl]
  simp only [tourTime_apply, fig1_tspTourLoc_3, fig1_tspTourLoc_4, euclideanTravelTime_apply,
    div_one]
  rw [fig1_loc3, fig1_loc4]
  exact fig1_dist_upper (by norm_num) (by norm_num)

private lemma fig1_drone_48_bounds :
    let d := tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8))
    d 4 5 ≤ 1 ∧ d 5 6 ≤ 3 / 2 ∧ d 6 7 ≤ 3 / 2 ∧ d 7 8 ≤ 3 / 2 ∧
      d 5 8 ≤ 7 / 2 ∧ d 6 8 ≤ 9 / 4 := by
  dsimp only
  simp only [tourTime_apply, fig1_tspTourLoc_4, fig1_tspTourLoc_5, fig1_tspTourLoc_6,
    fig1_tspTourLoc_7, fig1_tspTourLoc_8, euclideanTravelTime_apply]
  rw [fig1_loc4, fig1_loc5, fig1_loc6, fig1_loc7, fig1_loc8]
  have h45 := fig1_dist_upper (x₁ := 7) (y₁ := 0) (x₂ := 15 / 2) (y₂ := -3 / 2) (b := 2)
    (by norm_num) (by norm_num)
  have h56 := fig1_dist_upper (x₁ := 15 / 2) (y₁ := -3 / 2) (x₂ := 5) (y₂ := -3) (b := 3)
    (by norm_num) (by norm_num)
  have h67 := fig1_dist_upper (x₁ := 5) (y₁ := -3) (x₂ := 5 / 2) (y₂ := -5 / 2) (b := 3)
    (by norm_num) (by norm_num)
  have h78 := fig1_dist_upper (x₁ := 5 / 2) (y₁ := -5 / 2) (x₂ := 1) (y₂ := -1) (b := 3)
    (by norm_num) (by norm_num)
  have h58 := fig1_dist_upper (x₁ := 15 / 2) (y₁ := -3 / 2) (x₂ := 1) (y₂ := -1) (b := 7)
    (by norm_num) (by norm_num)
  have h68 := fig1_dist_upper (x₁ := 5) (y₁ := -3) (x₂ := 1) (y₂ := -1) (b := 9 / 2)
    (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma fig1_truck_48_bounds :
    let t := tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))
    t 4 6 ≤ 4 ∧ t 4 7 ≤ 11 / 2 ∧ t 4 8 ≤ 13 / 2 ∧ t 6 7 ≤ 3 ∧ t 7 8 ≤ 5 / 2 := by
  dsimp only
  simp only [tourTime_apply, fig1_tspTourLoc_4, fig1_tspTourLoc_6, fig1_tspTourLoc_7,
    fig1_tspTourLoc_8, euclideanTravelTime_apply, div_one]
  rw [fig1_loc4, fig1_loc6, fig1_loc7, fig1_loc8]
  exact ⟨fig1_dist_upper (by norm_num) (by norm_num),
    fig1_dist_upper (by norm_num) (by norm_num),
    fig1_dist_upper (by norm_num) (by norm_num),
    fig1_dist_upper (by norm_num) (by norm_num),
    fig1_dist_upper (by norm_num) (by norm_num)⟩

private lemma fig1_arc3_le :
    coordArcTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
      (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
      4 7 8 ≤ 13 / 2 := by
  rw [coordArcTime_of_lt_of_succ _ _ (by decide) (by decide), fig1_subseq_4_7]
  obtain ⟨hd45, hd56, hd67, hd78, -, -⟩ := fig1_drone_48_bounds
  obtain ⟨-, -, ht48, -, -⟩ := fig1_truck_48_bounds
  exact max_le (by linarith) ht48

private lemma fig1_arc4_le :
    coordArcTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
      (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
      8 8 9 ≤ 5 / 2 := by
  rw [coordArcTime_self, subseqEdgeSum_succ _ rfl]
  simp only [tourTime_apply, fig1_tspTourLoc_8, fig1_tspTourLoc_9, euclideanTravelTime_apply,
    div_one]
  rw [fig1_loc8, fig1_loc0]
  exact fig1_dist_upper (by norm_num) (by norm_num)

private lemma fig1_tsp_ge :
    20 ≤ tspTourCompletionTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) := by
  let t := tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))
  rw [← subseqEdgeSum_zero_last t]
  change 20 ≤ subseqEdgeSum t 0 9
  have h01 := subseqEdgeSum_add_split t (a := 0) (b := 1) (c := 9) (by decide) (by decide)
  have h12 := subseqEdgeSum_add_split t (a := 1) (b := 2) (c := 9) (by decide) (by decide)
  have h23 := subseqEdgeSum_add_split t (a := 2) (b := 3) (c := 9) (by decide) (by decide)
  have h34 := subseqEdgeSum_add_split t (a := 3) (b := 4) (c := 9) (by decide) (by decide)
  have h45 := subseqEdgeSum_add_split t (a := 4) (b := 5) (c := 9) (by decide) (by decide)
  have h56 := subseqEdgeSum_add_split t (a := 5) (b := 6) (c := 9) (by decide) (by decide)
  have h67 := subseqEdgeSum_add_split t (a := 6) (b := 7) (c := 9) (by decide) (by decide)
  have h78 := subseqEdgeSum_add_split t (a := 7) (b := 8) (c := 9) (by decide) (by decide)
  rw [h01, h12, h23, h34, h45, h56, h67, h78,
    subseqEdgeSum_succ t (a := 0) (b := 1) rfl,
    subseqEdgeSum_succ t (a := 1) (b := 2) rfl,
    subseqEdgeSum_succ t (a := 2) (b := 3) rfl,
    subseqEdgeSum_succ t (a := 3) (b := 4) rfl,
    subseqEdgeSum_succ t (a := 4) (b := 5) rfl,
    subseqEdgeSum_succ t (a := 5) (b := 6) rfl,
    subseqEdgeSum_succ t (a := 6) (b := 7) rfl,
    subseqEdgeSum_succ t (a := 7) (b := 8) rfl,
    subseqEdgeSum_succ t (a := 8) (b := 9) rfl]
  simp only [t, tourTime_apply, fig1_tspTourLoc_0, fig1_tspTourLoc_1, fig1_tspTourLoc_2,
    fig1_tspTourLoc_3, fig1_tspTourLoc_4, fig1_tspTourLoc_5, fig1_tspTourLoc_6,
    fig1_tspTourLoc_7, fig1_tspTourLoc_8, fig1_tspTourLoc_9,
    euclideanTravelTime_apply, div_one]
  rw [fig1_loc0, fig1_loc1, fig1_loc2, fig1_loc3, fig1_loc4, fig1_loc5, fig1_loc6,
    fig1_loc7, fig1_loc8]
  have d01 := fig1_dist_lower (x₁ := -1) (y₁ := 0) (x₂ := 1) (y₂ := 7 / 2) (a := 4) (by norm_num)
  have d12 := fig1_dist_lower (x₁ := 1) (y₁ := 7 / 2) (x₂ := 2) (y₂ := 2) (a := 1) (by norm_num)
  have d23 := fig1_dist_lower (x₁ := 2) (y₁ := 2) (x₂ := 6) (y₂ := 2) (a := 4) (by norm_num)
  have d34 := fig1_dist_lower (x₁ := 6) (y₁ := 2) (x₂ := 7) (y₂ := 0) (a := 2) (by norm_num)
  have d45 := fig1_dist_lower (x₁ := 7) (y₁ := 0) (x₂ := 15 / 2) (y₂ := -3 / 2) (a := 3 / 2)
    (by norm_num)
  have d56 := fig1_dist_lower (x₁ := 15 / 2) (y₁ := -3 / 2) (x₂ := 5) (y₂ := -3) (a := 5 / 2)
    (by norm_num)
  have d67 := fig1_dist_lower (x₁ := 5) (y₁ := -3) (x₂ := 5 / 2) (y₂ := -5 / 2) (a := 5 / 2)
    (by norm_num)
  have d78 := fig1_dist_lower (x₁ := 5 / 2) (y₁ := -5 / 2) (x₂ := 1) (y₂ := -1) (a := 2)
    (by norm_num)
  have d80 := fig1_dist_lower (x₁ := 1) (y₁ := -1) (x₂ := -1) (y₂ := 0) (a := 2) (by norm_num)
  linarith

/-- The four-segment partition `fig1Partition` is a feasible MD-SPP tour partition on
`fig1Locations` with truck speed `1`, drone speed `2`, maximum drops `D = 3`, and flight
endurance `E = 10`. -/
theorem isTourPartition_fig1Partition :
    IsTourPartition
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
      (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
      3 10 fig1Partition := by
  rw [fig1Partition_def, isTourPartition_def, isPartitionPrefix_cons_iff]
  refine ⟨rfl, ⟨by decide, by decide, Or.inr ⟨by decide, fig1_arc1_le.trans (by norm_num)⟩⟩, ?_⟩
  rw [isPartitionPrefixAux_cons]
  refine ⟨rfl, ⟨by decide, by decide, Or.inl rfl⟩, ?_⟩
  rw [isPartitionPrefixAux_cons]
  refine ⟨rfl, ⟨by decide, by decide, Or.inr ⟨by decide, fig1_arc3_le.trans (by norm_num)⟩⟩, ?_⟩
  rw [isPartitionPrefixAux_cons]
  refine ⟨rfl, ⟨by decide, by decide, Or.inl rfl⟩, ?_⟩
  rw [isPartitionPrefixAux_nil]
  decide

/-- On the eight-customer Euclidean benchmark `fig1Locations` with truck speed `1` and drone
speed `2`, `fig1Partition` achieves a strictly smaller completion time than the truck-only TSP
tour. -/
theorem partitionCompletionTime_fig1Partition_lt_tspTourCompletionTime :
    partitionCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
        (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
        fig1Partition <
      tspTourCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) := by
  have hpart_le :
      partitionCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
        (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
        fig1Partition ≤ 39 / 2 := by
    rw [fig1Partition_def]
    simp only [partitionCompletionTime_cons, partitionCompletionTime_nil, add_zero]
    have h1 := fig1_arc1_le
    have h2 := fig1_arc2_le
    have h3 := fig1_arc3_le
    have h4 := fig1_arc4_le
    linarith
  have htsp_ge := fig1_tsp_ge
  linarith

/-- Positive relative completion-time savings (`0 < relativeSavingsPct`) of `fig1Partition` over
the truck-only TSP tour on `fig1Locations`. -/
theorem relativeSavingsPct_fig1Partition_pos :
    0 < relativeSavingsPct
      (tspTourCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))))
      (partitionCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
        (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
        fig1Partition) := by
  have htsp_pos : 0 < tspTourCompletionTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) := by
    have := fig1_tsp_ge; linarith
  exact (relativeSavingsPct_pos_iff htsp_pos).mpr
    partitionCompletionTime_fig1Partition_lt_tspTourCompletionTime

/-- Positive relative completion-time savings of the optimal MD-SPP split objective on the base
tour `Equiv.refl (Fin 8)` over the truck-only TSP tour on `fig1Locations`. -/
theorem relativeSavingsPct_tourSplitObjective_fig1Locations_pos :
    0 < relativeSavingsPct
      (tspTourCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))))
      (tourSplitObjective
        (euclideanTravelTime fig1Locations 1) (euclideanTravelTime fig1Locations 2)
        3 10 (Equiv.refl (Fin 8))) := by
  have htsp_pos : 0 < tspTourCompletionTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) := by
    have := fig1_tsp_ge; linarith
  rw [relativeSavingsPct_pos_iff htsp_pos, tourSplitObjective_def, mdSppOptimalCompletionTime_def]
  exact lt_of_le_of_lt
    (mdSppShortestDist_le_of_isPartitionPrefix _ _ 3 10 isTourPartition_fig1Partition)
    partitionCompletionTime_fig1Partition_lt_tspTourCompletionTime

/-- End-to-end MD-SPP-H guarantee on `fig1Locations`: for every perturbation threshold `η` and
perturbation schedule `moves`, the best-so-far tour returned by `runTourSearch` from
`Equiv.refl (Fin 8)` strictly improves upon the truck-only TSP completion time and yields strictly
positive relative percentage savings. -/
theorem tourSplitObjective_bsfTour_runTourSearch_fig1Locations_lt_tsp (η : ℕ)
    (moves : List ((Fin 8 × Fin 8) × (Fin 8 × Fin 8) × List (Fin 8 × Fin 8))) :
    let tLoc := euclideanTravelTime fig1Locations 1
    let dLoc := euclideanTravelTime fig1Locations 2
    let σ₀ := Equiv.refl (Fin 8)
    let zBsf := tourSplitObjective tLoc dLoc 3 10 (runTourSearch tLoc dLoc 3 10 η σ₀ moves).bsfTour
    let zTsp := tspTourCompletionTime (tourTime tLoc σ₀)
    zBsf < zTsp ∧ 0 < relativeSavingsPct zTsp zBsf := by
  dsimp only
  have htsp_pos : 0 < tspTourCompletionTime
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) := by
    have := fig1_tsp_ge; linarith
  have hlt₀ : tourSplitObjective
      (euclideanTravelTime fig1Locations 1) (euclideanTravelTime fig1Locations 2)
      3 10 (Equiv.refl (Fin 8)) <
      tspTourCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) :=
    (relativeSavingsPct_pos_iff htsp_pos).mp
      relativeSavingsPct_tourSplitObjective_fig1Locations_pos
  have hlt : tourSplitObjective
      (euclideanTravelTime fig1Locations 1) (euclideanTravelTime fig1Locations 2) 3 10
      (runTourSearch (euclideanTravelTime fig1Locations 1) (euclideanTravelTime fig1Locations 2)
        3 10 η (Equiv.refl (Fin 8)) moves).bsfTour <
      tspTourCompletionTime
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) :=
    lt_of_le_of_lt
      (tourSplitObjective_bsfTour_runTourSearch_le _ _ 3 10 η (Equiv.refl (Fin 8)) moves) hlt₀
  exact ⟨hlt, (relativeSavingsPct_pos_iff htsp_pos).mpr hlt⟩

/-! ### Subsequence `(4, 5, 6, 7, 8)` Partitioned at Node `6` -/

/-- Exact coordinated arc-time decomposition for subsequence `(4, 5, 6, 7, 8)` partitioned at node
`6` on an eight-customer tour: the drone flies `(4, 5, 6, 8)` while the truck traverses `(4, 7, 8)`,
with synchronized duration `max (d 4 5 + d 5 6 + d 6 8) (t 4 7 + t 7 8)`. -/
theorem coordArcTime_subseq_four_six_eight (t d : Fin 10 → Fin 10 → ℝ) :
    droneSortieFlightTime d 4 6 8 = d 4 5 + d 5 6 + d 6 8 ∧
      truckSubrouteTime t 4 6 8 = t 4 7 + t 7 8 ∧
      coordArcTime t d 4 6 8 = max (d 4 5 + d 5 6 + d 6 8) (t 4 7 + t 7 8) := by
  have hdrone : droneSortieFlightTime d 4 6 8 = d 4 5 + d 5 6 + d 6 8 := by
    rw [droneSortieFlightTime_def, fig1_subseq_4_6]
  have htruck : truckSubrouteTime t 4 6 8 = t 4 7 + t 7 8 := by
    rw [truckSubrouteTime_eq_of_lt t (by decide)]
    change t 4 7 + subseqEdgeSum t 7 8 = t 4 7 + t 7 8
    rw [subseqEdgeSum_succ t (a := 7) (b := 8) rfl]
  refine ⟨hdrone, htruck, ?_⟩
  have hne : (6 : Fin 10) ≠ 4 := by decide
  simp [coordArcTime_def, hne, hdrone, htruck]

/-- On `fig1Locations` (`v_truck = 1`, `v_drone = 2`, `D = 3`, `E = 10`), node `6` is a feasible
partition node for subsequence `(4, 5, 6, 7, 8)`. -/
theorem isPartitionNode_fig1Locations_four_six_eight :
    IsPartitionNode
      (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
      (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
      3 10 4 6 8 := by
  refine ⟨by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩
  rw [(coordArcTime_subseq_four_six_eight _ _).2.2]
  obtain ⟨hd45, hd56, -, -, -, hd68⟩ := fig1_drone_48_bounds
  obtain ⟨-, ht47, -, -, ht78⟩ := fig1_truck_48_bounds
  exact max_le (by linarith) (by linarith)

/-- On `fig1Locations` (`v_truck = 1`, `v_drone = 2`, `D = 3`, `E = 10`), all four candidate
partition nodes `k ∈ {4, 5, 6, 7}` examined on subsequence `(4, 5, 6, 7, 8)` satisfy
`IsPartitionNode`. -/
theorem forall_examined_isPartitionNode_fig1Locations_four_eight :
    ∀ k ∈ ({4, 5, 6, 7} : Finset (Fin 10)),
      IsPartitionNode
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)))
        (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)))
        3 10 4 k 8 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact isPartitionNode_succ _ _ 3 10 (by decide)
  · refine ⟨by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩
    rw [coordArcTime_of_lt_of_gt_succ _ _ (by decide) (by decide)]
    change max
        (subseqEdgeSum (tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8))) 4 5 +
          tourTime (euclideanTravelTime fig1Locations 2) (Equiv.refl (Fin 8)) 5 8)
        (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8)) 4 6 +
          subseqEdgeSum (tourTime (euclideanTravelTime fig1Locations 1) (Equiv.refl (Fin 8))) 6 8) ≤
        10
    rw [subseqEdgeSum_succ _ (a := 4) (b := 5) rfl, fig1_subseq_6_8]
    obtain ⟨hd45, -, -, -, hd58, -⟩ := fig1_drone_48_bounds
    obtain ⟨ht46, -, -, ht67, ht78⟩ := fig1_truck_48_bounds
    exact max_le (by linarith) (by linarith)
  · exact isPartitionNode_fig1Locations_four_six_eight
  · exact ⟨by decide, by decide, Or.inr ⟨by decide, fig1_arc3_le.trans (by norm_num)⟩⟩

/-! ### Planar Euclidean Counterexamples for Source Boundary Conditions -/

/-- Single-customer planar Euclidean instance with depot at `(0, 0)` and customer at `(10, 0)`. -/
noncomputable def longEdgeLocations : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 0
  | 1 => pt2 10 0

private lemma fin1_tspTourLoc_0 : tspTourLoc (1 : Equiv.Perm (Fin 1)) 0 = 0 := by simp
private lemma fin1_tspTourLoc_1 : tspTourLoc (1 : Equiv.Perm (Fin 1)) 1 = 1 := by
  simpa using tspTourLoc_succ_castSucc (1 : Equiv.Perm (Fin 1)) 0
private lemma fin1_tspTourLoc_2 : tspTourLoc (1 : Equiv.Perm (Fin 1)) 2 = 0 :=
  tspTourLoc_last (1 : Equiv.Perm (Fin 1))

private lemma fin1_tspTourCompletionTime (t : Fin 3 → Fin 3 → ℝ) :
    tspTourCompletionTime t = t 0 1 + t 1 2 := by
  rw [← subseqEdgeSum_zero_last t]
  change subseqEdgeSum t 0 2 = t 0 1 + t 1 2
  rw [subseqEdgeSum_add_split t (a := 0) (b := 1) (c := 2) (by decide) (by decide),
    subseqEdgeSum_succ t (a := 0) (b := 1) rfl,
    subseqEdgeSum_succ t (a := 1) (b := 2) rfl]

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma fin1_isTourPartition_cases {t d : Fin 3 → Fin 3 → ℝ} {D : ℕ} {E : ℝ}
    {P : List (PartitionSegment 1)} (hP : IsTourPartition t d D E P) :
    P = [⟨0, 0, 2⟩] ∨ (P = [⟨0, 1, 2⟩] ∧ 1 ≤ D ∧ coordArcTime t d 0 1 2 ≤ E) ∨
      P = [⟨0, 0, 1⟩, ⟨1, 1, 2⟩] := by
  induction P using List.reverseRecOn with
  | nil =>
    rw [isTourPartition_def, isPartitionPrefix_nil] at hP
    exact absurd hP (by decide)
  | append_singleton P₁ seg _ =>
    rw [isTourPartition_def, isPartitionPrefix_snoc] at hP
    rcases seg with ⟨l, p, r⟩
    rcases hP with ⟨hP₁, hrec, hpart⟩
    dsimp only at hP₁ hrec hpart
    have hr : r = 2 := hrec
    subst hr
    rcases fin3_cases l with rfl | rfl | rfl
    · have hP₁_nil : P₁ = [] := isPartitionPrefix_zero_iff.mp hP₁
      rcases fin3_cases p with rfl | rfl | rfl
      · exact Or.inl (by simp [hP₁_nil])
      · rcases hpart.2.2 with heq | ⟨hD, hE⟩
        · exact absurd heq (by decide)
        · exact Or.inr (Or.inl ⟨by simp [hP₁_nil], by simpa using hD, hE⟩)
      · exact absurd hpart.2.1 (by decide)
    · rcases fin3_cases p with rfl | rfl | rfl
      · exact absurd hpart.1 (by decide)
      · induction P₁ using List.reverseRecOn with
        | nil =>
          rw [isPartitionPrefix_nil] at hP₁; exact absurd hP₁ (by decide)
        | append_singleton P₀ seg₀ _ =>
          rw [isPartitionPrefix_snoc] at hP₁
          rcases seg₀ with ⟨l₀, p₀, r₀⟩
          rcases hP₁ with ⟨hP₀, hrec₀, hpart₀⟩
          dsimp only at hP₀ hrec₀ hpart₀
          subst hrec₀
          rcases fin3_cases l₀ with rfl | rfl | rfl
          · have hP₀_nil : P₀ = [] := isPartitionPrefix_zero_iff.mp hP₀
            rcases fin3_cases p₀ with rfl | rfl | rfl
            · exact Or.inr (Or.inr (by simp [hP₀_nil]))
            · exact absurd hpart₀.2.1 (by decide)
            · exact absurd hpart₀.2.1 (by decide)
          · exact absurd (lt_of_le_of_lt hpart₀.1 hpart₀.2.1) (by decide)
          · exact absurd (lt_of_le_of_lt hpart₀.1 hpart₀.2.1) (by decide)
      · exact absurd hpart.2.1 (by decide)
    · exact absurd (lt_of_le_of_lt hpart.1 hpart.2.1) (by decide)

private lemma longEdge_times :
    let t := tourTime (euclideanTravelTime longEdgeLocations 1) (1 : Equiv.Perm (Fin 1))
    let d := tourTime (euclideanTravelTime longEdgeLocations 2) (1 : Equiv.Perm (Fin 1))
    t 0 1 = 10 ∧ t 1 2 = 10 ∧ t 0 2 = 0 ∧ d 0 1 = 5 ∧ d 1 2 = 5 := by
  have hd01 : dist (pt2 0 0) (pt2 10 0) = 10 := dist_pt2_eq (by norm_num) (by norm_num)
  have hd10 : dist (pt2 10 0) (pt2 0 0) = 10 := dist_pt2_eq (by norm_num) (by norm_num)
  simp only [tourTime_apply, fin1_tspTourLoc_0, fin1_tspTourLoc_1, fin1_tspTourLoc_2,
    euclideanTravelTime_apply]
  change dist (pt2 0 0) (pt2 10 0) / 1 = 10 ∧ dist (pt2 10 0) (pt2 0 0) / 1 = 10 ∧
    dist (pt2 0 0) (pt2 0 0) / 1 = 0 ∧
    dist (pt2 0 0) (pt2 10 0) / 2 = 5 ∧ dist (pt2 10 0) (pt2 0 0) / 2 = 5
  rw [hd01, hd10, dist_self]
  norm_num

/-- Single-customer Euclidean counterexample (`n = 1`, depot `(0, 0)`, customer `(10, 0)`, truck
speed `1`, drone speed `2`, `D = 1`, `E = 2`, `σ = 1`): no `k : Fin 3` satisfies
`IsLiteralEq2PartitionNode` on `(0, 1)` because `t 0 1 = 10 > 2 = E`, whereas `IsPartitionNode`
exempts the carried transit `k = 0` and yields `mdSppOptimalCompletionTime t d 1 2 = 20`. -/
theorem literalEq2_empty_on_singleCustomer_longEdge :
    let t := tourTime (euclideanTravelTime longEdgeLocations 1) (1 : Equiv.Perm (Fin 1))
    let d := tourTime (euclideanTravelTime longEdgeLocations 2) (1 : Equiv.Perm (Fin 1))
    (∀ k : Fin 3, ¬ IsLiteralEq2PartitionNode t d 1 2 0 k 1) ∧
      IsPartitionNode t d 1 2 0 0 1 ∧
      mdSppOptimalCompletionTime t d 1 2 = 20 := by
  dsimp only
  set t := tourTime (euclideanTravelTime longEdgeLocations 1) (1 : Equiv.Perm (Fin 1))
  set d := tourTime (euclideanTravelTime longEdgeLocations 2) (1 : Equiv.Perm (Fin 1))
  obtain ⟨ht01, ht12, ht02, hd01, hd12⟩ :
      t 0 1 = 10 ∧ t 1 2 = 10 ∧ t 0 2 = 0 ∧ d 0 1 = 5 ∧ d 1 2 = 5 := longEdge_times
  have hs01 : subseqEdgeSum t 0 1 = 10 := by
    rw [subseqEdgeSum_succ t (a := 0) (b := 1) rfl, ht01]
  have hs12 : subseqEdgeSum t 1 2 = 10 := by
    rw [subseqEdgeSum_succ t (a := 1) (b := 2) rfl, ht12]
  have hs02 : subseqEdgeSum t 0 2 = 20 := by
    rw [subseqEdgeSum_add_split t (a := 0) (b := 1) (c := 2) (by decide) (by decide), hs01, hs12]
    norm_num
  have hc012 : coordArcTime t d 0 1 2 = 10 := by
    rw [coordArcTime_of_lt_of_succ t d (by decide) rfl,
      subseqEdgeSum_succ d (a := 0) (b := 1) rfl, hd01, hd12, ht02]; norm_num
  refine ⟨?_, isPartitionNode_succ t d 1 2 (by decide), ?_⟩
  · intro k hk
    rw [isLiteralEq2PartitionNode_def] at hk
    rcases fin3_cases k with rfl | rfl | rfl
    · have hle := hk.2.2.2
      rw [coordArcTime_self, hs01] at hle
      linarith
    · exact absurd hk.2.1 (by decide)
    · exact absurd hk.2.1 (by decide)
  · refine le_antisymm ?_ ?_
    · calc mdSppOptimalCompletionTime t d 1 2
        _ ≤ tspTourCompletionTime t := mdSppOptimalCompletionTime_le_tspTourCompletionTime t d 1 2
        _ = 20 := by rw [fin1_tspTourCompletionTime, ht01, ht12]; norm_num
    · obtain ⟨P, hP, hPtime⟩ := exists_isShortestTourPartition t d 1 2
      rw [mdSppOptimalCompletionTime_def, ← hPtime]
      rcases fin1_isTourPartition_cases hP with rfl | ⟨_, _, hE⟩ | rfl
      · simp [hs02]
      · linarith
      · simp [hs01, hs12]; norm_num

/-- Single-customer planar Euclidean instance with depot at `(0, 0)` and customer at `(1, 0)`. -/
noncomputable def unitEdgeLocations : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 0
  | 1 => pt2 1 0

private lemma unitEdge_times :
    let t := tourTime (euclideanTravelTime unitEdgeLocations 1) (1 : Equiv.Perm (Fin 1))
    let d := tourTime (euclideanTravelTime unitEdgeLocations 2) (1 : Equiv.Perm (Fin 1))
    t 0 1 = 1 ∧ t 1 2 = 1 ∧ t 0 2 = 0 ∧ d 0 1 = 1 / 2 ∧ d 1 2 = 1 / 2 := by
  have hd01 : dist (pt2 0 0) (pt2 1 0) = 1 := dist_pt2_eq (by norm_num) (by norm_num)
  have hd10 : dist (pt2 1 0) (pt2 0 0) = 1 := dist_pt2_eq (by norm_num) (by norm_num)
  simp only [tourTime_apply, fin1_tspTourLoc_0, fin1_tspTourLoc_1, fin1_tspTourLoc_2,
    euclideanTravelTime_apply]
  change dist (pt2 0 0) (pt2 1 0) / 1 = 1 ∧ dist (pt2 1 0) (pt2 0 0) / 1 = 1 ∧
    dist (pt2 0 0) (pt2 0 0) / 1 = 0 ∧
    dist (pt2 0 0) (pt2 1 0) / 2 = 1 / 2 ∧ dist (pt2 1 0) (pt2 0 0) / 2 = 1 / 2
  rw [hd01, hd10, dist_self]
  norm_num

/-- Single-customer Euclidean counterexample (`n = 1`, depot `(0, 0)`, customer `(1, 0)`, truck
speed `1`, drone speed `2`, `D = 1`, `E = 10`, `σ = 1`): `[⟨0, 1, 2⟩]` is a shortest tour
partition with `mdSppOptimalCompletionTime t d 1 10 = 1 < 2 = tspTourCompletionTime t`, while
both launch `tspTourLoc σ 0 = 0` and recovery `tspTourLoc σ 2 = 0` coincide at depot `0`
(`FstspLeg.sortie 0 0 [0] []` satisfies `FstspLeg.IsFeasible` via `u = 0` while failing
`FstspLeg.HasDistinctEndpoints`). -/
theorem depot_roundtrip_sortie_optimal_on_singleCustomer :
    let tLoc := euclideanTravelTime unitEdgeLocations 1
    let dLoc := euclideanTravelTime unitEdgeLocations 2
    let σ : Equiv.Perm (Fin 1) := 1
    let t := tourTime tLoc σ
    let d := tourTime dLoc σ
    let leg : FstspLeg 1 := FstspLeg.sortie 0 0 [0] []
    IsShortestTourPartition t d 1 10 [⟨0, 1, 2⟩] ∧
      mdSppOptimalCompletionTime t d 1 10 = 1 ∧
      tspTourCompletionTime t = 2 ∧
      tspTourLoc σ 0 = 0 ∧ tspTourLoc σ 2 = 0 ∧
      leg.IsFeasible tLoc dLoc 1 10 ∧ ¬ leg.HasDistinctEndpoints := by
  dsimp only
  set tLoc := euclideanTravelTime unitEdgeLocations 1
  set dLoc := euclideanTravelTime unitEdgeLocations 2
  set σ : Equiv.Perm (Fin 1) := 1
  set t := tourTime tLoc σ
  set d := tourTime dLoc σ
  obtain ⟨ht01, ht12, ht02, hd01, hd12⟩ :
      t 0 1 = 1 ∧ t 1 2 = 1 ∧ t 0 2 = 0 ∧ d 0 1 = 1 / 2 ∧ d 1 2 = 1 / 2 := unitEdge_times
  have hs01 : subseqEdgeSum t 0 1 = 1 := by
    rw [subseqEdgeSum_succ t (a := 0) (b := 1) rfl, ht01]
  have hs12 : subseqEdgeSum t 1 2 = 1 := by
    rw [subseqEdgeSum_succ t (a := 1) (b := 2) rfl, ht12]
  have hs02 : subseqEdgeSum t 0 2 = 2 := by
    rw [subseqEdgeSum_add_split t (a := 0) (b := 1) (c := 2) (by decide) (by decide), hs01, hs12]
    norm_num
  have hc012 : coordArcTime t d 0 1 2 = 1 := by
    rw [coordArcTime_of_lt_of_succ t d (by decide) rfl,
      subseqEdgeSum_succ d (a := 0) (b := 1) rfl, hd01, hd12, ht02]; norm_num
  have hpart012 : IsTourPartition t d 1 10 [⟨0, 1, 2⟩] := by
    rw [isTourPartition_def, isPartitionPrefix_singleton]
    exact ⟨rfl, rfl, by decide, by decide, Or.inr ⟨by decide, by linarith [hc012]⟩⟩
  have hopt_eq : mdSppOptimalCompletionTime t d 1 10 = 1 := by
    refine le_antisymm ?_ ?_
    · calc mdSppOptimalCompletionTime t d 1 10
        _ ≤ partitionCompletionTime t d [⟨0, 1, 2⟩] :=
          mdSppShortestDist_le_of_isPartitionPrefix t d 1 10 hpart012
        _ = 1 := by simp [hc012]
    · obtain ⟨P, hP, hPtime⟩ := exists_isShortestTourPartition t d 1 10
      rw [mdSppOptimalCompletionTime_def, ← hPtime]
      rcases fin1_isTourPartition_cases hP with rfl | ⟨rfl, _, _⟩ | rfl
      · simp [hs02]
      · simp [hc012]
      · simp [hs01, hs12]
  have hshort : IsShortestTourPartition t d 1 10 [⟨0, 1, 2⟩] := by
    rw [isShortestTourPartition_def]
    exact ⟨hpart012, by simp [hc012, hopt_eq]⟩
  have htsp : tspTourCompletionTime t = 2 := by
    rw [fin1_tspTourCompletionTime, ht01, ht12]; norm_num
  have hleg : (FstspLeg.sortie (0 : Fin 2) 0 [0] []).IsFeasible tLoc dLoc 1 10 := by
    rw [FstspLeg.isFeasible_sortie]
    refine ⟨by simp, by simp, ?_, Or.inr rfl⟩
    simp only [FstspLeg.duration_sortie, FstspLeg.droneFlightTime_sortie_cons,
      FstspLeg.droneFlightTime_sortie_nil, FstspLeg.truckTravelTime_sortie_nil]
    have hdLoc01 : dLoc 0 1 = 1 / 2 := by
      simpa [d, σ, fin1_tspTourLoc_0, fin1_tspTourLoc_1] using hd01
    have hdLoc10 : dLoc 1 0 = 1 / 2 := by
      simpa [d, σ, fin1_tspTourLoc_1, fin1_tspTourLoc_2] using hd12
    have htLoc00 : tLoc 0 0 = 0 := by
      simpa [t, σ, fin1_tspTourLoc_0, fin1_tspTourLoc_2] using ht02
    change max (dLoc 0 1 + dLoc 1 0) (tLoc 0 0) ≤ 10
    rw [hdLoc01, hdLoc10, htLoc00]; norm_num
  exact ⟨hshort, hopt_eq, htsp, fin1_tspTourLoc_0, fin1_tspTourLoc_2, hleg, by simp⟩

/-! ### End-to-End Split Algorithm and Synchronized Route Integration -/

/-- Translating `fig1Partition` on `fig1Locations` produces a feasible synchronized FSTSP-MD route
whose legs all have strictly distinct physical endpoints and whose total duration strictly improves
on the truck-only TSP tour. -/
theorem isFeasibleFstspRoute_fig1Partition :
    let tLoc := euclideanTravelTime fig1Locations 1
    let dLoc := euclideanTravelTime fig1Locations 2
    let σ : Equiv.Perm (Fin 8) := Equiv.refl (Fin 8)
    let legs := partitionToFstspRoute σ fig1Partition
    IsFeasibleFstspRoute tLoc dLoc 3 10 legs ∧
      (∀ leg ∈ legs, leg.HasDistinctEndpoints) ∧
      fstspRouteCompletionTime tLoc dLoc legs < tspTourCompletionTime (tourTime tLoc σ) := by
  dsimp only
  have hpart := isTourPartition_fig1Partition
  refine ⟨isFeasibleFstspRoute_partitionToFstspRoute _ _ _ hpart,
    fun leg hleg ↦ hasDistinctEndpoints_of_two_le_length hpart (by simp [fig1Partition_def]) hleg,
    ?_⟩
  rw [fstspRouteCompletionTime_partitionToFstspRoute _ _ _ hpart]
  exact partitionCompletionTime_fig1Partition_lt_tspTourCompletionTime

/-- For every customer permutation `σ : Equiv.Perm (Fin n)`, the nested-loop split procedure
evaluates to the exact MD-SPP optimal objective `tourSplitObjective tLoc dLoc D E σ` and admits a
feasible synchronized FSTSP-MD route generated uniquely from `σ` attaining that completion time. -/
theorem exists_isFeasibleFstspRoute_alg1CompletionTime {n : ℕ}
    (tLoc dLoc : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℕ) (E : ℝ) (σ : Equiv.Perm (Fin n)) :
    alg1CompletionTime (tourTime tLoc σ) (tourTime dLoc σ) D E =
      tourSplitObjective tLoc dLoc D E σ ∧
      ∃ P : List (PartitionSegment n),
        IsShortestTourPartition (tourTime tLoc σ) (tourTime dLoc σ) D E P ∧
        IsFeasibleFstspRoute tLoc dLoc D E (partitionToFstspRoute σ P) ∧
        fstspRouteCompletionTime tLoc dLoc (partitionToFstspRoute σ P) =
          alg1CompletionTime (tourTime tLoc σ) (tourTime dLoc σ) D E := by
  have halg :
      alg1CompletionTime (tourTime tLoc σ) (tourTime dLoc σ) D E =
        tourSplitObjective tLoc dLoc D E σ := by
    rw [alg1CompletionTime_eq, tourSplitObjective_def]
  refine ⟨halg, ?_⟩
  obtain ⟨P, hshort, htime⟩ :=
    exists_isShortestTourPartition_alg1CompletionTime (tourTime tLoc σ) (tourTime dLoc σ) D E
  refine ⟨P, hshort, isFeasibleFstspRoute_partitionToFstspRoute tLoc dLoc σ hshort.1, ?_⟩
  rw [fstspRouteCompletionTime_partitionToFstspRoute tLoc dLoc σ hshort.1, htime]

end Papers.arxiv_2403_18091
