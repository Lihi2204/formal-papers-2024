module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yi C. Huang, "A one-line proof of a minimax theorem (for a notion of curvature on finite
   graphs)", arXiv:2405.13047v1, https://arxiv.org/abs/2405.13047v1. Original paper copyright
   (c) 2024 Yi C. Huang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

/-!
# Concrete Finite Connected Graph Witnesses for Steinerberger Curvature

This module constructs three concrete finite connected simple graphs on `Fin 5`, `Fin 3`, and
`Fin 4` together with their exact shortest-path distance formulas, exact solutions `w` to the
Steinerberger curvature equation `G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1`, exact
`ℓ¹` norms, and probability weight vectors witnessing the interior, boundary, and signed-curvature
regimes of the distance-matrix minimax inequality:

1. **5-vertex house graph (`SimpleGraph.houseFinFive`)**: a connected, incomplete, irregular
   simple graph (`houseFinFive.degree 0 = 3`, `houseFinFive.degree 2 = 2`) admitting a strictly
   positive, non-constant curvature vector
   `houseFinFiveCurvature = ![5 / 14, 5 / 14, 15 / 14, 15 / 14, 20 / 14]` with `ℓ¹` norm `30 / 7`
   and ratio `5 / (30 / 7) = 7 / 6`, paired with a strictly positive non-uniform probability
   vector `houseFinFiveProbVec = ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8]` satisfying strict two-sided
   minimax bounds `5 / 8 < 7 / 6 < 3 / 2`.
2. **3-vertex path graph `P₃` (`SimpleGraph.pathFinThree`)**: a connected simple graph witnessing
   the boundary non-negativity regime `min_i w_i = 0` via
   `pathFinThreeCurvature = ![3 / 2, 0, 3 / 2]` with `ℓ¹` norm `3` and probability vector
   `pathFinThreeProbVec = ![1 / 2, 1 / 2, 0]`.
3. **4-vertex star graph `K₁,₃` (`SimpleGraph.starFinFour`)**: a connected simple graph admitting
   the signed curvature vector `starFinFourCurvature = ![-4 / 3, 4 / 3, 4 / 3, 4 / 3]` with
   `min_i w_i = -4 / 3 < 0`, `ℓ¹` norm `16 / 3`, and ratio `4 / (16 / 3) = 3 / 4`. Against the
   leaf-uniform probability vector `starFinFourLeafProbVec = ![0, 1 / 3, 1 / 3, 1 / 3]`, the
   minimum expected distance is `1` and the maximum expected distance is `4 / 3`, demonstrating
   that the upper bound `n / ‖w‖₁ ≤ B` persists for signed curvature (`3 / 4 ≤ 4 / 3`) whereas the
   lower bound `A ≤ n / ‖w‖₁` fails without `0 ≤ min_i w_i` (`3 / 4 < 1`).

## Main declarations

- **5-vertex house graph (`SimpleGraph`)**: `houseFinFive`, `houseFinFive_def`,
  `houseFinFive_adj`, `connected_houseFinFive`, `houseFinFive_ne_top`, `degree_houseFinFive_zero`,
  `degree_houseFinFive_two`, `not_exists_isRegularOfDegree_houseFinFive`, `dist_houseFinFive`,
  `houseFinFiveCurvature`, `houseFinFiveCurvature_def`, `houseFinFiveCurvature_apply`,
  `houseFinFive_distanceMatrix_mulVec`, `houseFinFiveCurvature_pos`, `inf'_houseFinFiveCurvature`,
  `houseFinFiveCurvature_nonconstant`, `sum_abs_houseFinFiveCurvature`,
  `norm_toLp_one_houseFinFiveCurvature`, `card_div_norm_toLp_one_houseFinFiveCurvature`,
  `houseFinFiveProbVec`, `houseFinFiveProbVec_def`, `houseFinFiveProbVec_apply`,
  `houseFinFiveProbVec_pos`, `houseFinFiveProbVec_nonneg`, `sum_houseFinFiveProbVec`,
  `houseFinFiveProbVec_zero_ne_one`, `houseFinFive_distanceMatrix_mulVec_probVec_zero`,
  `houseFinFive_distanceMatrix_mulVec_probVec_two`,
  `inf'_houseFinFive_distanceMatrix_mulVec_probVec`,
  `sup'_houseFinFive_distanceMatrix_mulVec_probVec`, `strict_minimax_bounds_houseFinFive`.
- **3-vertex path graph `P₃` (`SimpleGraph`)**: `pathFinThree`, `pathFinThree_def`,
  `pathFinThree_adj`, `connected_pathFinThree`, `dist_pathFinThree`, `dist_pathFinThree_zero_two`,
  `pathFinThreeCurvature`, `pathFinThreeCurvature_def`, `pathFinThreeCurvature_apply`,
  `pathFinThree_distanceMatrix_mulVec`, `pathFinThreeCurvature_nonneg`,
  `inf'_pathFinThreeCurvature`, `sum_abs_pathFinThreeCurvature`,
  `norm_toLp_one_pathFinThreeCurvature`, `card_div_norm_toLp_one_pathFinThreeCurvature`,
  `pathFinThreeProbVec`, `pathFinThreeProbVec_def`, `pathFinThreeProbVec_apply`,
  `pathFinThreeProbVec_nonneg`, `sum_pathFinThreeProbVec`,
  `inf'_pathFinThree_distanceMatrix_mulVec_probVec`,
  `sup'_pathFinThree_distanceMatrix_mulVec_probVec`.
- **4-vertex star graph `K₁,₃` (`SimpleGraph`)**: `starFinFour`, `starFinFour_def`,
  `starFinFour_adj`, `connected_starFinFour`, `dist_starFinFour`, `dist_starFinFour_zero_of_ne`,
  `dist_starFinFour_leaves`, `starFinFourCurvature`, `starFinFourCurvature_def`,
  `starFinFourCurvature_apply`, `starFinFour_distanceMatrix_mulVec`, `starFinFourCurvature_zero`,
  `starFinFourCurvature_zero_lt_zero`, `inf'_starFinFourCurvature`,
  `inf'_starFinFourCurvature_lt_zero`, `sum_abs_starFinFourCurvature`,
  `norm_toLp_one_starFinFourCurvature`, `card_div_norm_toLp_one_starFinFourCurvature`,
  `starFinFourLeafProbVec`, `starFinFourLeafProbVec_def`, `starFinFourLeafProbVec_apply`,
  `starFinFourLeafProbVec_nonneg`, `sum_starFinFourLeafProbVec`,
  `inf'_starFinFour_distanceMatrix_mulVec_leafProbVec`,
  `sup'_starFinFour_distanceMatrix_mulVec_leafProbVec`,
  `card_div_norm_lt_inf'_starFinFour_leafProbVec`,
  `card_div_norm_le_sup'_starFinFour_leafProbVec`.

## Source correspondence

- `Hua-SteinerMinMax.ltx` (lines 332–342): concrete graph witnesses
  for the curvature equation `D w = n • 1`, the non-negatively curved minimax bounds
  `A ≤ n / ‖w‖₁ ≤ B` (both strictly positive interior curvature on `houseFinFive` and boundary
  `min_i w_i = 0` curvature on `pathFinThree`), and the signed-curvature extension of the upper
  bound together with lower-bound failure when `min_i w_i < 0` on `starFinFour`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_13047

namespace SimpleGraph

/-! ### Private Diameter-2 and Extrema Helpers -/

section Helpers

private lemma connected_of_common_neighbor {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (h : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v) :
    G.Connected where
  preconnected u v := by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · by_cases hadj : G.Adj u v
      · exact hadj.reachable
      · obtain ⟨w, huw, hwv⟩ := h u v huv hadj
        exact huw.reachable.trans hwv.reachable

private lemma dist_eq_ite_of_common_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v) (u v : V) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · obtain ⟨w, huw, hwv⟩ := h u v huv hadj
    have hreach : G.Reachable u v := huw.reachable.trans hwv.reachable
    have hle : G.dist u v ≤ 2 :=
      (G.dist_le (SimpleGraph.Walk.cons huw
        (SimpleGraph.Walk.cons hwv SimpleGraph.Walk.nil))).trans_eq rfl
    have hpos : 0 < G.dist u v := hreach.pos_dist_of_ne huv
    have hne1 : G.dist u v ≠ 1 := mt SimpleGraph.dist_eq_one_iff_adj.mp hadj
    omega

private lemma inf'_univ_eq {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (i₀ : ι) (hi₀ : f i₀ = c) (hle : ∀ i, c ≤ f i) :
    Finset.univ.inf' Finset.univ_nonempty f = c :=
  le_antisymm ((Finset.inf'_le f (Finset.mem_univ i₀)).trans_eq hi₀)
    ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ hle i)

private lemma sup'_univ_eq {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (i₀ : ι) (hi₀ : f i₀ = c) (hle : ∀ i, f i ≤ c) :
    Finset.univ.sup' Finset.univ_nonempty f = c :=
  le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ hle i)
    (hi₀.symm.trans_le (Finset.le_sup' f (Finset.mem_univ i₀)))

private lemma norm_toLp_one_eq_sum_abs {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ‖WithLp.toLp 1 w‖ = ∑ i : ι, |w i| := by
  rw [PiLp.norm_eq_of_L1]
  exact Fintype.sum_congr _ _ fun i ↦ Real.norm_eq_abs (w i)

end Helpers

/-! ### 1. The 5-Vertex House Graph (`SimpleGraph.houseFinFive`) -/

section HouseFinFive

/-- The 5-vertex house graph on `Fin 5`, formed by the 4-cycle `0 - 1 - 2 - 3 - 0` together with
the roof edges `0 - 4` and `1 - 4`. -/
def houseFinFive : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4)

/-- Definitional unfolding of `SimpleGraph.houseFinFive`. -/
theorem houseFinFive_def :
    houseFinFive =
      SimpleGraph.fromRel fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
          (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4) := rfl

@[simp, grind =]
theorem houseFinFive_adj (u v : Fin 5) :
    houseFinFive.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
        (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by
  fin_cases u <;> fin_cases v <;> simp [houseFinFive_def]

/-- Computable decidability instance for adjacency in `SimpleGraph.houseFinFive`. -/
instance instDecidableRelHouseFinFiveAdj : DecidableRel houseFinFive.Adj :=
  fun u v ↦ decidable_of_iff' _ (houseFinFive_adj u v)

private lemma exists_common_neighbor_houseFinFive :
    ∀ u v : Fin 5, u ≠ v → ¬ houseFinFive.Adj u v →
      ∃ w : Fin 5, houseFinFive.Adj u w ∧ houseFinFive.Adj w v := by
  decide

/-- The 5-vertex house graph `SimpleGraph.houseFinFive` is connected. -/
theorem connected_houseFinFive : houseFinFive.Connected :=
  connected_of_common_neighbor exists_common_neighbor_houseFinFive

/-- The 5-vertex house graph is not the complete graph on `Fin 5` (for instance, `0` and `2` are
not adjacent). -/
theorem houseFinFive_ne_top : houseFinFive ≠ ⊤ := by
  intro h
  have hadj : houseFinFive.Adj 0 2 := by rw [h]; decide
  exact absurd hadj (by decide)

/-- Vertex `0` has degree `3` in `SimpleGraph.houseFinFive`. -/
theorem degree_houseFinFive_zero : houseFinFive.degree 0 = 3 := by decide

/-- Vertex `2` has degree `2` in `SimpleGraph.houseFinFive`. -/
theorem degree_houseFinFive_two : houseFinFive.degree 2 = 2 := by decide

/-- The 5-vertex house graph `SimpleGraph.houseFinFive` is not regular of any degree `d`. -/
theorem not_exists_isRegularOfDegree_houseFinFive :
    ¬ ∃ d : ℕ, houseFinFive.IsRegularOfDegree d := by
  rintro ⟨d, hd⟩
  have h0 : houseFinFive.degree 0 = d := hd 0
  have h2 : houseFinFive.degree 2 = d := hd 2
  rw [degree_houseFinFive_zero] at h0
  rw [degree_houseFinFive_two] at h2
  omega

/-- Exact all-pairs shortest-path distances in `SimpleGraph.houseFinFive`: diagonal pairs have
distance `0`, adjacent pairs have distance `1`, and distinct non-adjacent pairs (`{0, 2}`,
`{1, 3}`, `{2, 4}`, `{3, 4}`) have distance `2`. -/
@[simp, grind =]
theorem dist_houseFinFive (u v : Fin 5) :
    houseFinFive.dist u v = if u = v then 0 else if houseFinFive.Adj u v then 1 else 2 :=
  dist_eq_ite_of_common_neighbor exists_common_neighbor_houseFinFive u v

/-- The Steinerberger curvature vector `![5 / 14, 5 / 14, 15 / 14, 15 / 14, 20 / 14]` of the
5-vertex house graph `SimpleGraph.houseFinFive`. -/
noncomputable def houseFinFiveCurvature : Fin 5 → ℝ :=
  ![5 / 14, 5 / 14, 15 / 14, 15 / 14, 20 / 14]

/-- Definitional unfolding of `SimpleGraph.houseFinFiveCurvature`. -/
theorem houseFinFiveCurvature_def :
    houseFinFiveCurvature = ![5 / 14, 5 / 14, 15 / 14, 15 / 14, 20 / 14] := rfl

@[simp, grind =]
theorem houseFinFiveCurvature_apply (v : Fin 5) :
    houseFinFiveCurvature v =
      if v = 0 ∨ v = 1 then 5 / 14 else if v = 2 ∨ v = 3 then 15 / 14 else 20 / 14 := by
  fin_cases v <;> rfl

/-- `SimpleGraph.houseFinFiveCurvature` satisfies the Steinerberger curvature equation
`D w = 5 • 1` on `SimpleGraph.houseFinFive`. -/
theorem houseFinFive_distanceMatrix_mulVec :
    houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveCurvature = (Fintype.card (Fin 5) : ℝ) • 1 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Fintype.card_fin, Fin.sum_univ_five]
  fin_cases u <;> norm_num [dist_houseFinFive, houseFinFive_adj, houseFinFiveCurvature_apply]

/-- Every coordinate of `SimpleGraph.houseFinFiveCurvature` is strictly positive. -/
theorem houseFinFiveCurvature_pos (v : Fin 5) : 0 < houseFinFiveCurvature v := by
  fin_cases v <;> norm_num [houseFinFiveCurvature_apply]

/-- The minimum entry of `SimpleGraph.houseFinFiveCurvature` over `Fin 5` is `5 / 14`. -/
theorem inf'_houseFinFiveCurvature :
    Finset.univ.inf' Finset.univ_nonempty houseFinFiveCurvature = 5 / 14 :=
  inf'_univ_eq 0 (by norm_num [houseFinFiveCurvature_apply]) fun v ↦ by
    fin_cases v <;> norm_num [houseFinFiveCurvature_apply]

/-- `SimpleGraph.houseFinFiveCurvature` takes three distinct values across vertices `0`, `2`, and
`4`, witnessing non-constant positive curvature. -/
theorem houseFinFiveCurvature_nonconstant :
    houseFinFiveCurvature 0 ≠ houseFinFiveCurvature 2 ∧
      houseFinFiveCurvature 2 ≠ houseFinFiveCurvature 4 := by
  norm_num [houseFinFiveCurvature_apply]

/-- The sum of absolute values of `SimpleGraph.houseFinFiveCurvature` equals `30 / 7`. -/
theorem sum_abs_houseFinFiveCurvature : ∑ v : Fin 5, |houseFinFiveCurvature v| = 30 / 7 := by
  rw [Fin.sum_univ_five]
  norm_num [houseFinFiveCurvature_apply]

/-- The `ℓ¹` norm `‖WithLp.toLp 1 houseFinFiveCurvature‖` equals `30 / 7`. -/
theorem norm_toLp_one_houseFinFiveCurvature :
    ‖WithLp.toLp 1 houseFinFiveCurvature‖ = 30 / 7 := by
  rw [norm_toLp_one_eq_sum_abs, sum_abs_houseFinFiveCurvature]

/-- The Steinerberger minimax ratio `|V| / ‖w‖₁` for `SimpleGraph.houseFinFiveCurvature` equals
`7 / 6`. -/
theorem card_div_norm_toLp_one_houseFinFiveCurvature :
    (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ = 7 / 6 := by
  rw [Fintype.card_fin, norm_toLp_one_houseFinFiveCurvature]
  norm_num

/-- Strictly positive non-uniform probability weight vector
`![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8]` on `Fin 5`. -/
noncomputable def houseFinFiveProbVec : Fin 5 → ℝ :=
  ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8]

/-- Definitional unfolding of `SimpleGraph.houseFinFiveProbVec`. -/
theorem houseFinFiveProbVec_def :
    houseFinFiveProbVec = ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8] := rfl

@[simp, grind =]
theorem houseFinFiveProbVec_apply (v : Fin 5) :
    houseFinFiveProbVec v = if v = 0 then 1 / 2 else 1 / 8 := by
  fin_cases v <;> rfl

/-- Every coordinate of `SimpleGraph.houseFinFiveProbVec` is strictly positive. -/
theorem houseFinFiveProbVec_pos (v : Fin 5) : 0 < houseFinFiveProbVec v := by
  fin_cases v <;> norm_num [houseFinFiveProbVec_apply]

/-- Every coordinate of `SimpleGraph.houseFinFiveProbVec` is nonnegative. -/
theorem houseFinFiveProbVec_nonneg (v : Fin 5) : 0 ≤ houseFinFiveProbVec v :=
  (houseFinFiveProbVec_pos v).le

/-- The coordinates of `SimpleGraph.houseFinFiveProbVec` sum to `1`. -/
theorem sum_houseFinFiveProbVec : ∑ v : Fin 5, houseFinFiveProbVec v = 1 := by
  rw [Fin.sum_univ_five]
  norm_num [houseFinFiveProbVec_apply]

/-- `SimpleGraph.houseFinFiveProbVec` is non-uniform (`1 / 2 ≠ 1 / 8`). -/
theorem houseFinFiveProbVec_zero_ne_one : houseFinFiveProbVec 0 ≠ houseFinFiveProbVec 1 := by
  norm_num [houseFinFiveProbVec_apply]

private lemma houseFinFive_distanceMatrix_mulVec_probVec_eval (u : Fin 5) :
    (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveProbVec) u =
      if u = 0 then 5 / 8 else if u = 1 then 1 else if u = 2 then 3 / 2 else 9 / 8 := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Fin.sum_univ_five]
  fin_cases u <;> norm_num [dist_houseFinFive, houseFinFive_adj, houseFinFiveProbVec_apply]

/-- Expected distance from vertex `0` under `SimpleGraph.houseFinFiveProbVec` equals `5 / 8`. -/
theorem houseFinFive_distanceMatrix_mulVec_probVec_zero :
    (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveProbVec) 0 = 5 / 8 := by
  rw [houseFinFive_distanceMatrix_mulVec_probVec_eval]; norm_num

/-- Expected distance from vertex `2` under `SimpleGraph.houseFinFiveProbVec` equals `3 / 2`. -/
theorem houseFinFive_distanceMatrix_mulVec_probVec_two :
    (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveProbVec) 2 = 3 / 2 := by
  rw [houseFinFive_distanceMatrix_mulVec_probVec_eval]; norm_num

/-- The minimum expected distance `min_u (D P)_u` on `SimpleGraph.houseFinFive` under
`SimpleGraph.houseFinFiveProbVec` equals `5 / 8`. -/
theorem inf'_houseFinFive_distanceMatrix_mulVec_probVec :
    Finset.univ.inf' Finset.univ_nonempty
      (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveProbVec) = 5 / 8 :=
  inf'_univ_eq 0 houseFinFive_distanceMatrix_mulVec_probVec_zero fun u ↦ by
    rw [houseFinFive_distanceMatrix_mulVec_probVec_eval]
    fin_cases u <;> norm_num

/-- The maximum expected distance `max_u (D P)_u` on `SimpleGraph.houseFinFive` under
`SimpleGraph.houseFinFiveProbVec` equals `3 / 2`. -/
theorem sup'_houseFinFive_distanceMatrix_mulVec_probVec :
    Finset.univ.sup' Finset.univ_nonempty
      (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveProbVec) = 3 / 2 :=
  sup'_univ_eq 2 houseFinFive_distanceMatrix_mulVec_probVec_two fun u ↦ by
    rw [houseFinFive_distanceMatrix_mulVec_probVec_eval]
    fin_cases u <;> norm_num

/-- Strict two-sided minimax inequalities `5 / 8 < 7 / 6 < 3 / 2` on `SimpleGraph.houseFinFive`
for `SimpleGraph.houseFinFiveCurvature` and `SimpleGraph.houseFinFiveProbVec`. -/
theorem strict_minimax_bounds_houseFinFive :
    Finset.univ.inf' Finset.univ_nonempty
        (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveProbVec) <
      (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ ∧
    (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ <
      Finset.univ.sup' Finset.univ_nonempty
        (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveProbVec) := by
  rw [inf'_houseFinFive_distanceMatrix_mulVec_probVec,
    sup'_houseFinFive_distanceMatrix_mulVec_probVec,
    card_div_norm_toLp_one_houseFinFiveCurvature]
  norm_num

end HouseFinFive

/-! ### 2. The 3-Vertex Path Graph `P₃` (`SimpleGraph.pathFinThree`) -/

section PathFinThree

/-- The 3-vertex path graph `P₃` (`0 - 1 - 2`) on `Fin 3`. -/
def pathFinThree : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Definitional unfolding of `SimpleGraph.pathFinThree`. -/
theorem pathFinThree_def :
    pathFinThree = SimpleGraph.fromRel fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := rfl

@[simp, grind =]
theorem pathFinThree_adj (u v : Fin 3) :
    pathFinThree.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  fin_cases u <;> fin_cases v <;> simp [pathFinThree_def]

/-- Computable decidability instance for adjacency in `SimpleGraph.pathFinThree`. -/
instance instDecidableRelPathFinThreeAdj : DecidableRel pathFinThree.Adj :=
  fun u v ↦ decidable_of_iff' _ (pathFinThree_adj u v)

private lemma exists_common_neighbor_pathFinThree :
    ∀ u v : Fin 3, u ≠ v → ¬ pathFinThree.Adj u v →
      ∃ w : Fin 3, pathFinThree.Adj u w ∧ pathFinThree.Adj w v := by
  decide

/-- The 3-vertex path graph `SimpleGraph.pathFinThree` is connected. -/
theorem connected_pathFinThree : pathFinThree.Connected :=
  connected_of_common_neighbor exists_common_neighbor_pathFinThree

/-- Exact all-pairs shortest-path distances in `SimpleGraph.pathFinThree`: diagonal pairs have
distance `0`, adjacent pairs have distance `1`, and the endpoint pair `{0, 2}` has distance `2`. -/
@[simp, grind =]
theorem dist_pathFinThree (u v : Fin 3) :
    pathFinThree.dist u v = if u = v then 0 else if pathFinThree.Adj u v then 1 else 2 :=
  dist_eq_ite_of_common_neighbor exists_common_neighbor_pathFinThree u v

/-- The endpoints `0` and `2` of `SimpleGraph.pathFinThree` lie at shortest-path distance `2`. -/
theorem dist_pathFinThree_zero_two : pathFinThree.dist 0 2 = 2 := by simp

/-- The boundary non-negative Steinerberger curvature vector `![3 / 2, 0, 3 / 2]` of the 3-vertex
path graph `SimpleGraph.pathFinThree`, vanishing at the midpoint `1`. -/
noncomputable def pathFinThreeCurvature : Fin 3 → ℝ :=
  ![3 / 2, 0, 3 / 2]

/-- Definitional unfolding of `SimpleGraph.pathFinThreeCurvature`. -/
theorem pathFinThreeCurvature_def : pathFinThreeCurvature = ![3 / 2, 0, 3 / 2] := rfl

@[simp, grind =]
theorem pathFinThreeCurvature_apply (v : Fin 3) :
    pathFinThreeCurvature v = if v = 1 then 0 else 3 / 2 := by
  fin_cases v <;> rfl

/-- `SimpleGraph.pathFinThreeCurvature` satisfies the Steinerberger curvature equation
`D w = 3 • 1` on `SimpleGraph.pathFinThree`. -/
theorem pathFinThree_distanceMatrix_mulVec :
    pathFinThree.distanceMatrix ℝ *ᵥ pathFinThreeCurvature = (Fintype.card (Fin 3) : ℝ) • 1 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Fintype.card_fin, Fin.sum_univ_three]
  fin_cases u <;> norm_num [dist_pathFinThree, pathFinThree_adj, pathFinThreeCurvature_apply]

/-- Every coordinate of `SimpleGraph.pathFinThreeCurvature` is nonnegative. -/
theorem pathFinThreeCurvature_nonneg (v : Fin 3) : 0 ≤ pathFinThreeCurvature v := by
  fin_cases v <;> norm_num [pathFinThreeCurvature_apply]

/-- The minimum entry of `SimpleGraph.pathFinThreeCurvature` over `Fin 3` is `0`, witnessing the
boundary case `min_i w_i = 0`. -/
theorem inf'_pathFinThreeCurvature :
    Finset.univ.inf' Finset.univ_nonempty pathFinThreeCurvature = 0 :=
  inf'_univ_eq 1 (by norm_num [pathFinThreeCurvature_apply]) pathFinThreeCurvature_nonneg

/-- The sum of absolute values of `SimpleGraph.pathFinThreeCurvature` equals `3`. -/
theorem sum_abs_pathFinThreeCurvature : ∑ v : Fin 3, |pathFinThreeCurvature v| = 3 := by
  rw [Fin.sum_univ_three]
  norm_num [pathFinThreeCurvature_apply]

/-- The `ℓ¹` norm `‖WithLp.toLp 1 pathFinThreeCurvature‖` equals `3`. -/
theorem norm_toLp_one_pathFinThreeCurvature :
    ‖WithLp.toLp 1 pathFinThreeCurvature‖ = 3 := by
  rw [norm_toLp_one_eq_sum_abs, sum_abs_pathFinThreeCurvature]

/-- The Steinerberger minimax ratio `|V| / ‖w‖₁` for `SimpleGraph.pathFinThreeCurvature` equals
`1`. -/
theorem card_div_norm_toLp_one_pathFinThreeCurvature :
    (Fintype.card (Fin 3) : ℝ) / ‖WithLp.toLp 1 pathFinThreeCurvature‖ = 1 := by
  rw [Fintype.card_fin, norm_toLp_one_pathFinThreeCurvature]
  norm_num

/-- Boundary probability weight vector `![1 / 2, 1 / 2, 0]` on `Fin 3` supported on `{0, 1}`. -/
noncomputable def pathFinThreeProbVec : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 0]

/-- Definitional unfolding of `SimpleGraph.pathFinThreeProbVec`. -/
theorem pathFinThreeProbVec_def : pathFinThreeProbVec = ![1 / 2, 1 / 2, 0] := rfl

@[simp, grind =]
theorem pathFinThreeProbVec_apply (v : Fin 3) :
    pathFinThreeProbVec v = if v = 2 then 0 else 1 / 2 := by
  fin_cases v <;> rfl

/-- Every coordinate of `SimpleGraph.pathFinThreeProbVec` is nonnegative. -/
theorem pathFinThreeProbVec_nonneg (v : Fin 3) : 0 ≤ pathFinThreeProbVec v := by
  fin_cases v <;> norm_num [pathFinThreeProbVec_apply]

/-- The coordinates of `SimpleGraph.pathFinThreeProbVec` sum to `1`. -/
theorem sum_pathFinThreeProbVec : ∑ v : Fin 3, pathFinThreeProbVec v = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [pathFinThreeProbVec_apply]

private lemma pathFinThree_distanceMatrix_mulVec_probVec_eval (u : Fin 3) :
    (pathFinThree.distanceMatrix ℝ *ᵥ pathFinThreeProbVec) u =
      if u = 2 then 3 / 2 else 1 / 2 := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Fin.sum_univ_three]
  fin_cases u <;> norm_num [dist_pathFinThree, pathFinThree_adj, pathFinThreeProbVec_apply]

/-- The minimum expected distance `min_u (D P)_u` on `SimpleGraph.pathFinThree` under
`SimpleGraph.pathFinThreeProbVec` equals `1 / 2`. -/
theorem inf'_pathFinThree_distanceMatrix_mulVec_probVec :
    Finset.univ.inf' Finset.univ_nonempty
      (pathFinThree.distanceMatrix ℝ *ᵥ pathFinThreeProbVec) = 1 / 2 :=
  inf'_univ_eq 0 (by rw [pathFinThree_distanceMatrix_mulVec_probVec_eval]; norm_num) fun u ↦ by
    rw [pathFinThree_distanceMatrix_mulVec_probVec_eval]
    fin_cases u <;> norm_num

/-- The maximum expected distance `max_u (D P)_u` on `SimpleGraph.pathFinThree` under
`SimpleGraph.pathFinThreeProbVec` equals `3 / 2`. -/
theorem sup'_pathFinThree_distanceMatrix_mulVec_probVec :
    Finset.univ.sup' Finset.univ_nonempty
      (pathFinThree.distanceMatrix ℝ *ᵥ pathFinThreeProbVec) = 3 / 2 :=
  sup'_univ_eq 2 (by rw [pathFinThree_distanceMatrix_mulVec_probVec_eval]; norm_num) fun u ↦ by
    rw [pathFinThree_distanceMatrix_mulVec_probVec_eval]
    fin_cases u <;> norm_num

end PathFinThree

/-! ### 3. The 4-Vertex Star Graph `K₁,₃` (`SimpleGraph.starFinFour`) -/

section StarFinFour

/-- The 4-vertex star graph `K₁,₃` on `Fin 4` with central hub `0` adjacent to the three leaves
`1`, `2`, and `3`. -/
def starFinFour : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦ u = 0 ∧ v ≠ 0

/-- Definitional unfolding of `SimpleGraph.starFinFour`. -/
theorem starFinFour_def :
    starFinFour = SimpleGraph.fromRel fun u v ↦ u = 0 ∧ v ≠ 0 := rfl

@[simp, grind =]
theorem starFinFour_adj (u v : Fin 4) :
    starFinFour.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by
  fin_cases u <;> fin_cases v <;> simp [starFinFour_def]

/-- Computable decidability instance for adjacency in `SimpleGraph.starFinFour`. -/
instance instDecidableRelStarFinFourAdj : DecidableRel starFinFour.Adj :=
  fun u v ↦ decidable_of_iff' _ (starFinFour_adj u v)

private lemma exists_common_neighbor_starFinFour :
    ∀ u v : Fin 4, u ≠ v → ¬ starFinFour.Adj u v →
      ∃ w : Fin 4, starFinFour.Adj u w ∧ starFinFour.Adj w v := by
  decide

/-- The 4-vertex star graph `SimpleGraph.starFinFour` is connected. -/
theorem connected_starFinFour : starFinFour.Connected :=
  connected_of_common_neighbor exists_common_neighbor_starFinFour

/-- Exact all-pairs shortest-path distances in `SimpleGraph.starFinFour`: diagonal pairs have
distance `0`, hub-leaf pairs have distance `1`, and distinct leaves have distance `2`. -/
@[simp, grind =]
theorem dist_starFinFour (u v : Fin 4) :
    starFinFour.dist u v = if u = v then 0 else if starFinFour.Adj u v then 1 else 2 :=
  dist_eq_ite_of_common_neighbor exists_common_neighbor_starFinFour u v

/-- Every leaf `v ≠ 0` of `SimpleGraph.starFinFour` has distance `1` from the hub `0`. -/
theorem dist_starFinFour_zero_of_ne {v : Fin 4} (hv : v ≠ 0) : starFinFour.dist 0 v = 1 := by
  simp [hv, hv.symm]

/-- Any two distinct leaves `u, v ≠ 0` of `SimpleGraph.starFinFour` have shortest-path distance
`2`. -/
theorem dist_starFinFour_leaves {u v : Fin 4} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    starFinFour.dist u v = 2 := by
  simp [hu, hv, huv]

/-- The signed Steinerberger curvature vector `![-4 / 3, 4 / 3, 4 / 3, 4 / 3]` of the 4-vertex star
graph `SimpleGraph.starFinFour`, negatively curved at the central hub `0`. -/
noncomputable def starFinFourCurvature : Fin 4 → ℝ :=
  ![-4 / 3, 4 / 3, 4 / 3, 4 / 3]

/-- Definitional unfolding of `SimpleGraph.starFinFourCurvature`. -/
theorem starFinFourCurvature_def :
    starFinFourCurvature = ![-4 / 3, 4 / 3, 4 / 3, 4 / 3] := rfl

@[simp, grind =]
theorem starFinFourCurvature_apply (v : Fin 4) :
    starFinFourCurvature v = if v = 0 then -4 / 3 else 4 / 3 := by
  fin_cases v <;> rfl

/-- `SimpleGraph.starFinFourCurvature` satisfies the Steinerberger curvature equation
`D w = 4 • 1` on `SimpleGraph.starFinFour`. -/
theorem starFinFour_distanceMatrix_mulVec :
    starFinFour.distanceMatrix ℝ *ᵥ starFinFourCurvature = (Fintype.card (Fin 4) : ℝ) • 1 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Fintype.card_fin, Fin.sum_univ_four]
  fin_cases u <;> norm_num [dist_starFinFour, starFinFour_adj, starFinFourCurvature_apply]

/-- The hub coordinate `starFinFourCurvature 0` equals `-4 / 3`. -/
theorem starFinFourCurvature_zero : starFinFourCurvature 0 = -4 / 3 := by simp

/-- The hub coordinate `starFinFourCurvature 0` is strictly negative. -/
theorem starFinFourCurvature_zero_lt_zero : starFinFourCurvature 0 < 0 := by
  norm_num [starFinFourCurvature_apply]

/-- The minimum entry of `SimpleGraph.starFinFourCurvature` over `Fin 4` equals `-4 / 3`. -/
theorem inf'_starFinFourCurvature :
    Finset.univ.inf' Finset.univ_nonempty starFinFourCurvature = -4 / 3 :=
  inf'_univ_eq 0 starFinFourCurvature_zero fun v ↦ by
    fin_cases v <;> norm_num [starFinFourCurvature_apply]

/-- The minimum entry of `SimpleGraph.starFinFourCurvature` is strictly negative (`-4 / 3 < 0`). -/
theorem inf'_starFinFourCurvature_lt_zero :
    Finset.univ.inf' Finset.univ_nonempty starFinFourCurvature < 0 := by
  rw [inf'_starFinFourCurvature]; norm_num

/-- The sum of absolute values of `SimpleGraph.starFinFourCurvature` equals `16 / 3`. -/
theorem sum_abs_starFinFourCurvature : ∑ v : Fin 4, |starFinFourCurvature v| = 16 / 3 := by
  rw [Fin.sum_univ_four]
  norm_num [starFinFourCurvature_apply]

/-- The `ℓ¹` norm `‖WithLp.toLp 1 starFinFourCurvature‖` equals `16 / 3`. -/
theorem norm_toLp_one_starFinFourCurvature :
    ‖WithLp.toLp 1 starFinFourCurvature‖ = 16 / 3 := by
  rw [norm_toLp_one_eq_sum_abs, sum_abs_starFinFourCurvature]

/-- The Steinerberger minimax ratio `|V| / ‖w‖₁` for `SimpleGraph.starFinFourCurvature` equals
`3 / 4`. -/
theorem card_div_norm_toLp_one_starFinFourCurvature :
    (Fintype.card (Fin 4) : ℝ) / ‖WithLp.toLp 1 starFinFourCurvature‖ = 3 / 4 := by
  rw [Fintype.card_fin, norm_toLp_one_starFinFourCurvature]
  norm_num

/-- Leaf-uniform probability weight vector `![0, 1 / 3, 1 / 3, 1 / 3]` on `Fin 4`, assigning mass
`0` to the hub `0` and mass `1 / 3` to each leaf `1, 2, 3`. -/
noncomputable def starFinFourLeafProbVec : Fin 4 → ℝ :=
  ![0, 1 / 3, 1 / 3, 1 / 3]

/-- Definitional unfolding of `SimpleGraph.starFinFourLeafProbVec`. -/
theorem starFinFourLeafProbVec_def :
    starFinFourLeafProbVec = ![0, 1 / 3, 1 / 3, 1 / 3] := rfl

@[simp, grind =]
theorem starFinFourLeafProbVec_apply (v : Fin 4) :
    starFinFourLeafProbVec v = if v = 0 then 0 else 1 / 3 := by
  fin_cases v <;> rfl

/-- Every coordinate of `SimpleGraph.starFinFourLeafProbVec` is nonnegative. -/
theorem starFinFourLeafProbVec_nonneg (v : Fin 4) : 0 ≤ starFinFourLeafProbVec v := by
  fin_cases v <;> norm_num [starFinFourLeafProbVec_apply]

/-- The coordinates of `SimpleGraph.starFinFourLeafProbVec` sum to `1`. -/
theorem sum_starFinFourLeafProbVec : ∑ v : Fin 4, starFinFourLeafProbVec v = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [starFinFourLeafProbVec_apply]

private lemma starFinFour_distanceMatrix_mulVec_leafProbVec_eval (u : Fin 4) :
    (starFinFour.distanceMatrix ℝ *ᵥ starFinFourLeafProbVec) u =
      if u = 0 then 1 else 4 / 3 := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Fin.sum_univ_four]
  fin_cases u <;> norm_num [dist_starFinFour, starFinFour_adj, starFinFourLeafProbVec_apply]

/-- The minimum expected distance `min_u (D P)_u` on `SimpleGraph.starFinFour` under
`SimpleGraph.starFinFourLeafProbVec` equals `1` (attained at the hub `0`). -/
theorem inf'_starFinFour_distanceMatrix_mulVec_leafProbVec :
    Finset.univ.inf' Finset.univ_nonempty
      (starFinFour.distanceMatrix ℝ *ᵥ starFinFourLeafProbVec) = 1 :=
  inf'_univ_eq 0 (by rw [starFinFour_distanceMatrix_mulVec_leafProbVec_eval]; norm_num) fun u ↦ by
    rw [starFinFour_distanceMatrix_mulVec_leafProbVec_eval]
    fin_cases u <;> norm_num

/-- The maximum expected distance `max_u (D P)_u` on `SimpleGraph.starFinFour` under
`SimpleGraph.starFinFourLeafProbVec` equals `4 / 3` (attained at every leaf). -/
theorem sup'_starFinFour_distanceMatrix_mulVec_leafProbVec :
    Finset.univ.sup' Finset.univ_nonempty
      (starFinFour.distanceMatrix ℝ *ᵥ starFinFourLeafProbVec) = 4 / 3 :=
  sup'_univ_eq 1 (by rw [starFinFour_distanceMatrix_mulVec_leafProbVec_eval]; norm_num) fun u ↦ by
    rw [starFinFour_distanceMatrix_mulVec_leafProbVec_eval]
    fin_cases u <;> norm_num

/-- Sharpness of the `0 ≤ min_i w_i` hypothesis for the lower bound `A ≤ |V| / ‖w‖₁`: on
`SimpleGraph.starFinFour` with signed curvature `SimpleGraph.starFinFourCurvature` and
`SimpleGraph.starFinFourLeafProbVec`, `|V| / ‖w‖₁ = 3 / 4 < 1 = A`. -/
theorem card_div_norm_lt_inf'_starFinFour_leafProbVec :
    (Fintype.card (Fin 4) : ℝ) / ‖WithLp.toLp 1 starFinFourCurvature‖ <
      Finset.univ.inf' Finset.univ_nonempty
        (starFinFour.distanceMatrix ℝ *ᵥ starFinFourLeafProbVec) := by
  rw [card_div_norm_toLp_one_starFinFourCurvature,
    inf'_starFinFour_distanceMatrix_mulVec_leafProbVec]
  norm_num

/-- Persistence of the upper bound `|V| / ‖w‖₁ ≤ B` for signed curvature: on
`SimpleGraph.starFinFour` with `SimpleGraph.starFinFourCurvature` (`min_i w_i = -4 / 3 < 0`) and
`SimpleGraph.starFinFourLeafProbVec`, `|V| / ‖w‖₁ = 3 / 4 ≤ 4 / 3 = B`. -/
theorem card_div_norm_le_sup'_starFinFour_leafProbVec :
    (Fintype.card (Fin 4) : ℝ) / ‖WithLp.toLp 1 starFinFourCurvature‖ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (starFinFour.distanceMatrix ℝ *ᵥ starFinFourLeafProbVec) := by
  rw [card_div_norm_toLp_one_starFinFourCurvature,
    sup'_starFinFour_distanceMatrix_mulVec_leafProbVec]
  norm_num

end StarFinFour

end SimpleGraph

end Papers.arxiv_2405_13047
