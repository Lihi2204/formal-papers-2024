module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Venkateshwaran, Indu Kant Deo, Jasmin
   Jelovica, Rajeev K. Jaiman, "A multi-objective optimization framework for reducing the impact
   of ship noise on marine mammals", arXiv:2402.02647 (v1), https://arxiv.org/abs/2402.02647v1.
   Original paper copyright (c) 2024 Akash Venkateshwaran, Indu Kant Deo, Jasmin Jelovica,
   Rajeev K. Jaiman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.Hypervolume
public import PaperLib.Optimization.Multiobjective.Topsis
public import Papers.arxiv_2402_02647.Acoustics
public import Papers.arxiv_2402_02647.FuelPropulsion

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Objective Voyage Optimization, Ideal–Nadir Normalization, TOPSIS, and Hypervolume Tuning

This module formalizes in Lean with standard Lean axioms the bi-objective voyage optimization
problem, ideal–nadir objective normalization, TOPSIS trade-off selection, and hypervolume-guided
NSGA-II hyperparameter tuning framework of Venkateshwaran, Deo, Jelovica, and Jaiman
(`arXiv:2402.02647v1`):

1. **Bi-objective voyage problem, convexity, and inverse-sixth-power slowdown law**:
   `voyageFeasibleSet`, `voyageObjectivePair`, and `voyageSpeedNoiseFuelObjective` combining
   `rossVoyageNoiseObjective` and `lapKellerVoyageFuel`; convexity of `voyageFeasibleSet` on
   positive speeds when `pBrake` is convex (including cubic brake power $P_B(v) = c_P v^3$);
   strict convexity of any convex scalarization on the positive speed orthant, yielding unique
   minimizers and Pareto efficiency; and the interior KKT inverse-sixth-power balance
   $W_i v_i^6 / d_i = c$, showing that speeds decrease near susceptible marine mammals and
   increase in low-susceptibility legs.
2. **Ideal–nadir vectors and objective normalization**: `idealVector`, `nadirVector`,
   `normalizeObjectives`, and `normalizedVoyageObjectives`, proving strict separation
   $\mathcal{J}^*_k < \mathcal{J}^N_k$ when individual minimizers are distinct, corner
   evaluations $(0, 1)$ and $(1, 0)$, and invariance of Pareto efficiency and weak Pareto
   efficiency under normalization.
3. **TOPSIS multi-criteria trade-off selection**: `equalWeightsFin2` and
   `voyageTopsisCloseness` wrapping `Multiobjective.finsetTopsisScore` on normalized bi-objective
   values, proving unit-weight invariance, closeness range $[0, 1]$, Pareto efficiency of every
   TOPSIS-optimal solution, and existence of a Pareto-efficient TOPSIS trade-off solution on any
   nonempty finite Pareto front.
4. **Hypervolume indicator and SMAC3 configuration space**: `maxHypervolume` connecting
   maximization-order hypervolume $\mathcal{L}(\bigcup_{a \in A} \{b \mid a \ge b \ge r\})$ to
   `Multiobjective.hypervolume` via negation duality, together with `Nsga2Config`,
   `Nsga2Config.IsAdmissible`, and admissibility of `smac3OptimalNsga2Config = ⟨200, 0.88, 0.025⟩`.

## Main declarations

* `Papers.arxiv_2402_02647.voyageFeasibleSet`, `voyageObjectivePair`,
  `voyageSpeedNoiseFuelObjective`, `convex_voyageFeasibleSet`, `convex_voyageFeasibleSet_cubic`:
  constrained bi-objective voyage optimization formulation and feasible-set convexity.
* `Papers.arxiv_2402_02647.strictConvexOn_weightedObj_voyageSpeedNoiseFuelObjective`,
  `isEfficient_voyageSpeedNoiseFuelObjective_of_isMinOn_weightedObj`,
  `unique_min_fifth_pow_of_inv_sixth_balance`, `speed_lt_of_weight_gt_equidistant`:
  strict convexity of scalarized noise–fuel objectives, Pareto efficiency, and the interior
  inverse-sixth-power speed-allocation optimality theorem.
* `Papers.arxiv_2402_02647.idealVector`, `nadirVector`, `normalizeObjectives`,
  `normalizedVoyageObjectives`, `idealVector_lt_nadirVector`,
  `isEfficient_normalizeObjectives_iff`, `isWeaklyEfficient_normalizeObjectives_iff`:
  ideal–nadir normalization, corner values, and Pareto-efficiency invariance.
* `Papers.arxiv_2402_02647.equalWeightsFin2`, `voyageTopsisCloseness`,
  `isEfficient_of_isMaxOn_voyageTopsisCloseness`,
  `exists_isMaxOn_and_isEfficient_voyageTopsisCloseness`: equal-weight TOPSIS trade-off ranking
  and Pareto efficiency.
* `Papers.arxiv_2402_02647.maxHypervolume`, `Nsga2Config`, `Nsga2Config.IsAdmissible`,
  `smac3OptimalNsga2Config`, `smac3OptimalNsga2Config_isAdmissible`: hypervolume indicator and
  SMAC3 hyperparameter search space for NSGA-II.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.02647v1`):
* Section 4 (`\label{sec_opt_toolbox}`, lines 506–510) & Eq. (14) (lines 526–539):
  `voyageFeasibleSet`, `voyageObjectivePair`, `voyageSpeedNoiseFuelObjective`,
  `convex_voyageFeasibleSet`, `convex_voyageFeasibleSet_cubic`,
  `strictConvexOn_weightedObj_voyageSpeedNoiseFuelObjective`,
  `unique_min_fifth_pow_of_inv_sixth_balance`, `speed_lt_of_weight_gt_equidistant`.
* Section 4, Eqs. (12)–(13) (`\label{eq_ideal_nadir}`, lines 511–525):
  `idealVector`, `nadirVector`, `normalizeObjectives`, `normalizedVoyageObjectives`,
  `idealVector_lt_nadirVector`, `isEfficient_normalizeObjectives_iff`.
* Section 4 (lines 582–585): `equalWeightsFin2`, `voyageTopsisCloseness`,
  `isEfficient_of_isMaxOn_voyageTopsisCloseness`,
  `exists_isMaxOn_and_isEfficient_voyageTopsisCloseness`.
* Appendix C (`\label{sec_hyperparam}`, Table 3 `\label{tab_config}`, Eqs. (15)–(16),
  lines 843–892): `maxHypervolume`, `Nsga2Config`, `Nsga2Config.IsAdmissible`,
  `smac3OptimalNsga2Config`, `smac3OptimalNsga2Config_isAdmissible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02647

open Multiobjective

/-! ### Part 1: Bi-Objective Voyage Optimization Problem, Convexity, and Slowdown Law -/

/-- Feasible set of leg speed profiles satisfying positive speeds, arrival deadline `eta`,
speed box `[vMin, vMax]`, and engine brake-power bound `pBrake (v i) ≤ pMax`. -/
@[expose] def voyageFeasibleSet {L : ℕ} (d : Fin L → ℝ) (eta vMin vMax : ℝ)
    (pBrake : ℝ → ℝ) (pMax : ℝ) : Set (Fin L → ℝ) :=
  {v : Fin L → ℝ | IsVoyageFeasible d eta vMin vMax pBrake pMax v}

theorem voyageFeasibleSet_def {L : ℕ} (d : Fin L → ℝ) (eta vMin vMax : ℝ)
    (pBrake : ℝ → ℝ) (pMax : ℝ) :
    voyageFeasibleSet d eta vMin vMax pBrake pMax =
      {v : Fin L → ℝ | IsVoyageFeasible d eta vMin vMax pBrake pMax v} := rfl

@[simp, grind =]
theorem mem_voyageFeasibleSet_iff {L : ℕ} {d : Fin L → ℝ} {eta vMin vMax pMax : ℝ}
    {pBrake : ℝ → ℝ} {v : Fin L → ℝ} :
    v ∈ voyageFeasibleSet d eta vMin vMax pBrake pMax ↔
      IsVoyageFeasible d eta vMin vMax pBrake pMax v := Iff.rfl

/-- Every feasible speed profile lies in the positive speed orthant `{v | ∀ i, 0 < v i}`. -/
theorem voyageFeasibleSet_subset_pos {L : ℕ} (d : Fin L → ℝ) (eta vMin vMax : ℝ)
    (pBrake : ℝ → ℝ) (pMax : ℝ) :
    voyageFeasibleSet d eta vMin vMax pBrake pMax ⊆ {v : Fin L → ℝ | ∀ i, 0 < v i} :=
  fun _ hv ↦ hv.1

/-- The uniform-speed profile `constantVoyageSpeed d eta` belongs to `voyageFeasibleSet`
whenever `D / eta ∈ [vMin, vMax]` and `pBrake (D / eta) ≤ pMax`. -/
theorem constantVoyageSpeed_mem_voyageFeasibleSet {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ}
    {eta vMin vMax pMax : ℝ} {pBrake : ℝ → ℝ}
    (hd : ∀ i, 0 < d i) (heta : 0 < eta)
    (hvMin : vMin ≤ (∑ j, d j) / eta) (hvMax : (∑ j, d j) / eta ≤ vMax)
    (hpMax : pBrake ((∑ j, d j) / eta) ≤ pMax) :
    constantVoyageSpeed d eta ∈ voyageFeasibleSet d eta vMin vMax pBrake pMax :=
  isVoyageFeasible_constantVoyageSpeed hL hd heta hvMin hvMax hpMax

/-- Bi-objective vector `(j1 v, j2 v) : Fin 2 → ℝ` pairing two scalar voyage objectives. -/
@[expose] def voyageObjectivePair {U : Type*} (j1 j2 : U → ℝ) (v : U) : Fin 2 → ℝ :=
  ![j1 v, j2 v]

theorem voyageObjectivePair_def {U : Type*} (j1 j2 : U → ℝ) :
    voyageObjectivePair j1 j2 = fun v ↦ ![j1 v, j2 v] := rfl

@[simp, grind =]
theorem voyageObjectivePair_apply_zero {U : Type*} (j1 j2 : U → ℝ) (v : U) :
    voyageObjectivePair j1 j2 v 0 = j1 v := rfl

@[simp, grind =]
theorem voyageObjectivePair_apply_one {U : Type*} (j1 j2 : U → ℝ) (v : U) :
    voyageObjectivePair j1 j2 v 1 = j2 v := rfl

/-- Bi-objective voyage performance map combining total Ross underwater radiated noise
`rossVoyageNoiseObjective` (criterion `0`) and quadratic-drag Lap–Keller voyage fuel consumption
`lapKellerVoyageFuel` (criterion `1`). -/
@[expose] noncomputable def voyageSpeedNoiseFuelObjective {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (d : Fin L → ℝ) (kFuel : ℝ) (v : Fin L → ℝ) : Fin 2 → ℝ :=
  voyageObjectivePair
    (rossVoyageNoiseObjective i0 dt freq df tl α)
    (lapKellerVoyageFuel d kFuel) v

theorem voyageSpeedNoiseFuelObjective_def {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (d : Fin L → ℝ) (kFuel : ℝ) :
    voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel =
      voyageObjectivePair
        (rossVoyageNoiseObjective i0 dt freq df tl α)
        (lapKellerVoyageFuel d kFuel) := rfl

@[simp, grind =]
theorem voyageSpeedNoiseFuelObjective_apply_zero {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (d : Fin L → ℝ) (kFuel : ℝ) (v : Fin L → ℝ) :
    voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel v 0 =
      rossVoyageNoiseObjective i0 dt freq df tl α v := rfl

@[simp, grind =]
theorem voyageSpeedNoiseFuelObjective_apply_one {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (d : Fin L → ℝ) (kFuel : ℝ) (v : Fin L → ℝ) :
    voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel v 1 =
      lapKellerVoyageFuel d kFuel v := rfl

/-- Internal helper: leg sailing time `v ↦ d / v` is convex on `(0, ∞)` whenever `0 ≤ d`. -/
private lemma convexOn_legSailingTime_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (legSailingTime d) := by
  rcases hd.eq_or_lt with rfl | hpos
  · have hzero : legSailingTime 0 = fun _ ↦ (0 : ℝ) := by ext v; rw [legSailingTime_def]; simp
    rw [hzero]
    exact convexOn_const 0 (convex_Ioi (0 : ℝ))
  · exact (strictConvexOn_legSailingTime hpos).convexOn

/-- Convexity of `voyageFeasibleSet` on positive leg speeds whenever all leg distances satisfy
`0 ≤ d i` and the engine brake-power curve `pBrake` is convex on `(0, ∞)`. -/
theorem convex_voyageFeasibleSet {L : ℕ} {d : Fin L → ℝ} (eta vMin vMax pMax : ℝ)
    {pBrake : ℝ → ℝ} (hd : ∀ i, 0 ≤ d i) (hp : ConvexOn ℝ (Set.Ioi 0) pBrake) :
    Convex ℝ (voyageFeasibleSet d eta vMin vMax pBrake pMax) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx_pos, hx_arr, hx_box, hx_pow⟩ := hx
  obtain ⟨hy_pos, hy_arr, hy_box, hy_pow⟩ := hy
  refine ⟨fun i ↦ convex_Ioi (0 : ℝ) (hx_pos i) (hy_pos i) ha hb hab, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsum : voyageArrivalTime d (a • x + b • y) ≤
        a * voyageArrivalTime d x + b * voyageArrivalTime d y := by
      rw [voyageArrivalTime_def, voyageArrivalTime_def, voyageArrivalTime_def,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (convexOn_legSailingTime_of_nonneg (hd i)).2 (hx_pos i) (hy_pos i) ha hb hab
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    calc
      voyageArrivalTime d (a • x + b • y)
          ≤ a * voyageArrivalTime d x + b * voyageArrivalTime d y := hsum
      _ ≤ a * eta + b * eta :=
          add_le_add (mul_le_mul_of_nonneg_left hx_arr ha) (mul_le_mul_of_nonneg_left hy_arr hb)
      _ = eta := by linear_combination eta * hab
  · exact convex_Icc vMin vMax (hx_box i) (hy_box i) ha hb hab
  · have hpi := hp.2 (hx_pos i) (hy_pos i) ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpi ⊢
    calc
      pBrake (a * x i + b * y i) ≤ a * pBrake (x i) + b * pBrake (y i) := hpi
      _ ≤ a * pMax + b * pMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hx_pow i) ha)
            (mul_le_mul_of_nonneg_left (hy_pow i) hb)
      _ = pMax := by linear_combination pMax * hab

/-- Convexity of `voyageFeasibleSet` for the cubic propulsion brake-power law
$P_B(v) = c_P v^3$ (`0 ≤ cP`) and nonnegative leg distances. -/
theorem convex_voyageFeasibleSet_cubic {L : ℕ} {d : Fin L → ℝ} (eta vMin vMax pMax : ℝ)
    {cP : ℝ} (hd : ∀ i, 0 ≤ d i) (hcP : 0 ≤ cP) :
    Convex ℝ (voyageFeasibleSet d eta vMin vMax (fun v ↦ cP * v ^ (3 : ℕ)) pMax) := by
  have hcube : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun v : ℝ ↦ v ^ (3 : ℕ)) :=
    (convexOn_pow 3).subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))
  exact convex_voyageFeasibleSet eta vMin vMax pMax hd (hcube.smul hcP)

/-- Internal helper: a nonnegative nontrivial linear combination `w₁ * j1 + w₂ * j2` of two
strictly convex functions on a convex set `s` is strictly convex. -/
private lemma strictConvexOn_weightedObj_fin_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {j1 j2 : E → ℝ} (hj1 : StrictConvexOn ℝ s j1) (hj2 : StrictConvexOn ℝ s j2)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_sum : 0 < w₁ + w₂) :
    StrictConvexOn ℝ s (weightedObj ![w₁, w₂] (voyageObjectivePair j1 j2)) := by
  refine ⟨hj1.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, voyageObjectivePair_apply_zero, voyageObjectivePair_apply_one,
    smul_eq_mul]
  rcases hw₁.eq_or_lt with rfl | hw₁_pos
  · have hw₂_pos : 0 < w₂ := by linarith
    have h2 := hj2.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h2
    nlinarith
  · have h1 := hj1.2 hx hy hxy ha hb hab
    have h2 := hj2.convexOn.2 hx hy ha.le hb.le hab
    simp only [smul_eq_mul] at h1 h2
    nlinarith

/-- Strict convexity of every nontrivial convex scalarization
`weightedObj ![w₁, w₂] (voyageSpeedNoiseFuelObjective ...)` (`w₁, w₂ ≥ 0`, `w₁ + w₂ > 0`) on the
positive speed orthant `{v : Fin L → ℝ | ∀ i, 0 < v i}`. -/
theorem strictConvexOn_weightedObj_voyageSpeedNoiseFuelObjective
    {L m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] [Nonempty κ]
    {i0 dt : ℝ} {freq df : κ → ℝ} (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    {d : Fin L → ℝ} {kFuel w₁ w₂ : ℝ}
    (hi0 : 0 < i0) (hdt : 0 < dt) (hfreq : ∀ k, 0 < freq k) (hdf : ∀ k, 0 < df k)
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_sum : 0 < w₁ + w₂) :
    StrictConvexOn ℝ {v : Fin L → ℝ | ∀ i, 0 < v i}
      (weightedObj ![w₁, w₂]
        (voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel)) :=
  strictConvexOn_weightedObj_fin_two
    (strictConvexOn_rossVoyageNoiseObjective tl α hi0 hdt hfreq hdf)
    (strictConvexOn_pos_lapKellerVoyageFuel hd hk) hw₁ hw₂ hw_sum

/-- Internal helper: any minimizer of a strictly convex function on a set `S` is unique. -/
private lemma eq_of_isMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ S f)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hmin : IsMinOn f S x) (hley : f y ≤ f x) :
    y = x := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x ∈ S :=
    hf.1 hy hx (by norm_num) (by norm_num) (by norm_num)
  have hlt := hf.2 hy hx hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle_mid : f x ≤ f ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) := hmin hmid
  linarith

/-- On any convex subset `S` of positive speed profiles, a minimizer `vStar ∈ S` of any
nontrivial convex scalarization `weightedObj ![w₁, w₂] (voyageSpeedNoiseFuelObjective ...)`
(`w₁, w₂ ≥ 0`, `w₁ + w₂ > 0`) is the unique minimizer on `S` and is Pareto efficient. -/
theorem isEfficient_voyageSpeedNoiseFuelObjective_of_isMinOn_weightedObj
    {L m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] [Nonempty κ]
    {i0 dt : ℝ} {freq df : κ → ℝ} (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    {d : Fin L → ℝ} {kFuel w₁ w₂ : ℝ}
    (hi0 : 0 < i0) (hdt : 0 < dt) (hfreq : ∀ k, 0 < freq k) (hdf : ∀ k, 0 < df k)
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_sum : 0 < w₁ + w₂)
    {S : Set (Fin L → ℝ)} (hS_conv : Convex ℝ S)
    (hS_pos : S ⊆ {v : Fin L → ℝ | ∀ i, 0 < v i})
    {vStar : Fin L → ℝ} (hvStar : vStar ∈ S)
    (hmin : IsMinOn
      (weightedObj ![w₁, w₂] (voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel))
      S vStar) :
    (∀ v ∈ S, v ≠ vStar →
      weightedObj ![w₁, w₂] (voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel) vStar <
        weightedObj ![w₁, w₂] (voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel) v) ∧
      IsEfficient S (voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel) vStar := by
  have hsc := (strictConvexOn_weightedObj_voyageSpeedNoiseFuelObjective
    tl α hi0 hdt hfreq hdf hd hk hw₁ hw₂ hw_sum).subset hS_pos hS_conv
  have hstrict : ∀ v ∈ S, v ≠ vStar →
      weightedObj ![w₁, w₂] (voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel) vStar <
        weightedObj ![w₁, w₂] (voyageSpeedNoiseFuelObjective i0 dt freq df tl α d kFuel) v := by
    intro v hv hne
    by_contra hle
    exact hne (eq_of_isMinOn_of_strictConvexOn hsc hvStar hv hmin (not_lt.mp hle))
  have hw_nonneg : ∀ k : Fin 2, 0 ≤ (![w₁, w₂] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> assumption
  exact ⟨hstrict, isEfficient_of_strictMinOn_weightedObj hvStar hw_nonneg hstrict⟩

/-- Internal supporting-hyperplane inequality for `v ↦ v⁵` versus `v ↦ 1 / v` on `(0, ∞)`:
`v⁵ - v₀⁵ + 5 v₀⁶ (1 / v - 1 / v₀) = v₀⁵ (v / v₀ - 1)² (∑_{k=0}^4 (k + 1) (v / v₀)^k) ≥ 0`,
with equality if and only if `v = v₀`. -/
private lemma fifth_pow_kkt_supporting_ineq {v₀ v : ℝ} (hv₀ : 0 < v₀) (hv : 0 < v) :
    0 ≤ v ^ (5 : ℕ) - v₀ ^ (5 : ℕ) + 5 * v₀ ^ (6 : ℕ) * (1 / v - 1 / v₀) ∧
      (v ^ (5 : ℕ) - v₀ ^ (5 : ℕ) + 5 * v₀ ^ (6 : ℕ) * (1 / v - 1 / v₀) = 0 ↔ v = v₀) := by
  set x : ℝ := v / v₀
  have hx : 0 < x := div_pos hv hv₀
  have hpoly : 0 < x ^ 4 + 2 * x ^ 3 + 3 * x ^ 2 + 4 * x + 5 := by positivity
  have hid : v ^ (5 : ℕ) - v₀ ^ (5 : ℕ) + 5 * v₀ ^ (6 : ℕ) * (1 / v - 1 / v₀) =
      (v₀ ^ (5 : ℕ) * (x ^ 4 + 2 * x ^ 3 + 3 * x ^ 2 + 4 * x + 5) / x) * (x - 1) ^ 2 := by
    dsimp only [x]
    field_simp [hv₀.ne', hv.ne']
    ring
  have hcoeff : 0 < v₀ ^ (5 : ℕ) * (x ^ 4 + 2 * x ^ 3 + 3 * x ^ 2 + 4 * x + 5) / x := by
    positivity
  refine ⟨?_, ?_⟩
  · rw [hid]
    exact mul_nonneg hcoeff.le (sq_nonneg _)
  · rw [hid, mul_eq_zero, or_iff_right hcoeff.ne', sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ by dsimp only [x] at h; exact (div_eq_one_iff_eq hv₀.ne').mp h,
      fun h ↦ by dsimp only [x]; rw [h, div_self hv₀.ne']⟩

/-- Interior KKT optimality theorem for the fifth-power voyage noise objective
`∑ i, W i * (v i / 10) ^ 5` subject to `voyageArrivalTime d v ≤ eta`: any positive speed profile
`vStar` saturating `voyageArrivalTime d vStar = eta` and satisfying the equal-marginal-cost
balance `W i * (vStar i) ^ 6 / d i = c` (`c > 0`) across all legs `i` is the unique global
minimizer over all positive speed profiles meeting the arrival deadline. -/
theorem unique_min_fifth_pow_of_inv_sixth_balance {L : ℕ} {W d : Fin L → ℝ} {eta c : ℝ}
    {vStar : Fin L → ℝ}
    (hW : ∀ i, 0 < W i) (hd : ∀ i, 0 < d i) (hc : 0 < c)
    (hvStar : ∀ i, 0 < vStar i) (hArrStar : voyageArrivalTime d vStar = eta)
    (hKKT : ∀ i, W i * (vStar i) ^ (6 : ℕ) / d i = c) :
    ∀ v : Fin L → ℝ, (∀ i, 0 < v i) → voyageArrivalTime d v ≤ eta →
      ∑ i, W i * (vStar i / 10) ^ (5 : ℕ) ≤ ∑ i, W i * (v i / 10) ^ (5 : ℕ) ∧
        (∑ i, W i * (v i / 10) ^ (5 : ℕ) = ∑ i, W i * (vStar i / 10) ^ (5 : ℕ) ↔
          v = vStar) := by
  intro v hv hArr
  set α : ℝ := 5 * c / (10 : ℝ) ^ (5 : ℕ)
  have hα : 0 < α := by dsimp only [α]; positivity
  let term : Fin L → ℝ := fun i ↦
    (W i / (10 : ℝ) ^ (5 : ℕ)) *
      ((v i) ^ (5 : ℕ) - (vStar i) ^ (5 : ℕ) +
        5 * (vStar i) ^ (6 : ℕ) * (1 / v i - 1 / vStar i))
  have hterm_nonneg : ∀ i, 0 ≤ term i := fun i ↦
    mul_nonneg (div_nonneg (hW i).le (by norm_num))
      (fifth_pow_kkt_supporting_ineq (hvStar i) (hv i)).1
  have hterm_sum : ∑ i, term i =
      (∑ i, W i * (v i / 10) ^ (5 : ℕ)) - (∑ i, W i * (vStar i / 10) ^ (5 : ℕ)) +
        α * (voyageArrivalTime d v - voyageArrivalTime d vStar) := by
    rw [voyageArrivalTime_def, voyageArrivalTime_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hWi : W i * (vStar i) ^ (6 : ℕ) = c * d i := (div_eq_iff (hd i).ne').mp (hKKT i)
    rw [legSailingTime_def, legSailingTime_def]
    dsimp only [term, α]
    calc
      (W i / (10 : ℝ) ^ (5 : ℕ)) *
          ((v i) ^ (5 : ℕ) - (vStar i) ^ (5 : ℕ) +
            5 * (vStar i) ^ (6 : ℕ) * (1 / v i - 1 / vStar i))
        = W i * (v i / 10) ^ (5 : ℕ) - W i * (vStar i / 10) ^ (5 : ℕ) +
            (5 / (10 : ℝ) ^ (5 : ℕ)) * (W i * (vStar i) ^ (6 : ℕ)) *
              (1 / v i - 1 / vStar i) := by ring
      _ = W i * (v i / 10) ^ (5 : ℕ) - W i * (vStar i / 10) ^ (5 : ℕ) +
            (5 * c / (10 : ℝ) ^ (5 : ℕ)) * (d i / v i - d i / vStar i) := by
          rw [hWi]; ring
  have hsum_nonneg : 0 ≤ ∑ i, term i := Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  have hdiff_nonneg :
      0 ≤ (∑ i, W i * (v i / 10) ^ (5 : ℕ)) - (∑ i, W i * (vStar i / 10) ^ (5 : ℕ)) := by
    have h1 : α * (voyageArrivalTime d v - voyageArrivalTime d vStar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
    linarith
  refine ⟨sub_nonneg.mp hdiff_nonneg, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hsum_zero : ∑ i, term i = 0 := by
    have h1 : α * (voyageArrivalTime d v - voyageArrivalTime d vStar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
    linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp hsum_zero
  ext i
  have hi0 : term i = 0 := hall_zero i (Finset.mem_univ i)
  have hcoeff_ne : W i / (10 : ℝ) ^ (5 : ℕ) ≠ 0 := (div_pos (hW i) (by norm_num)).ne'
  exact (fifth_pow_kkt_supporting_ineq (hvStar i) (hv i)).2.mp
    ((mul_eq_zero.mp hi0).resolve_left hcoeff_ne)

/-- On equidistant legs (`d i₁ = d i₂ > 0`) satisfying the inverse-sixth-power KKT optimality
balance `W i * (vStar i) ^ 6 / d i = c`, a higher mammalian acoustic susceptibility weight
`W i₂ < W i₁` strictly lowers the optimal vessel speed `vStar i₁ < vStar i₂`. -/
theorem speed_lt_of_weight_gt_equidistant {L : ℕ} {W d : Fin L → ℝ} {c : ℝ}
    {vStar : Fin L → ℝ} {i₁ i₂ : Fin L}
    (hd₁ : 0 < d i₁) (hd_eq : d i₁ = d i₂)
    (hW₂ : 0 < W i₂) (hW_lt : W i₂ < W i₁)
    (hv₁ : 0 < vStar i₁) (hv₂ : 0 < vStar i₂)
    (hKKT₁ : W i₁ * (vStar i₁) ^ (6 : ℕ) / d i₁ = c)
    (hKKT₂ : W i₂ * (vStar i₂) ^ (6 : ℕ) / d i₂ = c) :
    vStar i₁ < vStar i₂ := by
  have hbal : W i₁ * (vStar i₁) ^ (6 : ℕ) = W i₂ * (vStar i₂) ^ (6 : ℕ) := by
    have h1 := (div_eq_iff hd₁.ne').mp hKKT₁
    have h2 := (div_eq_iff (hd_eq ▸ hd₁).ne').mp hKKT₂
    rw [← hd_eq] at h2
    linarith
  by_contra hle
  have hpow : (vStar i₂) ^ (6 : ℕ) ≤ (vStar i₁) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hv₂.le (not_lt.mp hle) 6
  have hmul : W i₂ * (vStar i₂) ^ (6 : ℕ) < W i₁ * (vStar i₁) ^ (6 : ℕ) :=
    calc
      W i₂ * (vStar i₂) ^ (6 : ℕ) ≤ W i₂ * (vStar i₁) ^ (6 : ℕ) :=
        mul_le_mul_of_nonneg_left hpow hW₂.le
      _ < W i₁ * (vStar i₁) ^ (6 : ℕ) :=
        mul_lt_mul_of_pos_right hW_lt (pow_pos hv₁ 6)
  linarith

/-! ### Part 2: Ideal–Nadir Vectors and Objective Normalization (Eqs. 12–13) -/

/-- Ideal objective vector `J* = (J₁(v^{[1]}), J₂(v^{[2]}))` assembled from individual
single-objective minimizers `v1` and `v2`. -/
@[expose] def idealVector {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) : Fin 2 → ℝ :=
  ![j1 v1, j2 v2]

theorem idealVector_def {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) :
    idealVector j1 j2 v1 v2 = ![j1 v1, j2 v2] := rfl

@[simp, grind =]
theorem idealVector_apply_zero {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) :
    idealVector j1 j2 v1 v2 0 = j1 v1 := rfl

@[simp, grind =]
theorem idealVector_apply_one {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) :
    idealVector j1 j2 v1 v2 1 = j2 v2 := rfl

/-- Nadir objective vector `J^N = (J₁(v^{[2]}), J₂(v^{[1]}))` assembled from individual
single-objective minimizers `v1` and `v2`. -/
@[expose] def nadirVector {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) : Fin 2 → ℝ :=
  ![j1 v2, j2 v1]

theorem nadirVector_def {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) :
    nadirVector j1 j2 v1 v2 = ![j1 v2, j2 v1] := rfl

@[simp, grind =]
theorem nadirVector_apply_zero {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) :
    nadirVector j1 j2 v1 v2 0 = j1 v2 := rfl

@[simp, grind =]
theorem nadirVector_apply_one {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) :
    nadirVector j1 j2 v1 v2 1 = j2 v1 := rfl

/-- Componentwise ideal–nadir normalization `z_hat k = (z k - zStar k) / (zNadir k - zStar k)`. -/
@[expose] noncomputable def normalizeObjectives {ι : Type*} (zStar zNadir z : ι → ℝ) (k : ι) : ℝ :=
  (z k - zStar k) / (zNadir k - zStar k)

theorem normalizeObjectives_def {ι : Type*} (zStar zNadir z : ι → ℝ) :
    normalizeObjectives zStar zNadir z = fun k ↦ (z k - zStar k) / (zNadir k - zStar k) := rfl

@[simp, grind =]
theorem normalizeObjectives_apply {ι : Type*} (zStar zNadir z : ι → ℝ) (k : ι) :
    normalizeObjectives zStar zNadir z k = (z k - zStar k) / (zNadir k - zStar k) := rfl

/-- Ideal–nadir normalized bi-objective map `v ↦ normalizeObjectives J* J^N (j1 v, j2 v)`. -/
@[expose] noncomputable def normalizedVoyageObjectives {U : Type*} (j1 j2 : U → ℝ)
    (v1 v2 v : U) : Fin 2 → ℝ :=
  normalizeObjectives (idealVector j1 j2 v1 v2) (nadirVector j1 j2 v1 v2)
    (voyageObjectivePair j1 j2 v)

theorem normalizedVoyageObjectives_def {U : Type*} (j1 j2 : U → ℝ) (v1 v2 : U) :
    normalizedVoyageObjectives j1 j2 v1 v2 =
      fun v ↦ normalizeObjectives (idealVector j1 j2 v1 v2) (nadirVector j1 j2 v1 v2)
        (voyageObjectivePair j1 j2 v) := rfl

@[simp, grind =]
theorem normalizedVoyageObjectives_apply {U : Type*} (j1 j2 : U → ℝ) (v1 v2 v : U) (k : Fin 2) :
    normalizedVoyageObjectives j1 j2 v1 v2 v k =
      normalizeObjectives (idealVector j1 j2 v1 v2) (nadirVector j1 j2 v1 v2)
        (voyageObjectivePair j1 j2 v) k := rfl

/-- Non-strict dominance `idealVector ≤ nadirVector` whenever `v1, v2 ∈ S` minimize `j1` and `j2`
on `S`. -/
theorem idealVector_le_nadirVector {U : Type*} {S : Set U} {j1 j2 : U → ℝ} {v1 v2 : U}
    (hv1 : v1 ∈ S) (hv2 : v2 ∈ S) (hmin1 : IsMinOn j1 S v1) (hmin2 : IsMinOn j2 S v2) :
    idealVector j1 j2 v1 v2 ≤ nadirVector j1 j2 v1 v2 := by
  intro k
  fin_cases k
  · exact hmin1 hv2
  · exact hmin2 hv1

/-- Strict coordinatewise separation `idealVector k < nadirVector k` whenever `v1 ≠ v2` are the
unique feasible minimizers of `j1` and `j2` respectively. -/
theorem idealVector_lt_nadirVector {U : Type*} {S : Set U} {j1 j2 : U → ℝ} {v1 v2 : U}
    (hv1 : v1 ∈ S) (hv2 : v2 ∈ S) (hne : v1 ≠ v2)
    (huniq1 : ∀ v ∈ S, v ≠ v1 → j1 v1 < j1 v)
    (huniq2 : ∀ v ∈ S, v ≠ v2 → j2 v2 < j2 v) :
    ∀ k : Fin 2, idealVector j1 j2 v1 v2 k < nadirVector j1 j2 v1 v2 k := by
  intro k
  fin_cases k
  · exact huniq1 v2 hv2 hne.symm
  · exact huniq2 v1 hv1 hne

/-- Corner evaluation mapping `(zStar 0, zNadir 1)` to `(0, 1)` under ideal–nadir normalization. -/
theorem normalizeObjectives_corner_zero_one {zStar zNadir : Fin 2 → ℝ}
    (h1 : zStar 1 < zNadir 1) :
    normalizeObjectives zStar zNadir ![zStar 0, zNadir 1] = ![0, 1] := by
  ext k
  fin_cases k
  · simp [normalizeObjectives]
  · simp [normalizeObjectives, div_self (sub_pos.mpr h1).ne']

/-- Corner evaluation mapping `(zNadir 0, zStar 1)` to `(1, 0)` under ideal–nadir normalization. -/
theorem normalizeObjectives_corner_one_zero {zStar zNadir : Fin 2 → ℝ}
    (h0 : zStar 0 < zNadir 0) :
    normalizeObjectives zStar zNadir ![zNadir 0, zStar 1] = ![1, 0] := by
  ext k
  fin_cases k
  · simp [normalizeObjectives, div_self (sub_pos.mpr h0).ne']
  · simp [normalizeObjectives]

/-- Single-coordinate affine normalization `(x - a) / (b - a)` as an order embedding `ℝ ↪o ℝ`
when `a < b`. -/
noncomputable def normalizeCoordOrderEmbedding {a b : ℝ} (hab : a < b) : ℝ ↪o ℝ where
  toFun x := (x - a) / (b - a)
  inj' x y h := by
    have hden : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
    have hsub : x - a = y - a := (div_left_inj₀ hden).mp h
    linarith
  map_rel_iff' := by
    intro x y
    change (x - a) / (b - a) ≤ (y - a) / (b - a) ↔ x ≤ y
    rw [div_le_div_iff_of_pos_right (sub_pos.mpr hab), sub_le_sub_iff_right]

/-- Invariance of `IsEfficient` under componentwise ideal–nadir normalization whenever
`zStar k < zNadir k` for all `k`. -/
theorem isEfficient_normalizeObjectives_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {zStar zNadir : ι → ℝ} (hsep : ∀ k, zStar k < zNadir k) {uStar : U} :
    IsEfficient S (fun u ↦ normalizeObjectives zStar zNadir (J u)) uStar ↔
      IsEfficient S J uStar := by
  simp only [isEfficient_iff_forall_lt, normalizeObjectives_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  have hle_iff : ∀ k,
      (J u k - zStar k) / (zNadir k - zStar k) ≤ (J uStar k - zStar k) / (zNadir k - zStar k) ↔
        J u k ≤ J uStar k := fun k ↦ by
    rw [div_le_div_iff_of_pos_right (sub_pos.mpr (hsep k)), sub_le_sub_iff_right]
  have hlt_iff : ∀ k,
      (J u k - zStar k) / (zNadir k - zStar k) < (J uStar k - zStar k) / (zNadir k - zStar k) ↔
        J u k < J uStar k := fun k ↦ by
    rw [div_lt_div_iff_of_pos_right (sub_pos.mpr (hsep k)), sub_lt_sub_iff_right]
  simp only [hle_iff, hlt_iff]

/-- Invariance of `IsWeaklyEfficient` under componentwise ideal–nadir normalization whenever
`zStar k < zNadir k` for all `k`. -/
theorem isWeaklyEfficient_normalizeObjectives_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {zStar zNadir : ι → ℝ} (hsep : ∀ k, zStar k < zNadir k) {uStar : U} :
    IsWeaklyEfficient S (fun u ↦ normalizeObjectives zStar zNadir (J u)) uStar ↔
      IsWeaklyEfficient S J uStar := by
  simp only [isWeaklyEfficient_iff, stronglyDominates_iff, normalizeObjectives_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  have hlt_iff : ∀ k,
      (J u k - zStar k) / (zNadir k - zStar k) < (J uStar k - zStar k) / (zNadir k - zStar k) ↔
        J u k < J uStar k := fun k ↦ by
    rw [div_lt_div_iff_of_pos_right (sub_pos.mpr (hsep k)), sub_lt_sub_iff_right]
  simp only [hlt_iff]

/-- Invariance of `IsEfficient` under uniform-box normalization via
`Multiobjective.isEfficient_comp_orderEmbedding_iff`. -/
theorem isEfficient_normalizeObjectives_const_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {a b : ℝ} (hab : a < b) {uStar : U} :
    IsEfficient S (fun u ↦ normalizeObjectives (fun _ ↦ a) (fun _ ↦ b) (J u)) uStar ↔
      IsEfficient S J uStar :=
  isEfficient_comp_orderEmbedding_iff (normalizeCoordOrderEmbedding hab)

/-- Pareto efficiency of `normalizedVoyageObjectives` coincides identically with Pareto
efficiency of `voyageObjectivePair j1 j2` whenever the ideal and nadir vectors are strictly
separated. -/
theorem isEfficient_normalizedVoyageObjectives_iff {U : Type*} {S : Set U} {j1 j2 : U → ℝ}
    {v1 v2 vStar : U}
    (hsep : ∀ k : Fin 2, idealVector j1 j2 v1 v2 k < nadirVector j1 j2 v1 v2 k) :
    IsEfficient S (normalizedVoyageObjectives j1 j2 v1 v2) vStar ↔
      IsEfficient S (voyageObjectivePair j1 j2) vStar :=
  isEfficient_normalizeObjectives_iff hsep

/-! ### Part 3: TOPSIS Multi-Criteria Trade-Off Selection (Section 4) -/

/-- Equal criterion weight vector `(1 / 2, 1 / 2) : Fin 2 → ℝ` used for bi-objective TOPSIS
trade-off selection between underwater noise and fuel consumption. -/
@[expose] noncomputable def equalWeightsFin2 : Fin 2 → ℝ := fun _ ↦ 1 / 2

theorem equalWeightsFin2_def : equalWeightsFin2 = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem equalWeightsFin2_apply (k : Fin 2) : equalWeightsFin2 k = 1 / 2 := rfl

theorem equalWeightsFin2_pos (k : Fin 2) : 0 < equalWeightsFin2 k := by norm_num

/-- TOPSIS relative closeness coefficient on a nonempty finite candidate front `P : Finset U`
evaluated on `normalizedVoyageObjectives j1 j2 v1 v2` with equal criterion weights
`equalWeightsFin2`. -/
@[expose] noncomputable def voyageTopsisCloseness {U : Type*} (P : Finset U) (hP : P.Nonempty)
    (j1 j2 : U → ℝ) (v1 v2 : U) (v : P) : ℝ :=
  finsetTopsisScore P hP (normalizedVoyageObjectives j1 j2 v1 v2) equalWeightsFin2 v

theorem voyageTopsisCloseness_def {U : Type*} (P : Finset U) (hP : P.Nonempty)
    (j1 j2 : U → ℝ) (v1 v2 : U) :
    voyageTopsisCloseness P hP j1 j2 v1 v2 =
      finsetTopsisScore P hP (normalizedVoyageObjectives j1 j2 v1 v2) equalWeightsFin2 := rfl

@[simp, grind =]
theorem voyageTopsisCloseness_apply {U : Type*} (P : Finset U) (hP : P.Nonempty)
    (j1 j2 : U → ℝ) (v1 v2 : U) (v : P) :
    voyageTopsisCloseness P hP j1 j2 v1 v2 v =
      finsetTopsisScore P hP (normalizedVoyageObjectives j1 j2 v1 v2) equalWeightsFin2 v := rfl

/-- Equal-weight `voyageTopsisCloseness` coincides identically with unit-weight TOPSIS closeness.
-/
theorem voyageTopsisCloseness_eq_unit_weights {U : Type*} (P : Finset U) (hP : P.Nonempty)
    (j1 j2 : U → ℝ) (v1 v2 : U) (v : P) :
    voyageTopsisCloseness P hP j1 j2 v1 v2 v =
      finsetTopsisScore P hP (normalizedVoyageObjectives j1 j2 v1 v2) (fun _ ↦ 1) v := by
  rw [voyageTopsisCloseness_apply, equalWeightsFin2_def]
  exact finsetTopsisScore_const_weight_pos P hP _ (by norm_num : (0 : ℝ) < 1 / 2) v

/-- Every TOPSIS relative closeness score `voyageTopsisCloseness` lies in `[0, 1]`. -/
theorem voyageTopsisCloseness_mem_Icc {U : Type*} (P : Finset U) (hP : P.Nonempty)
    (j1 j2 : U → ℝ) (v1 v2 : U) (v : P) :
    voyageTopsisCloseness P hP j1 j2 v1 v2 v ∈ Set.Icc (0 : ℝ) 1 := by
  let _ : Nonempty P := hP.coe_sort
  exact topsisScore_mem_Icc _ _ v

/-- Every maximizer `vStar : P` of `voyageTopsisCloseness` over a nonempty finite set `P` is
Pareto efficient on `(P : Set U)` with respect to `voyageObjectivePair j1 j2` whenever the
ideal and nadir vectors are strictly separated. -/
theorem isEfficient_of_isMaxOn_voyageTopsisCloseness {U : Type*} {P : Finset U} (hP : P.Nonempty)
    {j1 j2 : U → ℝ} {v1 v2 : U}
    (hsep : ∀ k : Fin 2, idealVector j1 j2 v1 v2 k < nadirVector j1 j2 v1 v2 k)
    {vStar : P} (hmax : IsMaxOn (voyageTopsisCloseness P hP j1 j2 v1 v2) Set.univ vStar) :
    IsEfficient (P : Set U) (voyageObjectivePair j1 j2) vStar.1 :=
  (isEfficient_normalizedVoyageObjectives_iff hsep).mp
    (isEfficient_of_isMaxOn_finsetTopsisScore hP equalWeightsFin2_pos hmax)

/-- On any nonempty finite candidate or Pareto front `P : Finset U` with strictly separated
ideal and nadir vectors, there exists a TOPSIS-optimal trade-off solution `vStar : P` that is
Pareto efficient on `(P : Set U)` for `voyageObjectivePair j1 j2`. -/
theorem exists_isMaxOn_and_isEfficient_voyageTopsisCloseness {U : Type*} (P : Finset U)
    (hP : P.Nonempty) (j1 j2 : U → ℝ) (v1 v2 : U)
    (hsep : ∀ k : Fin 2, idealVector j1 j2 v1 v2 k < nadirVector j1 j2 v1 v2 k) :
    ∃ vStar : P,
      IsMaxOn (voyageTopsisCloseness P hP j1 j2 v1 v2) Set.univ vStar ∧
        IsEfficient (P : Set U) (voyageObjectivePair j1 j2) vStar.1 := by
  obtain ⟨vStar, hmax, heff⟩ :=
    exists_isMaxOn_and_isEfficient_finsetTopsisScore hP
      (normalizedVoyageObjectives j1 j2 v1 v2) equalWeightsFin2_pos
  exact ⟨vStar, hmax, (isEfficient_normalizedVoyageObjectives_iff hsep).mp heff⟩

/-! ### Part 4: Hypervolume Indicator and SMAC3 Configuration Space (Appendix C) -/

/-- Maximization-order Zitzler–Thiele hypervolume indicator
$\mathrm{HV}(A, r) = \mathcal{L}(\bigcup_{a \in A} \{b \mid a \ge b \ge r\})$ (Eq. (16)),
defined via negation duality from minimization-order `Multiobjective.hypervolume`. -/
@[expose] noncomputable def maxHypervolume {ι : Type*} [Fintype ι]
    (A : Finset (ι → ℝ)) (r : ι → ℝ) : ℝ :=
  hypervolume (objImageFinset A Neg.neg) (-r)

theorem maxHypervolume_def {ι : Type*} [Fintype ι] (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    maxHypervolume A r = hypervolume (objImageFinset A Neg.neg) (-r) := rfl

/-- Maximization-order hypervolume is nonnegative for all `A` and `r`. -/
theorem maxHypervolume_nonneg {ι : Type*} [Fintype ι] (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    0 ≤ maxHypervolume A r :=
  hypervolume_nonneg _ _

/-- The maximization-order hypervolume of the empty set is `0`. -/
@[simp]
theorem maxHypervolume_empty {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    maxHypervolume (∅ : Finset (ι → ℝ)) r = 0 := by
  simp [maxHypervolume, objImageFinset_empty]

/-- The maximization-order hypervolume of a singleton `{a}` with respect to reference point `r`
equals `∏ i, max 0 (a i - r i)`. -/
theorem maxHypervolume_singleton {ι : Type*} [Fintype ι] (a r : ι → ℝ) :
    maxHypervolume ({a} : Finset (ι → ℝ)) r = ∏ i, max 0 (a i - r i) := by
  simp only [maxHypervolume, objImageFinset_singleton, hypervolume_singleton, Pi.neg_apply,
    sub_neg_eq_add, neg_add_eq_sub]

/-- When `r ≤ a`, `maxHypervolume {a} r` equals the hyperrectangle volume `∏ i, (a i - r i)`. -/
theorem maxHypervolume_singleton_of_le {ι : Type*} [Fintype ι] {a r : ι → ℝ} (h : r ≤ a) :
    maxHypervolume ({a} : Finset (ι → ℝ)) r = ∏ i, (a i - r i) := by
  rw [maxHypervolume_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ max_eq_right (sub_nonneg.mpr (h i))

/-- Subset monotonicity of `maxHypervolume`. -/
theorem maxHypervolume_mono_subset {ι : Type*} [Fintype ι] {A₁ A₂ : Finset (ι → ℝ)}
    (h : A₁ ⊆ A₂) (r : ι → ℝ) :
    maxHypervolume A₁ r ≤ maxHypervolume A₂ r :=
  hypervolume_mono_subset (objImageFinset_mono h Neg.neg) (-r)

/-- Maximization-order dominance monotonicity of `maxHypervolume`: if every `a₁ ∈ A₁` is
dominated by some `a₂ ∈ A₂` (`a₁ ≤ a₂`), then `maxHypervolume A₁ r ≤ maxHypervolume A₂ r`. -/
theorem maxHypervolume_le_of_forall_exists_ge {ι : Type*} [Fintype ι]
    {A₁ A₂ : Finset (ι → ℝ)} (h : ∀ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a₁ ≤ a₂) (r : ι → ℝ) :
    maxHypervolume A₁ r ≤ maxHypervolume A₂ r := by
  refine hypervolume_le_of_forall_exists_le (fun y₁ hy₁ ↦ ?_) (-r)
  obtain ⟨a₁, ha₁, rfl⟩ := mem_objImageFinset_iff.mp hy₁
  obtain ⟨a₂, ha₂, hle⟩ := h a₁ ha₁
  exact ⟨-a₂, mem_objImageFinset_iff.mpr ⟨a₂, ha₂, rfl⟩, neg_le_neg hle⟩

/-- Hyperparameter configuration of the NSGA-II multi-objective evolutionary algorithm tuned via
SMAC3 in Appendix C (Table 3). -/
@[ext]
structure Nsga2Config where
  /-- Population size `N`. -/
  popSize : ℕ
  /-- Simulated binary crossover probability `p_c`. -/
  crossoverProb : ℝ
  /-- Polynomial mutation probability `p_m`. -/
  mutationProb : ℝ

/-- Admissibility predicate defining the SMAC3 hyperparameter search space for NSGA-II:
`50 ≤ popSize ≤ 250`, `0.01 ≤ crossoverProb ≤ 1.0`, and `0.01 ≤ mutationProb ≤ 1.0`. -/
@[expose] def Nsga2Config.IsAdmissible (cfg : Nsga2Config) : Prop :=
  (50 ≤ cfg.popSize ∧ cfg.popSize ≤ 250) ∧
    (0.01 ≤ cfg.crossoverProb ∧ cfg.crossoverProb ≤ 1.0) ∧
    (0.01 ≤ cfg.mutationProb ∧ cfg.mutationProb ≤ 1.0)

theorem Nsga2Config.isAdmissible_def (cfg : Nsga2Config) :
    cfg.IsAdmissible =
      ((50 ≤ cfg.popSize ∧ cfg.popSize ≤ 250) ∧
        (0.01 ≤ cfg.crossoverProb ∧ cfg.crossoverProb ≤ 1.0) ∧
        (0.01 ≤ cfg.mutationProb ∧ cfg.mutationProb ≤ 1.0)) := rfl

@[simp, grind =]
theorem Nsga2Config.isAdmissible_iff (cfg : Nsga2Config) :
    cfg.IsAdmissible ↔
      (50 ≤ cfg.popSize ∧ cfg.popSize ≤ 250) ∧
        (0.01 ≤ cfg.crossoverProb ∧ cfg.crossoverProb ≤ 1.0) ∧
        (0.01 ≤ cfg.mutationProb ∧ cfg.mutationProb ≤ 1.0) := Iff.rfl

/-- SMAC3-tuned optimal NSGA-II hyperparameter configuration (`N = 200`, `p_c = 0.88`,
`p_m = 0.025`) reported in Table 3 of Appendix C. -/
@[expose] noncomputable def smac3OptimalNsga2Config : Nsga2Config := ⟨200, 0.88, 0.025⟩

@[simp, grind =]
theorem smac3OptimalNsga2Config_popSize : smac3OptimalNsga2Config.popSize = 200 := rfl

@[simp, grind =]
theorem smac3OptimalNsga2Config_crossoverProb :
    smac3OptimalNsga2Config.crossoverProb = 0.88 := rfl

@[simp, grind =]
theorem smac3OptimalNsga2Config_mutationProb :
    smac3OptimalNsga2Config.mutationProb = 0.025 := rfl

/-- The SMAC3-tuned optimal NSGA-II configuration `⟨200, 0.88, 0.025⟩` lies strictly inside the
admissible configuration space. -/
theorem smac3OptimalNsga2Config_isAdmissible : smac3OptimalNsga2Config.IsAdmissible := by
  norm_num [Nsga2Config.isAdmissible_iff, smac3OptimalNsga2Config]

end Papers.arxiv_2402_02647
