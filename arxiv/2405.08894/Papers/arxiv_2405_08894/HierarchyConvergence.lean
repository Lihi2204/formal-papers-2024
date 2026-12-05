module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08894.HierarchyUpperBounds

import PaperLib.Algebra.Order.RealNullstellensatz
import PaperLib.Optimization.SumOfSquares.MomentCone
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convergence of Upper-Bound Scaling and Regularity Witness

This module completes Section 3.3 of Marek Tyburec, Michal Kočvara, Marouan Handa, and Jan Zeman,
*Global weight optimization of frame structures under free-vibration eigenvalue constraints*
(`arXiv:2405.08894`), proving the compactness and invariance properties of the global minimizer
sets `scaledOptSet` and `optSet`, convergence of first-order relaxed moments to the convex hull of
global minimizers (and to `optSet` when `optSet` is convex), local uniform `(1 + η)`-scaling
feasibility under interior positivity and strict membrane positivity, the repaired upper-bound gap
convergence theorem `\label{th:convergence_up}`, and a joint non-vacuity witness
`interiorOptSampleFrame`.

## Main declarations

- Global minimizer sets and affine invariance:
  `FrameProblem.scaledFeasibleSet`, `FrameProblem.scaledOptSet`, `FrameProblem.optSet`,
  `FrameProblem.isCompact_scaledFeasibleSet`, `FrameProblem.isCompact_scaledOptSet`,
  `FrameProblem.scaledOptSet_nonempty`, `FrameProblem.image_scaleVar_scaledOptSet`,
  `FrameProblem.isCompact_optSet`, `FrameProblem.convex_scaledOptSet_iff`.
- First-order moment convergence to the convex hull / convex `optSet`:
  `FrameProblem.tendsto_nhdsSet_convexHull_scaledOptSet`,
  `FrameProblem.tendsto_nhdsSet_optSet`.
- Local `(1 + η)` lower-level feasibility and optimal scaling factor:
  `FrameProblem.minScalingFactor`, `FrameProblem.isClosed_lowerFeasibleSet`,
  `FrameProblem.exists_ball_isLowerFeasible_one_add`.
- Repaired `\label{th:convergence_up}` and joint non-vacuity witness:
  `FrameProblem.tendsto_upperBound_gap_of_regular`,
  `interiorOptSampleFrame`, `interiorOptSampleFrame_optSet_eq`,
  `interiorOptSampleFrame_convergence_witness`.
-/

public section

open Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

namespace FrameProblem

/-! ### Global Minimizer Sets and Affine Scaling Invariance -/

section MinimizerSets

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- Feasible set of the compactified scaled formulation `\label{eq:opt_po}`. -/
@[expose] def scaledFeasibleSet (wBar : ℝ) : Set (Elem → ℝ) :=
  {a_s : Elem → ℝ | P.IsScaledOptFeasible wBar a_s}

theorem scaledFeasibleSet_def (wBar : ℝ) :
    P.scaledFeasibleSet wBar = {a_s : Elem → ℝ | P.IsScaledOptFeasible wBar a_s} := rfl

/-- Global minimizer set of the compactified scaled formulation `\label{eq:opt_po}`. -/
@[expose] noncomputable def scaledOptSet (wBar : ℝ) : Set (Elem → ℝ) :=
  {a_s : Elem → ℝ | P.IsScaledOptFeasible wBar a_s ∧
    scaledWeight wBar a_s = P.scaledOptVal wBar}

theorem scaledOptSet_def (wBar : ℝ) :
    P.scaledOptSet wBar = {a_s : Elem → ℝ | P.IsScaledOptFeasible wBar a_s ∧
      scaledWeight wBar a_s = P.scaledOptVal wBar} := rfl

/-- Global minimizer set of `\label{eq:opt}`. -/
@[expose] noncomputable def optSet : Set (Elem → ℝ) :=
  {a : Elem → ℝ | P.IsSdpFeasible a ∧ P.weight a = P.sdpOptVal}

theorem optSet_def :
    P.optSet = {a : Elem → ℝ | P.IsSdpFeasible a ∧ P.weight a = P.sdpOptVal} := rfl

private lemma continuous_scaledWeight (wBar : ℝ) :
    Continuous (scaledWeight (Elem := Elem) wBar) := by
  have heq : scaledWeight (Elem := Elem) wBar =
      fun a_s ↦ wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, a_s e) :=
    funext (scaledWeight_def wBar)
  rw [heq]
  exact continuous_const.mul
    (continuous_const.add (continuous_finsetSum _ fun e _ ↦ continuous_apply e))

omit [Fintype Elem] in
private lemma continuous_scaleVar (wBar : ℝ) : Continuous (P.scaleVar wBar) := by
  refine continuous_pi fun e ↦ ?_
  simp_rw [scaleVar_def]
  exact continuous_const.mul ((continuous_apply e).add continuous_const)

omit [Fintype Elem] in
private lemma scaleVar_comb {wBar a b : ℝ} (hab : a + b = 1) (x y : Elem → ℝ) :
    P.scaleVar wBar (fun e ↦ a * x e + b * y e) =
      fun e ↦ a * P.scaleVar wBar x e + b * P.scaleVar wBar y e := by
  ext e
  simp only [scaleVar_def]
  have h1 : a * x e + b * y e + 1 = a * (x e + 1) + b * (y e + 1) := by
    calc a * x e + b * y e + 1 = a * x e + b * y e + (a + b) := by rw [hab]
      _ = a * (x e + 1) + b * (y e + 1) := by ring
  rw [h1]
  ring

omit [Fintype Elem] in
private lemma unscaleVar_comb {wBar a b : ℝ} (hab : a + b = 1) (x y : Elem → ℝ) :
    P.unscaleVar wBar (fun e ↦ a * x e + b * y e) =
      fun e ↦ a * P.unscaleVar wBar x e + b * P.unscaleVar wBar y e := by
  ext e
  simp only [unscaleVar_def]
  calc 2 * P.density e * P.len e / wBar * (a * x e + b * y e) - 1
      = 2 * P.density e * P.len e / wBar * (a * x e + b * y e) - (a + b) := by rw [hab]
    _ = a * (2 * P.density e * P.len e / wBar * x e - 1) +
        b * (2 * P.density e * P.len e / wBar * y e - 1) := by ring

theorem isClosed_scaledFeasibleSet [Finite Ls] [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)] (wBar : ℝ) :
    IsClosed (P.scaledFeasibleSet wBar) := by
  let _ := Fintype.ofFinite Ls
  let _ := Fintype.ofFinite Lfv
  let _ := fun j ↦ Fintype.ofFinite (DofS j)
  let _ := fun j ↦ Fintype.ofFinite (DofV j)
  have hset : P.scaledFeasibleSet wBar =
      basicClosedSet (matrixQuadraticModule (P.framePolyG wBar) : Set (MvPolynomial Elem ℝ)) := by
    ext a_s
    rw [scaledFeasibleSet_def, Set.mem_ofPred_eq,
      mem_basicClosedSet_matrixQuadraticModule_iff (P.framePolyG_isSymm wBar),
      P.posSemidef_framePolyG_eval_iff wBar a_s]
  rw [hset]
  exact isClosed_basicClosedSet _

theorem scaledFeasibleSet_subset_box (wBar : ℝ) :
    P.scaledFeasibleSet wBar ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := by
  intro a_s ha e _
  have hsq : a_s e ^ 2 ≤ 1 ^ 2 := by simpa only [one_pow] using sub_nonneg.mp (ha.2.2.2 e)
  exact abs_le_of_sq_le_sq' hsq zero_le_one

theorem isCompact_scaledFeasibleSet [Finite Ls] [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)] (wBar : ℝ) :
    IsCompact (P.scaledFeasibleSet wBar) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (P.isClosed_scaledFeasibleSet wBar) (P.scaledFeasibleSet_subset_box wBar)

theorem isCompact_scaledOptSet [Finite Ls] [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)] (wBar : ℝ) :
    IsCompact (P.scaledOptSet wBar) := by
  have hset : P.scaledOptSet wBar =
      P.scaledFeasibleSet wBar ∩ {a_s : Elem → ℝ | scaledWeight wBar a_s = P.scaledOptVal wBar} :=
    rfl
  rw [hset]
  exact (P.isCompact_scaledFeasibleSet wBar).inter_right
    (isClosed_singleton.preimage (continuous_scaledWeight (Elem := Elem) wBar))

theorem scaledOptSet_nonempty [Finite Ls] [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)]
    {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar) : (P.scaledOptSet wBar).Nonempty := by
  have ha₀_s : P.unscaleVar wBar a₀ ∈ P.scaledFeasibleSet wBar :=
    P.isScaledOptFeasible_unscaleVar_of_sdpFeasible hw ha₀ hw₀
  obtain ⟨a_s, ha_mem, ha_min⟩ := (P.isCompact_scaledFeasibleSet wBar).exists_isMinOn
    ⟨P.unscaleVar wBar a₀, ha₀_s⟩ (continuous_scaledWeight (Elem := Elem) wBar).continuousOn
  have hbdd : BddBelow {w : ℝ | ∃ b_s : Elem → ℝ, P.IsScaledOptFeasible wBar b_s ∧
      w = scaledWeight wBar b_s} := ⟨0, by
    rintro _ ⟨b_s, hb, rfl⟩
    rw [← P.weight_scaleVar]
    exact P.weight_nonneg (P.isSdpFeasible_scaleVar_of_scaledOptFeasible hw hb).1.1⟩
  have hle : P.scaledOptVal wBar ≤ scaledWeight wBar a_s :=
    csInf_le hbdd ⟨a_s, ha_mem, rfl⟩
  have hge : scaledWeight wBar a_s ≤ P.scaledOptVal wBar := by
    refine le_csInf ⟨scaledWeight wBar (P.unscaleVar wBar a₀),
      P.unscaleVar wBar a₀, ha₀_s, rfl⟩ ?_
    rintro _ ⟨b_s, hb, rfl⟩
    exact ha_min hb
  exact ⟨a_s, ha_mem, le_antisymm hge hle⟩

theorem image_scaleVar_scaledOptSet {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar) :
    P.scaleVar wBar '' P.scaledOptSet wBar = P.optSet := by
  ext a
  constructor
  · rintro ⟨a_s, ha_s, rfl⟩
    exact (P.scaledOpt_minimizer_iff hw ha₀ hw₀ a_s).mp ha_s
  · intro ha
    refine ⟨P.unscaleVar wBar a, ?_, P.scaleVar_unscaleVar hw.ne' a⟩
    rw [scaledOptSet_def, Set.mem_ofPred_eq, P.scaledOpt_minimizer_iff hw ha₀ hw₀,
      P.scaleVar_unscaleVar hw.ne']
    exact ha

theorem isCompact_optSet [Finite Ls] [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)]
    {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar) : IsCompact P.optSet := by
  rw [← P.image_scaleVar_scaledOptSet hw ha₀ hw₀]
  exact (P.isCompact_scaledOptSet wBar).image (P.continuous_scaleVar wBar)

theorem optSet_nonempty [Finite Ls] [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)]
    {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar) : P.optSet.Nonempty := by
  rw [← P.image_scaleVar_scaledOptSet hw ha₀ hw₀]
  exact (P.scaledOptSet_nonempty hw ha₀ hw₀).image _

theorem convex_scaledOptSet_iff {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar) :
    Convex ℝ (P.scaledOptSet wBar) ↔ Convex ℝ P.optSet := by
  constructor
  · intro hconv x hx y hy a b ha0 hb0 hab
    rw [← P.image_scaleVar_scaledOptSet hw ha₀ hw₀] at hx hy ⊢
    rcases hx with ⟨xs, hxs, rfl⟩
    rcases hy with ⟨ys, hys, rfl⟩
    refine ⟨fun e ↦ a * xs e + b * ys e, hconv hxs hys ha0 hb0 hab, ?_⟩
    exact P.scaleVar_comb hab xs ys
  · intro hconv xs hxs ys hys a b ha0 hb0 hab
    have hx : P.scaleVar wBar xs ∈ P.optSet := by
      rw [← P.image_scaleVar_scaledOptSet hw ha₀ hw₀]; exact ⟨xs, hxs, rfl⟩
    have hy : P.scaleVar wBar ys ∈ P.optSet := by
      rw [← P.image_scaleVar_scaledOptSet hw ha₀ hw₀]; exact ⟨ys, hys, rfl⟩
    have hcomb : (fun e ↦ a * P.scaleVar wBar xs e + b * P.scaleVar wBar ys e) ∈ P.optSet :=
      hconv hx hy ha0 hb0 hab
    rw [← P.scaleVar_comb hab xs ys, ← P.image_scaleVar_scaledOptSet hw ha₀ hw₀] at hcomb
    rcases hcomb with ⟨zs, hzs, heq⟩
    have hzs_eq : zs = a • xs + b • ys := by
      have hu := congrArg (P.unscaleVar wBar) heq
      rw [P.unscaleVar_scaleVar hw.ne', P.unscaleVar_scaleVar hw.ne'] at hu
      ext e
      exact congrFun hu e
    rwa [← hzs_eq]

end MinimizerSets

/-! ### Moment Convergence to Convex Hull and Convex Minimizer Sets -/

section MomentClusterConvergence

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
  (P : FrameProblem Elem Ls Lfv DofS DofV)

private lemma firstMoment_mem_Icc_of_momentFeasible {r : ℕ} (hr : 1 ≤ r) (wBar : ℝ)
    {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L)
    (e : Elem) : L (X e) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hbox := P.box_nonneg_of_momentFeasible hL e
  have hX2_le : L (X e ^ 2) ≤ 1 := by
    rw [map_sub, hL.1] at hbox
    linarith
  have hvar : 0 ≤ L ((C (L (X e)) - X e) ^ 2) := by
    refine (posSemidef_momentMatrix_iff.mp hL.2.1) _ (isBoundedDegreeSOS_sq ?_)
    have hsub : C (L (X e)) - X e = C (L (X e)) + C (-1 : ℝ) * X e := by
      simp only [map_neg, map_one]; ring
    rw [hsub]
    refine (totalDegree_add _ _).trans <| max_le (by simp) ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X e).le.trans hr
  have hvar_eq : L ((C (L (X e)) - X e) ^ 2) = L (X e ^ 2) - L (X e) ^ 2 := by
    have hsq : (C (L (X e)) - X e) ^ 2 = C (L (X e) ^ 2) - C (2 * L (X e)) * X e + X e ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]
      ring
    rw [hsq, map_add, map_sub, ← mul_one (C (L (X e) ^ 2)), ← smul_eq_C_mul, map_smul, hL.1,
      ← smul_eq_C_mul, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
    ring
  rw [hvar_eq] at hvar
  have hsq : L (X e) ^ 2 ≤ 1 ^ 2 := by simpa only [one_pow] using (by linarith : L (X e) ^ 2 ≤ 1)
  exact abs_le_of_sq_le_sq' hsq zero_le_one

/-- Any sequence of asymptotically optimal feasible moment functionals `L r` has first-order moment
vectors `fun e ↦ L r (X e)` converging to `convexHull ℝ (P.scaledOptSet wBar)` (for every open
neighborhood `U` of the convex hull, `∀ᶠ r in atTop, (fun e ↦ L r (X e)) ∈ U`). -/
theorem tendsto_nhdsSet_convexHull_scaledOptSet {wBar : ℝ} (hw : 0 < wBar)
    {a₀ : Elem → ℝ} (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar)
    {L : ℕ → MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL_feas : ∀ᶠ r in atTop, IsMatrixMomentFeasible r (P.framePolyG wBar) (L r))
    (hL_tend : Tendsto (fun r ↦ L r (scaledWeightPoly Elem wBar)) atTop (𝓝 P.sdpOptVal))
    {U : Set (Elem → ℝ)} (hU_open : IsOpen U)
    (hU_sub : convexHull ℝ (P.scaledOptSet wBar) ⊆ U) :
    ∀ᶠ r in atTop, (fun e ↦ L r (X e)) ∈ U := by
  classical
  let x : ℕ → Elem → ℝ := fun r e ↦ L r (X e)
  by_contra hnot
  have hfreq_notU : ∃ᶠ r in atTop, x r ∉ U := Filter.not_eventually.mp hnot
  have hev_box : ∀ᶠ r in atTop, x r ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1, hL_feas] with r hr hLr e _
    exact P.firstMoment_mem_Icc_of_momentFeasible hr wBar hLr e
  let Bout : Set (Elem → ℝ) := (Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1) \ U
  have hBout_comp : IsCompact Bout :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).diff hU_open
  have hfreq_Bout : ∃ᶠ y in Filter.map x atTop, y ∈ Bout := by
    rw [Filter.frequently_map]
    exact hfreq_notU.and_eventually hev_box |>.mono fun r ⟨hnU, hbox⟩ ↦ ⟨hbox, hnU⟩
  obtain ⟨y, hy_Bout, hy_cl⟩ := hBout_comp.exists_clusterPt_of_frequently hfreq_Bout
  have hy_notHull : y ∉ convexHull ℝ (P.scaledOptSet wBar) := fun hy ↦ hy_Bout.2 (hU_sub hy)
  have hHull_comp : IsCompact (convexHull ℝ (P.scaledOptSet wBar)) :=
    (P.isCompact_scaledOptSet wBar).convexHull
  obtain ⟨φ, u, hφ_lt, hφ_gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (P.scaledOptSet wBar)) hHull_comp.isClosed hy_notHull
  let φPoly : MvPolynomial Elem ℝ := ∑ e : Elem, C (φ (Pi.single e 1)) * X e
  have hφ_eval : ∀ z : Elem → ℝ, eval z φPoly = φ z := fun z ↦ by
    conv_rhs => rw [pi_eq_sum_univ' z, map_sum]
    simp only [φPoly, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  have hφ_L : ∀ L₀ : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ, L₀ φPoly = φ (fun e ↦ L₀ (X e)) := fun L₀ ↦ by
    conv_rhs => rw [pi_eq_sum_univ' (fun e ↦ L₀ (X e)), map_sum]
    simp only [φPoly, map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  let Kbad : Set (Elem → ℝ) := P.scaledFeasibleSet wBar ∩ {z | u ≤ φ z}
  have hKbad_comp : IsCompact Kbad :=
    (P.isCompact_scaledFeasibleSet wBar).inter_right (isClosed_Ici.preimage φ.continuous)
  have ht_ex : ∃ t : ℝ, 0 ≤ t ∧ ∀ z ∈ P.scaledFeasibleSet wBar,
      0 < u - φ z + t * (scaledWeight wBar z - P.sdpOptVal) := by
    have hscaled_val := P.scaledOptVal_eq_sdpOptVal hw ha₀ hw₀
    have hdiff_nn : ∀ z ∈ P.scaledFeasibleSet wBar, 0 ≤ scaledWeight wBar z - P.sdpOptVal :=
      fun z hz ↦ by
        rw [← hscaled_val]
        have hbdd : BddBelow {w : ℝ | ∃ b_s : Elem → ℝ, P.IsScaledOptFeasible wBar b_s ∧
            w = scaledWeight wBar b_s} := ⟨0, by
          rintro _ ⟨b_s, hb, rfl⟩
          rw [← P.weight_scaleVar]
          exact P.weight_nonneg (P.isSdpFeasible_scaleVar_of_scaledOptFeasible hw hb).1.1⟩
        have hle : P.scaledOptVal wBar ≤ scaledWeight wBar z := by
          rw [scaledOptVal_def]
          exact csInf_le hbdd ⟨z, hz, rfl⟩
        linarith
    by_cases hKbad_ne : Kbad.Nonempty
    · obtain ⟨z_m, hz_m, hz_min⟩ := hKbad_comp.exists_isMinOn hKbad_ne
        (continuous_scaledWeight (Elem := Elem) wBar).continuousOn
      have hmw_pos : 0 < scaledWeight wBar z_m - P.sdpOptVal := by
        have hnn := hdiff_nn z_m hz_m.1
        refine lt_of_le_of_ne hnn fun heq ↦ ?_
        have hmem_opt : z_m ∈ P.scaledOptSet wBar :=
          ⟨hz_m.1, by rw [hscaled_val]; linarith⟩
        have hlt := hφ_lt z_m (subset_convexHull ℝ _ hmem_opt)
        have hge : u ≤ φ z_m := hz_m.2
        linarith
      obtain ⟨a_opt, ha_opt⟩ := P.scaledOptSet_nonempty hw ha₀ hw₀
      obtain ⟨z_φ, _, hz_φ⟩ := (P.isCompact_scaledFeasibleSet wBar).exists_isMinOn
        ⟨a_opt, ha_opt.1⟩ (continuous_const.sub φ.continuous).continuousOn
      let Mφ : ℝ := max (-(u - φ z_φ)) 1
      have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hφ_low : ∀ z ∈ P.scaledFeasibleSet wBar, -Mφ ≤ u - φ z := fun z hz ↦ by
        have h1 : -(u - φ z_φ) ≤ Mφ := le_max_left _ _
        have h2 : u - φ z_φ ≤ u - φ z := hz_φ hz
        linarith
      let t : ℝ := (Mφ + 1) / (scaledWeight wBar z_m - P.sdpOptVal)
      refine ⟨t, by positivity, fun z hz ↦ ?_⟩
      by_cases hbad : u ≤ φ z
      · have hw_ge : scaledWeight wBar z_m - P.sdpOptVal ≤ scaledWeight wBar z - P.sdpOptVal :=
          sub_le_sub_right (hz_min ⟨hz, hbad⟩) _
        have htm : Mφ + 1 ≤ t * (scaledWeight wBar z - P.sdpOptVal) := by
          have ht_eq : t * (scaledWeight wBar z_m - P.sdpOptVal) = Mφ + 1 := by
            dsimp only [t]; field_simp [hmw_pos.ne']
          nlinarith [show (0 : ℝ) ≤ t by positivity]
        linarith [hφ_low z hz]
      · have hlt : 0 < u - φ z := by linarith [not_le.mp hbad]
        have h2 : 0 ≤ t * (scaledWeight wBar z - P.sdpOptVal) :=
          mul_nonneg (by positivity) (hdiff_nn z hz)
        linarith
    · refine ⟨0, le_rfl, fun z hz ↦ ?_⟩
      have hnot_bad : ¬ u ≤ φ z := fun hge ↦ hKbad_ne ⟨z, hz, hge⟩
      linarith [not_le.mp hnot_bad]
  obtain ⟨t, ht_nn, ht_pos⟩ := ht_ex
  let Q : MvPolynomial Elem ℝ := C u - φPoly + C t * (scaledWeightPoly Elem wBar - C P.sdpOptVal)
  have hQ_pos : ∀ z : Elem → ℝ, ((P.framePolyG wBar).map (eval z)).PosSemidef → 0 < eval z Q :=
    fun z hz ↦ by
      have hz_feas : z ∈ P.scaledFeasibleSet wBar :=
        (P.posSemidef_framePolyG_eval_iff wBar z).mp hz
      have hQ_ev : eval z Q = u - φ z + t * (scaledWeight wBar z - P.sdpOptVal) := by
        simp only [Q, map_add, map_sub, map_mul, eval_C, hφ_eval z, eval_scaledWeightPoly]
      rw [hQ_ev]
      exact ht_pos z hz_feas
  obtain ⟨d, p₀, S, hp₀, hS, hQ_decomp⟩ := mem_matrixQuadraticModule_iff.mp
    (mem_matrixQuadraticModule_of_forall_pos_of_isMatrixArchimedean
      (P.framePolyG_isSymm wBar) (P.framePolyG_isMatrixArchimedean wBar) hQ_pos)
  let δsep : ℝ := (φ y - u) / 2
  have hδsep : 0 < δsep := by dsimp only [δsep]; linarith
  let Vy : Set (Elem → ℝ) := {z | (u + φ y) / 2 < φ z}
  have hy_Vy : (u + φ y) / 2 < φ y := by linarith
  have hVy_mem : Vy ∈ 𝓝 y := (isOpen_lt continuous_const φ.continuous).mem_nhds hy_Vy
  have hfreq_Vy : ∃ᶠ r in atTop, (u + φ y) / 2 < φ (x r) := by
    rw [← Filter.frequently_map]
    exact (clusterPt_iff_frequently.mp hy_cl) Vy hVy_mem
  have hev_deg : ∀ᶠ r in atTop, d + matrixHalfDegree (P.framePolyG wBar) ≤ r :=
    eventually_ge_atTop _
  have hev_err : ∀ᶠ r in atTop,
      |L r (scaledWeightPoly Elem wBar) - P.sdpOptVal| < δsep / (2 * (t + 1)) := by
    have hlt := (Metric.tendsto_atTop.mp hL_tend) (δsep / (2 * (t + 1))) (by positivity)
    refine eventually_atTop.mpr ⟨hlt.choose, fun r hr ↦ ?_⟩
    simpa only [Real.dist_eq] using hlt.choose_spec r hr
  obtain ⟨r, hr_Vy, hr_deg, hr_feas, hr_err⟩ :=
    (hfreq_Vy.and_eventually (hev_deg.and (hL_feas.and hev_err))).exists
  have hL_nn : 0 ≤ L r Q := by
    rw [hQ_decomp]
    exact hr_feas.nonneg_of_sos_decomp (P.framePolyG_isSymm wBar)
      (Nat.le_trans (Nat.le_add_right d _) hr_deg) (Nat.le_sub_of_add_le hr_deg) hp₀ hS
  have hL_eq : L r Q =
      u - φ (x r) + t * (L r (scaledWeightPoly Elem wBar) - P.sdpOptVal) := by
    dsimp only [Q]
    rw [map_add, map_sub, ← mul_one (C u), ← smul_eq_C_mul, map_smul, hr_feas.1,
      smul_eq_mul, mul_one, hφ_L (L r), ← smul_eq_C_mul, map_smul, smul_eq_mul,
      map_sub, ← mul_one (C P.sdpOptVal), ← smul_eq_C_mul, map_smul, hr_feas.1,
      smul_eq_mul, mul_one]
  have h_err_lt : t * (L r (scaledWeightPoly Elem wBar) - P.sdpOptVal) < δsep / 2 := by
    have h1 : L r (scaledWeightPoly Elem wBar) - P.sdpOptVal < δsep / (2 * (t + 1)) :=
      (abs_lt.mp hr_err).2
    have h2 : t * (L r (scaledWeightPoly Elem wBar) - P.sdpOptVal) ≤ t * (δsep / (2 * (t + 1))) :=
      mul_le_mul_of_nonneg_left h1.le ht_nn
    have h3 : t * (δsep / (2 * (t + 1))) < (t + 1) * (δsep / (2 * (t + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h4 : (t + 1) * (δsep / (2 * (t + 1))) = δsep / 2 := by
      field_simp [show (t + 1 : ℝ) ≠ 0 by linarith]
    linarith
  have h_sep_lt : u - φ (x r) < -δsep := by dsimp only [δsep]; linarith
  linarith

/-- When `P.optSet` is convex, the relaxed first-order areas `P.relaxedArea1 wBar (L r)` enter
every open neighborhood of `P.optSet` as `r → ∞`. -/
theorem tendsto_nhdsSet_optSet {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar)
    (hconv : Convex ℝ P.optSet)
    {L : ℕ → MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL_feas : ∀ᶠ r in atTop, IsMatrixMomentFeasible r (P.framePolyG wBar) (L r))
    (hL_tend : Tendsto (fun r ↦ L r (scaledWeightPoly Elem wBar)) atTop (𝓝 P.sdpOptVal))
    {U : Set (Elem → ℝ)} (hU_open : IsOpen U) (hU_sub : P.optSet ⊆ U) :
    ∀ᶠ r in atTop, P.relaxedArea1 wBar (L r) ∈ U := by
  have hconv_s : Convex ℝ (P.scaledOptSet wBar) :=
    (P.convex_scaledOptSet_iff hw ha₀ hw₀).mpr hconv
  let V : Set (Elem → ℝ) := (P.scaleVar wBar) ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (P.continuous_scaleVar wBar)
  have hV_sub : convexHull ℝ (P.scaledOptSet wBar) ⊆ V := by
    rw [hconv_s.convexHull_eq]
    intro a_s ha_s
    refine hU_sub ?_
    rw [← P.image_scaleVar_scaledOptSet hw ha₀ hw₀]
    exact ⟨a_s, ha_s, rfl⟩
  have hev := P.tendsto_nhdsSet_convexHull_scaledOptSet hw ha₀ hw₀ hL_feas hL_tend hV_open hV_sub
  refine hev.mono fun r hr ↦ ?_
  have h_eq : P.relaxedArea1 wBar (L r) = P.scaleVar wBar (fun e ↦ L r (X e)) := by
    ext e; rfl
  rw [h_eq]
  exact hr

end MomentClusterConvergence

/-! ### Local Uniform `(1 + η)` Lower-Level Feasibility -/

section LocalUpperBoundScaling

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- Optimal lower-level scaling factor `δStar(aHat) = sInf {δ | P.IsLowerFeasible aHat δ}` for
`\label{eq:bilevel-lower}`. -/
@[expose] noncomputable def minScalingFactor (aHat : Elem → ℝ) : ℝ :=
  sInf {δ : ℝ | P.IsLowerFeasible aHat δ}

theorem minScalingFactor_def (aHat : Elem → ℝ) :
    P.minScalingFactor aHat = sInf {δ : ℝ | P.IsLowerFeasible aHat δ} := rfl

omit [Fintype Elem] in
private lemma isClosed_preimage_posSemidef {α n : Type*} [TopologicalSpace α] [Finite n]
    {A : α → Matrix n n ℝ} (hA : ∀ i j, Continuous (fun x ↦ A x i j)) :
    IsClosed {x : α | (A x).PosSemidef} := by
  let _ := Fintype.ofFinite n
  have hset : {x : α | (A x).PosSemidef} =
      (⋂ i : n, ⋂ j : n, {x : α | A x j i = A x i j}) ∩
        (⋂ v : n → ℝ, {x : α | 0 ≤ dotProduct v ((A x).mulVec v)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun h ↦ ⟨fun i j ↦ ?_, fun v ↦ ?_⟩, fun ⟨hsym, hq⟩ ↦ ?_⟩
    · exact congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h.isHermitian) i) j
    · simpa only [star_trivial] using h.dotProduct_mulVec_nonneg v
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ by
        rw [star_trivial]; exact hq v
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      exact hsym i j
  rw [hset]
  refine IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (hA j i) (hA i j))
    (isClosed_iInter fun v ↦ isClosed_le continuous_const ?_)
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
  exact continuous_finsetSum _ fun j _ ↦ (hA i j).mul continuous_const

private lemma continuous_polyStiffness_entry {n : Type*} (K1 K2 K3 : Elem → Matrix n n ℝ)
    (i j : n) : Continuous (fun a : Elem → ℝ ↦ polyStiffness K1 K2 K3 a i j) := by
  simp only [polyStiffness_def, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun e _ ↦ ?_
  exact (((continuous_apply e).mul continuous_const).add
    (((continuous_apply e).pow 2).mul continuous_const)).add
    (((continuous_apply e).pow 3).mul continuous_const)

private lemma continuous_affineMass_entry {n : Type*} (M0 : Matrix n n ℝ)
    (M1 : Elem → Matrix n n ℝ) (i j : n) :
    Continuous (fun a : Elem → ℝ ↦ affineMass M0 M1 a i j) := by
  simp only [affineMass_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.add
    (continuous_finsetSum _ fun e _ ↦ (continuous_apply e).mul continuous_const)

theorem isClosed_lowerFeasibleSet [∀ j, Finite (DofS j)] [∀ j, Finite (DofV j)]
    (aHat : Elem → ℝ) : IsClosed {δ : ℝ | P.IsLowerFeasible aHat δ} := by
  have hset : {δ : ℝ | P.IsLowerFeasible aHat δ} =
      {δ : ℝ | 0 ≤ δ} ∩
        (⋂ j : Ls, {δ : ℝ | (P.staticBlock j (fun e ↦ δ * aHat e)).PosSemidef}) ∩
        (⋂ j : Lfv, {δ : ℝ | (P.vibK j (fun e ↦ δ * aHat e) -
          P.lambdaBar j • P.vibM j (fun e ↦ δ * aHat e)).PosSemidef}) := by
    ext δ
    simp only [isLowerFeasible_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  have hscale : Continuous (fun δ : ℝ ↦ fun e : Elem ↦ δ * aHat e) :=
    continuous_pi fun e ↦ continuous_id.mul continuous_const
  rw [hset]
  refine (isClosed_Ici.inter (isClosed_iInter fun j ↦ isClosed_preimage_posSemidef fun p q ↦ ?_))
    |>.inter (isClosed_iInter fun j ↦ isClosed_preimage_posSemidef fun p q ↦ ?_)
  · rcases p with p | p <;> rcases q with q | q
    · simp only [staticBlock_def, complianceBlock_def, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      exact continuous_const
    · simp only [staticBlock_def, complianceBlock_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      exact continuous_const
    · simp only [staticBlock_def, complianceBlock_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      exact continuous_const
    · simp only [staticBlock_def, complianceBlock_def, Matrix.fromBlocks_apply₂₂, staticK_def]
      exact (continuous_polyStiffness_entry (P.staticK1 j) (P.staticK2 j)
        (P.staticK3 j) p q).comp hscale
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vibK_def, vibM_def]
    exact ((continuous_polyStiffness_entry (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) p q).comp
      hscale).sub (continuous_const.mul
      ((continuous_affineMass_entry (P.mass0 j) (P.mass1 j) p q).comp hscale))

omit [Fintype Elem] in
private lemma lt_fold_min {α : Type*} (s : Finset α) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {f : α → ℝ} (hf : ∀ a, 0 < f a) :
    0 < s.fold min τ₀ f ∧ s.fold min τ₀ f ≤ τ₀ ∧ ∀ a ∈ s, s.fold min τ₀ f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hτ₀]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2.2 b hbs)

private lemma staticBlock_posSemidef_of_le {c d : Elem → ℝ} (hc : ∀ e, 0 ≤ c e)
    (hle : ∀ e, c e ≤ d e) (j : Ls) [Finite (DofS j)] (hblk : (P.staticBlock j c).PosSemidef) :
    (P.staticBlock j d).PosSemidef := by
  let _ := Fintype.ofFinite (DofS j)
  have hd : ∀ e, 0 ≤ d e := fun e ↦ (hc e).trans (hle e)
  have hKdiff : (P.staticK j d - P.staticK j c).PosSemidef := by
    have hrew : P.staticK j d - P.staticK j c =
        ∑ e : Elem, ((d e - c e) • P.staticK1 j e + (d e ^ 2 - c e ^ 2) • P.staticK2 j e +
          (d e ^ 3 - c e ^ 3) • P.staticK3 j e) := by
      simp only [staticK_def, polyStiffness_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ext p q; simp; ring
    rw [hrew]
    refine Finset.sum_induction _ (fun M : Matrix (DofS j) (DofS j) ℝ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun e _ ↦ ?_
    have h1 : 0 ≤ d e - c e := sub_nonneg.mpr (hle e)
    have h2 : 0 ≤ d e ^ 2 - c e ^ 2 := by nlinarith [hc e, hle e]
    have h3 : 0 ≤ d e ^ 3 - c e ^ 3 := by
      have : c e ^ 2 ≤ d e ^ 2 := by nlinarith [hc e, hle e]
      nlinarith [hc e, hle e]
    exact (((P.staticK1PSD j e).smul h1).add ((P.staticK2PSD j e).smul h2)).add
      ((P.staticK3PSD j e).smul h3)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (complianceBlock_isHermitian _ _ (P.posSemidef_staticK j hd).isHermitian) fun z ↦ ?_
  rw [star_trivial]
  have hz_eq : z = Sum.elim (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) := by
    ext i
    rcases i with i | i
    · rw [Fin.eq_zero i]; rfl
    · rfl
  conv_rhs => rw [hz_eq]
  rw [staticBlock_def, dotProduct_complianceBlock_sumElim]
  have h1 := hblk.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr))
  rw [star_trivial, staticBlock_def, dotProduct_complianceBlock_sumElim] at h1
  have hq :
      0 ≤ dotProduct (z ∘ Sum.inr) ((P.staticK j d - P.staticK j c).mulVec (z ∘ Sum.inr)) := by
    simpa only [star_trivial] using hKdiff.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
  rw [Matrix.sub_mulVec, dotProduct_sub] at hq
  linarith

private lemma isHermitian_vibDiff (j : Lfv) (a' : Elem → ℝ) :
    (P.vibK j a' - P.lambdaBar j • P.vibM j a').IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext p q
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    vibK_def, vibM_def, polyStiffness_def, affineMass_def, Matrix.sum_apply, Matrix.add_apply]
  have hsym : ∀ (M : Matrix (DofV j) (DofV j) ℝ), M.PosSemidef → M q p = M p q := fun M hM ↦
    congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) p) q
  have hK : (∑ e : Elem, (a' e * P.vibK1 j e q p + a' e ^ 2 * P.vibK2 j e q p +
      a' e ^ 3 * P.vibK3 j e q p)) =
      ∑ e : Elem, (a' e * P.vibK1 j e p q + a' e ^ 2 * P.vibK2 j e p q +
        a' e ^ 3 * P.vibK3 j e p q) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hsym _ (P.vibK1PSD j e), hsym _ (P.vibK2PSD j e), hsym _ (P.vibK3PSD j e)]
  have hM : P.mass0 j q p + ∑ e : Elem, a' e * P.mass1 j e q p =
      P.mass0 j p q + ∑ e : Elem, a' e * P.mass1 j e p q := by
    rw [hsym _ (P.mass0PSD j)]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hsym _ (P.mass1PSD j e)]
  rw [hK, hM]

private lemma ker_vib_all_zero_of_pos {aStar : Elem → ℝ} (haStar_pos : ∀ e, 0 < aStar e) (j : Lfv)
    [Fintype (DofV j)] (hfv : (P.vibK j aStar - P.lambdaBar j • P.vibM j aStar).PosSemidef)
    {w : DofV j → ℝ} (hw : w ∈ LinearMap.ker (P.vibK j aStar).mulVecLin) (a' : Elem → ℝ) :
    (P.vibK j a' - P.lambdaBar j • P.vibM j a').mulVec w = 0 := by
  have haStar_nn : ∀ e, 0 ≤ aStar e := fun e ↦ (haStar_pos e).le
  have hrange := range_le_of_posSemidef_sub (P.posSemidef_vibM j haStar_nn) (P.lambdaBarPos j) hfv
  have hK := P.posSemidef_vibK j haStar_nn
  have hM := P.posSemidef_vibM j haStar_nn
  have h1 := posSemidef_hatStiffTerm (P.vibK1PSD j) 1 haStar_nn
  have h2 := posSemidef_hatStiffTerm (P.vibK2PSD j) 2 haStar_nn
  have h3 := posSemidef_hatStiffTerm (P.vibK3PSD j) 3 haStar_nn
  have hm1 := posSemidef_hatMass1 (P.mass1PSD j) haStar_nn
  have hwK : w ∈ LinearMap.ker (P.vibK j aStar).mulVecLin := hw
  rw [vibK_def, polyStiffness_eq_hatStiff_add, (h1.add h2).ker_add_eq_inf h3,
    h1.ker_add_eq_inf h2] at hw
  obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
  obtain ⟨ε, _, hsub⟩ :=
    (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hK hM).mp hrange
  have hwM : w ∈ LinearMap.ker (P.vibM j aStar).mulVecLin := by
    rw [hM.mem_ker_mulVecLin_iff_dotProduct_eq_zero]
    have hK0 := (hK.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwK
    have hsub0 : 0 ≤ dotProduct w ((P.vibK j aStar - ε • P.vibM j aStar).mulVec w) := by
      simpa only [star_trivial] using hsub.dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hK0, zero_sub] at hsub0
    have hMnn : 0 ≤ dotProduct w ((P.vibM j aStar).mulVec w) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg w
    nlinarith
  rw [vibM_def, affineMass_def, ← hatMass1_def, (P.mass0PSD j).ker_add_eq_inf hm1] at hwM
  obtain ⟨hwm0, hwm1⟩ := hwM
  have hker_elem : ∀ (K : Elem → Matrix (DofV j) (DofV j) ℝ) (k : ℕ),
      (∀ e, (K e).PosSemidef) →
      w ∈ LinearMap.ker (hatStiffTerm K k aStar).mulVecLin →
      ∀ e, (K e).mulVec w = 0 := fun K k hKpsd hwk e ↦ by
    have hq :=
      (posSemidef_hatStiffTerm hKpsd k haStar_nn).mem_ker_mulVecLin_iff_dotProduct_eq_zero.mp hwk
    have hsum : ∑ e' : Elem, aStar e' ^ k * dotProduct w ((K e').mulVec w) = 0 := by
      simpa only [hatStiffTerm_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul] using hq
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      mul_nonneg (pow_nonneg (haStar_nn e') k)
        (by simpa only [star_trivial] using (hKpsd e').dotProduct_mulVec_nonneg w)).mp hsum e
        (Finset.mem_univ e)
    have hq0 : dotProduct w ((K e).mulVec w) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero k (haStar_pos e).ne')
    exact LinearMap.mem_ker.mp ((hKpsd e).mem_ker_mulVecLin_iff_dotProduct_eq_zero.mpr hq0)
  have hk1 := hker_elem (P.vibK1 j) 1 (P.vibK1PSD j) hw1
  have hk2 := hker_elem (P.vibK2 j) 2 (P.vibK2PSD j) hw2
  have hk3 := hker_elem (P.vibK3 j) 3 (P.vibK3PSD j) hw3
  have hkm1 := hker_elem (P.mass1 j) 1 (P.mass1PSD j) (by
    rw [hatStiffTerm_def]
    simp_rw [pow_one]
    rw [← hatMass1_def]
    exact hwm1)
  have hk0 : (P.mass0 j).mulVec w = 0 := LinearMap.mem_ker.mp hwm0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, vibK_def, vibM_def, polyStiffness_def, affineMass_def,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
  have hK0 : (∑ e : Elem, (a' e • P.vibK1 j e + a' e ^ 2 • P.vibK2 j e +
      a' e ^ 3 • P.vibK3 j e).mulVec w) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hk1 e, hk2 e, hk3 e, smul_zero, add_zero]
  have hM0 : (∑ e : Elem, (a' e • P.mass1 j e).mulVec w) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp only [Matrix.smul_mulVec, hkm1 e, smul_zero]
  rw [hK0, hk0, hM0, add_zero, smul_zero, sub_zero]

private lemma vib_ball_posSemidef_of_regular {aStar : Elem → ℝ} (haStar_pos : ∀ e, 0 < aStar e)
    (j : Lfv) [Fintype (DofV j)]
    (hfv : (P.vibK j aStar - P.lambdaBar j • P.vibM j aStar).PosSemidef)
    (hstrict : ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 aStar +
        hatStiffTerm (P.vibK3 j) 3 aStar).mulVecLin →
      w ∈ LinearMap.range (P.vibK j aStar).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aStar -
        P.lambdaBar j • hatMass1 (P.mass1 j) aStar).mulVec w))
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ aHat ∈ Metric.ball aStar τ,
      (P.vibK j (fun e ↦ (1 + η) * aHat e) -
        P.lambdaBar j • P.vibM j (fun e ↦ (1 + η) * aHat e)).PosSemidef := by
  classical
  let KStar := P.vibK j aStar
  let MStar := P.vibM j aStar
  let lam := P.lambdaBar j
  have haStar_nn : ∀ e, 0 ≤ aStar e := fun e ↦ (haStar_pos e).le
  have hKStar := P.posSemidef_vibK j haStar_nn
  let D : (Elem → ℝ) → Matrix (DofV j) (DofV j) ℝ := fun a' ↦
    P.vibK j (fun e ↦ (1 + η) * a' e) - lam • P.vibM j (fun e ↦ (1 + η) * a' e)
  let hsplit_vec : ∀ v : DofV j → ℝ, ∃ u w : DofV j → ℝ,
      v = u + w ∧ u ∈ LinearMap.range KStar.mulVecLin ∧
        w ∈ LinearMap.ker KStar.mulVecLin := fun v ↦ by
    let b := hKStar.isHermitian.eigenvectorBasis
    let lamK := hKStar.isHermitian.eigenvalues
    have hinner : ∀ (i : DofV j) (x : DofV j → ℝ),
        inner ℝ (b i) (WithLp.toLp 2 x) = dotProduct (b i).ofLp x := fun i x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hv_repr : v = ∑ i : DofV j, dotProduct (b i).ofLp v • (b i).ofLp := by
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, hinner] using
        congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 v)).symm
    let p : DofV j → Prop := fun i ↦ lamK i ≠ 0
    refine ⟨∑ i ∈ Finset.univ.filter p, dotProduct (b i).ofLp v • (b i).ofLp,
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬p i), dotProduct (b i).ofLp v • (b i).ofLp,
      ?_, ?_, ?_⟩
    · conv_lhs => rw [hv_repr]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
    · refine ⟨∑ i ∈ Finset.univ.filter p,
          (dotProduct (b i).ofLp v / lamK i) • (b i).ofLp, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Matrix.mulVec_smul, hKStar.isHermitian.mulVec_eigenvectorBasis, smul_smul,
        div_mul_cancel₀ _ (Finset.mem_filter.mp hi).2]
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hzero : hKStar.isHermitian.eigenvalues i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        rw [Matrix.mulVec_smul, hKStar.isHermitian.mulVec_eigenvectorBasis, hzero, zero_smul,
          smul_zero]
  let S : Set (DofV j → ℝ) :=
    Metric.sphere (0 : DofV j → ℝ) 1 ∩ (LinearMap.range KStar.mulVecLin : Set (DofV j → ℝ))
  have hS_comp : IsCompact S := (isCompact_sphere (0 : DofV j → ℝ) 1).inter_right
    (LinearMap.range KStar.mulVecLin).isClosed_of_finiteDimensional
  have hquad_pos : ∀ u ∈ S, 0 < dotProduct u ((D aStar).mulVec u) := fun u ⟨hu_sp, hu_im⟩ ↦ by
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hs := mem_sphere_zero_iff_norm.mp hu_sp
      rw [h0, norm_zero] at hs
      linarith
    let hatK1 := hatStiffTerm (P.vibK1 j) 1 aStar
    let hatK2 := hatStiffTerm (P.vibK2 j) 2 aStar
    let hatK3 := hatStiffTerm (P.vibK3 j) 3 aStar
    let hatM1 := hatMass1 (P.mass1 j) aStar
    have hhatK2 := posSemidef_hatStiffTerm (P.vibK2PSD j) 2 haStar_nn
    have hhatK3 := posSemidef_hatStiffTerm (P.vibK3PSD j) 3 haStar_nn
    have hid1 : dotProduct u ((D aStar).mulVec u) =
        (1 + η) * dotProduct u ((KStar - lam • MStar).mulVec u) +
        η * (1 + η) * dotProduct u (hatK2.mulVec u) +
        η * (1 + η) * (2 + η) * dotProduct u (hatK3.mulVec u) +
        η * lam * dotProduct u ((P.mass0 j).mulVec u) := by
      dsimp only [D, KStar, MStar, lam, hatK2, hatK3]
      simp_rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, vibK_def, vibM_def, dotProduct_polyStiffness_smul,
        dotProduct_affineMass_smul, polyStiffness_eq_hatStiff_add, affineMass_def,
        ← hatMass1_def, Matrix.add_mulVec, dotProduct_add]
      ring
    have hid2 : dotProduct u ((D aStar).mulVec u) =
        dotProduct u ((KStar - lam • MStar).mulVec u) +
        η * dotProduct u ((hatK1 - lam • hatM1).mulVec u) +
        ((1 + η) ^ 2 - 1) * dotProduct u (hatK2.mulVec u) +
        ((1 + η) ^ 3 - 1) * dotProduct u (hatK3.mulVec u) := by
      dsimp only [D, KStar, MStar, lam, hatK1, hatK2, hatK3, hatM1]
      simp_rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, vibK_def, vibM_def, dotProduct_polyStiffness_smul,
        dotProduct_affineMass_smul, polyStiffness_eq_hatStiff_add, affineMass_def,
        ← hatMass1_def, Matrix.add_mulVec, dotProduct_add]
      ring
    have hfv_u : 0 ≤ dotProduct u ((KStar - lam • MStar).mulVec u) := by
      simpa only [star_trivial] using hfv.dotProduct_mulVec_nonneg u
    have hk2_u : 0 ≤ dotProduct u (hatK2.mulVec u) := by
      simpa only [star_trivial] using hhatK2.dotProduct_mulVec_nonneg u
    have hk3_u : 0 ≤ dotProduct u (hatK3.mulVec u) := by
      simpa only [star_trivial] using hhatK3.dotProduct_mulVec_nonneg u
    have hm0_u : 0 ≤ dotProduct u ((P.mass0 j).mulVec u) := by
      simpa only [star_trivial] using (P.mass0PSD j).dotProduct_mulVec_nonneg u
    by_cases huB : u ∈ LinearMap.ker (hatK2 + hatK3).mulVecLin
    · rw [hid2]
      have hstr := hstrict u huB hu_im hu_ne
      have hc2 : 0 ≤ (1 + η) ^ 2 - 1 := by nlinarith
      have hc3 : 0 ≤ (1 + η) ^ 3 - 1 := by
        have : (1 : ℝ) ≤ (1 + η) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    · rw [hid1]
      have hB_pos : 0 < dotProduct u ((hatK2 + hatK3).mulVec u) := by
        refine lt_of_le_of_ne ?_
          (Ne.symm (mt ((hhatK2.add hhatK3).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr huB))
        simpa only [star_trivial] using (hhatK2.add hhatK3).dotProduct_mulVec_nonneg u
      rw [Matrix.add_mulVec, dotProduct_add] at hB_pos
      have h2_or_3 : 0 < dotProduct u (hatK2.mulVec u) ∨ 0 < dotProduct u (hatK3.mulVec u) := by
        rcases lt_or_ge 0 (dotProduct u (hatK2.mulVec u)) with h2p | h2n
        · exact Or.inl h2p
        · exact Or.inr (by linarith)
      have hlam_pos : 0 < lam := P.lambdaBarPos j
      rcases h2_or_3 with h2p | h3p
      · have : 0 < η * (1 + η) * dotProduct u (hatK2.mulVec u) :=
          mul_pos (mul_pos hη (by linarith)) h2p
        nlinarith [mul_nonneg (show 0 ≤ 1 + η by linarith) hfv_u,
          mul_nonneg (show 0 ≤ η * (1 + η) * (2 + η) by positivity) hk3_u,
          mul_nonneg (show 0 ≤ η * lam by positivity) hm0_u]
      · have : 0 < η * (1 + η) * (2 + η) * dotProduct u (hatK3.mulVec u) :=
          mul_pos (by positivity) h3p
        nlinarith [mul_nonneg (show 0 ≤ 1 + η by linarith) hfv_u,
          mul_nonneg (show 0 ≤ η * (1 + η) by positivity) hk2_u,
          mul_nonneg (show 0 ≤ η * lam by positivity) hm0_u]
  by_cases hS_ne : S.Nonempty
  · have hquad_cont : Continuous (fun u : DofV j → ℝ ↦ dotProduct u ((D aStar).mulVec u)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun p _ ↦
        (continuous_apply p).mul (continuous_finsetSum _ fun q _ ↦
          continuous_const.mul (continuous_apply q))
    obtain ⟨u₀, hu₀, hu_min⟩ := hS_comp.exists_isMinOn hS_ne hquad_cont.continuousOn
    let m : ℝ := dotProduct u₀ ((D aStar).mulVec u₀)
    have hm_pos : 0 < m := hquad_pos u₀ hu₀
    let err : (Elem → ℝ) → ℝ := fun a' ↦ ∑ p : DofV j, ∑ q : DofV j, |D a' p q - D aStar p q|
    have hD_cont : ∀ p q : DofV j, Continuous (fun a' : Elem → ℝ ↦ D a' p q) := fun p q ↦ by
      have hsc : Continuous (fun a' : Elem → ℝ ↦ fun e : Elem ↦ (1 + η) * a' e) :=
        continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)
      simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vibK_def, vibM_def]
      exact ((continuous_polyStiffness_entry (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) p q).comp
        hsc).sub (continuous_const.mul
        ((continuous_affineMass_entry (P.mass0 j) (P.mass1 j) p q).comp hsc))
    have herr_cont : Continuous err :=
      continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
        ((hD_cont p q).sub continuous_const).abs
    have herr_0 : err aStar = 0 := by simp [err]
    obtain ⟨τ, hτ_pos, hτ_ball⟩ :=
      Metric.continuousAt_iff.mp herr_cont.continuousAt m hm_pos
    refine ⟨τ, hτ_pos, fun aHat haHat ↦ ?_⟩
    have hD_herm := P.isHermitian_vibDiff j (fun e ↦ (1 + η) * aHat e)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD_herm fun v ↦ ?_
    rw [star_trivial]
    obtain ⟨u, w, rfl, hu_im, hw_ker⟩ := hsplit_vec v
    have hDw : (D aHat).mulVec w = 0 :=
      P.ker_vib_all_zero_of_pos haStar_pos j hfv hw_ker (fun e ↦ (1 + η) * aHat e)
    have hwDu : dotProduct w ((D aHat).mulVec u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.isHermitian_iff_isSymm.mp hD_herm, hDw, zero_dotProduct]
    have hv_eq :
        dotProduct (u + w) ((D aHat).mulVec (u + w)) = dotProduct u ((D aHat).mulVec u) := by
      rw [Matrix.mulVec_add, hDw, add_zero, add_dotProduct, hwDu, add_zero]
    change dotProduct (u + w) ((D aHat).mulVec (u + w)) ≥ 0
    rw [hv_eq]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let uHat : DofV j → ℝ := ‖u‖⁻¹ • u
      have huHat_S : uHat ∈ S := by
        refine ⟨mem_sphere_zero_iff_norm.mpr ?_, Submodule.smul_mem _ _ hu_im⟩
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      have hu_norm : ∀ p : DofV j, |uHat p| ≤ 1 := fun p ↦ by
        simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp huHat_S.1] using
          norm_le_pi_norm uHat p
      have hdiff_bd : |dotProduct uHat ((D aHat).mulVec uHat) -
          dotProduct uHat ((D aStar).mulVec uHat)| ≤ err aHat := by
        have hrew : dotProduct uHat ((D aHat).mulVec uHat) -
            dotProduct uHat ((D aStar).mulVec uHat) =
            ∑ p : DofV j, ∑ q : DofV j, uHat p * (D aHat p q - D aStar p q) * uHat q := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          ring
        rw [hrew]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [abs_mul, abs_mul]
        calc |uHat p| * |D aHat p q - D aStar p q| * |uHat q|
            ≤ 1 * |D aHat p q - D aStar p q| * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (hu_norm p) (abs_nonneg _))
                (hu_norm q) (abs_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
          _ = |D aHat p q - D aStar p q| := by ring
      have herr_lt : err aHat < m := by
        have := hτ_ball (Metric.mem_ball.mp haHat)
        rw [herr_0, Real.dist_eq, sub_zero, abs_of_nonneg] at this
        · exact this
        · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hm_le : m ≤ dotProduct uHat ((D aStar).mulVec uHat) := hu_min huHat_S
      have hS_nn : 0 ≤ dotProduct uHat ((D aHat).mulVec uHat) := by
        linarith [(abs_le.mp hdiff_bd).1]
      have hscale : dotProduct u ((D aHat).mulVec u) =
          ‖u‖ ^ 2 * dotProduct uHat ((D aHat).mulVec uHat) := by
        simp only [uHat, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp [hnorm_pos.ne']
      rw [hscale]
      exact mul_nonneg (sq_nonneg ‖u‖) hS_nn
  · refine ⟨1, zero_lt_one, fun aHat _ ↦ ?_⟩
    have hD_herm := P.isHermitian_vibDiff j (fun e ↦ (1 + η) * aHat e)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD_herm fun v ↦ ?_
    rw [star_trivial]
    obtain ⟨u, w, rfl, hu_im, hw_ker⟩ := hsplit_vec v
    have hu0 : u = 0 := by
      by_contra hne
      have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
      refine hS_ne ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr ?_, Submodule.smul_mem _ _ hu_im⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
    subst hu0
    rw [zero_add]
    have hDw : (D aHat).mulVec w = 0 :=
      P.ker_vib_all_zero_of_pos haStar_pos j hfv hw_ker (fun e ↦ (1 + η) * aHat e)
    change dotProduct w ((D aHat).mulVec w) ≥ 0
    rw [hDw, dotProduct_zero]

/-- Around any strictly positive feasible design `aStar` satisfying strict membrane positivity on
`Ker(hatK₂ + hatK₃) ∩ Im(K_j)`, every point `aHat` in a small open ball `Metric.ball aStar τ`
has strictly positive coordinates and satisfies `P.IsLowerFeasible aHat (1 + η)`. -/
theorem exists_ball_isLowerFeasible_one_add [Finite Lfv]
    [∀ j, Finite (DofS j)] [∀ j, Fintype (DofV j)]
    {aStar : Elem → ℝ} (haStar_feas : P.IsSdpFeasible aStar)
    (haStar_pos : ∀ e, 0 < aStar e)
    (hstrict : ∀ j : Lfv, ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 aStar +
        hatStiffTerm (P.vibK3 j) 3 aStar).mulVecLin →
      w ∈ LinearMap.range (P.vibK j aStar).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aStar -
        P.lambdaBar j • hatMass1 (P.mass1 j) aStar).mulVec w))
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ aHat ∈ Metric.ball aStar τ,
      (∀ e, 0 < aHat e) ∧ P.IsLowerFeasible aHat (1 + η) := by
  classical
  let _ := Fintype.ofFinite Lfv
  have hst_ex : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ aHat ∈ Metric.ball aStar τ₀,
      (∀ e, 0 < aHat e) ∧ ∀ j : Ls, (P.staticBlock j (fun e ↦ (1 + η) * aHat e)).PosSemidef := by
    by_cases hne : Nonempty Elem
    · let m_a : ℝ := Finset.univ.inf' Finset.univ_nonempty aStar
      have hm_pos : 0 < m_a := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun e _ ↦ haStar_pos e
      let τ₀ : ℝ := (η / (1 + η)) * m_a / 2
      have hτ₀ : 0 < τ₀ := by positivity
      refine ⟨τ₀, hτ₀, fun aHat haHat ↦ ?_⟩
      have haHat_pos : ∀ e, 0 < aHat e := fun e ↦ by
        have hdist : |aHat e - aStar e| < τ₀ := by
          simpa only [Real.dist_eq] using (dist_pi_lt_iff hτ₀).mp (Metric.mem_ball.mp haHat) e
        have hm_le : m_a ≤ aStar e := Finset.inf'_le aStar (Finset.mem_univ e)
        have hstep : τ₀ < (η / (1 + η)) * aStar e := by
          have : (η / (1 + η)) * m_a ≤ (η / (1 + η)) * aStar e :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
          dsimp only [τ₀]
          linarith [show 0 < (η / (1 + η)) * m_a by positivity]
        have h1 : aStar e / (1 + η) < aHat e := by
          have hsub : aStar e - aHat e < (η / (1 + η)) * aStar e := by
            linarith [(abs_lt.mp hdist).1]
          have hdiv : aStar e - (η / (1 + η)) * aStar e = aStar e / (1 + η) := by
            field_simp [show (1 + η : ℝ) ≠ 0 by linarith]
            ring
          linarith
        have hpos : 0 < aStar e / (1 + η) := div_pos (haStar_pos e) (by linarith)
        linarith
      refine ⟨haHat_pos, fun j ↦ ?_⟩
      refine P.staticBlock_posSemidef_of_le (fun e ↦ (haStar_pos e).le) (fun e ↦ ?_) j
        (haStar_feas.2.2 j)
      have hdist : |aHat e - aStar e| < τ₀ := by
        simpa only [Real.dist_eq] using (dist_pi_lt_iff hτ₀).mp (Metric.mem_ball.mp haHat) e
      have hm_le : m_a ≤ aStar e := Finset.inf'_le aStar (Finset.mem_univ e)
      have hstep : τ₀ < (η / (1 + η)) * aStar e := by
        have : (η / (1 + η)) * m_a ≤ (η / (1 + η)) * aStar e :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
        dsimp only [τ₀]
        linarith [show 0 < (η / (1 + η)) * m_a by positivity]
      have h1 : aStar e / (1 + η) < aHat e := by
        have hsub : aStar e - aHat e < (η / (1 + η)) * aStar e := by linarith [(abs_lt.mp hdist).1]
        have hdiv : aStar e - (η / (1 + η)) * aStar e = aStar e / (1 + η) := by
          field_simp [show (1 + η : ℝ) ≠ 0 by linarith]
          ring
        linarith
      have hle' : aStar e ≤ aHat e * (1 + η) :=
        ((div_lt_iff₀ (show 0 < 1 + η by linarith)).mp h1).le
      linarith
    · refine ⟨1, zero_lt_one, fun aHat _ ↦ ?_⟩
      have he : IsEmpty Elem := not_nonempty_iff.mp hne
      have heq : (fun e : Elem ↦ (1 + η) * aHat e) = aStar := by
        ext e; exact he.elim e
      refine ⟨fun e ↦ he.elim e, fun j ↦ ?_⟩
      rw [heq]
      exact haStar_feas.2.2 j
  obtain ⟨τ₀, hτ₀_pos, hst_ball⟩ := hst_ex
  have hfv_ex : ∀ j : Lfv, ∃ τ_j : ℝ, 0 < τ_j ∧ ∀ aHat ∈ Metric.ball aStar τ_j,
      (P.vibK j (fun e ↦ (1 + η) * aHat e) -
        P.lambdaBar j • P.vibM j (fun e ↦ (1 + η) * aHat e)).PosSemidef := fun j ↦
    P.vib_ball_posSemidef_of_regular haStar_pos j (haStar_feas.2.1 j) (hstrict j) hη
  choose τfv hτfv_pos hτfv_ball using hfv_ex
  let τ : ℝ := Finset.univ.fold min τ₀ τfv
  obtain ⟨hτ_pos, hτ_le₀, hτ_lefv⟩ := lt_fold_min Finset.univ hτ₀_pos hτfv_pos
  refine ⟨τ, hτ_pos, fun aHat haHat ↦ ?_⟩
  have haHat₀ : aHat ∈ Metric.ball aStar τ₀ :=
    Metric.ball_subset_ball hτ_le₀ haHat
  obtain ⟨haHat_pos, hst⟩ := hst_ball aHat haHat₀
  refine ⟨haHat_pos, ⟨by linarith, hst, fun j ↦ ?_⟩⟩
  exact hτfv_ball j aHat (Metric.ball_subset_ball (hτ_lefv j (Finset.mem_univ j)) haHat)

end LocalUpperBoundScaling

/-! ### Repaired Upper-Bound Convergence Theorem -/

section ConvergenceUpperTheorem

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
  (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- **Theorem `\label{th:convergence_up}` (repaired)**: if `P.optSet` is convex and every
global minimizer `aStar ∈ P.optSet` is strictly positive (`∀ e, 0 < aStar e`) and satisfies strict
membrane eigenvalue positivity on `Ker(hatK₂(aStar) + hatK₃(aStar)) ∩ Im(K_j(aStar))`, then for
any asymptotically optimal sequence of feasible moment functionals `L r`, the optimal lower-level
scaling factor `δStar r := P.minScalingFactor (P.relaxedArea1 wBar (L r))` is eventually
attained (yielding feasible upper-bound designs `δStar r • a1(r)`), satisfies `δStar r → 1` when
`Elem` is nonempty, and closes the upper-bound optimality gap
`(δStar r - 1) * (wBar / 2 * (n_e + ∑ e, L r (X e))) → 0`. -/
theorem tendsto_upperBound_gap_of_regular {wBar : ℝ} (hw : 0 < wBar) {a₀ : Elem → ℝ}
    (ha₀ : P.IsSdpFeasible a₀) (hw₀ : P.weight a₀ ≤ wBar)
    (hconv : Convex ℝ P.optSet)
    (hpos : ∀ aStar ∈ P.optSet, ∀ e : Elem, 0 < aStar e)
    (hstrict : ∀ aStar ∈ P.optSet, ∀ j : Lfv, ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 aStar +
        hatStiffTerm (P.vibK3 j) 3 aStar).mulVecLin →
      w ∈ LinearMap.range (P.vibK j aStar).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aStar -
        P.lambdaBar j • hatMass1 (P.mass1 j) aStar).mulVec w))
    {L : ℕ → MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL_feas : ∀ᶠ r in atTop, IsMatrixMomentFeasible r (P.framePolyG wBar) (L r))
    (hL_tend : Tendsto (fun r ↦ L r (scaledWeightPoly Elem wBar)) atTop (𝓝 P.sdpOptVal)) :
    let δStar : ℕ → ℝ := fun r ↦ P.minScalingFactor (P.relaxedArea1 wBar (L r))
    (∀ᶠ r in atTop, P.IsLowerFeasible (P.relaxedArea1 wBar (L r)) (δStar r) ∧
      P.IsSdpFeasible (fun e ↦ δStar r * P.relaxedArea1 wBar (L r) e)) ∧
    (Nonempty Elem → Tendsto δStar atTop (𝓝 1)) ∧
    Tendsto (fun r ↦ (δStar r - 1) *
      (wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, L r (X e)))) atTop (𝓝 0) ∧
    ((∀ᶠ r in atTop, L r (scaledWeightPoly Elem wBar) ≤ P.sdpOptVal) → Nonempty Elem →
      ∀ᶠ r in atTop, 1 ≤ δStar r) := by
  intro δStar
  have hev_le_add : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop,
      P.IsLowerFeasible (P.relaxedArea1 wBar (L r)) (1 + η) := fun η hη ↦ by
    choose τ hτ_pos hτ_ball using fun (aStar : Elem → ℝ) (haStar : aStar ∈ P.optSet) ↦
      P.exists_ball_isLowerFeasible_one_add haStar.1 (hpos aStar haStar) (hstrict aStar haStar) hη
    let box : ∀ (aStar : Elem → ℝ), aStar ∈ P.optSet → Set (Elem → ℝ) := fun aStar haStar ↦
      Set.pi Set.univ fun e ↦ Set.Ioo (aStar e - τ aStar haStar) (aStar e + τ aStar haStar)
    let U : Set (Elem → ℝ) :=
      ⋃ (aStar : Elem → ℝ), ⋃ (haStar : aStar ∈ P.optSet), box aStar haStar
    have hU_open : IsOpen U := isOpen_iUnion fun aStar ↦
      isOpen_iUnion fun haStar ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hU_sub : P.optSet ⊆ U := fun aStar haStar ↦ by
      refine Set.mem_iUnion.mpr ⟨aStar, Set.mem_iUnion.mpr ⟨haStar, fun e _ ↦ ?_⟩⟩
      exact ⟨by linarith [hτ_pos aStar haStar], by linarith [hτ_pos aStar haStar]⟩
    refine (P.tendsto_nhdsSet_optSet hw ha₀ hw₀ hconv hL_feas hL_tend hU_open hU_sub).mono
      fun r hr ↦ ?_
    obtain ⟨aStar, haStar, hbox⟩ := Set.mem_iUnion₂.mp hr
    have hball : P.relaxedArea1 wBar (L r) ∈ Metric.ball aStar (τ aStar haStar) := by
      rw [Metric.mem_ball, dist_pi_lt_iff (hτ_pos aStar haStar)]
      intro e
      obtain ⟨hl, hu⟩ := hbox e (Set.mem_univ e)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact (hτ_ball aStar haStar _ hball).2
  have hev_feas : ∀ᶠ r in atTop,
      P.IsLowerFeasible (P.relaxedArea1 wBar (L r)) (δStar r) ∧
        P.IsSdpFeasible (fun e ↦ δStar r * P.relaxedArea1 wBar (L r) e) := by
    filter_upwards [eventually_ge_atTop 1, hL_feas, hev_le_add 1 zero_lt_one] with
      r hr1 hLr hlow2
    have hcl := P.isClosed_lowerFeasibleSet (P.relaxedArea1 wBar (L r))
    have hbdd : BddBelow {d : ℝ | P.IsLowerFeasible (P.relaxedArea1 wBar (L r)) d} :=
      ⟨0, fun _ hd ↦ hd.1⟩
    have hmem : δStar r ∈ {d : ℝ | P.IsLowerFeasible (P.relaxedArea1 wBar (L r)) d} :=
      hcl.csInf_mem ⟨2, show P.IsLowerFeasible (P.relaxedArea1 wBar (L r)) 2 from by
        simpa only [one_add_one_eq_two] using hlow2⟩ hbdd
    have ha1_nn : ∀ e, 0 ≤ P.relaxedArea1 wBar (L r) e := fun e ↦
      P.relaxedArea1_nonneg hr1 hw.le hLr.1 hLr.2.1 (P.box_nonneg_of_momentFeasible hLr e)
    exact ⟨hmem, ((P.bilevel_feasible_iff ha1_nn).mpr hmem).2⟩
  have hwt_eq : ∀ᶠ r in atTop,
      P.weight (P.relaxedArea1 wBar (L r)) =
        wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, L r (X e)) := by
    filter_upwards [hL_feas] with r hLr
    rw [P.weight_relaxedArea1_eq wBar (L r) hLr.1, scaledWeightPoly_def, ← smul_eq_C_mul,
      map_smul, map_add, ← mul_one (C (Fintype.card Elem : ℝ)), ← smul_eq_C_mul,
      map_smul, hLr.1, map_sum, smul_eq_mul, smul_eq_mul, mul_one]
  have hwt_L_eq : ∀ᶠ r in atTop,
      P.weight (P.relaxedArea1 wBar (L r)) = L r (scaledWeightPoly Elem wBar) := by
    filter_upwards [hL_feas] with r hLr
    exact P.weight_relaxedArea1_eq wBar (L r) hLr.1
  have hopt_bdd : BddBelow {w : ℝ | ∃ a : Elem → ℝ, P.IsSdpFeasible a ∧ w = P.weight a} :=
    ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact P.weight_nonneg ha.1⟩
  have hδ_tend : Nonempty Elem → Tendsto δStar atTop (𝓝 1) := fun ⟨e₀⟩ ↦ by
    obtain ⟨aStar, haStar⟩ := P.optSet_nonempty hw ha₀ hw₀
    have hopt_pos : 0 < P.sdpOptVal := by
      rw [← haStar.2, weight_def]
      refine Finset.sum_pos' (fun e _ ↦
        mul_nonneg (mul_nonneg (P.densityPos e).le (P.lenPos e).le) (hpos aStar haStar e).le)
        ⟨e₀, Finset.mem_univ e₀, by positivity [P.densityPos e₀, P.lenPos e₀, hpos aStar haStar e₀]⟩
    have hratio : Tendsto (fun r ↦ P.sdpOptVal / L r (scaledWeightPoly Elem wBar))
        atTop (𝓝 1) := by
      have hd := (tendsto_const_nhds (x := P.sdpOptVal)).div hL_tend hopt_pos.ne'
      rwa [div_self hopt_pos.ne'] at hd
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev_upper := hev_le_add (ε / 2) (half_pos hε)
    have hev_wpos : ∀ᶠ r in atTop, 0 < L r (scaledWeightPoly Elem wBar) :=
      hL_tend.eventually (Ioi_mem_nhds hopt_pos)
    have hev_ratio : ∀ᶠ r in atTop,
        1 - ε < P.sdpOptVal / L r (scaledWeightPoly Elem wBar) :=
      hratio.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hev_feas.and (hev_upper.and
      (hev_wpos.and (hev_ratio.and hwt_L_eq))))
    refine ⟨R, fun r hr ↦ ?_⟩
    obtain ⟨⟨_, hsdp⟩, hlow_eta, hw_pos, hrat_gt, hw_eq⟩ := hR r hr
    have hδ_le : δStar r ≤ 1 + ε / 2 :=
      csInf_le ⟨0, fun _ hd ↦ hd.1⟩ hlow_eta
    have hopt_le_w : P.sdpOptVal ≤ δStar r * L r (scaledWeightPoly Elem wBar) := by
      have h1 := csInf_le hopt_bdd ⟨fun e ↦ δStar r * P.relaxedArea1 wBar (L r) e, hsdp, rfl⟩
      rwa [← P.sdpOptVal_def, P.weight_smul, hw_eq] at h1
    have hδ_ge : P.sdpOptVal / L r (scaledWeightPoly Elem wBar) ≤ δStar r :=
      (div_le_iff₀ hw_pos).mpr hopt_le_w
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hgap_tend : Tendsto (fun r ↦ (δStar r - 1) *
      (wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, L r (X e)))) atTop (𝓝 0) := by
    by_cases hne : Nonempty Elem
    · have h0 : Tendsto (fun r ↦ (δStar r - 1) * L r (scaledWeightPoly Elem wBar)) atTop (𝓝 0) := by
        have hm := ((hδ_tend hne).sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hL_tend
        rwa [sub_self, zero_mul] at hm
      refine h0.congr' ?_
      filter_upwards [hwt_eq, hwt_L_eq] with r hr1 hr2
      rw [← hr1, hr2]
    · have he : IsEmpty Elem := not_nonempty_iff.mp hne
      have hcard : Fintype.card Elem = 0 := Fintype.card_eq_zero
      have hsum : ∀ r, ∑ e : Elem, L r (X e) = 0 := fun r ↦ by
        rw [Finset.univ_eq_empty_iff.mpr he, Finset.sum_empty]
      simp only [hcard, Nat.cast_zero, hsum, add_zero, mul_zero]
      exact tendsto_const_nhds
  have hge_one : (∀ᶠ r in atTop, L r (scaledWeightPoly Elem wBar) ≤ P.sdpOptVal) →
      Nonempty Elem → ∀ᶠ r in atTop, 1 ≤ δStar r := fun hlb ⟨e₀⟩ ↦ by
    obtain ⟨aStar, haStar⟩ := P.optSet_nonempty hw ha₀ hw₀
    have hopt_pos : 0 < P.sdpOptVal := by
      rw [← haStar.2, weight_def]
      refine Finset.sum_pos' (fun e _ ↦
        mul_nonneg (mul_nonneg (P.densityPos e).le (P.lenPos e).le) (hpos aStar haStar e).le)
        ⟨e₀, Finset.mem_univ e₀, by positivity [P.densityPos e₀, P.lenPos e₀, hpos aStar haStar e₀]⟩
    have hev_wpos : ∀ᶠ r in atTop, 0 < L r (scaledWeightPoly Elem wBar) :=
      hL_tend.eventually (Ioi_mem_nhds hopt_pos)
    filter_upwards [hev_feas, hlb, hev_wpos, hwt_L_eq] with r ⟨_, hsdp⟩ hL_le hw_pos hw_eq
    have h1 := csInf_le hopt_bdd ⟨fun e ↦ δStar r * P.relaxedArea1 wBar (L r) e, hsdp, rfl⟩
    rw [← P.sdpOptVal_def, P.weight_smul, hw_eq] at h1
    nlinarith
  exact ⟨hev_feas, hδ_tend, hgap_tend, hge_one⟩

end ConvergenceUpperTheorem

/-! ### Joint Non-Vacuity Witness for `\label{th:convergence_up}` -/

section InteriorSampleWitness

/-- A concrete 2-element, 2-DOF bending–membrane frame whose unique global minimizer `![1, 1]`
lies strictly in the positive orthant interior (`0 < aStar e`) and satisfies strict membrane
positivity, jointly satisfying all hypotheses of `tendsto_upperBound_gap_of_regular`. -/
noncomputable def interiorOptSampleFrame :
    FrameProblem (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  len := ![1, 1]
  lenPos e := by fin_cases e <;> norm_num
  density := ![1, 1]
  densityPos e := by fin_cases e <;> norm_num
  cBar := ![1]
  cBarPos _ := by norm_num
  force _ := ![1, 1]
  staticK1 _ e := if e = 0 then Matrix.diagonal ![2, 0] else Matrix.diagonal ![0, 2]
  staticK1PSD _ e := by
    split_ifs <;> exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  staticK2 _ _ := 0
  staticK2PSD _ _ := Matrix.PosSemidef.zero
  staticK3 _ _ := 0
  staticK3PSD _ _ := Matrix.PosSemidef.zero
  lambdaBar := ![1 / 2]
  lambdaBarPos _ := by norm_num
  vibK1 _ e := if e = 0 then Matrix.diagonal ![2, 0] else 0
  vibK1PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  vibK2 _ e := if e = 1 then Matrix.diagonal ![0, 2] else 0
  vibK2PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  vibK3 _ _ := 0
  vibK3PSD _ _ := Matrix.PosSemidef.zero
  mass0 _ := Matrix.diagonal ![1, 0]
  mass0PSD _ := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  mass1 _ e := if e = 0 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1]
  mass1PSD _ e := by
    split_ifs <;> exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma interiorOptSampleFrame_feasible_11 :
    interiorOptSampleFrame.IsSdpFeasible ![1, 1] := by
  rw [FrameProblem.isSdpFeasible_def]
  refine ⟨fun e ↦ by fin_cases e <;> norm_num, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Fin.eq_zero j]
    have hmat : interiorOptSampleFrame.vibK 0 ![1, 1] -
        interiorOptSampleFrame.lambdaBar 0 • interiorOptSampleFrame.vibM 0 ![1, 1] =
        Matrix.diagonal ![1, 3 / 2] := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [interiorOptSampleFrame, FrameProblem.vibK_def, FrameProblem.vibM_def,
          polyStiffness_def, affineMass_def] <;> norm_num
    rw [hmat]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · rw [Fin.eq_zero j]
    have hK : interiorOptSampleFrame.staticK 0 ![1, 1] = Matrix.diagonal ![2, 2] := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [interiorOptSampleFrame, FrameProblem.staticK_def, polyStiffness_def]
    refine (exists_disp_compliance_iff_complianceBlock_posSemidef
      (interiorOptSampleFrame.posSemidef_staticK 0 (fun e ↦ by fin_cases e <;> norm_num))).mp ?_
    refine ⟨![1 / 2, 1 / 2], ?_, ?_⟩
    · rw [hK]
      ext i; fin_cases i <;> simp [interiorOptSampleFrame, Matrix.mulVec, dotProduct]
    · simp [interiorOptSampleFrame, dotProduct]; norm_num

theorem interiorOptSampleFrame_optSet_eq :
    interiorOptSampleFrame.sdpOptVal = 2 ∧
      interiorOptSampleFrame.optSet = {![1, 1]} := by
  have hfeas11 := interiorOptSampleFrame_feasible_11
  have hw11 : interiorOptSampleFrame.weight ![1, 1] = 2 := by
    simp [FrameProblem.weight_def, interiorOptSampleFrame]; norm_num
  have hge2 : ∀ a : Fin 2 → ℝ, interiorOptSampleFrame.IsSdpFeasible a →
      2 ≤ interiorOptSampleFrame.weight a ∧
      (interiorOptSampleFrame.weight a = 2 → a = ![1, 1]) := fun a ha ↦ by
    have hst := ha.2.2 0
    obtain ⟨u, hu, hcu⟩ := (exists_disp_compliance_iff_complianceBlock_posSemidef
      (interiorOptSampleFrame.posSemidef_staticK 0 ha.1)).mpr hst
    have hK : interiorOptSampleFrame.staticK 0 a = Matrix.diagonal ![2 * a 0, 2 * a 1] := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [interiorOptSampleFrame, FrameProblem.staticK_def, polyStiffness_def] <;> ring
    rw [hK] at hu
    have hu0 : 2 * a 0 * u 0 = 1 := by
      have := congrFun hu 0
      simpa [Matrix.mulVec, dotProduct, interiorOptSampleFrame] using this
    have hu1 : 2 * a 1 * u 1 = 1 := by
      have := congrFun hu 1
      simpa [Matrix.mulVec, dotProduct, interiorOptSampleFrame] using this
    have hsum_u : u 0 + u 1 ≤ 1 := by
      simpa [interiorOptSampleFrame, dotProduct] using hcu
    have ha0_nn : 0 ≤ a 0 := ha.1 0
    have ha1_nn : 0 ≤ a 1 := ha.1 1
    have hw_eq : interiorOptSampleFrame.weight a = a 0 + a 1 := by
      simp [FrameProblem.weight_def, interiorOptSampleFrame]
    have h0_pos : 0 < a 0 := lt_of_le_of_ne ha0_nn fun h0 ↦ by rw [← h0] at hu0; norm_num at hu0
    have h1_pos : 0 < a 1 := lt_of_le_of_ne ha1_nn fun h0 ↦ by rw [← h0] at hu1; norm_num at hu1
    have hu0_pos : 0 < u 0 := by nlinarith
    have hu1_pos : 0 < u 1 := by nlinarith
    have hsq1 : 0 ≤ (a 0 - u 0) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (a 1 - u 1) ^ 2 := sq_nonneg _
    have hid_sum : 2 * (a 0 + a 1) * (u 0 + u 1) =
        2 + (2 * a 0 * u 1 + 2 * a 1 * u 0) := by
      have := hu0; have := hu1; ring_nf; linarith
    have hcross : 4 * (a 0 * a 1) * (u 0 * u 1) = 1 := by nlinarith
    have ham_gm : 2 ≤ 2 * a 0 * u 1 + 2 * a 1 * u 0 := by
      have hsq_c : 0 ≤ (2 * a 0 * u 1 - 2 * a 1 * u 0) ^ 2 := sq_nonneg _
      have hpos_sum : 0 ≤ 2 * a 0 * u 1 + 2 * a 1 * u 0 := by positivity
      have hsq_sum : 4 ≤ (2 * a 0 * u 1 + 2 * a 1 * u 0) ^ 2 := by nlinarith
      nlinarith
    have hw_ge2 : 2 ≤ a 0 + a 1 := by nlinarith
    refine ⟨by rwa [hw_eq], fun hweq ↦ ?_⟩
    rw [hw_eq] at hweq
    have hsum_u_eq : u 0 + u 1 = 1 := by nlinarith
    have hcross_eq : 2 * a 0 * u 1 + 2 * a 1 * u 0 = 2 := by nlinarith
    have h_diff_0 : 2 * a 0 * u 1 = 2 * a 1 * u 0 := by
      have hsq_c : (2 * a 0 * u 1 - 2 * a 1 * u 0) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq_c]
    have hau : a 0 * u 1 = 1 / 2 := by linarith
    have ha01 : a 0 = a 1 := by
      have : a 0 * u 1 = a 0 * u 0 := by linarith
      have hu_eq : u 1 = u 0 := mul_left_cancel₀ h0_pos.ne' this
      have : u 0 = 1 / 2 := by linarith
      have : a 0 = 1 := by nlinarith
      have : a 1 = 1 := by nlinarith
      linarith
    have ha0_eq : a 0 = 1 := by linarith
    ext i; fin_cases i <;> simp [ha0_eq, ← ha01]
  have hsdp_val : interiorOptSampleFrame.sdpOptVal = 2 := by
    rw [FrameProblem.sdpOptVal_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨2, ?_⟩ ⟨![1, 1], hfeas11, hw11.symm⟩
      rintro _ ⟨a, ha, rfl⟩; exact (hge2 a ha).1
    · refine le_csInf ⟨2, ![1, 1], hfeas11, hw11.symm⟩ ?_
      rintro _ ⟨a, ha, rfl⟩; exact (hge2 a ha).1
  refine ⟨hsdp_val, ?_⟩
  ext a
  rw [FrameProblem.optSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, hsdp_val]
  exact ⟨fun ⟨ha, hw⟩ ↦ (hge2 a ha).2 hw, fun h ↦ h ▸ ⟨hfeas11, hw11⟩⟩

/-- Joint non-vacuity witness instantiating every hypothesis of `tendsto_upperBound_gap_of_regular`
on `interiorOptSampleFrame` (`wBar = 3`, `a₀ = ![1, 1]`, and point-evaluation moment sequence at
`unscaleVar 3 ![1, 1]`). -/
theorem interiorOptSampleFrame_convergence_witness :
    let wBar : ℝ := 3
    let L : ℕ → MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      fun _ ↦ (aeval (interiorOptSampleFrame.unscaleVar wBar ![1, 1]) :
        MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ).toLinearMap
    let δStar : ℕ → ℝ := fun r ↦
      interiorOptSampleFrame.minScalingFactor (interiorOptSampleFrame.relaxedArea1 wBar (L r))
    Convex ℝ interiorOptSampleFrame.optSet ∧
    (∀ aStar ∈ interiorOptSampleFrame.optSet, ∀ e : Fin 2, 0 < aStar e) ∧
    (∀ aStar ∈ interiorOptSampleFrame.optSet, ∀ j : Fin 1, ∀ w : Fin 2 → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (interiorOptSampleFrame.vibK2 j) 2 aStar +
        hatStiffTerm (interiorOptSampleFrame.vibK3 j) 3 aStar).mulVecLin →
      w ∈ LinearMap.range (interiorOptSampleFrame.vibK j aStar).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (interiorOptSampleFrame.vibK1 j) 1 aStar -
        interiorOptSampleFrame.lambdaBar j •
          hatMass1 (interiorOptSampleFrame.mass1 j) aStar).mulVec w)) ∧
    Tendsto δStar atTop (𝓝 1) ∧
    Tendsto (fun r ↦ (δStar r - 1) *
      (wBar / 2 * ((Fintype.card (Fin 2) : ℝ) + ∑ e : Fin 2, L r (X e)))) atTop (𝓝 0) := by
  intro wBar L δStar
  have hopt_eq := interiorOptSampleFrame_optSet_eq.2
  have hval := interiorOptSampleFrame_optSet_eq.1
  have hconv : Convex ℝ interiorOptSampleFrame.optSet := by
    rw [hopt_eq]; exact convex_singleton _
  have hpos : ∀ aStar ∈ interiorOptSampleFrame.optSet, ∀ e : Fin 2, 0 < aStar e := by
    intro aStar haStar e
    rw [hopt_eq, Set.mem_singleton_iff] at haStar
    subst haStar
    fin_cases e <;> norm_num
  have hstrict : ∀ aStar ∈ interiorOptSampleFrame.optSet, ∀ j : Fin 1, ∀ w : Fin 2 → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (interiorOptSampleFrame.vibK2 j) 2 aStar +
        hatStiffTerm (interiorOptSampleFrame.vibK3 j) 3 aStar).mulVecLin →
      w ∈ LinearMap.range (interiorOptSampleFrame.vibK j aStar).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (interiorOptSampleFrame.vibK1 j) 1 aStar -
        interiorOptSampleFrame.lambdaBar j •
          hatMass1 (interiorOptSampleFrame.mass1 j) aStar).mulVec w) := by
    intro aStar haStar j w hwK _ hw0
    rw [hopt_eq, Set.mem_singleton_iff] at haStar
    subst haStar
    rw [Fin.eq_zero j] at hwK ⊢
    have hK23 : hatStiffTerm (interiorOptSampleFrame.vibK2 0) 2 ![1, 1] +
        hatStiffTerm (interiorOptSampleFrame.vibK3 0) 3 ![1, 1] = Matrix.diagonal ![0, 2] := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [hatStiffTerm_def, interiorOptSampleFrame]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hK23] at hwK
    have hw1 : w 1 = 0 := by
      have := congrFun hwK 1
      simp [Matrix.mulVec, dotProduct] at this
      linarith
    have hw0_ne : w 0 ≠ 0 := fun h0 ↦ hw0 (by ext i; fin_cases i <;> simp [h0, hw1])
    have hdiff : hatStiffTerm (interiorOptSampleFrame.vibK1 0) 1 ![1, 1] -
        interiorOptSampleFrame.lambdaBar 0 • hatMass1 (interiorOptSampleFrame.mass1 0) ![1, 1] =
        Matrix.diagonal ![3 / 2, -1 / 2] := by
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [hatStiffTerm_def, hatMass1_def, interiorOptSampleFrame] <;> norm_num
    rw [hdiff]
    simp [Matrix.mulVec, dotProduct, hw1]
    have hsq : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw0_ne
    nlinarith
  have hw_le : interiorOptSampleFrame.weight ![1, 1] ≤ wBar := by
    simp [FrameProblem.weight_def, interiorOptSampleFrame, wBar]; norm_num
  have hscaled :=
    interiorOptSampleFrame.isScaledOptFeasible_unscaleVar_of_sdpFeasible (wBar := wBar)
      (by norm_num) interiorOptSampleFrame_feasible_11 hw_le
  have hG := (interiorOptSampleFrame.posSemidef_framePolyG_eval_iff wBar _).mpr hscaled
  have hL_feas : ∀ᶠ r in atTop,
      IsMatrixMomentFeasible r (interiorOptSampleFrame.framePolyG wBar) (L r) :=
    Eventually.of_forall fun r ↦ isMatrixMomentFeasible_eval r hG
  have hL_val : ∀ r : ℕ, L r (scaledWeightPoly (Fin 2) wBar) = interiorOptSampleFrame.sdpOptVal :=
    fun r ↦ by
      have hwne : wBar ≠ 0 := by norm_num [wBar]
      rw [show L r (scaledWeightPoly (Fin 2) wBar) =
          eval (interiorOptSampleFrame.unscaleVar wBar ![1, 1])
            (scaledWeightPoly (Fin 2) wBar) from rfl,
        eval_scaledWeightPoly, ← FrameProblem.weight_scaleVar,
        interiorOptSampleFrame.scaleVar_unscaleVar hwne, hval]
      simp [FrameProblem.weight_def, interiorOptSampleFrame]
      norm_num
  have hL_tend : Tendsto (fun r ↦ L r (scaledWeightPoly (Fin 2) wBar)) atTop
      (𝓝 interiorOptSampleFrame.sdpOptVal) := by
    simp_rw [hL_val]
    exact tendsto_const_nhds
  obtain ⟨_, hδ_tend, hgap_tend, _⟩ :=
    interiorOptSampleFrame.tendsto_upperBound_gap_of_regular (wBar := wBar) (by norm_num)
      interiorOptSampleFrame_feasible_11 hw_le hconv hpos hstrict hL_feas hL_tend
  exact ⟨hconv, hpos, hstrict, hδ_tend inferInstance, hgap_tend⟩

end InteriorSampleWitness

end FrameProblem

end Papers.arxiv_2405_08894
