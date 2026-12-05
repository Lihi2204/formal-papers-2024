module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00482.MainTheorems

import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Concentric-Disc Domain, Electrode/Sector Partitions, and Galerkin Non-Vacuity Witnesses

Intended-domain geometric, analytic, and Galerkin-discretized joint satisfiability witnesses in
$\mathbb{R}^2$ for the shunt electrode Robin inverse problem (`arXiv:2411.00482`):

1. **Concentric-disc domain**: constructs $\Omega = B(0, 2)$ (`witnessOuterDomain`) and
   $\Omega_1 = B(0, 1)$ (`witnessInnerDomain`) and proves `isShuntDomain_witness`.
2. **Cap electrodes ($m \ge 2$) and sector partitions ($n \ge 2$)**: constructs separated boundary
   caps (`witnessCapElectrodes`) of positive radius (`witnessElectrodeRadius`) around equally spaced
   centers (`witnessElectrodeCenter`), constructs the `n`-sector frontier partition
   (`witnessSectorPartition`) of $\partial\Omega_1$, and proves joint forward-operator smoothness,
   symmetry, positive definiteness, antitonicity, and convexity
   (`witness_forward_joint_properties`).
3. **Explicit $D = 2$ Sobolev Galerkin basis and joint SDP satisfiability**: lifts localized smooth
   cutoffs into $H^1_\square(\Omega)$ (`witnessBasis`), proves linear independence and dual
   electrode voltages (`witnessP_eq_one`), computes positive diagonal stiffness matrices
   (`witnessB₀`, `witnessBRobin`) and `fderiv` of `discretizedForwardMap`, verifies the grid
   criteria, and jointly instantiates `discretized_uniqshunt`, `discretized_mainsemidefishunt`,
   `galerkin_uniqshunt`, and `galerkin_mainsemidefishunt` on $[1, 3]^2$
   (`witness_discretized_joint_satisfiability`, `witness_galerkin_joint_satisfiability`).

## Main declarations

* Domain: `witnessOuterDomain`, `witnessInnerDomain`, `isBoundedLipschitzDomain_witnessOuter`,
  `isBoundedLipschitzDomain_witnessInner`, `isShuntDomain_witness`.
* Electrodes & sectors: `witnessElectrodeCenter`, `witnessElectrodeCenter_mem_frontier`,
  `witnessElectrodeCenter_ne_of_ne`, `witnessElectrodeCenter_two_zero`,
  `witnessElectrodeCenter_two_one`, `witnessElectrodeRadius`, `witnessElectrodeRadius_pos`,
  `witnessElectrodeRadius_two`, `witnessCapElectrodes`,
  `isElectrodeConfiguration_witnessCapElectrodes`, `isSeparatedElectrodes_witnessCapElectrodes`,
  `isSeparatedElectrodes_witnessCapElectrodes_radius`, `witnessPolarAngle`,
  `witnessPolarAngle_mem_Ico`, `witnessSectorPartition`,
  `isFrontierPartition_witnessSectorPartition`, `witness_forward_joint_properties`.
* Galerkin basis & SDP witness: `witnessTwoElectrodes`,
  `isElectrodeConfiguration_witnessTwoElectrodes`, `isSeparatedElectrodes_witnessTwoElectrodes`,
  `witnessHalfCircle`, `isFrontierPartition_witnessHalfCircle`, `witnessBasis`,
  `electrodeVoltageL_witnessBasis`, `linearIndependent_witnessBasis`, `witnessB₀`, `witnessBRobin`,
  `witnessP`, `witnessP_eq_one`, `witnessB₀_eq_diagonal`, `witnessB₀_diag_pos`,
  `witnessBRobin_eq_diagonal_single`, `witnessBRobin_diag_pos`, `witnessBRobin_posSemidef`,
  `discretizedSystemMatrix_witness_eq_diagonal`, `discretizedSystemMatrix_witness_posDef`,
  `discretizedForwardMap_witness_hasFDerivAt`, `discretizedForwardMap_witness_fderiv`,
  `witness_grid_criterion`, `witness_discretized_joint_satisfiability`,
  `witness_galerkin_joint_satisfiability`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482`):
* Lines 209–246 & line 257: `witnessOuterDomain`,
  `witnessInnerDomain`, `isShuntDomain_witness`, `witnessCapElectrodes`, `witnessSectorPartition`,
  `witness_forward_joint_properties`.
* Lines 289–365 & lines 555–568, 628–666: `witnessBasis`, `witnessB₀`, `witnessBRobin`, `witnessP`,
  `witness_grid_criterion`, `witness_discretized_joint_satisfiability`,
  `witness_galerkin_joint_satisfiability`.

## Formalization Notes

* Separated electrodes (`isSeparatedElectrodes_witnessCapElectrodes`) witness strict positive
  definiteness of `shuntForwardMap` (cf. `ForwardProblem`), and
  `witness_discretized_joint_satisfiability` uses the repaired `convexStepBound` (`- 4 * n + 5`)
  from `LoewnerCalculus` / `DiscretizedForward`.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_00482

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder
open scoped NNReal

/-! ### Section 1: Concentric-Disc Shunt Domain in `ℝ²` -/

section ConcentricDiscDomain

/-- Outer open disk `Ω = B(0, 2) ⊂ ℝ²` for the concentric-circle shunt electrode geometry. -/
def witnessOuterDomain : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
theorem witnessOuterDomain_def :
    witnessOuterDomain = ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 2, isOpen_ball⟩ := by rfl
@[simp, grind =] theorem coe_witnessOuterDomain :
    (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 2 := by rfl
/-- Inner open disk `Ω₁ = B(0, 1) ⊂ ℝ²` for the concentric-circle shunt electrode geometry. -/
def witnessInnerDomain : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
theorem witnessInnerDomain_def :
    witnessInnerDomain = ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ := by rfl
@[simp, grind =] theorem coe_witnessInnerDomain :
    (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by rfl
/-- The outer disk `B(0, 2) ⊂ ℝ²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_witnessOuter :
    IsBoundedLipschitzDomain (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl zero_le_one
    two_pos 0).isBoundedLipschitzDomain
/-- The inner disk `B(0, 1) ⊂ ℝ²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_witnessInner :
    IsBoundedLipschitzDomain (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl zero_le_one
    one_pos 0).isBoundedLipschitzDomain

private lemma one_lt_rank_euclideanSpace_two :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
private lemma isPreconnected_witnessAnnulus :
    IsPreconnected ((witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) \
      (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Ico (1 : ℝ) 2 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)
  let φ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (p.1 * (2 / 3 : ℝ)) • p.2
  have hS_pre : IsPreconnected S := isPreconnected_Ico.prod
    ((isPathConnected_sphere one_lt_rank_euclideanSpace_two 0
      (by positivity)).isConnected.isPreconnected)
  have himg : φ '' S = ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ ball 0 1 := by
    ext x; constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      rw [mem_Ico] at hr; rw [mem_sphere_zero_iff_norm] at hu
      have hnorm : ‖φ (r, u)‖ = r := by
        dsimp only [φ]
        rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r * (2 / 3)), hu]; ring
      simp only [Set.mem_sdiff, mem_ball_zero_iff, hnorm, not_lt]; exact ⟨hr.2, hr.1⟩
    · rintro ⟨hx2, hx1⟩
      rw [mem_ball_zero_iff] at hx2; rw [mem_ball_zero_iff, not_lt] at hx1
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx1
      refine ⟨(‖x‖, ((3 / 2 : ℝ) * ‖x‖⁻¹) • x), ⟨⟨hx1, hx2⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * ‖x‖⁻¹), mul_assoc,
          inv_mul_cancel₀ hx_pos.ne', mul_one]
      · dsimp only [φ]; rw [smul_smul,
          show ‖x‖ * (2 / 3 : ℝ) * ((3 / 2 : ℝ) * ‖x‖⁻¹) = 1 by field_simp [hx_pos.ne'], one_smul]
  rw [coe_witnessOuterDomain, coe_witnessInnerDomain, ← himg]
  exact hS_pre.image φ ((continuous_fst.mul continuous_const).smul continuous_snd).continuousOn

/-- The concentric disks `Ω = B(0, 2)` and `Ω₁ = B(0, 1)` in `ℝ²` satisfy `IsShuntDomain`. -/
theorem isShuntDomain_witness : IsShuntDomain witnessOuterDomain witnessInnerDomain := by
  rw [isShuntDomain_iff]
  refine ⟨isBoundedLipschitzDomain_witnessOuter, isBoundedLipschitzDomain_witnessInner,
    ⟨0, mem_ball_self one_pos⟩, ball_subset_ball (by norm_num), ?_, isPreconnected_witnessAnnulus⟩
  rw [coe_witnessInnerDomain, coe_witnessOuterDomain, frontier_ball 0 one_ne_zero]
  intro x hx; rw [mem_sphere_zero_iff_norm] at hx; rw [mem_ball_zero_iff, hx]; norm_num
end ConcentricDiscDomain

/-! ### Section 2: Separated Cap Electrodes, Sector Partitions, and Forward-Map Non-Vacuity -/

section ElectrodesAndSectors

private lemma norm_sq_toLp_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma abs_coord_zero_sub_le_dist (x y : EuclideanSpace ℝ (Fin 2)) :
    |x 0 - y 0| ≤ dist x y := by
  rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
private lemma sin_pi_div_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
    (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m)))

/-- Uniformly spaced electrode center `c_k = (2 cos(2π k / m), 2 sin(2π k / m))` on `∂B(0, 2)`. -/
def witnessElectrodeCenter (m : ℕ) (k : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)),
    2 * Real.sin (2 * Real.pi * (k : ℝ) / (m : ℝ))]
theorem witnessElectrodeCenter_def (m : ℕ) (k : Fin m) :
    witnessElectrodeCenter m k =
      WithLp.toLp 2 ![2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)),
        2 * Real.sin (2 * Real.pi * (k : ℝ) / (m : ℝ))] := by rfl
/-- Every center `witnessElectrodeCenter m k` lies on `∂Ω = sphere 0 2`. -/
theorem witnessElectrodeCenter_mem_frontier (m : ℕ) (k : Fin m) :
    witnessElectrodeCenter m k ∈
      frontier (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_witnessOuterDomain, frontier_ball 0 two_ne_zero, mem_sphere_zero_iff_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) two_pos.le).mp ?_
  rw [witnessElectrodeCenter_def, norm_sq_toLp_two]
  linear_combination 4 * Real.cos_sq_add_sin_sq (2 * Real.pi * (k : ℝ) / (m : ℝ))
/-- Exact value `witnessElectrodeCenter 2 0 = (2, 0)`. -/
theorem witnessElectrodeCenter_two_zero : witnessElectrodeCenter 2 0 = WithLp.toLp 2 ![2, 0] := by
  ext i; fin_cases i <;> simp [witnessElectrodeCenter_def]
/-- Exact value `witnessElectrodeCenter 2 1 = (-2, 0)`. -/
theorem witnessElectrodeCenter_two_one : witnessElectrodeCenter 2 1 = WithLp.toLp 2 ![-2, 0] := by
  ext i; fin_cases i <;> simp [witnessElectrodeCenter_def]
private lemma sin_pi_div_le_dist_witnessElectrodeCenter {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    4 * Real.sin (Real.pi / (m : ℝ)) ≤
      dist (witnessElectrodeCenter m j) (witnessElectrodeCenter m k) := by
  have hm_two : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  wlog hlt : (j : ℕ) < (k : ℕ) generalizing j k
  · rw [dist_comm]; exact this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hjk.symm))
  let θ₁ : ℝ := 2 * Real.pi * (j : ℝ) / (m : ℝ)
  let θ₂ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  let Δ : ℝ := Real.pi * (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / (m : ℝ)
  have hdist_sq : dist (witnessElectrodeCenter m j) (witnessElectrodeCenter m k) ^ 2 =
      (4 * Real.sin Δ) ^ 2 := by
    rw [dist_eq_norm, witnessElectrodeCenter_def, witnessElectrodeCenter_def]
    have hsub : (WithLp.toLp 2 ![2 * Real.cos θ₁, 2 * Real.sin θ₁] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![2 * Real.cos θ₂, 2 * Real.sin θ₂] =
        WithLp.toLp 2 ![2 * Real.cos θ₁ - 2 * Real.cos θ₂,
          2 * Real.sin θ₁ - 2 * Real.sin θ₂] := by ext i; fin_cases i <;> rfl
    change ‖(WithLp.toLp 2 ![2 * Real.cos θ₁, 2 * Real.sin θ₁] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![2 * Real.cos θ₂, 2 * Real.sin θ₂]‖ ^ 2 = (4 * Real.sin Δ) ^ 2
    rw [hsub, norm_sq_toLp_two]
    have hcos_sub := Real.cos_sub θ₂ θ₁
    rw [show θ₂ - θ₁ = 2 * Δ by dsimp only [θ₁, θ₂, Δ]; ring, Real.cos_two_mul, Real.cos_sq']
      at hcos_sub
    linear_combination 4 * Real.cos_sq_add_sin_sq θ₁ + 4 * Real.cos_sq_add_sin_sq θ₂ + 8 * hcos_sub
  have hk_ge : (1 : ℝ) ≤ ((k : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
    linarith [show ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) by exact_mod_cast (hlt : (j : ℕ) + 1 ≤ k)]
  have hk_le : ((k : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
    linarith [show ((k : ℕ) : ℝ) + 1 ≤ (m : ℝ) by exact_mod_cast k.isLt,
      Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have hΔ_ge : Real.pi / (m : ℝ) ≤ Δ := by
    dsimp only [Δ]; rw [div_le_div_iff_of_pos_right hm_pos]; nlinarith [Real.pi_pos]
  have hΔ_le : Δ ≤ Real.pi - Real.pi / (m : ℝ) := by
    dsimp only [Δ]
    rw [show Real.pi - Real.pi / (m : ℝ) = Real.pi * ((m : ℝ) - 1) / (m : ℝ) by
      field_simp [hm_pos.ne'], div_le_div_iff_of_pos_right hm_pos]
    exact mul_le_mul_of_nonneg_left hk_le Real.pi_pos.le
  have hpi_div_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := sin_pi_div_pos hm_two
  have hsin_le : Real.sin (Real.pi / (m : ℝ)) ≤ Real.sin Δ := by
    rcases le_or_gt Δ (Real.pi / 2) with hhalf | hhalf
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf hΔ_ge
    · rw [← Real.sin_pi_sub Δ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
  linarith [(sq_eq_sq₀ dist_nonneg (by linarith : 0 ≤ 4 * Real.sin Δ)).mp hdist_sq]
/-- Distinct indices yield distinct electrode centers on `∂B(0, 2)`. -/
theorem witnessElectrodeCenter_ne_of_ne {m : ℕ} {k₁ k₂ : Fin m} (hne : k₁ ≠ k₂) :
    witnessElectrodeCenter m k₁ ≠ witnessElectrodeCenter m k₂ := fun heq ↦ by
  have hle := sin_pi_div_le_dist_witnessElectrodeCenter hne
  rw [heq, dist_self] at hle; linarith [sin_pi_div_pos (m := m) (by omega)]
/-- Canonical positive separation radius `(1 / 2) * sin(π / m)` for `m` uniformly spaced electrodes
on `∂B(0, 2)` (equal to `1 / 2` when `m = 2`). -/
def witnessElectrodeRadius (m : ℕ) : ℝ := (1 / 2 : ℝ) * Real.sin (Real.pi / (m : ℝ))
theorem witnessElectrodeRadius_def (m : ℕ) :
    witnessElectrodeRadius m = (1 / 2 : ℝ) * Real.sin (Real.pi / (m : ℝ)) := by rfl
/-- For `2 ≤ m`, `witnessElectrodeRadius m` is strictly positive. -/
theorem witnessElectrodeRadius_pos {m : ℕ} (hm : 2 ≤ m) : 0 < witnessElectrodeRadius m := by
  rw [witnessElectrodeRadius_def]; exact mul_pos (by norm_num) (sin_pi_div_pos hm)
/-- At `m = 2`, `witnessElectrodeRadius 2 = 1 / 2`. -/
@[simp, grind =] theorem witnessElectrodeRadius_two : witnessElectrodeRadius 2 = 1 / 2 := by
  rw [witnessElectrodeRadius_def]; norm_num
/-- Family of `m` circular cap electrodes `B(c_k, r) ∩ ∂Ω` on `∂B(0, 2)`. -/
def witnessCapElectrodes (m : ℕ) (r : ℝ) (k : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball (witnessElectrodeCenter m k) r ∩
    frontier (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))
theorem witnessCapElectrodes_def (m : ℕ) (r : ℝ) (k : Fin m) :
    witnessCapElectrodes m r k = ball (witnessElectrodeCenter m k) r ∩
      frontier (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) := by rfl
/-- For any positive cap radius `0 < r`, `witnessCapElectrodes m r` is an admissible electrode
configuration on `witnessOuterDomain`. -/
theorem isElectrodeConfiguration_witnessCapElectrodes {m : ℕ} {r : ℝ} (hr : 0 < r) :
    IsElectrodeConfiguration witnessOuterDomain (witnessCapElectrodes m r) := by
  rw [isElectrodeConfiguration_iff]
  refine ⟨fun k ↦ isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet,
    fun k ↦ inter_subset_right, fun k ↦ ?_⟩
  have hmeas : MeasurableSet (ball (witnessElectrodeCenter m k) r ∩
      frontier (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet
  rw [witnessCapElectrodes_def, euclideanSurfaceMeasure_apply _ hmeas, inter_assoc, inter_self,
    ← euclideanSurfaceMeasure_apply _ isOpen_ball.measurableSet]
  exact PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier
    isBoundedLipschitzDomain_witnessOuter (witnessElectrodeCenter_mem_frontier m k) hr
/-- Whenever `r < 2 * sin(π / m)`, the closures of `witnessCapElectrodes m r` are pairwise
disjoint. -/
theorem isSeparatedElectrodes_witnessCapElectrodes {m : ℕ} {r : ℝ}
    (hr : r < 2 * Real.sin (Real.pi / (m : ℝ))) :
    IsSeparatedElectrodes (witnessCapElectrodes m r) := by
  rw [isSeparatedElectrodes_iff]; intro j k hjk
  have hsub : ∀ i : Fin m,
      closure (witnessCapElectrodes m r i) ⊆ closedBall (witnessElectrodeCenter m i) r :=
    fun i ↦ closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  refine Disjoint.mono (hsub j) (hsub k) (disjoint_left.mpr fun x hxj hxk ↦ ?_)
  rw [mem_closedBall] at hxj hxk
  linarith [sin_pi_div_le_dist_witnessElectrodeCenter hjk,
    dist_triangle_left (witnessElectrodeCenter m j) (witnessElectrodeCenter m k) x]
/-- At the canonical radius `witnessElectrodeRadius m` (`2 ≤ m`), `witnessCapElectrodes` forms
pairwise-separated electrodes. -/
theorem isSeparatedElectrodes_witnessCapElectrodes_radius {m : ℕ} (hm : 2 ≤ m) :
    IsSeparatedElectrodes (witnessCapElectrodes m (witnessElectrodeRadius m)) := by
  have hpos := witnessElectrodeRadius_pos hm
  rw [witnessElectrodeRadius_def] at hpos ⊢
  exact isSeparatedElectrodes_witnessCapElectrodes (by linarith)
/-- Standard polar angle in `[0, 2π)` of `x ∈ ℝ²` via `Complex.arg` of `x 0 + x 1 * I`. -/
def witnessPolarAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let θ := Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)
  if 0 ≤ θ then θ else θ + 2 * Real.pi
theorem witnessPolarAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessPolarAngle x =
      let θ := Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)
      if 0 ≤ θ then θ else θ + 2 * Real.pi := by rfl
/-- `witnessPolarAngle x` always lies in `[0, 2π)`. -/
theorem witnessPolarAngle_mem_Ico (x : EuclideanSpace ℝ (Fin 2)) :
    witnessPolarAngle x ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  rw [witnessPolarAngle_def]; dsimp only
  set z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  split_ifs with h0
  · exact ⟨h0, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
  · exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
      by linarith [Complex.neg_pi_lt_arg z]⟩
private lemma measurable_witnessPolarAngle : Measurable witnessPolarAngle := by
  have hre : MeasurableSet {z : ℂ | 0 ≤ z.re} :=
    (isClosed_le continuous_const Complex.continuous_re).measurableSet
  have him : MeasurableSet {z : ℂ | 0 ≤ z.im} :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have h1 : Measurable fun z : ℂ ↦ Real.arcsin (z.im / ‖z‖) :=
    Real.continuous_arcsin.measurable.comp
      (Complex.continuous_im.measurable.div continuous_norm.measurable)
  have h2 : Measurable fun z : ℂ ↦ Real.arcsin ((-z).im / ‖z‖) :=
    Real.continuous_arcsin.measurable.comp
      ((Complex.continuous_im.comp continuous_neg).measurable.div continuous_norm.measurable)
  have harg : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) :=
    (Measurable.ite hre h1 (Measurable.ite him (h2.add_const _) (h2.sub_const _))).comp
      (((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
        ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul
          continuous_const)).measurable)
  rw [funext witnessPolarAngle_def]
  exact Measurable.ite (measurableSet_Ici.preimage harg) harg (harg.add_const _)
/-- Equidistant `n`-sector partition of `∂Ω₁ = sphere 0 1` into half-open angular arcs
`2π i / n ≤ θ(x) < 2π (i + 1) / n`. -/
def witnessSectorPartition (n : ℕ) (i : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩
    {x | witnessPolarAngle x ∈
      Ico (2 * Real.pi * (i : ℝ) / (n : ℝ)) (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ))}
theorem witnessSectorPartition_def (n : ℕ) (i : Fin n) :
    witnessSectorPartition n i = frontier (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {x | witnessPolarAngle x ∈
        Ico (2 * Real.pi * (i : ℝ) / (n : ℝ)) (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ))} := by rfl
/-- For every `0 < n` (in particular `2 ≤ n`), `witnessSectorPartition n` is a measurable
pairwise-disjoint partition of `∂Ω₁`. -/
theorem isFrontierPartition_witnessSectorPartition {n : ℕ} (hn : 0 < n) :
    IsFrontierPartition witnessInnerDomain (witnessSectorPartition n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [isFrontierPartition_iff]
  refine ⟨fun i ↦ isClosed_frontier.measurableSet.inter
      (measurableSet_Ico.preimage measurable_witnessPolarAngle), ?_, ?_⟩
  · intro i j hij
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))).symm
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    rw [witnessSectorPartition_def] at hxi hxj
    have hstep : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (hlt : (i : ℕ) + 1 ≤ j)
    have hmid : 2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ) ≤ 2 * Real.pi * (j : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff_of_pos_right hn_pos]; exact mul_le_mul_of_nonneg_left hstep (by positivity)
    linarith [hxi.2.2, hxj.2.1]
  · refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_
    rcases witnessPolarAngle_mem_Ico x with ⟨hθ0, hθ2pi⟩
    let s : ℝ := witnessPolarAngle x * (n : ℝ) / (2 * Real.pi)
    have hs_lt : s < (n : ℝ) := by dsimp only [s]; rw [div_lt_iff₀ Real.two_pi_pos]; nlinarith
    let k : ℕ := ⌊s⌋₊
    have hk_le : (k : ℝ) ≤ s := Nat.floor_le (by positivity)
    have hs_lt_succ : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
    let i : Fin n := ⟨k, Nat.cast_lt.mp (hk_le.trans_lt hs_lt)⟩
    have hs_eq : 2 * Real.pi * s / (n : ℝ) = witnessPolarAngle x := by
      dsimp only [s]; field_simp [hn_pos.ne', Real.two_pi_pos.ne']
    refine mem_iUnion.mpr ⟨i, hx, ?_, ?_⟩
    · exact (div_le_div_iff_of_pos_right hn_pos |>.mpr
        (mul_le_mul_of_nonneg_left hk_le Real.two_pi_pos.le)).trans_eq hs_eq
    · exact hs_eq.symm.trans_lt ((div_lt_div_iff_of_pos_right hn_pos).mpr
        (mul_lt_mul_of_pos_left hs_lt_succ Real.two_pi_pos))

/-- **Joint forward-problem intended-domain non-vacuity**: for every electrode count `m ≥ 2`,
partition resolution `n ≥ 2`, and positive conductivities `σ₁, σ₂ > 0`, the concentric-disc
geometry equipped with `witnessCapElectrodes m (witnessElectrodeRadius m)` and
`witnessSectorPartition n` satisfies all geometric hypotheses and yields a `C^∞`, symmetric,
strictly positive-definite, Loewner-antitone, and Loewner-convex forward map on `posOrthant n`. -/
theorem witness_forward_joint_properties {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let E := witnessCapElectrodes m (witnessElectrodeRadius m)
    let hΓ := isFrontierPartition_witnessSectorPartition (by omega : 0 < n)
    let F := shuntForwardMap Nat.zero_lt_two isShuntDomain_witness E hΓ hσ₁ hσ₂
    IsShuntDomain witnessOuterDomain witnessInnerDomain ∧
      IsElectrodeConfiguration witnessOuterDomain E ∧ IsSeparatedElectrodes E ∧
      IsFrontierPartition witnessInnerDomain (witnessSectorPartition n) ∧
      ContDiffOn ℝ ⊤ F (posOrthant n) ∧ IsSymmOn (posOrthant n) F ∧
      (∀ γ ∈ posOrthant n, (F γ).PosDef) ∧
      IsLoewnerAntitoneOn (posOrthant n) F ∧ IsLoewnerConvexOn (posOrthant n) F := by
  intro E hΓ F
  have hE : IsElectrodeConfiguration witnessOuterDomain E :=
    isElectrodeConfiguration_witnessCapElectrodes (witnessElectrodeRadius_pos hm)
  have hsep : IsSeparatedElectrodes E := isSeparatedElectrodes_witnessCapElectrodes_radius hm
  have hcont : ContDiffOn ℝ ⊤ F (posOrthant n) := by
    rw [posOrthant_def]
    exact shuntForwardMap_contDiffOn Nat.zero_lt_two isShuntDomain_witness E hΓ hσ₁ hσ₂
  refine ⟨isShuntDomain_witness, hE, hsep, hΓ, hcont,
    isSymmOn_iff.mpr fun γ hγ ↦ shuntForwardMap_isSymm Nat.zero_lt_two isShuntDomain_witness E hΓ
      hσ₁ hσ₂ (mem_posOrthant.mp hγ),
    fun γ hγ ↦ shuntForwardMap_posDef_of_isSeparatedElectrodes Nat.zero_lt_two
      isShuntDomain_witness E hΓ hσ₁ hσ₂ hE hsep (mem_posOrthant.mp hγ),
    isLoewnerAntitoneOn_iff.mpr fun γ₀ hγ₀ _ _ hle ↦ shuntForwardMap_antitone Nat.zero_lt_two
      isShuntDomain_witness E hΓ hσ₁ hσ₂ (mem_posOrthant.mp hγ₀) hle,
    isLoewnerConvexOn_iff.mpr fun γ₀ hγ₀ γ₁ hγ₁ _ ht ↦ shuntForwardMap_convex Nat.zero_lt_two
      isShuntDomain_witness E hΓ hσ₁ hσ₂ (mem_posOrthant.mp hγ₀) (mem_posOrthant.mp hγ₁) ht⟩

end ElectrodesAndSectors

/-! ### Section 3: Explicit `D = 2` Sobolev Galerkin Basis and Joint SDP Satisfiability -/

section GalerkinWitness
private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
/-- Concrete two-electrode configuration `E = witnessCapElectrodes 2 (1 / 2)` centered at
`(2, 0)` and `(-2, 0)` on `∂B(0, 2)`. -/
def witnessTwoElectrodes : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := witnessCapElectrodes 2 (1 / 2)
theorem witnessTwoElectrodes_def : witnessTwoElectrodes = witnessCapElectrodes 2 (1 / 2) := by rfl
/-- `witnessTwoElectrodes` is an admissible electrode configuration on `witnessOuterDomain`. -/
theorem isElectrodeConfiguration_witnessTwoElectrodes :
    IsElectrodeConfiguration witnessOuterDomain witnessTwoElectrodes :=
  isElectrodeConfiguration_witnessCapElectrodes (by norm_num)
/-- `witnessTwoElectrodes` has disjoint electrode closures. -/
theorem isSeparatedElectrodes_witnessTwoElectrodes :
    IsSeparatedElectrodes witnessTwoElectrodes := by
  rw [witnessTwoElectrodes_def, ← witnessElectrodeRadius_two]
  exact isSeparatedElectrodes_witnessCapElectrodes_radius le_rfl
/-- Concrete two-piece half-circle partition of `∂Ω₁ = sphere 0 1` into `{x ∈ ∂Ω₁ | 0 ≤ x 0}` and
`{x ∈ ∂Ω₁ | x 0 < 0}`. -/
def witnessHalfCircle (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩
    if i = 0 then {x | 0 ≤ x 0} else {x | x 0 < 0}
theorem witnessHalfCircle_def (i : Fin 2) :
    witnessHalfCircle i = frontier (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩
      if i = 0 then {x | 0 ≤ x 0} else {x | x 0 < 0} := by rfl
/-- `witnessHalfCircle` is a measurable pairwise-disjoint partition of `∂Ω₁`. -/
theorem isFrontierPartition_witnessHalfCircle :
    IsFrontierPartition witnessInnerDomain witnessHalfCircle := by
  rw [isFrontierPartition_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [witnessHalfCircle_def]; refine isClosed_frontier.measurableSet.inter ?_
    split_ifs
    · exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
    · exact (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
  · refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact hij rfl
    · rw [witnessHalfCircle_def] at hxi hxj; simp at hxi hxj; linarith [hxi.2, hxj.2]
    · rw [witnessHalfCircle_def] at hxi hxj; simp at hxi hxj; linarith [hxi.2, hxj.2]
    · exact hij rfl
  · ext x; simp only [mem_iUnion, witnessHalfCircle_def, mem_inter_iff]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    rcases le_or_gt 0 (x 0) with h0 | h0
    · exact ⟨0, hx, by simpa using h0⟩
    · exact ⟨1, hx, by simpa using h0⟩
private def witnessSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1
@[simp] private lemma witnessSign_zero : witnessSign 0 = 1 := rfl
@[simp] private lemma witnessSign_one : witnessSign 1 = -1 := rfl
private lemma witnessSign_sq (i : Fin 2) : witnessSign i ^ 2 = 1 := by
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num
private lemma abs_witnessSign (i : Fin 2) : |witnessSign i| = 1 := by
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num
private lemma witnessElectrodeCenter_two_eq (i : Fin 2) :
    witnessElectrodeCenter 2 i = WithLp.toLp 2 ![2 * witnessSign i, 0] := by
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · simpa using witnessElectrodeCenter_two_zero
  · simpa using witnessElectrodeCenter_two_one
private def witnessInnerPt (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![witnessSign i, 0]
private lemma witnessInnerPt_mem_outer (i : Fin 2) :
    witnessInnerPt i ∈ (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_witnessOuterDomain, mem_ball_zero_iff]
  have hsq : ‖witnessInnerPt i‖ ^ 2 = 1 ^ 2 := by
    rw [witnessInnerPt, norm_sq_toLp_two, witnessSign_sq, zero_pow two_ne_zero, add_zero, one_pow]
  linarith [(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq]
private lemma witnessInnerPt_mem_frontier_inner (i : Fin 2) :
    witnessInnerPt i ∈ frontier (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_witnessInnerDomain, frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [witnessInnerPt, norm_sq_toLp_two, witnessSign_sq, zero_pow two_ne_zero, add_zero,
      one_pow])

private def witnessCompact (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (witnessElectrodeCenter 2 i) (1 / 2) ∪ closedBall (witnessInnerPt i) (1 / 4)
private def witnessHalfSpace (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (1 / 8 : ℝ) < witnessSign i * x 0}
private lemma witnessSign_mul_coord_ge (i : Fin 2) {c r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (WithLp.toLp 2 ![c * witnessSign i, 0]) r) :
    c - r ≤ witnessSign i * x 0 := by
  have hcoord : |x 0 - c * witnessSign i| ≤ r := by
    simpa using (abs_coord_zero_sub_le_dist x _).trans (mem_closedBall.mp hx)
  have hmul : |witnessSign i * (x 0 - c * witnessSign i)| ≤ r := by
    rwa [abs_mul, abs_witnessSign, one_mul]
  rw [show witnessSign i * (x 0 - c * witnessSign i) = witnessSign i * x 0 - c by
    calc witnessSign i * (x 0 - c * witnessSign i)
        = witnessSign i * x 0 - c * witnessSign i ^ 2 := by ring
      _ = witnessSign i * x 0 - c := by rw [witnessSign_sq, mul_one], abs_le] at hmul
  linarith
private lemma witnessCompact_subset_witnessHalfSpace (i : Fin 2) :
    witnessCompact i ⊆ witnessHalfSpace i := by
  rintro x (hx | hx)
  · rw [witnessElectrodeCenter_two_eq] at hx
    change (1 / 8 : ℝ) < witnessSign i * x 0; linarith [witnessSign_mul_coord_ge i hx]
  · have hx' : x ∈ closedBall (WithLp.toLp 2 ![1 * witnessSign i, 0]) (1 / 4) := by
      simpa [witnessInnerPt] using hx
    change (1 / 8 : ℝ) < witnessSign i * x 0; linarith [witnessSign_mul_coord_ge i hx']
private lemma disjoint_witnessHalfSpace_of_ne {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (witnessHalfSpace i) (witnessHalfSpace j) := by
  refine disjoint_left.mpr fun x hxi hxj ↦ ?_
  change (1 / 8 : ℝ) < witnessSign i * x 0 at hxi
  change (1 / 8 : ℝ) < witnessSign j * x 0 at hxj
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · exact hij rfl
  · simp only [witnessSign_zero, witnessSign_one] at hxi hxj; linarith
  · simp only [witnessSign_zero, witnessSign_one] at hxi hxj; linarith
  · exact hij rfl

private lemma witnessCutoff_exists (i : Fin 2) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ∃ M : ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧ witnessCompact i ⊆ interior (ψ ⁻¹' {1}) ∧
        HasCompactSupport ψ ∧ tsupport ψ ⊆ witnessHalfSpace i ∧ 0 ≤ M ∧
        (∀ x, |ψ x| ≤ M) ∧ ∀ x, ‖∇ ψ x‖ ≤ M :=
  ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).exists_contDiff_cutoff_with_bounds
    (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ 0)))
    (witnessCompact_subset_witnessHalfSpace i)
private def witnessCutoff (i : Fin 2) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (witnessCutoff_exists i).choose
private lemma witnessCutoff_contDiff (i : Fin 2) : ContDiff ℝ ∞ (witnessCutoff i) :=
  (witnessCutoff_exists i).choose_spec.choose_spec.1
private lemma witnessCutoff_eq_one_of_mem_compact (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ witnessCompact i) : witnessCutoff i x = 1 :=
  mem_preimage.mp (interior_subset ((witnessCutoff_exists i).choose_spec.choose_spec.2.2.1 hx))
private lemma witnessCutoff_tsupport_subset (i : Fin 2) :
    tsupport (witnessCutoff i) ⊆ witnessHalfSpace i :=
  (witnessCutoff_exists i).choose_spec.choose_spec.2.2.2.2.1
private lemma witnessCutoff_eq_zero_of_notMem_halfSpace (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ witnessHalfSpace i) : witnessCutoff i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hts ↦ hx (witnessCutoff_tsupport_subset i hts)
private lemma witnessCutoff_grad_eq_zero_of_notMem_tsupport (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ tsupport (witnessCutoff i)) :
    ∇ (witnessCutoff i) x = 0 := by
  have hev : witnessCutoff i =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    (fderiv ℝ (witnessCutoff i) x) = 0
  rw [hev.fderiv_eq]; simp

private def witnessCutoffBound (i : Fin 2) : ℝ := (witnessCutoff_exists i).choose_spec.choose
private lemma witnessCutoffBound_spec (i : Fin 2) :
    0 ≤ witnessCutoffBound i ∧ (∀ x, |witnessCutoff i x| ≤ witnessCutoffBound i) ∧
      ∀ x, ‖∇ (witnessCutoff i) x‖ ≤ witnessCutoffBound i :=
  (witnessCutoff_exists i).choose_spec.choose_spec.2.2.2.2.2
private def witnessConstOne : W1p volume witnessOuterDomain 2 :=
  constW1p isShuntDomain_witness.volume_outer_lt_top 1
private def witnessRawW1p (i : Fin 2) : W1p volume witnessOuterDomain 2 :=
  W1p.contDiffSMul (witnessCutoff i) (witnessCutoff_contDiff i) (witnessCutoffBound_spec i).1
    (fun x _ ↦ (witnessCutoffBound_spec i).2.1 x) (fun x _ ↦ (witnessCutoffBound_spec i).2.2 x)
    witnessConstOne
private lemma value_witnessRawW1p_ae (i : Fin 2) :
    W1p.value (witnessRawW1p i) =ᵐ[
      volume.restrict (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))] witnessCutoff i := by
  filter_upwards [W1p.value_contDiffSMul_ae (mu := volume) (Omega := witnessOuterDomain) (p := 2)
      (witnessCutoff_contDiff i) (witnessCutoffBound_spec i).1
      (fun x _ ↦ (witnessCutoffBound_spec i).2.1 x) (fun x _ ↦ (witnessCutoffBound_spec i).2.2 x)
      witnessConstOne, value_constW1p_ae isShuntDomain_witness.volume_outer_lt_top 1] with x hx1 hx2
  rw [witnessRawW1p, hx1, witnessConstOne, hx2, smul_eq_mul, mul_one]
private lemma gradient_witnessRawW1p_ae (i : Fin 2) :
    W1p.gradient (witnessRawW1p i) =ᵐ[
      volume.restrict (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ ∇ (witnessCutoff i) x := by
  have hgrad0 : (W1p.gradient witnessConstOne :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        volume.restrict (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    rw [witnessConstOne, gradient_constW1p]; exact Lp.coeFn_zero _ 2 _
  filter_upwards [W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := witnessOuterDomain)
      (p := 2) (witnessCutoff_contDiff i) (witnessCutoffBound_spec i).1
      (fun x _ ↦ (witnessCutoffBound_spec i).2.1 x) (fun x _ ↦ (witnessCutoffBound_spec i).2.2 x)
      witnessConstOne, hgrad0, value_constW1p_ae isShuntDomain_witness.volume_outer_lt_top 1]
    with x hx1 hx2 hx3
  rw [witnessRawW1p, hx1, hx2, witnessConstOne, hx3, Pi.zero_apply, smul_zero, zero_add, one_smul]
private lemma partialBoundaryTrace_witnessRawW1p_ae (j i : Fin 2) :
    (partialBoundaryTraceL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
      (witnessTwoElectrodes j) (witnessRawW1p i) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure
        (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))).restrict (witnessTwoElectrodes j)]
      fun _ ↦ if j = i then (1 : ℝ) else 0 := by
  have htr := frontierTraceEuclidL_ae_eq_of_continuousOn Nat.zero_lt_two
    isBoundedLipschitzDomain_witnessOuter (witnessCutoff_contDiff i).continuous.continuousOn
    (value_witnessRawW1p_ae i)
  have hmeas_j :=
    ((isElectrodeConfiguration_iff _ _).mp isElectrodeConfiguration_witnessTwoElectrodes).1 j
  filter_upwards [partialBoundaryTraceL_ae_eq Nat.zero_lt_two
      isBoundedLipschitzDomain_witnessOuter (witnessTwoElectrodes j) (witnessRawW1p i),
    ae_restrict_of_ae htr, ae_restrict_mem hmeas_j] with x hx1 hx2 hxj
  rw [hx1, hx2]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    exact witnessCutoff_eq_one_of_mem_compact j (Or.inl (ball_subset_closedBall hxj.1))
  · simp only [hji, ↓reduceIte]
    exact witnessCutoff_eq_zero_of_notMem_halfSpace i fun hmem ↦
      (disjoint_witnessHalfSpace_of_ne hji).le_bot
        ⟨witnessCompact_subset_witnessHalfSpace j (Or.inl (ball_subset_closedBall hxj.1)), hmem⟩
private lemma witnessRawW1p_mem_shuntSubmodule (i : Fin 2) :
    witnessRawW1p i ∈ shuntSubmodule Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
      witnessTwoElectrodes :=
  (mem_shuntSubmodule_iff Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
    isElectrodeConfiguration_witnessTwoElectrodes _).mpr fun j ↦
      ⟨if j = i then 1 else 0, partialBoundaryTrace_witnessRawW1p_ae j i⟩
/-- Explicit `D = 2` Sobolev Galerkin basis `Λ : Fin 2 → H¹_□(Ω)` built from smooth cutoffs
localized in `{x | 1 / 8 < x 0}` and `{x | x 0 < -1 / 8}`. -/
def witnessBasis (i : Fin 2) :
    shuntSubmodule Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes :=
  ⟨witnessRawW1p i, witnessRawW1p_mem_shuntSubmodule i⟩
private lemma coe_witnessBasis (i : Fin 2) :
    (witnessBasis i : W1p volume witnessOuterDomain 2) = witnessRawW1p i := rfl
/-- `witnessBasis` is dual to the two electrode voltage functionals:
`electrodeVoltageL j (witnessBasis i) = δ_{j, i}`. -/
theorem electrodeVoltageL_witnessBasis (j i : Fin 2) :
    electrodeVoltageL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes j
      (witnessBasis i) = if j = i then 1 else 0 := by
  have : IsFiniteMeasure
      (euclideanSurfaceMeasure (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain
      isBoundedLipschitzDomain_witnessOuter
  have hpos_m :=
    ((isElectrodeConfiguration_iff _ _).mp isElectrodeConfiguration_witnessTwoElectrodes).2.2 j
  have hpos : 0 < (euclideanSurfaceMeasure (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))
      (witnessTwoElectrodes j)).toReal :=
    ENNReal.toReal_pos hpos_m.ne' (measure_lt_top _ _).ne
  rw [electrodeVoltageL_apply, coe_witnessBasis, boundaryMeanL_apply,
    integral_congr_ae (partialBoundaryTrace_witnessRawW1p_ae j i), integral_const,
    Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
/-- The two Sobolev basis functions `witnessBasis 0` and `witnessBasis 1` are linearly independent
in `H¹_□(Ω)`. -/
theorem linearIndependent_witnessBasis : LinearIndependent ℝ witnessBasis :=
  Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul, electrodeVoltageL_witnessBasis, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
      congrArg (electrodeVoltageL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
        witnessTwoElectrodes k) hc
/-- Explicit `2 × 2` Galerkin conductivity stiffness matrix `B₀` of `witnessBasis` with
piecewise-constant conductivities `σ₁ = 1` on `Ω₁` and `σ₂ = 2` on `Ω \ Ω₁`. -/
def witnessB₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  conductivityOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes
    witnessInnerDomain 1 2 (witnessBasis i) (witnessBasis j)
theorem witnessB₀_def : witnessB₀ = Matrix.of fun i j ↦
    conductivityOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes
      witnessInnerDomain 1 2 (witnessBasis i) (witnessBasis j) := by rfl
@[simp, grind =] theorem witnessB₀_apply (i j : Fin 2) : witnessB₀ i j =
    conductivityOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes
      witnessInnerDomain 1 2 (witnessBasis i) (witnessBasis j) := by rfl
/-- Explicit `2 × 2` Galerkin Robin boundary stiffness matrices `B_k` of `witnessBasis` on the
half-circle interface partition `witnessHalfCircle`. -/
def witnessBRobin (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  boundaryRobinOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
    isBoundedLipschitzDomain_witnessInner isShuntDomain_witness.inner_le_outer
    witnessTwoElectrodes (witnessHalfCircle k) (witnessBasis i) (witnessBasis j)
theorem witnessBRobin_def (k : Fin 2) : witnessBRobin k = Matrix.of fun i j ↦
    boundaryRobinOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
      isBoundedLipschitzDomain_witnessInner isShuntDomain_witness.inner_le_outer
      witnessTwoElectrodes (witnessHalfCircle k) (witnessBasis i) (witnessBasis j) := by rfl
@[simp, grind =] theorem witnessBRobin_apply (k i j : Fin 2) : witnessBRobin k i j =
    boundaryRobinOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
      isBoundedLipschitzDomain_witnessInner isShuntDomain_witness.inner_le_outer
      witnessTwoElectrodes (witnessHalfCircle k) (witnessBasis i) (witnessBasis j) := by rfl
/-- Explicit `2 × 2` Galerkin electrode load matrix `P` of `witnessBasis` on
`witnessTwoElectrodes`. -/
def witnessP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦
  electrodeVoltageL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes k
    (witnessBasis i)
theorem witnessP_def : witnessP = Matrix.of fun i k ↦
    electrodeVoltageL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes k
      (witnessBasis i) := by rfl
@[simp, grind =] theorem witnessP_apply (i k : Fin 2) : witnessP i k =
    electrodeVoltageL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter witnessTwoElectrodes k
      (witnessBasis i) := by rfl
/-- The Galerkin electrode load matrix `witnessP` equals the `2 × 2` identity matrix. -/
theorem witnessP_eq_one : witnessP = 1 := by
  ext i k; rw [witnessP_apply, electrodeVoltageL_witnessBasis, Matrix.one_apply]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    simp
private lemma eqOn_of_continuous_of_ae_restrict_open {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[μ.restrict Ω] g) : EqOn f g Ω := fun x hx ↦ by
  by_contra hne
  have hV_pos : 0 < μ (Ω ∩ {y | f y ≠ g y}) :=
    (hΩ.inter (isOpen_ne_fun hf hg)).measure_pos μ ⟨x, hx, hne⟩
  have h0 := ae_iff.mp hae; rw [Measure.restrict_apply' hΩ.measurableSet, inter_comm] at h0
  exact hV_pos.ne' h0
/-- Off-diagonal entries of `witnessB₀` vanish, so `witnessB₀` is diagonal. -/
theorem witnessB₀_eq_diagonal : witnessB₀ = Matrix.diagonal fun i ↦ witnessB₀ i i := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij, witnessB₀_apply, conductivityOnShunt_apply,
      conductivityForm_apply, coe_witnessBasis, coe_witnessBasis]
    have hae : (fun x ↦ conductivityWeight witnessInnerDomain 1 2 x *
        ⟪W1p.gradient (witnessRawW1p i) x, W1p.gradient (witnessRawW1p j) x⟫_ℝ) =ᵐ[
        volume.restrict (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      filter_upwards [gradient_witnessRawW1p_ae i, gradient_witnessRawW1p_ae j] with x hgi hgj
      rw [hgi, hgj]; by_cases hts : x ∈ tsupport (witnessCutoff i)
      · have hnot : x ∉ tsupport (witnessCutoff j) := fun hts_j ↦
          (disjoint_witnessHalfSpace_of_ne hij).le_bot
            ⟨witnessCutoff_tsupport_subset i hts, witnessCutoff_tsupport_subset j hts_j⟩
        rw [witnessCutoff_grad_eq_zero_of_notMem_tsupport j hnot, inner_zero_right, mul_zero]; rfl
      · rw [witnessCutoff_grad_eq_zero_of_notMem_tsupport i hts, inner_zero_left, mul_zero]; rfl
    rw [integral_congr_ae hae, Pi.zero_def, integral_zero]
/-- Both diagonal entries of `witnessB₀` are strictly positive. -/
theorem witnessB₀_diag_pos (i : Fin 2) : 0 < witnessB₀ i i := by
  have hge := conductivityForm_self_ge witnessOuterDomain witnessInnerDomain 1 2
    (witnessBasis i : W1p volume witnessOuterDomain 2)
  rw [show min (1 : ℝ) 2 = 1 by norm_num, one_mul, ← conductivityOnShunt_apply, ← witnessB₀_apply]
    at hge
  refine lt_of_lt_of_le (sq_pos_of_ne_zero fun hnorm0 ↦ ?_) hge
  have hgrad0 : W1p.gradient (witnessRawW1p i) = 0 := by
    rw [← coe_witnessBasis]; exact norm_eq_zero.mp hnorm0
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    isShuntDomain_witness.isPreconnected_outer hgrad0
  have heq := eqOn_of_continuous_of_ae_restrict_open witnessOuterDomain.isOpen
    (witnessCutoff_contDiff i).continuous continuous_const
    ((value_witnessRawW1p_ae i).symm.trans hc)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (witnessOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_witnessOuterDomain]; exact mem_ball_self two_pos
  have h0_val : witnessCutoff i 0 = 0 :=
    witnessCutoff_eq_zero_of_notMem_halfSpace i (by simp [witnessHalfSpace])
  have h1_val : witnessCutoff i (witnessInnerPt i) = 1 :=
    witnessCutoff_eq_one_of_mem_compact i (Or.inr (mem_closedBall_self (by norm_num)))
  exact one_ne_zero (((heq (witnessInnerPt_mem_outer i)).symm.trans h1_val).symm.trans
    ((heq h0_mem).symm.trans h0_val))
private lemma robinTraceL_witnessRawW1p_ae (i : Fin 2) :
    robinTraceL Nat.zero_lt_two isBoundedLipschitzDomain_witnessInner
      isShuntDomain_witness.inner_le_outer (witnessRawW1p i) =ᵐ[
      euclideanSurfaceMeasure (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      witnessCutoff i := by
  have hsub := isShuntDomain_witness.inner_le_outer; rw [robinTraceL_apply]
  exact frontierTraceEuclidL_ae_eq_of_continuousOn Nat.zero_lt_two
    isBoundedLipschitzDomain_witnessInner (witnessCutoff_contDiff i).continuous.continuousOn
    ((W1p.value_restrictL_ae hsub (witnessRawW1p i)).trans
      (ae_restrict_of_ae_restrict_of_subset hsub (value_witnessRawW1p_ae i)))
private lemma witnessCutoff_eq_zero_on_other_halfCircle {k a : Fin 2} (hka : a ≠ k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ witnessHalfCircle k) : witnessCutoff a x = 0 := by
  refine witnessCutoff_eq_zero_of_notMem_halfSpace a fun hmem ↦ ?_
  rw [witnessHalfCircle_def] at hx; change (1 / 8 : ℝ) < witnessSign a * x 0 at hmem
  rcases fin2_eq_zero_or_one k with rfl | rfl <;> rcases fin2_eq_zero_or_one a with rfl | rfl
  · exact hka rfl
  · simp at hx hmem; linarith [hx.2]
  · simp at hx hmem; linarith [hx.2]
  · exact hka rfl
/-- Each Galerkin Robin matrix `witnessBRobin k` has a single nonzero entry on the `(k, k)`
diagonal position: `witnessBRobin k = Matrix.diagonal (Pi.single k r_k)`. -/
theorem witnessBRobin_eq_diagonal_single (k : Fin 2) :
    witnessBRobin k = Matrix.diagonal (Pi.single k (witnessBRobin k k k)) := by
  have hmeas_k := ((isFrontierPartition_iff _ _).mp isFrontierPartition_witnessHalfCircle).1 k
  ext a b; by_cases hboth : a = k ∧ b = k
  · rcases hboth with ⟨rfl, rfl⟩; simp
  · have hrhs : Matrix.diagonal (Pi.single k (witnessBRobin k k k)) a b = 0 := by
      by_cases hab : a = b
      · subst hab; rw [Matrix.diagonal_apply_eq]
        exact Pi.single_eq_of_ne (fun hak ↦ hboth ⟨hak, hak⟩) _
      · exact Matrix.diagonal_apply_ne _ hab
    rw [hrhs, witnessBRobin_apply, boundaryRobinOnShunt_apply, boundaryRobinForm_apply,
      coe_witnessBasis, coe_witnessBasis]
    have hae : (fun x ↦
        robinTraceL Nat.zero_lt_two isBoundedLipschitzDomain_witnessInner
          isShuntDomain_witness.inner_le_outer (witnessRawW1p a) x *
        robinTraceL Nat.zero_lt_two isBoundedLipschitzDomain_witnessInner
          isShuntDomain_witness.inner_le_outer (witnessRawW1p b) x) =ᵐ[
        (euclideanSurfaceMeasure (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2)))).restrict
          (witnessHalfCircle k)] 0 := by
      filter_upwards [ae_restrict_of_ae (robinTraceL_witnessRawW1p_ae a),
        ae_restrict_of_ae (robinTraceL_witnessRawW1p_ae b),
        ae_restrict_mem hmeas_k] with x hxa hxb hxk
      rw [hxa, hxb]; by_cases hak : a = k
      · rw [witnessCutoff_eq_zero_on_other_halfCircle (fun hbk ↦ hboth ⟨hak, hbk⟩) hxk, mul_zero]
        rfl
      · rw [witnessCutoff_eq_zero_on_other_halfCircle hak hxk, zero_mul]; rfl
    rw [integral_congr_ae hae, Pi.zero_def, integral_zero]
/-- The active `(k, k)` diagonal entry of each Galerkin Robin matrix `witnessBRobin k` is strictly
positive. -/
theorem witnessBRobin_diag_pos (k : Fin 2) : 0 < witnessBRobin k k k := by
  let σ₁ := euclideanSurfaceMeasure (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure σ₁ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain
      isBoundedLipschitzDomain_witnessInner
  have hmeas_k := ((isFrontierPartition_iff _ _).mp isFrontierPartition_witnessHalfCircle).1 k
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball (witnessInnerPt k) (1 / 4)
  let S : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ witnessHalfCircle k
  have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.inter hmeas_k
  have hB_sub_half : B ∩ frontier (witnessInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      witnessHalfCircle k := fun x ⟨hxB, hxfr⟩ ↦ by
    have hge := witnessSign_mul_coord_ge k (c := 1) (r := 1 / 4)
      (by simpa [witnessInnerPt] using ball_subset_closedBall hxB)
    rw [witnessHalfCircle_def]; refine ⟨hxfr, ?_⟩
    rcases fin2_eq_zero_or_one k with rfl | rfl <;> (simp at hge ⊢; linarith)
  have hσS_eq : σ₁ S = σ₁ B := by
    rw [euclideanSurfaceMeasure_apply _ hS_meas,
      euclideanSurfaceMeasure_apply _ isOpen_ball.measurableSet]
    exact congrArg _ (Subset.antisymm (fun _ hx ↦ ⟨hx.1.1, hx.2⟩) fun _ hx ↦
      ⟨⟨hx.1, hB_sub_half hx⟩, hx.2⟩)
  have hreal_pos : 0 < (σ₁ S).toReal := by
    rw [hσS_eq]
    exact ENNReal.toReal_pos
      (PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier
        isBoundedLipschitzDomain_witnessInner (witnessInnerPt_mem_frontier_inner k)
        (by norm_num)).ne' (measure_lt_top σ₁ B).ne
  let tr := robinTraceL Nat.zero_lt_two isBoundedLipschitzDomain_witnessInner
    isShuntDomain_witness.inner_le_outer (witnessRawW1p k)
  have hint_psi : Integrable (fun x ↦ witnessCutoff k x * witnessCutoff k x) σ₁ :=
    ((L2.integrable_inner (𝕜 := ℝ) tr tr).congr (Eventually.of_forall fun _ ↦ by
      simp only; rw [RCLike.inner_apply, conj_trivial])).congr
      (by filter_upwards [robinTraceL_witnessRawW1p_ae k] with x hx; rw [hx])
  have hmono := setIntegral_mono_set hint_psi.integrableOn
    (Eventually.of_forall fun _ ↦ mul_self_nonneg _)
    (Eventually.of_forall fun _ (hx : _ ∈ S) ↦ hx.2)
  have hS_eval : ∫ x in S, witnessCutoff k x * witnessCutoff k x ∂σ₁ = (σ₁ S).toReal := by
    have hae_one : (fun x ↦ witnessCutoff k x * witnessCutoff k x) =ᵐ[σ₁.restrict S]
        fun _ ↦ (1 : ℝ) :=
      (ae_restrict_mem hS_meas).mono fun x hx ↦ by
        dsimp only; rw [witnessCutoff_eq_one_of_mem_compact k
          (Or.inr (ball_subset_closedBall hx.1)), mul_one]
    rw [integral_congr_ae hae_one, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
  rw [witnessBRobin_apply, boundaryRobinOnShunt_apply, boundaryRobinForm_apply, coe_witnessBasis,
    integral_congr_ae ((ae_restrict_of_ae (robinTraceL_witnessRawW1p_ae k)).mono fun x hx ↦
      congrArg (fun t ↦ t * t) hx)]
  exact hreal_pos.trans_le (hS_eval ▸ hmono)
/-! #### Abstract `2 × 2` Diagonal Matrix Algebra (Decoupled from Sobolev Internals) -/

private lemma posSemidef_diagonal_of_nonneg {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (Matrix.diagonal w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal w), fun x ↦ ?_⟩
  rw [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  exact add_nonneg (by nlinarith [hw 0, sq_nonneg (x 0)]) (by nlinarith [hw 1, sq_nonneg (x 1)])
private lemma posDef_diagonal_of_pos {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal w), fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext (Fin.forall_fin_two.mpr hall))
  rcases hne with h0 | h1
  · linarith [show 0 < x 0 * (w 0 * x 0) by nlinarith [hw 0, sq_pos_of_ne_zero h0],
      show 0 ≤ x 1 * (w 1 * x 1) by nlinarith [hw 1, sq_nonneg (x 1)]]
  · linarith [show 0 < x 1 * (w 1 * x 1) by nlinarith [hw 1, sq_pos_of_ne_zero h1],
      show 0 ≤ x 0 * (w 0 * x 0) by nlinarith [hw 0, sq_nonneg (x 0)]]
private lemma inv_diagonal_of_pos {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal,
    show (fun i : Fin 2 ↦ (w i)⁻¹ * w i) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ inv_mul_cancel₀ (hw i).ne', Matrix.diagonal_one]
private lemma diag_discretizedSystemMatrix_eq {B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {b r : Fin 2 → ℝ} (hB₀ : B₀ = Matrix.diagonal b)
    (hB : ∀ i, B i = Matrix.diagonal (Pi.single i (r i))) (γ : Fin 2 → ℝ) :
    discretizedSystemMatrix B₀ B γ = Matrix.diagonal fun i ↦ b i + γ i * r i := by
  rw [discretizedSystemMatrix_def, hB₀]; ext j k
  rw [Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.smul_apply,
    hB 0, hB 1]
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    simp
private lemma diag_discretizedForwardDeriv_eq {B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} {b r : Fin 2 → ℝ}
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i) (hB₀ : B₀ = Matrix.diagonal b)
    (hB : ∀ i, B i = Matrix.diagonal (Pi.single i (r i))) (hP : P = 1)
    {γ : Fin 2 → ℝ} (hγ : γ ∈ posOrthant 2) (δ : Fin 2 → ℝ) :
    discretizedForwardDeriv B₀ B P γ δ =
      Matrix.diagonal fun i ↦ -(δ i * r i) / (b i + γ i * r i) ^ 2 := by
  let w : Fin 2 → ℝ := fun i ↦ b i + γ i * r i
  have hw : ∀ i, 0 < w i := fun i ↦ add_pos (hb i) (mul_pos (mem_posOrthant.mp hγ i) (hr i))
  have hinv : (discretizedSystemMatrix B₀ B γ)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ := by
    rw [diag_discretizedSystemMatrix_eq hB₀ hB γ]; exact inv_diagonal_of_pos hw
  rw [discretizedForwardDeriv_apply, hP, Matrix.transpose_one,
    show (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ = Matrix.diagonal fun i ↦ (w i)⁻¹ by
      rw [hinv, Matrix.diagonal_transpose], hinv]; ext j k
  rw [Matrix.neg_apply, Matrix.sum_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.smul_apply,
    hB 0, hB 1]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal, smul_eq_mul]
  have h10 : Pi.single (M := fun _ : Fin 2 ↦ ℝ) 1 (r 1) 0 = 0 := Pi.single_eq_of_ne (by decide) _
  have h01 : Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 (r 0) 1 = 0 := Pi.single_eq_of_ne (by decide) _
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp only [Matrix.diagonal_apply_eq, Pi.single_eq_same, h10]; dsimp [w]
    field_simp [(hw 0).ne']; ring
  · simp
  · simp
  · simp only [Matrix.diagonal_apply_eq, Pi.single_eq_same, h01]; dsimp [w]
    field_simp [(hw 1).ne']; ring
private lemma not_le_zero_of_diag_pos {M : Matrix (Fin 2) (Fin 2) ℝ} {j : Fin 2}
    (hpos : 0 < M j j) : ¬ (M ≤ 0) := fun hle ↦ by
  rw [Matrix.le_iff, zero_sub, Matrix.posSemidef_iff_dotProduct_mulVec] at hle
  have hval := hle.2 (Pi.single j (1 : ℝ))
  rw [show star (Pi.single j (1 : ℝ)) ⬝ᵥ ((-M) *ᵥ Pi.single j 1) = -M j j by
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]] at hval; linarith
private lemma l2_opNorm_smul_one_le {c : ℝ} (hc : 0 ≤ c) :
    ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg hc, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le

/-! #### Witness System Matrix, Derivative, Grid Criterion, and Joint SDP Satisfiability -/
/-- Every Galerkin Robin matrix `witnessBRobin i` is positive semidefinite. -/
theorem witnessBRobin_posSemidef (i : Fin 2) : (witnessBRobin i).PosSemidef := by
  rw [witnessBRobin_eq_diagonal_single i]; refine posSemidef_diagonal_of_nonneg fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa using (witnessBRobin_diag_pos j).le
  · simp [Pi.single_eq_of_ne hji]
/-- Explicit diagonal form of `discretizedSystemMatrix witnessB₀ witnessBRobin γ`. -/
theorem discretizedSystemMatrix_witness_eq_diagonal (γ : Fin 2 → ℝ) :
    discretizedSystemMatrix witnessB₀ witnessBRobin γ =
      Matrix.diagonal fun i ↦ witnessB₀ i i + γ i * witnessBRobin i i i :=
  diag_discretizedSystemMatrix_eq witnessB₀_eq_diagonal witnessBRobin_eq_diagonal_single γ
/-- Positive definiteness of `discretizedSystemMatrix witnessB₀ witnessBRobin γ` for every
`γ ∈ posOrthant 2`. -/
theorem discretizedSystemMatrix_witness_posDef {γ : Fin 2 → ℝ} (hγ : γ ∈ posOrthant 2) :
    (discretizedSystemMatrix witnessB₀ witnessBRobin γ).PosDef := by
  rw [discretizedSystemMatrix_witness_eq_diagonal]
  exact posDef_diagonal_of_pos fun i ↦
    add_pos (witnessB₀_diag_pos i) (mul_pos (mem_posOrthant.mp hγ i) (witnessBRobin_diag_pos i))
/-- Exact `HasFDerivAt` evaluation for `discretizedForwardMap witnessB₀ witnessBRobin witnessP` at
every `γ ∈ posOrthant 2`. -/
theorem discretizedForwardMap_witness_hasFDerivAt {γ : Fin 2 → ℝ} (hγ : γ ∈ posOrthant 2) :
    HasFDerivAt (discretizedForwardMap witnessB₀ witnessBRobin witnessP)
      (discretizedForwardDeriv witnessB₀ witnessBRobin witnessP γ) γ :=
  discretizedForwardMap_hasFDerivAt witnessB₀ witnessBRobin witnessP
    (discretizedSystemMatrix_witness_posDef hγ)
/-- Explicit diagonal evaluation of the Fréchet derivative of
`discretizedForwardMap witnessB₀ witnessBRobin witnessP` on `posOrthant 2`. -/
theorem discretizedForwardMap_witness_fderiv {γ : Fin 2 → ℝ} (hγ : γ ∈ posOrthant 2)
    (δ : Fin 2 → ℝ) :
    fderiv ℝ (discretizedForwardMap witnessB₀ witnessBRobin witnessP) γ δ =
      Matrix.diagonal fun i ↦
        -(δ i * witnessBRobin i i i) / (witnessB₀ i i + γ i * witnessBRobin i i i) ^ 2 := by
  rw [(discretizedForwardMap_witness_hasFDerivAt hγ).fderiv]
  exact diag_discretizedForwardDeriv_eq witnessB₀_diag_pos witnessBRobin_diag_pos
    witnessB₀_eq_diagonal witnessBRobin_eq_diagonal_single witnessP_eq_one hγ δ
/-- Universal finite-grid directional non-negativity violation for
`(witnessB₀, witnessBRobin, witnessP)`: for every `0 < a`, `0 < C`, `b : ℝ`, coordinate `j : Fin 2`,
and step `k : ℕ`, `¬ (F'(evalPoint 2 a C j k) (testDir 2 a b C j) ≤ 0)`. -/
theorem witness_grid_criterion {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (b : ℝ) (j : Fin 2) (k : ℕ) :
    ¬ (fderiv ℝ (discretizedForwardMap witnessB₀ witnessBRobin witnessP)
        (evalPoint 2 a C j k) (testDir 2 a b C j) ≤ 0) := by
  have hz : evalPoint 2 a C j k ∈ posOrthant 2 := evalPoint_mem_posOrthant ha hC j k
  refine not_le_zero_of_diag_pos (j := j) ?_
  rw [discretizedForwardMap_witness_fderiv hz, Matrix.diagonal_apply_eq, testDir_self]
  have hr : 0 < witnessBRobin j j j := witnessBRobin_diag_pos j
  have hden : 0 < witnessB₀ j j + evalPoint 2 a C j k j * witnessBRobin j j j :=
    add_pos (witnessB₀_diag_pos j) (mul_pos (mem_posOrthant.mp hz j) hr)
  rw [show -(-(1 / 2 : ℝ) * witnessBRobin j j j) = (1 / 2 : ℝ) * witnessBRobin j j j by ring]
  positivity

/-- **Joint satisfiability of `discretized_uniqshunt` and `discretized_mainsemidefishunt`** on the
Sobolev Galerkin witness `(witnessB₀, witnessBRobin, witnessP)` over `box 2 1 3`, evaluated at the
concrete true parameter `γhat = (2, 2) ∈ [1, 3]^2`, noise level `δ = 1 / 10`, and genuinely
perturbed symmetric measurement matrix `Yδ = F(γhat) + (1 / 20) • I ≠ F(γhat)`. -/
theorem witness_discretized_joint_satisfiability :
    let F := discretizedForwardMap witnessB₀ witnessBRobin witnessP
    let γhat : Fin 2 → ℝ := fun _ ↦ 2
    let δ : ℝ := 1 / 10
    let Yδ : Matrix (Fin 2) (Fin 2) ℝ := F γhat + (1 / 20 : ℝ) • 1
    let lam₁ := uniqStabilityConst Nat.zero_lt_two Nat.zero_lt_two
      (discretizedForwardMap_isSymmOn witnessB₀ witnessBRobin witnessP
        fun _ hγ ↦ discretizedSystemMatrix_witness_posDef hγ) 1 3 one_pos
    let lam₂ := convexStabilityConst le_rfl Nat.zero_lt_two
      (discretizedForwardMap_isSymmOn witnessB₀ witnessBRobin witnessP
        fun _ hγ ↦ discretizedSystemMatrix_witness_posDef hγ) 1 3 one_pos
    let Snoiseless := {γ ∈ box 2 1 3 | -(blockDataMatrix witnessB₀ witnessP (F γhat)) ≤
      ∑ j : Fin 2, γ j • blockRobinMatrix (m := 2) (witnessBRobin j)}
    let Snoisy := {γ ∈ box 2 1 3 | -(blockDataMatrix witnessB₀ witnessP (Yδ + δ • 1)) ≤
      ∑ j : Fin 2, γ j • blockRobinMatrix (m := 2) (witnessBRobin j)}
    LinearIndependent ℝ witnessBasis ∧ witnessP = 1 ∧ γhat ∈ box 2 1 3 ∧ 0 < δ ∧
      Yδ ≠ F γhat ∧ Yδ.IsSymm ∧ ‖F γhat - Yδ‖ ≤ δ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧
      (∀ x ∈ box 2 1 3, Function.Injective (fderiv ℝ F x) ∧
        ∀ d : Fin 2 → ℝ, lam₁ * ‖d‖ ≤ ‖fderiv ℝ F x d‖) ∧
      Set.InjOn F (box 2 1 3) ∧
      (∀ x₁ ∈ box 2 1 3, ∀ x₂ ∈ box 2 1 3, lam₁ * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖) ∧
      IsMinOn (fun γ : Fin 2 → ℝ ↦ ∑ i, γ i) Snoiseless γhat ∧
      (∀ γ ∈ Snoiseless, IsMinOn (fun γ' : Fin 2 → ℝ ↦ ∑ i, γ' i) Snoiseless γ → γ = γhat) ∧
      (∃ γδ ∈ Snoisy, IsMinOn (fun γ : Fin 2 → ℝ ↦ ∑ i, γ i) Snoisy γδ) ∧
      (∀ γδ ∈ Snoisy, IsMinOn (fun γ : Fin 2 → ℝ ↦ ∑ i, γ i) Snoisy γδ →
        ‖γhat - γδ‖ ≤ 2 * δ / lam₂) := by
  intro F γhat δ Yδ lam₁ lam₂ Snoiseless Snoisy
  have hγhat : γhat ∈ box 2 1 3 := mem_box.mpr fun _ ↦ ⟨by norm_num [γhat], by norm_num [γhat]⟩
  have hYδ_symm : Yδ.IsSymm :=
    (discretizedForwardMap_isSymmOn witnessB₀ witnessBRobin witnessP
      (fun _ hγ ↦ discretizedSystemMatrix_witness_posDef hγ) γhat
      (box_subset_posOrthant one_pos hγhat)).add (Matrix.isSymm_one.smul (1 / 20 : ℝ))
  have hYδ_ne : Yδ ≠ F γhat := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Yδ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00; linarith
  have hnoise : ‖F γhat - Yδ‖ ≤ δ := by
    rw [show F γhat - Yδ = -((1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) by dsimp [Yδ]; abel,
      norm_neg]
    exact (l2_opNorm_smul_one_le (by norm_num)).trans (by norm_num [δ])
  obtain ⟨hlam₁, hfd₁, hinj₁, hlip₁⟩ := discretized_uniqshunt le_rfl le_rfl one_pos witnessB₀
    witnessBRobin witnessP witnessBRobin_posSemidef
    (fun _ hγ ↦ discretizedSystemMatrix_witness_posDef hγ)
    fun j k _ ↦ witness_grid_criterion one_pos one_pos 3 j k
  obtain ⟨⟨hlam₂, _, _, _⟩, h_a, h_b⟩ := discretized_mainsemidefishunt le_rfl le_rfl one_pos
    witnessB₀ witnessBRobin witnessP witnessBRobin_posSemidef
    (fun _ hγ ↦ discretizedSystemMatrix_witness_posDef hγ)
    fun j k _ ↦ witness_grid_criterion one_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ) - 1) 3 j k
  obtain ⟨hmin_a, huniq_a⟩ := h_a γhat hγhat
  obtain ⟨hex_b, herr_b⟩ := h_b γhat hγhat hYδ_symm hnoise
  refine ⟨linearIndependent_witnessBasis, witnessP_eq_one, hγhat, by norm_num [δ], hYδ_ne,
    hYδ_symm, hnoise, hlam₁, hlam₂, hfd₁, hinj₁, hlip₁, hmin_a, huniq_a, hex_b,
    fun γδ hmem hmin ↦ ?_⟩
  have hbnd := herr_b γδ hmem hmin
  rwa [show 2 * δ * (((2 : ℕ) : ℝ) - 1) / lam₂ = 2 * δ / lam₂ by norm_num] at hbnd

private lemma boundaryRobinForm_proof_irrel {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
    (h₁ h₂ : IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))
    (hs₁ hs₂ : Ω₁ ≤ Ω) (S : Set (EuclideanSpace ℝ (Fin d))) (u v : W1p volume Ω 2) :
    boundaryRobinForm hd h₁ hs₁ S u v = boundaryRobinForm hd h₂ hs₂ S u v := by
  cases Subsingleton.elim h₁ h₂
  cases Subsingleton.elim hs₁ hs₂
  rfl

private lemma boundaryMeanL_proof_irrel {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h₁ h₂ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    boundaryMeanL hd h₁ S u = boundaryMeanL hd h₂ S u := by
  cases Subsingleton.elim h₁ h₂
  rfl

/-- **Joint satisfiability of `galerkin_uniqshunt` and `galerkin_mainsemidefishunt`** directly on
the explicit `D = 2` Sobolev basis `witnessBasis` over `box 2 1 3`, evaluated at `γhat = (2, 2)`,
`δ = 1 / 10`, and `Yδ = F γhat + (1 / 20) • 1 ≠ F γhat`. -/
theorem witness_galerkin_joint_satisfiability :
    let F := galerkinForwardMap Nat.zero_lt_two isShuntDomain_witness witnessHalfCircle 1 2
      witnessBasis
    let B₀ := galerkinStiffnessMatrix Nat.zero_lt_two isShuntDomain_witness 1 2 witnessBasis
    let B := galerkinRobinMatrix Nat.zero_lt_two isShuntDomain_witness witnessHalfCircle
      witnessBasis
    let P := galerkinLoadMatrix Nat.zero_lt_two isShuntDomain_witness witnessBasis
    let γhat : Fin 2 → ℝ := fun _ ↦ 2
    let δ : ℝ := 1 / 10
    let Yδ : Matrix (Fin 2) (Fin 2) ℝ := F γhat + (1 / 20 : ℝ) • 1
    let lam₁ := uniqStabilityConst Nat.zero_lt_two Nat.zero_lt_two
      (galerkinForwardMap_isSymmOn Nat.zero_lt_two isShuntDomain_witness witnessHalfCircle 1 2
        witnessBasis) 1 3 one_pos
    let lam₂ := convexStabilityConst le_rfl Nat.zero_lt_two
      (galerkinForwardMap_isSymmOn Nat.zero_lt_two isShuntDomain_witness witnessHalfCircle 1 2
        witnessBasis) 1 3 one_pos
    let Snoiseless := {γ ∈ box 2 1 3 | -(blockDataMatrix B₀ P (F γhat)) ≤
      ∑ j : Fin 2, γ j • blockRobinMatrix (m := 2) (B j)}
    let Snoisy := {γ ∈ box 2 1 3 | -(blockDataMatrix B₀ P (Yδ + δ • 1)) ≤
      ∑ j : Fin 2, γ j • blockRobinMatrix (m := 2) (B j)}
    LinearIndependent ℝ witnessBasis ∧ P = 1 ∧ γhat ∈ box 2 1 3 ∧ 0 < δ ∧
      Yδ ≠ F γhat ∧ Yδ.IsSymm ∧ ‖F γhat - Yδ‖ ≤ δ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧
      (∀ γ ∈ box 2 1 3, Function.Injective (fderiv ℝ F γ) ∧
        ∀ d : Fin 2 → ℝ, lam₁ * ‖d‖ ≤ ‖fderiv ℝ F γ d‖) ∧
      Set.InjOn F (box 2 1 3) ∧
      (∀ γ₁ ∈ box 2 1 3, ∀ γ₂ ∈ box 2 1 3, lam₁ * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖) ∧
      IsMinOn (fun γ : Fin 2 → ℝ ↦ ∑ i, γ i) Snoiseless γhat ∧
      (∀ γ ∈ Snoiseless, IsMinOn (fun γ' : Fin 2 → ℝ ↦ ∑ i, γ' i) Snoiseless γ → γ = γhat) ∧
      (∃ γδ ∈ Snoisy, IsMinOn (fun γ : Fin 2 → ℝ ↦ ∑ i, γ i) Snoisy γδ) ∧
      (∀ γδ ∈ Snoisy, IsMinOn (fun γ : Fin 2 → ℝ ↦ ∑ i, γ i) Snoisy γδ →
        ‖γhat - γδ‖ ≤ 2 * δ / lam₂) := by
  intro F B₀ B P γhat δ Yδ lam₁ lam₂ Snoiseless Snoisy
  have hB₀ : B₀ = witnessB₀ := by
    ext i j
    calc B₀ i j
        = conductivityOnShunt Nat.zero_lt_two isShuntDomain_witness.isBoundedLipschitzDomain_outer
            witnessTwoElectrodes witnessInnerDomain 1 2 (witnessBasis i) (witnessBasis j) :=
          galerkinStiffnessMatrix_apply Nat.zero_lt_two isShuntDomain_witness 1 2 witnessBasis i j
      _ = conductivityForm witnessOuterDomain witnessInnerDomain 1 2
            (witnessBasis i : W1p volume witnessOuterDomain 2)
            (witnessBasis j : W1p volume witnessOuterDomain 2) :=
          conductivityOnShunt_apply Nat.zero_lt_two
            isShuntDomain_witness.isBoundedLipschitzDomain_outer witnessTwoElectrodes
            witnessInnerDomain 1 2 (witnessBasis i) (witnessBasis j)
      _ = conductivityOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
            witnessTwoElectrodes witnessInnerDomain 1 2 (witnessBasis i) (witnessBasis j) :=
          (conductivityOnShunt_apply Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
            witnessTwoElectrodes witnessInnerDomain 1 2 (witnessBasis i) (witnessBasis j)).symm
      _ = witnessB₀ i j := (witnessB₀_apply i j).symm
  have hB : B = witnessBRobin := by
    funext k; ext i j
    calc B k i j
        = boundaryRobinOnShunt Nat.zero_lt_two isShuntDomain_witness.isBoundedLipschitzDomain_outer
            isShuntDomain_witness.isBoundedLipschitzDomain_inner
            isShuntDomain_witness.inner_le_outer witnessTwoElectrodes (witnessHalfCircle k)
            (witnessBasis i) (witnessBasis j) :=
          galerkinRobinMatrix_apply Nat.zero_lt_two isShuntDomain_witness witnessHalfCircle
            witnessBasis k i j
      _ = boundaryRobinForm Nat.zero_lt_two isShuntDomain_witness.isBoundedLipschitzDomain_inner
            isShuntDomain_witness.inner_le_outer (witnessHalfCircle k)
            (witnessBasis i : W1p volume witnessOuterDomain 2)
            (witnessBasis j : W1p volume witnessOuterDomain 2) :=
          boundaryRobinOnShunt_apply Nat.zero_lt_two
            isShuntDomain_witness.isBoundedLipschitzDomain_outer
            isShuntDomain_witness.isBoundedLipschitzDomain_inner
            isShuntDomain_witness.inner_le_outer witnessTwoElectrodes (witnessHalfCircle k)
            (witnessBasis i) (witnessBasis j)
      _ = boundaryRobinForm Nat.zero_lt_two isBoundedLipschitzDomain_witnessInner
            isShuntDomain_witness.inner_le_outer (witnessHalfCircle k)
            (witnessBasis i : W1p volume witnessOuterDomain 2)
            (witnessBasis j : W1p volume witnessOuterDomain 2) :=
          boundaryRobinForm_proof_irrel Nat.zero_lt_two
            isShuntDomain_witness.isBoundedLipschitzDomain_inner
            isBoundedLipschitzDomain_witnessInner isShuntDomain_witness.inner_le_outer
            isShuntDomain_witness.inner_le_outer (witnessHalfCircle k)
            (witnessBasis i : W1p volume witnessOuterDomain 2)
            (witnessBasis j : W1p volume witnessOuterDomain 2)
      _ = boundaryRobinOnShunt Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
            isBoundedLipschitzDomain_witnessInner isShuntDomain_witness.inner_le_outer
            witnessTwoElectrodes (witnessHalfCircle k) (witnessBasis i) (witnessBasis j) :=
          (boundaryRobinOnShunt_apply Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
            isBoundedLipschitzDomain_witnessInner isShuntDomain_witness.inner_le_outer
            witnessTwoElectrodes (witnessHalfCircle k) (witnessBasis i) (witnessBasis j)).symm
      _ = witnessBRobin k i j := (witnessBRobin_apply k i j).symm
  have hP : P = witnessP := by
    ext i k
    calc P i k
        = electrodeVoltageL Nat.zero_lt_two isShuntDomain_witness.isBoundedLipschitzDomain_outer
            witnessTwoElectrodes k (witnessBasis i) :=
          galerkinLoadMatrix_apply Nat.zero_lt_two isShuntDomain_witness witnessBasis i k
      _ = boundaryMeanL Nat.zero_lt_two isShuntDomain_witness.isBoundedLipschitzDomain_outer
            (witnessTwoElectrodes k) (witnessBasis i : W1p volume witnessOuterDomain 2) :=
          electrodeVoltageL_apply Nat.zero_lt_two
            isShuntDomain_witness.isBoundedLipschitzDomain_outer witnessTwoElectrodes k
            (witnessBasis i)
      _ = boundaryMeanL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
            (witnessTwoElectrodes k) (witnessBasis i : W1p volume witnessOuterDomain 2) :=
          boundaryMeanL_proof_irrel Nat.zero_lt_two
            isShuntDomain_witness.isBoundedLipschitzDomain_outer
            isBoundedLipschitzDomain_witnessOuter (witnessTwoElectrodes k)
            (witnessBasis i : W1p volume witnessOuterDomain 2)
      _ = electrodeVoltageL Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
            witnessTwoElectrodes k (witnessBasis i) :=
          (electrodeVoltageL_apply Nat.zero_lt_two isBoundedLipschitzDomain_witnessOuter
            witnessTwoElectrodes k (witnessBasis i)).symm
      _ = witnessP i k := (witnessP_apply i k).symm
  have hF : F = discretizedForwardMap witnessB₀ witnessBRobin witnessP := by
    funext γ
    calc F γ
        = discretizedForwardMap (galerkinStiffnessMatrix Nat.zero_lt_two isShuntDomain_witness 1 2
            witnessBasis) (galerkinRobinMatrix Nat.zero_lt_two isShuntDomain_witness
            witnessHalfCircle witnessBasis) (galerkinLoadMatrix Nat.zero_lt_two
            isShuntDomain_witness witnessBasis) γ :=
          galerkinForwardMap_apply Nat.zero_lt_two isShuntDomain_witness witnessHalfCircle 1 2
            witnessBasis γ
      _ = discretizedForwardMap witnessB₀ witnessBRobin witnessP γ := by
          change discretizedForwardMap B₀ B P γ = _
          rw [hB₀, hB, hP]
  have hγhat : γhat ∈ box 2 1 3 := mem_box.mpr fun _ ↦ ⟨by norm_num [γhat], by norm_num [γhat]⟩
  have hYδ_symm : Yδ.IsSymm :=
    (galerkinForwardMap_isSymm Nat.zero_lt_two isShuntDomain_witness witnessHalfCircle 1 2
      witnessBasis γhat).add (Matrix.isSymm_one.smul (1 / 20 : ℝ))
  have hYδ_ne : Yδ ≠ F γhat := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Yδ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00; linarith
  have hnoise : ‖F γhat - Yδ‖ ≤ δ := by
    rw [show F γhat - Yδ = -((1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) by dsimp [Yδ]; abel,
      norm_neg]
    exact (l2_opNorm_smul_one_le (by norm_num)).trans (by norm_num [δ])
  obtain ⟨hlam₁, hfd₁, hinj₁, hlip₁⟩ := galerkin_uniqshunt le_rfl le_rfl Nat.zero_lt_two
    isShuntDomain_witness isFrontierPartition_witnessHalfCircle one_pos two_pos
    linearIndependent_witnessBasis (b := 3) one_pos fun j k _ ↦ by
      change ¬ (fderiv ℝ F (evalPoint 2 1 1 j k) (testDir 2 1 3 1 j) ≤ 0)
      rw [hF]; exact witness_grid_criterion one_pos one_pos 3 j k
  obtain ⟨⟨hlam₂, _, _, _⟩, h_a, h_b⟩ := galerkin_mainsemidefishunt le_rfl le_rfl Nat.zero_lt_two
    isShuntDomain_witness isFrontierPartition_witnessHalfCircle one_pos two_pos
    linearIndependent_witnessBasis (b := 3) one_pos fun j k _ ↦ by
      change ¬ (fderiv ℝ F (evalPoint 2 1 ((2 : ℝ) - 1) j k)
        (testDir 2 1 3 ((2 : ℝ) - 1) j) ≤ 0)
      rw [hF]
      exact witness_grid_criterion one_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ) - 1) 3 j k
  obtain ⟨hmin_a, huniq_a⟩ := h_a γhat hγhat
  obtain ⟨hex_b, herr_b⟩ := h_b γhat hγhat hYδ_symm hnoise
  refine ⟨linearIndependent_witnessBasis, hP ▸ witnessP_eq_one, hγhat, by norm_num [δ], hYδ_ne,
    hYδ_symm, hnoise, hlam₁, hlam₂, fun γ hγ ↦ ⟨(hfd₁ γ hγ).1, (hfd₁ γ hγ).2.1⟩, hinj₁, hlip₁,
    hmin_a, huniq_a, hex_b, fun γδ hmem hmin ↦ ?_⟩
  have hbnd := herr_b γδ hmem hmin
  rwa [show 2 * δ * (((2 : ℕ) : ℝ) - 1) / lam₂ = 2 * δ / lam₂ by norm_num] at hbnd

end GalerkinWitness

end Papers.arxiv_2411_00482
