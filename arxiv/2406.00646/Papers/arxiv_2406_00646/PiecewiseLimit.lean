module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Papers.arxiv_2406_00646.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Piecewise-Smooth Limit of the Adjusted Welander Model

This module formalizes the piecewise-smooth (`ε = 0`) Filippov limit of the non-dimensional
adjusted Welander model studied by Bailie, Dijkstra, and Krauskopf (arXiv:2406.00646):

1. **Filippov phase-plane partition and vector fields**: the deep-decoupling zone
   `piecewiseR1`, the deep-coupling zone `piecewiseR2`, the switching line `switchingLine`,
   their topological and closure properties, `linearWelanderField`, `piecewiseWelanderField`,
   and the singular limit `ε → 0⁺` of `welanderField` on `piecewiseR1` and `piecewiseR2`.
2. **Closed-form linear flow and non-existence of single-zone periodic orbits**: explicit
   exponential solutions `linearFlow` of `linearWelanderField`, forward uniqueness on `[a, ∞)` and
   `(a, b)`, constancy of single-zone periodic solutions, impossibility of non-constant
   periodic Filippov solutions confined to `closure (piecewiseR1 η)` or `closure (piecewiseR2 η)`,
   and mandatory double crossing of `switchingLine η` (`exists_two_switchingLine_crossings`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Filippov Phase-Plane Partition and Vector Fields -/

section FilippovZones

/-- Deep-decoupling zone `R₁ = {(x, y) ∈ ℝ² | y < x + η}` (`ρ < η`) in the piecewise-smooth
limit. -/
def piecewiseR1 (η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 1 < z 0 + η}

/-- Defining equation for `piecewiseR1`. -/
theorem piecewiseR1_def (η : ℝ) :
    piecewiseR1 η = {z : EuclideanSpace ℝ (Fin 2) | z 1 < z 0 + η} := rfl

/-- Membership characterization for `piecewiseR1`. -/
@[simp, grind =]
theorem mem_piecewiseR1_iff {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ piecewiseR1 η ↔ z 1 < z 0 + η := Iff.rfl

/-- Density characterization for `piecewiseR1`. -/
theorem mem_piecewiseR1_density_iff {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ piecewiseR1 η ↔ density z < η := by
  rw [mem_piecewiseR1_iff, density_def]
  exact sub_lt_iff_lt_add'.symm

/-- Deep-coupling zone `R₂ = {(x, y) ∈ ℝ² | x + η < y}` (`η < ρ`) in the piecewise-smooth
limit. -/
def piecewiseR2 (η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 + η < z 1}

/-- Defining equation for `piecewiseR2`. -/
theorem piecewiseR2_def (η : ℝ) :
    piecewiseR2 η = {z : EuclideanSpace ℝ (Fin 2) | z 0 + η < z 1} := rfl

/-- Membership characterization for `piecewiseR2`. -/
@[simp, grind =]
theorem mem_piecewiseR2_iff {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ piecewiseR2 η ↔ z 0 + η < z 1 := Iff.rfl

/-- Density characterization for `piecewiseR2`. -/
theorem mem_piecewiseR2_density_iff {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ piecewiseR2 η ↔ η < density z := by
  rw [mem_piecewiseR2_iff, density_def]
  exact lt_sub_iff_add_lt'.symm

/-- Switching line `Σ = {(x, y) ∈ ℝ² | y = x + η}` (`ρ = η`) separating `R₁` and `R₂`. -/
def switchingLine (η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 1 = z 0 + η}

/-- Defining equation for `switchingLine`. -/
theorem switchingLine_def (η : ℝ) :
    switchingLine η = {z : EuclideanSpace ℝ (Fin 2) | z 1 = z 0 + η} := rfl

/-- Membership characterization for `switchingLine`. -/
@[simp, grind =]
theorem mem_switchingLine_iff {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ switchingLine η ↔ z 1 = z 0 + η := Iff.rfl

/-- Density characterization for `switchingLine`. -/
theorem mem_switchingLine_density_iff {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ switchingLine η ↔ density z = η := by
  rw [mem_switchingLine_iff, density_def]
  exact sub_eq_iff_eq_add'.symm

/-- Continuity of `density` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_density : Continuous density :=
  contDiff_density.continuous

/-- Openness of the deep-decoupling zone `piecewiseR1 η`. -/
theorem isOpen_piecewiseR1 (η : ℝ) : IsOpen (piecewiseR1 η) := by
  have heq : piecewiseR1 η = density ⁻¹' Set.Iio η := by
    ext z
    exact mem_piecewiseR1_density_iff
  rw [heq]
  exact isOpen_Iio.preimage continuous_density

/-- Openness of the deep-coupling zone `piecewiseR2 η`. -/
theorem isOpen_piecewiseR2 (η : ℝ) : IsOpen (piecewiseR2 η) := by
  have heq : piecewiseR2 η = density ⁻¹' Set.Ioi η := by
    ext z
    exact mem_piecewiseR2_density_iff
  rw [heq]
  exact isOpen_Ioi.preimage continuous_density

/-- Closedness of the switching line `switchingLine η`. -/
theorem isClosed_switchingLine (η : ℝ) : IsClosed (switchingLine η) := by
  have heq : switchingLine η = density ⁻¹' {η} := by
    ext z
    exact mem_switchingLine_density_iff
  rw [heq]
  exact isClosed_singleton.preimage continuous_density

/-- Closure of `piecewiseR1 η` is `{z | z 1 ≤ z 0 + η}`. -/
theorem closure_piecewiseR1 (η : ℝ) :
    closure (piecewiseR1 η) = {z : EuclideanSpace ℝ (Fin 2) | z 1 ≤ z 0 + η} := by
  apply Subset.antisymm
  · refine closure_minimal (fun z hz ↦ le_of_lt (mem_piecewiseR1_iff.mp hz)) ?_
    have heq : {z : EuclideanSpace ℝ (Fin 2) | z 1 ≤ z 0 + η} = density ⁻¹' Set.Iic η := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, density_def]
      exact sub_le_iff_le_add'.symm
    rw [heq]
    exact isClosed_Iic.preimage continuous_density
  · intro z hz
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ vec2 (z 0) (z 1 - 1 / ((n : ℝ) + 1)), fun n ↦ ?_, ?_⟩
    · simp only [mem_piecewiseR1_iff, vec2_apply_zero, vec2_apply_one]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [show z 1 ≤ z 0 + η from hz]
    · have hlim : Tendsto (fun n : ℕ ↦ z 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (z 1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hlim
      have hvec : Tendsto (fun n : ℕ ↦ vec2 (z 0) (z 1 - 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (vec2 (z 0) (z 1))) := by
        have hcont : Continuous (fun y : ℝ ↦ vec2 (z 0) y) :=
          (contDiff_vec2 (n := ⊤) contDiff_const contDiff_id).continuous
        exact (hcont.tendsto (z 1)).comp hlim
      simpa [vec2_eta] using hvec

/-- Closure of `piecewiseR2 η` is `{z | z 0 + η ≤ z 1}`. -/
theorem closure_piecewiseR2 (η : ℝ) :
    closure (piecewiseR2 η) = {z : EuclideanSpace ℝ (Fin 2) | z 0 + η ≤ z 1} := by
  apply Subset.antisymm
  · refine closure_minimal (fun z hz ↦ le_of_lt (mem_piecewiseR2_iff.mp hz)) ?_
    have heq : {z : EuclideanSpace ℝ (Fin 2) | z 0 + η ≤ z 1} = density ⁻¹' Set.Ici η := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, density_def]
      exact le_sub_iff_add_le'.symm
    rw [heq]
    exact isClosed_Ici.preimage continuous_density
  · intro z hz
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ vec2 (z 0) (z 1 + 1 / ((n : ℝ) + 1)), fun n ↦ ?_, ?_⟩
    · simp only [mem_piecewiseR2_iff, vec2_apply_zero, vec2_apply_one]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [show z 0 + η ≤ z 1 from hz]
    · have hlim : Tendsto (fun n : ℕ ↦ z 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (z 1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hlim
      have hvec : Tendsto (fun n : ℕ ↦ vec2 (z 0) (z 1 + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (vec2 (z 0) (z 1))) := by
        have hcont : Continuous (fun y : ℝ ↦ vec2 (z 0) y) :=
          (contDiff_vec2 (n := ⊤) contDiff_const contDiff_id).continuous
        exact (hcont.tendsto (z 1)).comp hlim
      simpa [vec2_eta] using hvec

/-- Pointwise trichotomy of the phase plane into `piecewiseR1 η`, `switchingLine η`, and
`piecewiseR2 η`. -/
theorem piecewiseZones_trichotomy (η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ piecewiseR1 η ∨ z ∈ switchingLine η ∨ z ∈ piecewiseR2 η := by
  rcases lt_trichotomy (z 1) (z 0 + η) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Disjointness and full-plane partition of `piecewiseR1 η`, `switchingLine η`, and
`piecewiseR2 η`. -/
theorem trichotomy_piecewiseZones (η : ℝ) :
    Disjoint (piecewiseR1 η) (piecewiseR2 η) ∧
    Disjoint (piecewiseR1 η) (switchingLine η) ∧
    Disjoint (piecewiseR2 η) (switchingLine η) ∧
    piecewiseR1 η ∪ switchingLine η ∪ piecewiseR2 η = Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z h1 h2
    rw [mem_piecewiseR1_iff] at h1
    rw [mem_piecewiseR2_iff] at h2
    exact (lt_asymm h1 h2).elim
  · rw [Set.disjoint_left]
    intro z h1 h2
    rw [mem_piecewiseR1_iff] at h1
    rw [mem_switchingLine_iff] at h2
    exact (ne_of_lt h1 h2).elim
  · rw [Set.disjoint_left]
    intro z h2 h3
    rw [mem_piecewiseR2_iff] at h2
    rw [mem_switchingLine_iff] at h3
    exact (ne_of_gt h2 h3).elim
  · ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases piecewiseZones_trichotomy η z with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Affine Welander vector field `F_κ(x, y) = (1 - (1 + κ) x, μ - κ y)` for constant vertical
mixing coefficient `κ`. -/
def linearWelanderField (κ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (1 - (1 + κ) * z 0) (μ - κ * z 1)

/-- Defining equation for `linearWelanderField`. -/
theorem linearWelanderField_def (κ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    linearWelanderField κ μ z = vec2 (1 - (1 + κ) * z 0) (μ - κ * z 1) := rfl

/-- First component (`dx/dt`) of `linearWelanderField`. -/
@[simp]
theorem linearWelanderField_apply_zero (κ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    linearWelanderField κ μ z 0 = 1 - (1 + κ) * z 0 := rfl

/-- Second component (`dy/dt`) of `linearWelanderField`. -/
@[simp]
theorem linearWelanderField_apply_one (κ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    linearWelanderField κ μ z 1 = μ - κ * z 1 := rfl

/-- Continuity of `linearWelanderField κ μ`. -/
theorem continuous_linearWelanderField (κ μ : ℝ) : Continuous (linearWelanderField κ μ) :=
  (contDiff_vec2 (n := ⊤)
    (contDiff_const.sub (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))
    (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).continuous

/-- Piecewise-smooth Filippov vector field (`ε = 0` limit) equal to `linearWelanderField κ₁ μ`
on `piecewiseR1 η`, `linearWelanderField κ₂ μ` on `piecewiseR2 η`, and their midpoint on
`switchingLine η`. -/
def piecewiseWelanderField (κ₁ κ₂ μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if z 1 < z 0 + η then linearWelanderField κ₁ μ z
  else if z 0 + η < z 1 then linearWelanderField κ₂ μ z
  else (1 / 2 : ℝ) • (linearWelanderField κ₁ μ z + linearWelanderField κ₂ μ z)

/-- Defining equation for `piecewiseWelanderField`. -/
theorem piecewiseWelanderField_def (κ₁ κ₂ μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    piecewiseWelanderField κ₁ κ₂ μ η z =
      if z 1 < z 0 + η then linearWelanderField κ₁ μ z
      else if z 0 + η < z 1 then linearWelanderField κ₂ μ z
      else (1 / 2 : ℝ) • (linearWelanderField κ₁ μ z + linearWelanderField κ₂ μ z) := rfl

/-- Value of `piecewiseWelanderField` on `piecewiseR1 η`. -/
theorem piecewiseWelanderField_eq_of_mem_piecewiseR1 {κ₁ κ₂ μ η : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ piecewiseR1 η) :
    piecewiseWelanderField κ₁ κ₂ μ η z = linearWelanderField κ₁ μ z := by
  rw [piecewiseWelanderField_def]
  split_ifs with h1 h2
  · rfl
  · exact (lt_asymm hz h2).elim
  · exact (h1 hz).elim

/-- Value of `piecewiseWelanderField` on `piecewiseR2 η`. -/
theorem piecewiseWelanderField_eq_of_mem_piecewiseR2 {κ₁ κ₂ μ η : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ piecewiseR2 η) :
    piecewiseWelanderField κ₁ κ₂ μ η z = linearWelanderField κ₂ μ z := by
  rw [piecewiseWelanderField_def]
  split_ifs with h1 h2
  · exact (lt_asymm h1 hz).elim
  · rfl
  · exact (h2 hz).elim

/-- Value of `piecewiseWelanderField` on `switchingLine η`. -/
theorem piecewiseWelanderField_eq_of_mem_switchingLine {κ₁ κ₂ μ η : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ switchingLine η) :
    piecewiseWelanderField κ₁ κ₂ μ η z =
      (1 / 2 : ℝ) • (linearWelanderField κ₁ μ z + linearWelanderField κ₂ μ z) := by
  rw [mem_switchingLine_iff] at hz
  rw [piecewiseWelanderField_def]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

/-- When `κ₂ = κ₁`, `welanderField` reduces identically to `linearWelanderField κ₁ μ`. -/
@[simp]
theorem welanderField_self (κ eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderField κ κ eps μ η z = linearWelanderField κ μ z := by
  ext i
  fin_cases i
  · change welanderField κ κ eps μ η z 0 = linearWelanderField κ μ z 0
    simp only [welanderField_apply_zero, convExchange2D_def, convExchange_self,
      linearWelanderField_apply_zero]
    ring
  · change welanderField κ κ eps μ η z 1 = linearWelanderField κ μ z 1
    simp only [welanderField_apply_one, convExchange2D_def, convExchange_self,
      linearWelanderField_apply_one]

/-- Singular limit `welanderField κ₁ κ₂ eps μ η z → linearWelanderField κ₁ μ z` as `eps → 0⁺` for
every `z ∈ piecewiseR1 η`. -/
theorem tendsto_welanderField_zero_piecewiseR1 {κ₁ κ₂ μ η : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ piecewiseR1 η) :
    Tendsto (fun eps : ℝ ↦ welanderField κ₁ κ₂ eps μ η z) (𝓝[>] 0)
      (𝓝 (linearWelanderField κ₁ μ z)) := by
  have hK : Tendsto (fun eps : ℝ ↦ convExchange2D κ₁ κ₂ eps η z) (𝓝[>] 0) (𝓝 κ₁) :=
    tendsto_convExchange_zero_lt (mem_piecewiseR1_density_iff.mp hz)
  have h0 : Tendsto (fun eps : ℝ ↦ 1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0) (𝓝[>] 0)
      (𝓝 (1 - z 0 - κ₁ * z 0)) :=
    tendsto_const_nhds.sub (hK.mul tendsto_const_nhds)
  have h1 : Tendsto (fun eps : ℝ ↦ μ - convExchange2D κ₁ κ₂ eps η z * z 1) (𝓝[>] 0)
      (𝓝 (μ - κ₁ * z 1)) :=
    tendsto_const_nhds.sub (hK.mul tendsto_const_nhds)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
    (contDiff_vec2 (n := ⊤) contDiff_fst contDiff_snd).continuous
  have hlim := (hcont.tendsto (1 - z 0 - κ₁ * z 0, μ - κ₁ * z 1)).comp (h0.prodMk_nhds h1)
  have hval : vec2 (1 - z 0 - κ₁ * z 0) (μ - κ₁ * z 1) = linearWelanderField κ₁ μ z := by
    ext i
    fin_cases i
    · change vec2 (1 - z 0 - κ₁ * z 0) (μ - κ₁ * z 1) 0 = linearWelanderField κ₁ μ z 0
      simp only [vec2_apply_zero, linearWelanderField_apply_zero]; ring
    · change vec2 (1 - z 0 - κ₁ * z 0) (μ - κ₁ * z 1) 1 = linearWelanderField κ₁ μ z 1
      simp only [vec2_apply_one, linearWelanderField_apply_one]
  simpa only [Function.comp_def, welanderField_def, hval] using hlim

/-- Singular limit `welanderField κ₁ κ₂ eps μ η z → linearWelanderField κ₂ μ z` as `eps → 0⁺` for
every `z ∈ piecewiseR2 η`. -/
theorem tendsto_welanderField_zero_piecewiseR2 {κ₁ κ₂ μ η : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ piecewiseR2 η) :
    Tendsto (fun eps : ℝ ↦ welanderField κ₁ κ₂ eps μ η z) (𝓝[>] 0)
      (𝓝 (linearWelanderField κ₂ μ z)) := by
  have hK : Tendsto (fun eps : ℝ ↦ convExchange2D κ₁ κ₂ eps η z) (𝓝[>] 0) (𝓝 κ₂) :=
    tendsto_convExchange_zero_gt (mem_piecewiseR2_density_iff.mp hz)
  have h0 : Tendsto (fun eps : ℝ ↦ 1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0) (𝓝[>] 0)
      (𝓝 (1 - z 0 - κ₂ * z 0)) :=
    tendsto_const_nhds.sub (hK.mul tendsto_const_nhds)
  have h1 : Tendsto (fun eps : ℝ ↦ μ - convExchange2D κ₁ κ₂ eps η z * z 1) (𝓝[>] 0)
      (𝓝 (μ - κ₂ * z 1)) :=
    tendsto_const_nhds.sub (hK.mul tendsto_const_nhds)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
    (contDiff_vec2 (n := ⊤) contDiff_fst contDiff_snd).continuous
  have hlim := (hcont.tendsto (1 - z 0 - κ₂ * z 0, μ - κ₂ * z 1)).comp (h0.prodMk_nhds h1)
  have hval : vec2 (1 - z 0 - κ₂ * z 0) (μ - κ₂ * z 1) = linearWelanderField κ₂ μ z := by
    ext i
    fin_cases i
    · change vec2 (1 - z 0 - κ₂ * z 0) (μ - κ₂ * z 1) 0 = linearWelanderField κ₂ μ z 0
      simp only [vec2_apply_zero, linearWelanderField_apply_zero]; ring
    · change vec2 (1 - z 0 - κ₂ * z 0) (μ - κ₂ * z 1) 1 = linearWelanderField κ₂ μ z 1
      simp only [vec2_apply_one, linearWelanderField_apply_one]
  simpa only [Function.comp_def, welanderField_def, hval] using hlim

end FilippovZones

/-! ## 2. Closed-Form Linear Flow and Non-Existence of Single-Zone Periodic Orbits -/

section LinearFlowAndNonexistence

/-- Explicit closed-form flow `Φ_κ^t(z₀)` of `linearWelanderField κ μ` starting from `z₀`. -/
def linearFlow (κ μ t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2
    (1 / (1 + κ) + (z₀ 0 - 1 / (1 + κ)) * Real.exp (-(1 + κ) * t))
    (μ / κ + (z₀ 1 - μ / κ) * Real.exp (-κ * t))

/-- Defining equation for `linearFlow`. -/
theorem linearFlow_def (κ μ t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    linearFlow κ μ t z₀ =
      vec2
        (1 / (1 + κ) + (z₀ 0 - 1 / (1 + κ)) * Real.exp (-(1 + κ) * t))
        (μ / κ + (z₀ 1 - μ / κ) * Real.exp (-κ * t)) := rfl

/-- First coordinate of `linearFlow`. -/
@[simp]
theorem linearFlow_apply_zero (κ μ t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    linearFlow κ μ t z₀ 0 =
      1 / (1 + κ) + (z₀ 0 - 1 / (1 + κ)) * Real.exp (-(1 + κ) * t) := rfl

/-- Second coordinate of `linearFlow`. -/
@[simp]
theorem linearFlow_apply_one (κ μ t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    linearFlow κ μ t z₀ 1 =
      μ / κ + (z₀ 1 - μ / κ) * Real.exp (-κ * t) := rfl

/-- Identity property `linearFlow κ μ 0 z₀ = z₀` at `t = 0`. -/
@[simp]
theorem linearFlow_zero (κ μ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    linearFlow κ μ 0 z₀ = z₀ := by
  ext i
  fin_cases i <;> simp

/-- Joint continuity of `linearFlow κ μ` in `(t, z₀)`. -/
theorem continuous_linearFlow (κ μ : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ linearFlow κ μ p.1 p.2) := by
  have hp0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
  have hp1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
  have h0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      1 / (1 + κ) + (p.2 0 - 1 / (1 + κ)) * Real.exp (-(1 + κ) * p.1)) :=
    continuous_const.add
      ((hp0.sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      μ / κ + (p.2 1 - μ / κ) * Real.exp (-κ * p.1)) :=
    continuous_const.add
      ((hp1.sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
  have hvec : Continuous (fun q : ℝ × ℝ ↦ vec2 q.1 q.2) :=
    (contDiff_vec2 (n := ⊤) contDiff_fst contDiff_snd).continuous
  exact hvec.comp (h0.prodMk h1)

/-- `linearFlow κ μ · z₀` solves `linearWelanderField κ μ` for all `t : ℝ` when `κ ≠ 0` and
`1 + κ ≠ 0`. -/
theorem hasDerivAt_linearFlow {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : 1 + κ ≠ 0)
    (μ t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ ↦ linearFlow κ μ s z₀)
      (linearWelanderField κ μ (linearFlow κ μ t z₀)) t := by
  have hx : HasDerivAt
      (fun s : ℝ ↦ 1 / (1 + κ) + (z₀ 0 - 1 / (1 + κ)) * Real.exp (-(1 + κ) * s))
      (linearWelanderField κ μ (linearFlow κ μ t z₀) 0) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + κ) * s))
        (Real.exp (-(1 + κ) * t) * (-(1 + κ))) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-(1 + κ))).exp
    have hfull := (hexp.const_mul (z₀ 0 - 1 / (1 + κ))).const_add (1 / (1 + κ))
    have hval : (z₀ 0 - 1 / (1 + κ)) * (Real.exp (-(1 + κ) * t) * (-(1 + κ))) =
        linearWelanderField κ μ (linearFlow κ μ t z₀) 0 := by
      simp only [linearWelanderField_apply_zero, linearFlow_apply_zero]
      field_simp [hκ1]
      ring
    rwa [hval] at hfull
  have hy : HasDerivAt
      (fun s : ℝ ↦ μ / κ + (z₀ 1 - μ / κ) * Real.exp (-κ * s))
      (linearWelanderField κ μ (linearFlow κ μ t z₀) 1) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-κ * s))
        (Real.exp (-κ * t) * (-κ)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-κ)).exp
    have hfull := (hexp.const_mul (z₀ 1 - μ / κ)).const_add (μ / κ)
    have hval : (z₀ 1 - μ / κ) * (Real.exp (-κ * t) * (-κ)) =
        linearWelanderField κ μ (linearFlow κ μ t z₀) 1 := by
      simp only [linearWelanderField_apply_one, linearFlow_apply_one]
      field_simp [hκ0]
      ring
    rwa [hval] at hfull
  simpa only [linearFlow_def, vec2_eta] using hasDerivAt_vec2 hx hy

/-- Forward uniqueness on `[a, ∞)`: any `HasDerivWithinAt` solution of `linearWelanderField κ μ`
on `Set.Ici a` agrees with `linearFlow κ μ (t - a) (z a)` for all `a ≤ t`. -/
theorem eq_linearFlow_of_hasDerivWithinAt_Ici {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : 1 + κ ≠ 0)
    {μ a t : ℝ} (hat : a ≤ t) {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ s ∈ Set.Ici a, HasDerivWithinAt z (linearWelanderField κ μ (z s)) (Set.Ici a) s) :
    z t = linearFlow κ μ (t - a) (z a) := by
  have hP0 : ∀ s ∈ Set.Ici a,
      HasDerivWithinAt (fun u ↦ z u 0 - 1 / (1 + κ))
        (-(1 + κ) • (z s 0 - 1 / (1 + κ))) (Set.Ici a) s := by
    intro s hs
    have hd := (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hz s hs)).1.sub_const (1 / (1 + κ))
    have hval : linearWelanderField κ μ (z s) 0 = -(1 + κ) • (z s 0 - 1 / (1 + κ)) := by
      simp only [linearWelanderField_apply_zero, smul_eq_mul]
      field_simp [hκ1]
      ring
    rwa [hval] at hd
  have hP1 : ∀ s ∈ Set.Ici a,
      HasDerivWithinAt (fun u ↦ z u 1 - μ / κ) (-κ • (z s 1 - μ / κ)) (Set.Ici a) s := by
    intro s hs
    have hd := (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hz s hs)).2.sub_const (μ / κ)
    have hval : linearWelanderField κ μ (z s) 1 = -κ • (z s 1 - μ / κ) := by
      simp only [linearWelanderField_apply_one, smul_eq_mul]
      field_simp [hκ0]
      ring
    rwa [hval] at hd
  have hsol0 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
    continuousOn_const hP0 Set.self_mem_Ici hat
  have hsol1 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
    continuousOn_const hP1 Set.self_mem_Ici hat
  have hint0 : (∫ _ in a..t, -(1 + κ)) = -(1 + κ) * (t - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint1 : (∫ _ in a..t, -κ) = -κ * (t - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint0, smul_eq_mul] at hsol0
  rw [hint1, smul_eq_mul] at hsol1
  ext i
  fin_cases i
  · change z t 0 = linearFlow κ μ (t - a) (z a) 0
    rw [linearFlow_apply_zero]
    linarith
  · change z t 1 = linearFlow κ μ (t - a) (z a) 1
    rw [linearFlow_apply_one]
    linarith

/-- Closed-interval representation on `[a, b]`: any curve continuous on `[a, b]` that solves
`linearWelanderField κ μ` on `(a, b)` equals `linearFlow κ μ (t - a) (z a)` for all
`t ∈ Set.Icc a b`. -/
theorem eq_linearFlow_of_hasDerivAt_Ioo {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : 1 + κ ≠ 0)
    {μ a b : ℝ} (hab : a ≤ b) {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn z (Set.Icc a b))
    (hz : ∀ s ∈ Set.Ioo a b, HasDerivAt z (linearWelanderField κ μ (z s)) s) :
    ∀ t ∈ Set.Icc a b, z t = linearFlow κ μ (t - a) (z a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta, sub_self, linearFlow_zero]
  · have hIoo : ∀ c ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, z t = linearFlow κ μ (t - c) (z c) := by
      intro c hc t ht
      have hP0 : ∀ s ∈ Set.Ioo a b,
          HasDerivWithinAt (fun u ↦ z u 0 - 1 / (1 + κ))
            (-(1 + κ) • (z s 0 - 1 / (1 + κ))) (Set.Ioo a b) s := by
        intro s hs
        have hd := ((hasDerivAt_euclideanSpace_fin2_iff.mp (hz s hs)).1.sub_const
          (1 / (1 + κ))).hasDerivWithinAt (s := Set.Ioo a b)
        have hval : linearWelanderField κ μ (z s) 0 = -(1 + κ) • (z s 0 - 1 / (1 + κ)) := by
          simp only [linearWelanderField_apply_zero, smul_eq_mul]
          field_simp [hκ1]
          ring
        rwa [hval] at hd
      have hP1 : ∀ s ∈ Set.Ioo a b,
          HasDerivWithinAt (fun u ↦ z u 1 - μ / κ)
            (-κ • (z s 1 - μ / κ)) (Set.Ioo a b) s := by
        intro s hs
        have hd := ((hasDerivAt_euclideanSpace_fin2_iff.mp (hz s hs)).2.sub_const
          (μ / κ)).hasDerivWithinAt (s := Set.Ioo a b)
        have hval : linearWelanderField κ μ (z s) 1 = -κ • (z s 1 - μ / κ) := by
          simp only [linearWelanderField_apply_one, smul_eq_mul]
          field_simp [hκ0]
          ring
        rwa [hval] at hd
      have hsol0 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ioo
        continuousOn_const hP0 hc ht
      have hsol1 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ioo
        continuousOn_const hP1 hc ht
      have hint0 : (∫ _ in c..t, -(1 + κ)) = -(1 + κ) * (t - c) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hint1 : (∫ _ in c..t, -κ) = -κ * (t - c) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hint0, smul_eq_mul] at hsol0
      rw [hint1, smul_eq_mul] at hsol1
      ext i
      fin_cases i
      · change z t 0 = linearFlow κ μ (t - c) (z c) 0
        rw [linearFlow_apply_zero]
        linarith
      · change z t 1 = linearFlow κ μ (t - c) (z c) 1
        rw [linearFlow_apply_one]
        linarith
    have hIoo_a : ∀ t ∈ Set.Ioo a b, z t = linearFlow κ μ (t - a) (z a) := by
      intro t ht
      let seq : ℕ → ℝ := fun n ↦ a + (t - a) / ((n : ℝ) + 1)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo a b := fun n ↦ by
        have hpos : (0 : ℝ) < (t - a) / ((n : ℝ) + 1) :=
          div_pos (sub_pos.mpr ht.1) (by positivity)
        have hle : (t - a) / ((n : ℝ) + 1) ≤ t - a :=
          div_le_self (sub_pos.mpr ht.1).le (by linarith)
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith [ht.2]⟩
      have hseq_tendsto : Tendsto seq atTop (𝓝 a) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (t - a) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := t - a)).mul tendsto_one_div_add_atTop_nhds_zero_nat
        have hdiv' : Tendsto (fun n : ℕ ↦ (t - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hdiv
        simpa [seq] using tendsto_const_nhds.add hdiv'
      have hseq_within : Tendsto seq atTop (𝓝[Set.Icc a b] a) :=
        tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Eventually.of_forall fun n ↦
          Ioo_subset_Icc_self (hseq_mem n)⟩
      have hz_lim : Tendsto (fun n ↦ z (seq n)) atTop (𝓝 (z a)) :=
        (hcont a (left_mem_Icc.mpr hab)).tendsto.comp hseq_within
      have hflow_lim : Tendsto (fun n ↦ linearFlow κ μ (t - seq n) (z (seq n))) atTop
          (𝓝 (linearFlow κ μ (t - a) (z a))) :=
        ((continuous_linearFlow κ μ).tendsto (t - a, z a)).comp
          ((tendsto_const_nhds.sub hseq_tendsto).prodMk_nhds hz_lim)
      have hconst : (fun n ↦ linearFlow κ μ (t - seq n) (z (seq n))) = fun _ ↦ z t :=
        funext fun n ↦ (hIoo (seq n) (hseq_mem n) t ht).symm
      rw [hconst] at hflow_lim
      exact tendsto_nhds_unique tendsto_const_nhds hflow_lim
    have hcont_flow : ContinuousOn (fun t ↦ linearFlow κ μ (t - a) (z a)) (Set.Icc a b) :=
      ((continuous_linearFlow κ μ).comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousOn
    intro t ht
    have hmem_cl : t ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab_lt.ne]
      exact ht
    obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    have hseq_within : Tendsto seq atTop (𝓝[Set.Icc a b] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Eventually.of_forall fun n ↦
        Ioo_subset_Icc_self (hseq_mem n)⟩
    have hz_lim : Tendsto (fun n ↦ z (seq n)) atTop (𝓝 (z t)) :=
      (hcont t ht).tendsto.comp hseq_within
    have hflow_lim : Tendsto (fun n ↦ linearFlow κ μ (seq n - a) (z a)) atTop
        (𝓝 (linearFlow κ μ (t - a) (z a))) :=
      (hcont_flow t ht).tendsto.comp hseq_within
    have hfun : (fun n ↦ z (seq n)) = fun n ↦ linearFlow κ μ (seq n - a) (z a) :=
      funext fun n ↦ hIoo_a (seq n) (hseq_mem n)
    rw [hfun] at hz_lim
    exact tendsto_nhds_unique hz_lim hflow_lim

/-- For `0 < κ` and `0 < T`, any `T`-periodic `HasDerivAt` solution of `linearWelanderField κ μ`
on `ℝ` is constant and equal to `(1 / (1 + κ), μ / κ)`. -/
theorem eq_const_of_periodic_linearWelanderField {κ μ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ t : ℝ, HasDerivAt z (linearWelanderField κ μ (z t)) t)
    (hper : ∀ t : ℝ, z (t + T) = z t) :
    ∀ t : ℝ, z t = vec2 (1 / (1 + κ)) (μ / κ) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκ1 : 1 + κ ≠ 0 := by linarith
  intro t
  have hflow : z (t + T) = linearFlow κ μ T (z t) := by
    have heq := eq_linearFlow_of_hasDerivWithinAt_Ici (a := t) (t := t + T) hκ0 hκ1
      (le_add_of_nonneg_right hT.le) (fun s _ ↦ (hz s).hasDerivWithinAt)
    simpa [add_sub_cancel_left] using heq
  rw [hper t] at hflow
  have h0 : z t 0 = 1 / (1 + κ) + (z t 0 - 1 / (1 + κ)) * Real.exp (-(1 + κ) * T) := by
    simpa [linearFlow_apply_zero] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hflow
  have h1 : z t 1 = μ / κ + (z t 1 - μ / κ) * Real.exp (-κ * T) := by
    simpa [linearFlow_apply_one] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hflow
  have hexp0 : Real.exp (-(1 + κ) * T) ≠ 1 := by
    have hneg : -(1 + κ) * T < 0 := mul_neg_of_neg_of_pos (by linarith) hT
    exact (Real.exp_lt_one_iff.mpr hneg).ne
  have hexp1 : Real.exp (-κ * T) ≠ 1 := by
    have hneg : -κ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) hT
    exact (Real.exp_lt_one_iff.mpr hneg).ne
  have hx : z t 0 = 1 / (1 + κ) := by
    have hmul : (z t 0 - 1 / (1 + κ)) * (1 - Real.exp (-(1 + κ) * T)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hexp
    · exact sub_eq_zero.mp hsub
    · exact (hexp0 (sub_eq_zero.mp hexp).symm).elim
  have hy : z t 1 = μ / κ := by
    have hmul : (z t 1 - μ / κ) * (1 - Real.exp (-κ * T)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hexp
    · exact sub_eq_zero.mp hsub
    · exact (hexp1 (sub_eq_zero.mp hexp).symm).elim
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Continuous piecewise-smooth solution predicate for the `ε = 0` Welander model on `piecewiseR1 η`
and `piecewiseR2 η`. -/
def IsPiecewiseFilippovSol (κ₁ κ₂ μ η : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Continuous z ∧
    (∀ t : ℝ, z t ∈ piecewiseR1 η → HasDerivAt z (linearWelanderField κ₁ μ (z t)) t) ∧
    (∀ t : ℝ, z t ∈ piecewiseR2 η → HasDerivAt z (linearWelanderField κ₂ μ (z t)) t)

/-- Set-valued Filippov differential inclusion right-hand side for the `ε = 0` Welander model,
equal to `{F_{κ₁}(z)}` on `piecewiseR1 η`, `{F_{κ₂}(z)}` on `piecewiseR2 η`, and the convex hull
`conv {F_{κ₁}(z), F_{κ₂}(z)}` on `switchingLine η`. -/
def filippovWelanderSet (κ₁ κ₂ μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  if z 1 < z 0 + η then {linearWelanderField κ₁ μ z}
  else if z 0 + η < z 1 then {linearWelanderField κ₂ μ z}
  else convexHull ℝ {linearWelanderField κ₁ μ z, linearWelanderField κ₂ μ z}

/-- Filippov solution predicate on `ℝ`: `z` is continuous, locally absolutely continuous on every
compact interval, and satisfies `z'(t) ∈ filippovWelanderSet κ₁ κ₂ μ η (z t)` almost everywhere. -/
def IsFilippovWelanderSol (κ₁ κ₂ μ η : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Continuous z ∧
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval z a b) ∧
    (∀ᵐ t : ℝ, ∃ v ∈ filippovWelanderSet κ₁ κ₂ μ η (z t), HasDerivAt z v t)

/-- On `piecewiseR1 η`, `filippovWelanderSet` reduces to `{linearWelanderField κ₁ μ z}`. -/
@[simp]
theorem filippovWelanderSet_of_mem_piecewiseR1 {κ₁ κ₂ μ η : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ piecewiseR1 η) :
    filippovWelanderSet κ₁ κ₂ μ η z = {linearWelanderField κ₁ μ z} := by
  rw [mem_piecewiseR1_iff] at hz
  rw [filippovWelanderSet]
  split_ifs
  · rfl
  · linarith

/-- On `piecewiseR2 η`, `filippovWelanderSet` reduces to `{linearWelanderField κ₂ μ z}`. -/
@[simp]
theorem filippovWelanderSet_of_mem_piecewiseR2 {κ₁ κ₂ μ η : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ piecewiseR2 η) :
    filippovWelanderSet κ₁ κ₂ μ η z = {linearWelanderField κ₂ μ z} := by
  rw [mem_piecewiseR2_iff] at hz
  rw [filippovWelanderSet]
  split_ifs
  · linarith
  · rfl

/-- Characterization of `filippovWelanderSet` on `switchingLine η` as `linearWelanderField κ μ z`
for `κ ∈ Set.Icc (min κ₁ κ₂) (max κ₁ κ₂)`. -/
theorem mem_filippovWelanderSet_switchingLine_iff {κ₁ κ₂ μ η : ℝ}
    {z v : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ switchingLine η) :
    v ∈ filippovWelanderSet κ₁ κ₂ μ η z ↔
      ∃ κ ∈ Set.Icc (min κ₁ κ₂) (max κ₁ κ₂), v = linearWelanderField κ μ z := by
  rw [mem_switchingLine_iff] at hz
  rw [filippovWelanderSet]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rw [convexHull_pair]
    have haff : ∀ a b : ℝ, a + b = 1 →
        a • linearWelanderField κ₁ μ z + b • linearWelanderField κ₂ μ z =
          linearWelanderField (a * κ₁ + b * κ₂) μ z := by
      intro a b hab
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change a * (1 - (1 + κ₁) * z 0) + b * (1 - (1 + κ₂) * z 0) =
          1 - (1 + (a * κ₁ + b * κ₂)) * z 0
        calc
          a * (1 - (1 + κ₁) * z 0) + b * (1 - (1 + κ₂) * z 0)
              = (a + b) - (a + b + (a * κ₁ + b * κ₂)) * z 0 := by ring
          _ = 1 - (1 + (a * κ₁ + b * κ₂)) * z 0 := by rw [hab]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change a * (μ - κ₁ * z 1) + b * (μ - κ₂ * z 1) = μ - (a * κ₁ + b * κ₂) * z 1
        calc
          a * (μ - κ₁ * z 1) + b * (μ - κ₂ * z 1)
              = (a + b) * μ - (a * κ₁ + b * κ₂) * z 1 := by ring
          _ = μ - (a * κ₁ + b * κ₂) * z 1 := by rw [hab, one_mul]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨a * κ₁ + b * κ₂, ⟨?_, ?_⟩, haff a b hab⟩
      · calc
          min κ₁ κ₂ = (a + b) * min κ₁ κ₂ := by rw [hab, one_mul]
          _ = a * min κ₁ κ₂ + b * min κ₁ κ₂ := add_mul a b _
          _ ≤ a * κ₁ + b * κ₂ := add_le_add
            (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      · calc
          a * κ₁ + b * κ₂ ≤ a * max κ₁ κ₂ + b * max κ₁ κ₂ := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = (a + b) * max κ₁ κ₂ := (add_mul a b _).symm
          _ = max κ₁ κ₂ := by rw [hab, one_mul]
    · rintro ⟨κ, ⟨hmin, hmax⟩, rfl⟩
      rcases eq_or_ne κ₁ κ₂ with rfl | hne
      · have hκ : κ = κ₁ := le_antisymm (by simpa using hmax) (by simpa using hmin)
        subst hκ
        refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
        simp
      · let b : ℝ := (κ - κ₁) / (κ₂ - κ₁)
        let a : ℝ := 1 - b
        have hab : a + b = 1 := sub_add_cancel 1 b
        have hκ_eq : a * κ₁ + b * κ₂ = κ := by
          dsimp [a, b]
          field_simp [sub_ne_zero.mpr (Ne.symm hne)]
          ring
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left hlt.le] at hmin
          rw [max_eq_right hlt.le] at hmax
          have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hmin) (sub_pos.mpr hlt).le
          have hb1 : b ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hmax κ₁)
          refine ⟨a, b, sub_nonneg.mpr hb1, hb0, hab, ?_⟩
          rw [haff a b hab, hκ_eq]
        · rw [min_eq_right hgt.le] at hmin
          rw [max_eq_left hgt.le] at hmax
          have hneg : κ₂ - κ₁ < 0 := sub_neg.mpr hgt
          have hb0 : 0 ≤ b := div_nonneg_of_nonpos (sub_nonpos.mpr hmax) hneg.le
          have hb1 : b ≤ 1 := (div_le_one_of_neg hneg).mpr (sub_le_sub_right hmin κ₁)
          refine ⟨a, b, sub_nonneg.mpr hb1, hb0, hab, ?_⟩
          rw [haff a b hab, hκ_eq]

private lemma eq_add_integral_of_absolutelyContinuousOnInterval
    {z g : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval z a b)
    (hg_cont : Continuous g)
    (hae : ∀ᵐ s, s ∈ Set.Icc a b → HasDerivAt z (g s) s) :
    ∀ t ∈ Set.Icc a b, z t = z a + ∫ s in a..t, g s := by
  have hcoord : ∀ i : Fin 2, ∀ t ∈ Set.Icc a b,
      z t i = z a i + ∫ s in a..t, g s i := by
    intro i t ht
    have hproj : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa [Real.dist_eq] using PiLp.dist_apply_le u v i
    have hac_i : AbsolutelyContinuousOnInterval (fun s ↦ z s i) a t :=
      (hproj.comp_absolutelyContinuousOnInterval hac).mono
        (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hab ▸ ht))
    have hftc : ∫ s in a..t, deriv (fun u ↦ z u i) s = z t i - z a i :=
      hac_i.integral_deriv_eq_sub
    have hae_eq : ∀ᵐ s, s ∈ Set.uIoc a t → deriv (fun u ↦ z u i) s = g s i := by
      filter_upwards [hae] with s hs hs_ioc
      rw [Set.uIoc_of_le ht.1, Set.mem_Ioc] at hs_ioc
      have hs_icc : s ∈ Set.Icc a b := ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩
      have hds : HasDerivAt (fun u ↦ z u i) (g s i) s := by
        have hpair := hasDerivAt_euclideanSpace_fin2_iff.mp (hs hs_icc)
        fin_cases i
        · exact hpair.1
        · exact hpair.2
      exact hds.deriv
    have hint_eq : ∫ s in a..t, deriv (fun u ↦ z u i) s = ∫ s in a..t, g s i :=
      intervalIntegral.integral_congr_ae hae_eq
    linarith
  intro t ht
  have hg_decomp : g = fun s ↦ g s 0 • vec2 1 0 + g s 1 • vec2 0 1 := by
    ext s i
    fin_cases i <;> simp
  have h0_int : IntervalIntegrable (fun s ↦ g s 0 • vec2 1 0) volume a t :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hg_cont).smul
      continuous_const).intervalIntegrable a t
  have h1_int : IntervalIntegrable (fun s ↦ g s 1 • vec2 0 1) volume a t :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hg_cont).smul
      continuous_const).intervalIntegrable a t
  have hint_vec : ∫ s in a..t, g s =
      (∫ s in a..t, g s 0) • vec2 1 0 + (∫ s in a..t, g s 1) • vec2 0 1 := by
    conv_lhs => rw [hg_decomp]
    rw [intervalIntegral.integral_add h0_int h1_int,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  ext i
  fin_cases i
  · simp [hint_vec, hcoord 0 t ht]
  · simp [hint_vec, hcoord 1 t ht]

/-- Every Filippov solution `IsFilippovWelanderSol` satisfies `IsPiecewiseFilippovSol` on the open
zones `piecewiseR1 η` and `piecewiseR2 η`. -/
theorem isPiecewiseFilippovSol_of_isFilippovWelanderSol {κ₁ κ₂ μ η : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : IsFilippovWelanderSol κ₁ κ₂ μ η z) :
    IsPiecewiseFilippovSol κ₁ κ₂ μ η z := by
  rcases hz with ⟨hcont, hac, hae⟩
  refine ⟨hcont, ?_, ?_⟩
  · intro t₀ ht₀
    have hopen : IsOpen {t : ℝ | z t ∈ piecewiseR1 η} :=
      (isOpen_piecewiseR1 η).preimage hcont
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
    let a := t₀ - δ / 2
    let b := t₀ + δ / 2
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hint : IntervalIntegrable (fun s ↦ linearWelanderField κ₁ μ (z s)) volume a b :=
      ((continuous_linearWelanderField κ₁ μ).comp hcont).continuousOn.intervalIntegrable
    have hae_ab : ∀ᵐ s, s ∈ Set.Icc a b →
        HasDerivAt z (linearWelanderField κ₁ μ (z s)) s := by
      filter_upwards [hae] with s hs hmem
      have hs_ball : s ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        dsimp [a, b] at hmem
        constructor <;> linarith [hmem.1, hmem.2]
      have hsR1 : z s ∈ piecewiseR1 η := hsub hs_ball
      rcases hs with ⟨v, hv, hdv⟩
      rw [filippovWelanderSet] at hv
      split_ifs at hv with h1 h2
      · rw [Set.mem_singleton_iff] at hv
        rwa [hv] at hdv
      · exact (lt_asymm hsR1 h2).elim
      · exact (h1 hsR1).elim
    have heq := eq_add_integral_of_absolutelyContinuousOnInterval hab (hac a b)
      ((continuous_linearWelanderField κ₁ μ).comp hcont) hae_ab
    have ht₀_ab : t₀ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hint_t₀ : IntervalIntegrable (fun s ↦ linearWelanderField κ₁ μ (z s)) volume a t₀ :=
      hint.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hab ▸ ht₀_ab))
    have hderiv_int : HasDerivAt (fun t ↦ z a + ∫ s in a..t, linearWelanderField κ₁ μ (z s))
        (linearWelanderField κ₁ μ (z t₀)) t₀ := by
      have hi : HasDerivAt (fun t ↦ ∫ s in a..t, linearWelanderField κ₁ μ (z s))
          (linearWelanderField κ₁ μ (z t₀)) t₀ :=
        intervalIntegral.integral_hasDerivAt_right hint_t₀
          (((continuous_linearWelanderField κ₁ μ).comp hcont).stronglyMeasurableAtFilter
            volume (𝓝 t₀))
          ((continuous_linearWelanderField κ₁ μ).comp hcont).continuousAt
      exact hi.const_add (z a)
    have hev : z =ᶠ[𝓝 t₀] fun t ↦ z a + ∫ s in a..t, linearWelanderField κ₁ μ (z s) := by
      refine Filter.mem_of_superset (Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
        fun t ht ↦ heq t (Ioo_subset_Icc_self ht)
    exact hderiv_int.congr_of_eventuallyEq hev
  · intro t₀ ht₀
    have hopen : IsOpen {t : ℝ | z t ∈ piecewiseR2 η} :=
      (isOpen_piecewiseR2 η).preimage hcont
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
    let a := t₀ - δ / 2
    let b := t₀ + δ / 2
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hint : IntervalIntegrable (fun s ↦ linearWelanderField κ₂ μ (z s)) volume a b :=
      ((continuous_linearWelanderField κ₂ μ).comp hcont).continuousOn.intervalIntegrable
    have hae_ab : ∀ᵐ s, s ∈ Set.Icc a b →
        HasDerivAt z (linearWelanderField κ₂ μ (z s)) s := by
      filter_upwards [hae] with s hs hmem
      have hs_ball : s ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        dsimp [a, b] at hmem
        constructor <;> linarith [hmem.1, hmem.2]
      have hsR2 : z s ∈ piecewiseR2 η := hsub hs_ball
      rcases hs with ⟨v, hv, hdv⟩
      rw [filippovWelanderSet] at hv
      split_ifs at hv with h1 h2
      · exact (lt_asymm h1 hsR2).elim
      · rw [Set.mem_singleton_iff] at hv
        rwa [hv] at hdv
      · exact (h2 hsR2).elim
    have heq := eq_add_integral_of_absolutelyContinuousOnInterval hab (hac a b)
      ((continuous_linearWelanderField κ₂ μ).comp hcont) hae_ab
    have ht₀_ab : t₀ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hint_t₀ : IntervalIntegrable (fun s ↦ linearWelanderField κ₂ μ (z s)) volume a t₀ :=
      hint.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hab ▸ ht₀_ab))
    have hderiv_int : HasDerivAt (fun t ↦ z a + ∫ s in a..t, linearWelanderField κ₂ μ (z s))
        (linearWelanderField κ₂ μ (z t₀)) t₀ := by
      have hi : HasDerivAt (fun t ↦ ∫ s in a..t, linearWelanderField κ₂ μ (z s))
          (linearWelanderField κ₂ μ (z t₀)) t₀ :=
        intervalIntegral.integral_hasDerivAt_right hint_t₀
          (((continuous_linearWelanderField κ₂ μ).comp hcont).stronglyMeasurableAtFilter
            volume (𝓝 t₀))
          ((continuous_linearWelanderField κ₂ μ).comp hcont).continuousAt
      exact hi.const_add (z a)
    have hev : z =ᶠ[𝓝 t₀] fun t ↦ z a + ∫ s in a..t, linearWelanderField κ₂ μ (z s) := by
      refine Filter.mem_of_superset (Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
        fun t ht ↦ heq t (Ioo_subset_Icc_self ht)
    exact hderiv_int.congr_of_eventuallyEq hev

/-- Any `T`-periodic `IsPiecewiseFilippovSol` confined to `piecewiseR1 η` is constant when `0 < κ₁`
and `0 < T`. -/
theorem eq_const_of_periodic_subset_piecewiseR1 {κ₁ κ₂ μ η T : ℝ}
    (hκ₁ : 0 < κ₁) (hT : 0 < T) {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : IsPiecewiseFilippovSol κ₁ κ₂ μ η z) (hper : ∀ t : ℝ, z (t + T) = z t)
    (hsub : ∀ t : ℝ, z t ∈ piecewiseR1 η) :
    ∀ t : ℝ, z t = vec2 (1 / (1 + κ₁)) (μ / κ₁) :=
  eq_const_of_periodic_linearWelanderField hκ₁ hT (fun t ↦ hz.2.1 t (hsub t)) hper

/-- Any `T`-periodic `IsPiecewiseFilippovSol` confined to `piecewiseR2 η` is constant when `0 < κ₂`
and `0 < T`. -/
theorem eq_const_of_periodic_subset_piecewiseR2 {κ₁ κ₂ μ η T : ℝ}
    (hκ₂ : 0 < κ₂) (hT : 0 < T) {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : IsPiecewiseFilippovSol κ₁ κ₂ μ η z) (hper : ∀ t : ℝ, z (t + T) = z t)
    (hsub : ∀ t : ℝ, z t ∈ piecewiseR2 η) :
    ∀ t : ℝ, z t = vec2 (1 / (1 + κ₂)) (μ / κ₂) :=
  eq_const_of_periodic_linearWelanderField hκ₂ hT (fun t ↦ hz.2.2 t (hsub t)) hper

/-- Any continuous `T`-periodic curve (`0 < T`) that visits both `piecewiseR1 η` and `piecewiseR2 η`
crosses `switchingLine η` at least twice in `Set.Ico 0 T`. -/
theorem exists_two_switchingLine_crossings {η T : ℝ} (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : Continuous z)
    (hper : ∀ t : ℝ, z (t + T) = z t)
    (h1 : ∃ t₁ : ℝ, z t₁ ∈ piecewiseR1 η) (h2 : ∃ t₂ : ℝ, z t₂ ∈ piecewiseR2 η) :
    ∃ s₁ ∈ Set.Ico 0 T, ∃ s₂ ∈ Set.Ico 0 T,
      s₁ ≠ s₂ ∧ z s₁ ∈ switchingLine η ∧ z s₂ ∈ switchingLine η := by
  have hshift : ∀ k : ℤ, ∀ t : ℝ, z (t + (k : ℝ) * T) = z t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
        intro t
        have heq : t + (((k : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((k : ℤ) : ℝ) * T) + T := by
          push_cast; ring
        rw [heq, hper, ih]
    | pred k ih =>
        intro t
        have heq : t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * T =
            (t - T) + ((-(k : ℤ) : ℤ) : ℝ) * T := by
          push_cast; ring
        rw [heq, ih (t - T), ← hper (t - T), sub_add_cancel]
  have modT : ∀ t : ℝ, ∃ r ∈ Set.Ico 0 T, z r = z t := by
    intro t
    let k : ℤ := ⌊t / T⌋
    let r : ℝ := t - (k : ℝ) * T
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · have hk : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
      have hmul : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp hk
      dsimp [r]; linarith
    · have hk : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have hmul : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hk
      dsimp [r]; linarith
    · have heq : r = t + ((-k : ℤ) : ℝ) * T := by dsimp [r]; push_cast; ring
      rw [heq, hshift (-k) t]
  obtain ⟨t₁', ht₁'⟩ := h1
  obtain ⟨t₂', ht₂'⟩ := h2
  obtain ⟨a, ha_ico, ha_eq⟩ := modT t₁'
  obtain ⟨b, hb_ico, hb_eq⟩ := modT t₂'
  have ha1 : z a ∈ piecewiseR1 η := ha_eq ▸ ht₁'
  have hb2 : z b ∈ piecewiseR2 η := hb_eq ▸ ht₂'
  let g : ℝ → ℝ := fun t ↦ density (z t) - η
  have hg_cont : Continuous g := (continuous_density.comp hcont).sub continuous_const
  have hga : g a < 0 := sub_neg.mpr (mem_piecewiseR1_density_iff.mp ha1)
  have hgb : 0 < g b := sub_pos.mpr (mem_piecewiseR2_density_iff.mp hb2)
  have hzero_Ioo : ∀ u v : ℝ, u < v → (g u < 0 ∧ 0 < g v ∨ 0 < g u ∧ g v < 0) →
      ∃ s ∈ Set.Ioo u v, z s ∈ switchingLine η := by
    intro u v huv hsign
    rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have himg : (0 : ℝ) ∈ Set.Icc (g u) (g v) := ⟨hu.le, hv.le⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc huv.le hg_cont.continuousOn himg
      have hsu : s ≠ u := fun h ↦ by rw [h] at hgs; linarith
      have hsv : s ≠ v := fun h ↦ by rw [h] at hgs; linarith
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 hsu.symm, lt_of_le_of_ne hs.2 hsv⟩, ?_⟩
      exact mem_switchingLine_density_iff.mpr (sub_eq_zero.mp hgs)
    · have himg : (0 : ℝ) ∈ Set.Icc (g v) (g u) := ⟨hv.le, hu.le⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' huv.le hg_cont.continuousOn himg
      have hsu : s ≠ u := fun h ↦ by rw [h] at hgs; linarith
      have hsv : s ≠ v := fun h ↦ by rw [h] at hgs; linarith
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 hsu.symm, lt_of_le_of_ne hs.2 hsv⟩, ?_⟩
      exact mem_switchingLine_density_iff.mpr (sub_eq_zero.mp hgs)
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨s₁, hs₁, hzs₁⟩ := hzero_Ioo a b hab (Or.inl ⟨hga, hgb⟩)
    have hgaT : g (a + T) < 0 := by simpa [g, hper a] using hga
    obtain ⟨s₂', hs₂', hzs₂'⟩ := hzero_Ioo b (a + T) (by linarith [hb_ico.2, ha_ico.1])
      (Or.inr ⟨hgb, hgaT⟩)
    rcases lt_trichotomy s₂' T with hs₂T | rfl | hTs₂
    · refine ⟨s₁, ⟨ha_ico.1.trans hs₁.1.le, hs₁.2.trans hb_ico.2⟩,
        s₂', ⟨hb_ico.1.trans hs₂'.1.le, hs₂T⟩, ?_, hzs₁, hzs₂'⟩
      exact ne_of_lt (hs₁.2.trans hs₂'.1)
    · have hz0 : z 0 ∈ switchingLine η := by
        rw [← hper 0, zero_add]
        exact hzs₂'
      refine ⟨s₁, ⟨ha_ico.1.trans hs₁.1.le, hs₁.2.trans hb_ico.2⟩,
        0, ⟨le_rfl, hT⟩, ?_, hzs₁, hz0⟩
      exact ne_of_gt (ha_ico.1.trans_lt hs₁.1)
    · let s₂ := s₂' - T
      have hs₂_ico : s₂ ∈ Set.Ico 0 T := ⟨by dsimp [s₂]; linarith,
        by dsimp [s₂]; linarith [hs₂'.2, ha_ico.2]⟩
      have hzs₂ : z s₂ ∈ switchingLine η := by
        have hper_s₂ : z (s₂ + T) = z s₂ := hper s₂
        have heq : s₂' = s₂ + T := (sub_add_cancel s₂' T).symm
        rw [heq, hper_s₂] at hzs₂'
        exact hzs₂'
      refine ⟨s₁, ⟨ha_ico.1.trans hs₁.1.le, hs₁.2.trans hb_ico.2⟩,
        s₂, hs₂_ico, ?_, hzs₁, hzs₂⟩
      have hs₂_lt : s₂ < a := by dsimp [s₂]; linarith [hs₂'.2]
      exact ne_of_gt (hs₂_lt.trans hs₁.1)
  · rw [mem_piecewiseR1_iff] at ha1
    rw [mem_piecewiseR2_iff] at hb2
    exact (lt_asymm ha1 hb2).elim
  · obtain ⟨s₁, hs₁, hzs₁⟩ := hzero_Ioo b a hba (Or.inr ⟨hgb, hga⟩)
    have hgbT : 0 < g (b + T) := by simpa [g, hper b] using hgb
    obtain ⟨s₂', hs₂', hzs₂'⟩ := hzero_Ioo a (b + T) (by linarith [ha_ico.2, hb_ico.1])
      (Or.inl ⟨hga, hgbT⟩)
    rcases lt_trichotomy s₂' T with hs₂T | rfl | hTs₂
    · refine ⟨s₁, ⟨hb_ico.1.trans hs₁.1.le, hs₁.2.trans ha_ico.2⟩,
        s₂', ⟨ha_ico.1.trans hs₂'.1.le, hs₂T⟩, ?_, hzs₁, hzs₂'⟩
      exact ne_of_lt (hs₁.2.trans hs₂'.1)
    · have hz0 : z 0 ∈ switchingLine η := by
        rw [← hper 0, zero_add]
        exact hzs₂'
      refine ⟨s₁, ⟨hb_ico.1.trans hs₁.1.le, hs₁.2.trans ha_ico.2⟩,
        0, ⟨le_rfl, hT⟩, ?_, hzs₁, hz0⟩
      exact ne_of_gt (hb_ico.1.trans_lt hs₁.1)
    · let s₂ := s₂' - T
      have hs₂_ico : s₂ ∈ Set.Ico 0 T := ⟨by dsimp [s₂]; linarith,
        by dsimp [s₂]; linarith [hs₂'.2, hb_ico.2]⟩
      have hzs₂ : z s₂ ∈ switchingLine η := by
        have hper_s₂ : z (s₂ + T) = z s₂ := hper s₂
        have heq : s₂' = s₂ + T := (sub_add_cancel s₂' T).symm
        rw [heq, hper_s₂] at hzs₂'
        exact hzs₂'
      refine ⟨s₁, ⟨hb_ico.1.trans hs₁.1.le, hs₁.2.trans ha_ico.2⟩,
        s₂, hs₂_ico, ?_, hzs₁, hzs₂⟩
      have hs₂_lt : s₂ < b := by dsimp [s₂]; linarith [hs₂'.2]
      exact ne_of_gt (hs₂_lt.trans hs₁.1)

end LinearFlowAndNonexistence

end Papers.arxiv_2406_00646

