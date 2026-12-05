module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.BackwardEuler
public import Papers.arxiv_2406_14317.SpaceTime
public import Papers.arxiv_2406_14317.SparseBackwardEuler
public import Papers.arxiv_2406_14317.SparseSpaceTime

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Non-Vacuity Witnesses and §2.3.2 CFL Counterexample & Repair

Constructs a concrete periodic `2 × 2` Cartesian `P¹` DGSEM mesh (`periodicQuadMesh2x2`) on
`[0, 2]²` together with 2D inviscid Burgers flux (`burgersFlux2D`), square entropy pair
(`halfSq`, `burgersSquareEntropyFlux`), Rusanov interface flux (`rusanovInterfaceFlux2D`), and
non-constant initial data (`nonconstUPrev`) to establish:

- **Joint space-time non-vacuity (`nonvacuity_spaceTime_exist_uniq_and_entropy`)**: unconditional
  existence, uniqueness, and global smooth/Kružkov entropy stability for `periodicQuadMesh2x2`.
- **Joint backward Euler non-vacuity (`nonvacuity_backwardEuler_exist_uniq_and_entropy`)**:
  unconditional existence, uniqueness, global smooth/Kružkov entropy stability, and halved
  square-entropy / central-flux well-posedness and entropy stability for `periodicQuadMesh2x2`.
- **§2.3.2 Case-1 counterexample (`interfaceFlux_cfl_alpha_ge_Lf_counterexample`,
  `not_threePointStep_mem_Icc_of_alpha_ge_Lf`)**: explicit counterexample showing that the literal
  `α ≥ L_f` threshold stated at §2.3.2 (L527–537) fails for Rusanov flux (`f = 0`, `L_f = 0`,
  `L₁ = L₂ = 1 / 2`, `α = 1 / 4 ≥ L_f`, giving `threePointStep = -1 ∉ [0, 1]`).
- **§2.3.2 sharp CFL repair (`interfaceFlux_sharp_cfl_repair`)**: under the sharp threshold
  `(L₁ + L₂) / 2 ≤ α` (`0 < α`), the three-point update preserves `[m, M]` and satisfies both the
  convex entropy inequality and Kružkov's entropy inequality.

All theorems rely only on standard Lean axioms.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - Section 2.3.2 `eq:MPP_interface_flux`–`eq:ES_interface_flux` (L527–539) [Case-1 CFL repair],
  - Section 3 Theorems 3.2 & 3.4 and Remarks (L591–804) [concrete `2 × 2` periodic witness],
  - Section 4 Theorem 4.2 & Theorem 4.4 (L878–998) [concrete `2 × 2` periodic witness].
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Topology
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

/-! ### 1. Concrete Periodic 2×2 Cartesian P¹ DGSEM Mesh -/

section PeriodicMesh

/-- Periodic neighbor pairing on a `2 × 2` Cartesian grid indexed by `Fin 2 × Fin 2` at `p = 1`.
-/
def periodicQuadOpp :
    (Fin 2 × Fin 2) × EdgeSide × Fin 2 → (Fin 2 × Fin 2) × EdgeSide × Fin 2
  | (κ, .left, k) => ((κ.1 - 1, κ.2), .right, k)
  | (κ, .right, k) => ((κ.1 + 1, κ.2), .left, k)
  | (κ, .bottom, k) => ((κ.1, κ.2 - 1), .top, k)
  | (κ, .top, k) => ((κ.1, κ.2 + 1), .bottom, k)

@[simp, grind =]
theorem periodicQuadOpp_left (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadOpp (κ, .left, k) = ((κ.1 - 1, κ.2), .right, k) := by rfl

@[simp, grind =]
theorem periodicQuadOpp_right (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadOpp (κ, .right, k) = ((κ.1 + 1, κ.2), .left, k) := by rfl

@[simp, grind =]
theorem periodicQuadOpp_bottom (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadOpp (κ, .bottom, k) = ((κ.1, κ.2 - 1), .top, k) := by rfl

@[simp, grind =]
theorem periodicQuadOpp_top (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadOpp (κ, .top, k) = ((κ.1, κ.2 + 1), .bottom, k) := by rfl

/-- Unit outward face normal on the `2 × 2` Cartesian grid. -/
def periodicQuadNormal : (Fin 2 × Fin 2) → EdgeSide → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | _, .left, _ => !₂[-1, 0]
  | _, .right, _ => !₂[1, 0]
  | _, .bottom, _ => !₂[0, -1]
  | _, .top, _ => !₂[0, 1]

@[simp, grind =]
theorem periodicQuadNormal_left (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadNormal κ .left k = !₂[-1, 0] := by rfl

@[simp, grind =]
theorem periodicQuadNormal_right (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadNormal κ .right k = !₂[1, 0] := by rfl

@[simp, grind =]
theorem periodicQuadNormal_bottom (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadNormal κ .bottom k = !₂[0, -1] := by rfl

@[simp, grind =]
theorem periodicQuadNormal_top (κ : Fin 2 × Fin 2) (k : Fin 2) :
    periodicQuadNormal κ .top k = !₂[0, 1] := by rfl

/-- Half-open unit square physical cell `[(κ.1 : ℝ), κ.1 + 1) × [(κ.2 : ℝ), κ.2 + 1)` in `ℝ²`.
-/
def periodicQuadCell (κ : Fin 2 × Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x : EuclideanSpace ℝ (Fin 2) |
    (κ.1 : ℝ) ≤ x 0 ∧ x 0 < (κ.1 : ℝ) + 1 ∧ (κ.2 : ℝ) ≤ x 1 ∧ x 1 < (κ.2 : ℝ) + 1 }

theorem periodicQuadCell_def (κ : Fin 2 × Fin 2) :
    periodicQuadCell κ =
      { x : EuclideanSpace ℝ (Fin 2) |
        (κ.1 : ℝ) ≤ x 0 ∧ x 0 < (κ.1 : ℝ) + 1 ∧ (κ.2 : ℝ) ≤ x 1 ∧ x 1 < (κ.2 : ℝ) + 1 } := by
  rfl

@[simp, grind =]
theorem mem_periodicQuadCell_iff (κ : Fin 2 × Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ periodicQuadCell κ ↔
      (κ.1 : ℝ) ≤ x 0 ∧ x 0 < (κ.1 : ℝ) + 1 ∧ (κ.2 : ℝ) ≤ x 1 ∧ x 1 < (κ.2 : ℝ) + 1 := by
  rfl

/-- Element barycenter `((κ.1 : ℝ) + 1 / 2, (κ.2 : ℝ) + 1 / 2)` on the `2 × 2` Cartesian grid. -/
noncomputable def periodicQuadBarycenter (κ : Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(κ.1 : ℝ) + 1 / 2, (κ.2 : ℝ) + 1 / 2]

theorem periodicQuadBarycenter_def (κ : Fin 2 × Fin 2) :
    periodicQuadBarycenter κ = !₂[(κ.1 : ℝ) + 1 / 2, (κ.2 : ℝ) + 1 / 2] := by rfl

@[simp, grind =]
theorem periodicQuadBarycenter_apply (κ : Fin 2 × Fin 2) :
    periodicQuadBarycenter κ = !₂[(κ.1 : ℝ) + 1 / 2, (κ.2 : ℝ) + 1 / 2] := by rfl

private lemma periodicQuadCell_measurable (κ : Fin 2 × Fin 2) :
    MeasurableSet (periodicQuadCell κ) := by
  rw [periodicQuadCell_def]
  have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter (measurableSet_lt h1 measurable_const)))

private lemma periodicQuadCell_disjoint :
    Pairwise (fun κ₁ κ₂ ↦ Disjoint (periodicQuadCell κ₁) (periodicQuadCell κ₂)) := by
  intro κ₁ κ₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_periodicQuadCell_iff] at hx₁ hx₂
  fin_cases κ₁ <;> fin_cases κ₂ <;> simp_all <;> linarith

private lemma periodicQuadCell_subset_ball (κ : Fin 2 × Fin 2) :
    periodicQuadCell κ ⊆ Metric.ball (periodicQuadBarycenter κ) 2 := by
  intro x hx
  rw [mem_periodicQuadCell_iff] at hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖x - periodicQuadBarycenter κ‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, periodicQuadBarycenter_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx0 : (x 0 - ((κ.1 : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2.1]
    have hx1 : (x 1 - ((κ.2 : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by nlinarith [hx.2.2.1, hx.2.2.2]
    linarith
  nlinarith [norm_nonneg (x - periodicQuadBarycenter κ)]

private lemma periodicQuadCell_subset_opp_ball (κ₁ κ₂ : Fin 2 × Fin 2) :
    periodicQuadCell κ₁ ⊆ Metric.ball (periodicQuadBarycenter κ₂) (2 * 2) := by
  intro x hx
  rw [mem_periodicQuadCell_iff] at hx
  rw [Metric.mem_ball, dist_eq_norm]
  have h01 : (κ₁.1 : ℝ) = 0 ∨ (κ₁.1 : ℝ) = 1 := by fin_cases κ₁ <;> simp
  have h02 : (κ₁.2 : ℝ) = 0 ∨ (κ₁.2 : ℝ) = 1 := by fin_cases κ₁ <;> simp
  have g01 : (κ₂.1 : ℝ) = 0 ∨ (κ₂.1 : ℝ) = 1 := by fin_cases κ₂ <;> simp
  have g02 : (κ₂.2 : ℝ) = 0 ∨ (κ₂.2 : ℝ) = 1 := by fin_cases κ₂ <;> simp
  have hsq : ‖x - periodicQuadBarycenter κ₂‖ ^ 2 < (2 * 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, periodicQuadBarycenter_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx0 : (x 0 - ((κ₂.1 : ℝ) + 1 / 2)) ^ 2 ≤ 9 / 4 := by
      rcases h01 with h | h <;> rcases g01 with g | g <;> nlinarith [hx.1, hx.2.1]
    have hx1 : (x 1 - ((κ₂.2 : ℝ) + 1 / 2)) ^ 2 ≤ 9 / 4 := by
      rcases h02 with h | h <;> rcases g02 with g | g <;> nlinarith [hx.2.2.1, hx.2.2.2]
    linarith
  nlinarith [norm_nonneg (x - periodicQuadBarycenter κ₂)]

private lemma periodicQuadCell_volume_eq (κ : Fin 2 × Fin 2) :
    MeasureTheory.volume (periodicQuadCell κ) =
      ENNReal.ofReal (∑ i : Fin 2, ∑ j : Fin 2,
        gllRefWeights 1 i * gllRefWeights 1 j * (1 / 4 : ℝ)) := by
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
      gllRefWeights 1 i * gllRefWeights 1 j * (1 / 4 : ℝ)) = 1 := by
    calc ∑ i : Fin 2, ∑ j : Fin 2, gllRefWeights 1 i * gllRefWeights 1 j * (1 / 4 : ℝ)
        = (∑ i : Fin 2, ∑ j : Fin 2, gllRefWeights 1 i * gllRefWeights 1 j) * (1 / 4 : ℝ) := by
            simp_rw [Finset.sum_mul]
      _ = ((∑ i : Fin 2, gllRefWeights 1 i) * ∑ j : Fin 2, gllRefWeights 1 j) * (1 / 4 : ℝ) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * 2 * (1 / 4 : ℝ) := by rw [sum_gllRefWeights (le_refl 1)]
      _ = 1 := by norm_num
  rw [hsum, ENNReal.ofReal_one]
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun m : Fin 2 ↦
    if m = 0 then Set.Ico (κ.1 : ℝ) ((κ.1 : ℝ) + 1)
    else Set.Ico (κ.2 : ℝ) ((κ.2 : ℝ) + 1))
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' (periodicQuadCell κ) = box := by
    ext y
    simp only [Set.mem_preimage, mem_periodicQuadCell_iff, MeasurableEquiv.coe_toLp,
      box, Set.mem_univ_pi]
    constructor
    · intro hy m
      fin_cases m
      · exact ⟨hy.1, hy.2.1⟩
      · exact ⟨hy.2.2.1, hy.2.2.2⟩
    · intro hy
      have h0 := hy 0
      have h1 := hy 1
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, Set.mem_Ico] at h0 h1
      exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hvol_pre := hmp.measure_preimage (periodicQuadCell_measurable κ).nullMeasurableSet
  dsimp only [MeasurableEquiv.symm_symm] at hvol_pre
  rw [hpre] at hvol_pre
  rw [← hvol_pre]
  change MeasureTheory.volume box = 1
  rw [volume_pi_pi, Fin.prod_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.ofReal_one, mul_one]

/-- Concrete non-degenerate periodic `2 × 2` Cartesian `P¹` DGSEM mesh on `[0, 2]²` with
`h = 2`, `β = 1 / 4`, `jac = 1 / 4`, and `faceJac = 1 / 2`. -/
noncomputable def periodicQuadMesh2x2 : DGSEMMesh (Fin 2 × Fin 2) 1 where
  hp := le_rfl
  h := 2
  h_pos := by norm_num
  β := 1 / 4
  β_pos := by norm_num
  jac := fun _ _ _ ↦ 1 / 4
  nXi := fun _ _ _ _ ↦ !₂[1 / 2, 0]
  nEta := fun _ _ _ _ ↦ !₂[0, 1 / 2]
  faceJac := fun _ _ _ ↦ 1 / 2
  faceNormal := periodicQuadNormal
  faceNormal_norm := fun κ e k ↦ by
    cases e <;> rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> simp
  opp := periodicQuadOpp
  opp_involutive := fun ⟨⟨a, b⟩, e, k⟩ ↦ by cases e <;> simp
  opp_faceJac := fun κ e k ↦ by cases e <;> rfl
  opp_faceNormal := fun κ e k ↦ by
    cases e <;> ext m <;> fin_cases m <;> simp
  opp_weight := fun κ e k ↦ by cases e <;> rfl
  nXi_symm := fun _ _ _ _ ↦ rfl
  nEta_symm := fun _ _ _ _ ↦ rfl
  metric_id := fun κ i j ↦ by
    rw [← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul,
      ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul, add_zero]
  link_right := fun κ j ↦ by ext m; fin_cases m <;> simp
  link_left := fun κ j ↦ by ext m; fin_cases m <;> simp
  link_top := fun κ i ↦ by ext m; fin_cases m <;> simp
  link_bottom := fun κ i ↦ by ext m; fin_cases m <;> simp
  jac_lower := fun _ _ _ ↦ by norm_num
  faceJac_pos := fun _ _ _ ↦ by norm_num
  faceJac_upper := fun _ _ _ ↦ by norm_num
  nXi_pos := fun _ _ _ _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  nXi_upper := fun _ _ _ _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp; norm_num
  nEta_pos := fun _ _ _ _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  nEta_upper := fun _ _ _ _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp; norm_num
  cell := periodicQuadCell
  barycenter := periodicQuadBarycenter
  cell_measurable := periodicQuadCell_measurable
  cell_disjoint := periodicQuadCell_disjoint
  cell_subset_ball := periodicQuadCell_subset_ball
  opp_cell_subset_ball := fun κ e k ↦ periodicQuadCell_subset_opp_ball _ κ
  cell_volume_eq := periodicQuadCell_volume_eq

end PeriodicMesh

/-! ### 2. Concrete 2D Burgers / Rusanov Data and Joint Non-Vacuity Witness -/

section BurgersWitness

/-- 2D inviscid Burgers physical flux `f(u) = (u² / 2, 0)`. -/
noncomputable def burgersFlux2D (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u ^ 2 / 2, 0]

theorem burgersFlux2D_def :
    burgersFlux2D = fun u : ℝ ↦ (!₂[u ^ 2 / 2, 0] : EuclideanSpace ℝ (Fin 2)) := by rfl

@[simp, grind =]
theorem burgersFlux2D_apply (u : ℝ) :
    burgersFlux2D u = (!₂[u ^ 2 / 2, 0] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- `burgersFlux2D` has directional Lipschitz constant `Lf = 1` on `[0, 1]`. -/
theorem isFluxLipschitzOn_burgersFlux2D : IsFluxLipschitzOn burgersFlux2D 0 1 1 := by
  rw [isFluxLipschitzOn_iff]
  refine ⟨zero_le_one, fun uL huL uR huR n hn ↦ ?_⟩
  have hnorm : ‖burgersFlux2D uR - burgersFlux2D uL‖ ≤ 1 * |uR - uL| := by
    have hsq : ‖burgersFlux2D uR - burgersFlux2D uL‖ ^ 2 = ((uR + uL) / 2 * (uR - uL)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, burgersFlux2D_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      ring
    have habs : ((uR + uL) / 2) ^ 2 ≤ 1 := by nlinarith [huL.1, huL.2, huR.1, huR.2]
    have hprod : ((uR + uL) / 2 * (uR - uL)) ^ 2 ≤ (1 * |uR - uL|) ^ 2 := by
      rw [mul_pow, one_mul, sq_abs]
      exact (mul_le_mul_of_nonneg_right habs (sq_nonneg _)).trans_eq (one_mul _)
    nlinarith [norm_nonneg (burgersFlux2D uR - burgersFlux2D uL), abs_nonneg (uR - uL)]
  calc |⟪burgersFlux2D uR - burgersFlux2D uL, n⟫_ℝ|
      ≤ ‖burgersFlux2D uR - burgersFlux2D uL‖ * ‖n‖ := abs_real_inner_le_norm _ _
    _ = ‖burgersFlux2D uR - burgersFlux2D uL‖ := by rw [hn, mul_one]
    _ ≤ 1 * |uR - uL| := hnorm

/-- Square entropy flux `q(u) = (u³ / 3, 0)` associated with `(burgersFlux2D, halfSq)`. -/
noncomputable def burgersSquareEntropyFlux (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u ^ 3 / 3, 0]

theorem burgersSquareEntropyFlux_def :
    burgersSquareEntropyFlux = fun u : ℝ ↦ (!₂[u ^ 3 / 3, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rfl

@[simp, grind =]
theorem burgersSquareEntropyFlux_apply (u : ℝ) :
    burgersSquareEntropyFlux u = (!₂[u ^ 3 / 3, 0] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- `(halfSq, burgersSquareEntropyFlux)` is a smooth convex entropy pair for `burgersFlux2D` on
`[0, 1]`. -/
theorem burgersSquareEntropyPair :
    IsSmoothEntropyPair burgersFlux2D 0 1 halfSq burgersSquareEntropyFlux := by
  have hϑ := isStrictConvexEntropy_halfSq
  rw [isStrictConvexEntropy_iff] at hϑ
  rw [isSmoothEntropyPair_iff]
  refine ⟨hϑ.1, fun u _ ↦ (hϑ.2 u).le, fun a _ b _ ↦ ?_⟩
  have hd1 : ∀ u : ℝ, deriv halfSq u = u := fun u ↦ by
    rw [← entropyVar_apply, entropyVar_halfSq]
  have hd2 : ∀ u : ℝ, deriv (deriv halfSq) u = 1 := fun u ↦ by
    rw [show deriv halfSq = id from funext hd1]; simp
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hflux_eq : ∀ w : ℝ, deriv (deriv halfSq) w • burgersFlux2D w = (w ^ 2 / 2) • e₀ :=
    fun w ↦ by
      rw [hd2 w, one_smul]
      ext m; fin_cases m <;> simp [e₀]
  have hint_eq : ∫ w in a..b, deriv (deriv halfSq) w • burgersFlux2D w =
      ((b ^ 3 / 6) - (a ^ 3 / 6)) • e₀ := by
    rw [intervalIntegral.integral_congr fun w _ ↦ hflux_eq w]
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun w : ℝ ↦ (w ^ 3 / 6) • e₀) ((x ^ 2 / 2) • e₀) x := fun x _ ↦
      (((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)).smul_const e₀
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun w : ℝ ↦ (w ^ 2 / 2) • e₀).intervalIntegrable a b),
      sub_smul]
  rw [hd1 b, hd1 a, hint_eq]
  ext m; fin_cases m <;> simp [e₀]; ring

/-- Rusanov interface numerical flux for `burgersFlux2D` with wave speed bound `α = 1`. -/
noncomputable def rusanovInterfaceFlux2D : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
  rusanovDirFlux burgersFlux2D 1

theorem rusanovInterfaceFlux2D_def :
    rusanovInterfaceFlux2D = rusanovDirFlux burgersFlux2D 1 := by rfl

@[simp, grind =]
theorem rusanovInterfaceFlux2D_apply (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    rusanovInterfaceFlux2D uL uR n = rusanovDirFlux burgersFlux2D 1 uL uR n := by rfl

/-- `rusanovInterfaceFlux2D` satisfies `IsMonotoneInterfaceFlux burgersFlux2D 0 1 1 1`. -/
theorem isMonotoneInterfaceFlux_rusanovInterfaceFlux2D :
    IsMonotoneInterfaceFlux burgersFlux2D 0 1 1 1 rusanovInterfaceFlux2D := by
  have hLip : LipschitzOnWith 1 burgersFlux2D (Set.Icc 0 1) := by
    have h := (isFluxLipschitzOn_iff_lipschitzOnWith.mp isFluxLipschitzOn_burgersFlux2D).2
    simpa using h
  have hSc : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
      IsMonotoneConservativeFlux burgersFlux2D rusanovInterfaceFlux2D 0 1 1 1 n := fun n hn ↦ by
    simpa [rusanovInterfaceFlux2D_def] using
      isMonotoneConservativeFlux_rusanovDirFlux hLip hn
  rw [isMonotoneInterfaceFlux_iff]
  exact ⟨zero_le_one, zero_le_one,
    fun u hu n hn ↦ (hSc n hn).consistent hu,
    fun uL huL uR huR n hn ↦ (hSc n hn).conservative huL huR,
    fun n hn uR huR u₁ h1 u₂ h2 hle ↦ (hSc n hn).mono_left h1 h2 huR hle,
    fun n hn uL huL u₁ h1 u₂ h2 hle ↦ (hSc n hn).anti_right huL h1 h2 hle,
    fun n hn u₁ h1 u₂ h2 uR huR ↦ (hSc n hn).lip_left h1 h2 huR,
    fun n hn uL huL u₁ h1 u₂ h2 ↦ (hSc n hn).lip_right huL h1 h2⟩

/-- Non-constant initial state on `periodicQuadMesh2x2` taking values `0` on the left column
(`κ.1 = 0`) and `1` on the right column (`κ.1 = 1`). -/
def nonconstUPrev (κ : Fin 2 × Fin 2) (_ _ : Fin 2) : ℝ :=
  if κ.1 = 0 then 0 else 1

theorem nonconstUPrev_def :
    nonconstUPrev = fun (κ : Fin 2 × Fin 2) (_ _ : Fin 2) ↦
      if κ.1 = 0 then (0 : ℝ) else 1 := by rfl

@[simp, grind =]
theorem nonconstUPrev_apply (κ : Fin 2 × Fin 2) (i j : Fin 2) :
    nonconstUPrev κ i j = if κ.1 = 0 then 0 else 1 := by rfl

theorem nonconstUPrev_mem_Icc (κ : Fin 2 × Fin 2) (i j : Fin 2) :
    nonconstUPrev κ i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [nonconstUPrev_apply]; split_ifs <;> norm_num

theorem nonconstUPrev_nonconst :
    nonconstUPrev (0, 0) 0 0 ≠ nonconstUPrev (1, 0) 0 0 := by
  simp

/-- **Joint Non-Vacuity Theorem (Space-Time DGSEM)**: on the concrete `2 × 2` periodic mesh
`periodicQuadMesh2x2` with 2D inviscid Burgers flux, Rusanov interface flux, square entropy
`halfSq`, non-constant initial data `nonconstUPrev`, `dt = 1`, `d = 4 * maxOffDiagDiffRatio 1`,
and `dn = 2 * maxOffDiagDiffRatio 1`, a unique `[0, 1]`-valued space-time solution exists and
satisfies both global smooth square-entropy stability and global Kružkov entropy stability for
every threshold `Kval : ℝ`. -/
theorem nonvacuity_spaceTime_exist_uniq_and_entropy :
    let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 4 * maxOffDiagDiffRatio 1
    let dn : ℝ := 2 * maxOffDiagDiffRatio 1
    (∃! U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc (0 : ℝ) 1) ∧
        IsSpaceTimeDGSEMSolution periodicQuadMesh2x2 1 burgersFlux2D
          (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D (ecTimeFlux halfSq)
          1 dn d nonconstUPrev U) ∧
    (∀ U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc (0 : ℝ) 1) →
      IsSpaceTimeDGSEMSolution periodicQuadMesh2x2 1 burgersFlux2D
        (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D (ecTimeFlux halfSq)
        1 dn d nonconstUPrev U →
      (∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
          dgsemCellAverage periodicQuadMesh2x2 κ
            (fun κ' i j ↦ halfSq (U κ' i j (Fin.last 1))) ≤
        ∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
          dgsemCellAverage periodicQuadMesh2x2 κ
            (fun κ' i j ↦ halfSq (nonconstUPrev κ' i j))) ∧
      (∀ Kval : ℝ,
        ∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
            dgsemCellAverage periodicQuadMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last 1))) ≤
          ∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
            dgsemCellAverage periodicQuadMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (nonconstUPrev κ' i j)))) := by
  intro d dn
  have hLu_le : entropyRatioBound halfSq 0 1 ≤ 1 := entropyRatioBound_halfSq_le_one 0 1
  have hd : ∀ κ, 4 * 1 * entropyRatioBound halfSq 0 1 * maxOffDiagDiffRatio 1 ≤ d κ :=
    fun κ ↦ by
      calc 4 * 1 * entropyRatioBound halfSq 0 1 * maxOffDiagDiffRatio 1
          ≤ 4 * 1 * 1 * maxOffDiagDiffRatio 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by norm_num))
              (maxOffDiagDiffRatio_nonneg 1)
        _ = d κ := by dsimp only [d]; ring
  have hdn : 2 * entropyRatioBound halfSq 0 1 * maxOffDiagDiffRatio 1 ≤ dn := by
    calc 2 * entropyRatioBound halfSq 0 1 * maxOffDiagDiffRatio 1
        ≤ 2 * 1 * maxOffDiagDiffRatio 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by norm_num))
            (maxOffDiagDiffRatio_nonneg 1)
      _ = dn := by dsimp only [dn]; ring
  refine ⟨existsUnique_spaceTimeDGSEMSolution periodicQuadMesh2x2 le_rfl
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_lt_one d hd hdn nonconstUPrev
      nonconstUPrev_mem_Icc,
    fun U hU_mem hSol ↦ ⟨spaceTimeDGSEMSolution_entropy_ineq_global periodicQuadMesh2x2 le_rfl
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D burgersSquareEntropyPair zero_le_one
      d hd hdn nonconstUPrev_mem_Icc hU_mem hSol, fun Kval ↦
    spaceTimeDGSEMSolution_kruzkov_ineq_global periodicQuadMesh2x2 le_rfl
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_le_one d hd hdn nonconstUPrev_mem_Icc
      hU_mem hSol Kval⟩⟩

/-- **Joint Non-Vacuity Theorem (Backward Euler DGSEM)**: on the concrete `2 × 2` periodic mesh
`periodicQuadMesh2x2` with 2D inviscid Burgers flux, Rusanov interface flux, square entropy
`halfSq`, non-constant initial data `nonconstUPrev`, `dt = 1`, `d = 4 * maxOffDiagDiffRatio 1`,
and the halved threshold `dHalf = 2 * maxOffDiagDiffRatio 1`:
1. A unique `[0, 1]`-valued backward Euler EC solution exists under `d` and satisfies both global
   smooth square-entropy stability and global Kružkov entropy stability for every `Kval : ℝ`.
2. Under the halved threshold `dHalf` (`rk:square_entropy2`), a unique `[0, 1]`-valued backward
   Euler EC solution exists and satisfies the cellwise square-entropy inequality.
3. Under `dHalf` with the non-EC central symmetric flux `centralFlux burgersFlux2D` (Section 3
   remark, L797–799), a unique `[0, 1]`-valued solution exists and satisfies the cellwise
   square-entropy inequality. -/
theorem nonvacuity_backwardEuler_exist_uniq_and_entropy :
    let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 4 * maxOffDiagDiffRatio 1
    let dHalf : Fin 2 × Fin 2 → ℝ := fun _ ↦ 2 * maxOffDiagDiffRatio 1
    (∃! U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) ∧
        IsBackwardEulerDGSEMSolution periodicQuadMesh2x2 burgersFlux2D
          (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D 1 d nonconstUPrev U) ∧
    (∀ U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) →
      IsBackwardEulerDGSEMSolution periodicQuadMesh2x2 burgersFlux2D
        (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D 1 d nonconstUPrev U →
      (∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
          dgsemCellAverage periodicQuadMesh2x2 κ (fun κ' i j ↦ halfSq (U κ' i j)) ≤
        ∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
          dgsemCellAverage periodicQuadMesh2x2 κ (fun κ' i j ↦ halfSq (nonconstUPrev κ' i j))) ∧
      (∀ Kval : ℝ,
        ∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
            dgsemCellAverage periodicQuadMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
          ∑ κ : Fin 2 × Fin 2, dgsemCellMeasure periodicQuadMesh2x2 κ *
            dgsemCellAverage periodicQuadMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (nonconstUPrev κ' i j)))) ∧
    ((∃! U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) ∧
        IsBackwardEulerDGSEMSolution periodicQuadMesh2x2 burgersFlux2D
          (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D 1 dHalf nonconstUPrev U) ∧
      ∀ U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
        (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) →
        IsBackwardEulerDGSEMSolution periodicQuadMesh2x2 burgersFlux2D
          (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D 1 dHalf nonconstUPrev U →
        ∀ κ : Fin 2 × Fin 2,
          dgsemCellAverage periodicQuadMesh2x2 κ (fun κ' i j ↦ halfSq (U κ' i j)) ≤
            dgsemCellAverage periodicQuadMesh2x2 κ (fun κ' i j ↦ halfSq (nonconstUPrev κ' i j)) -
              (1 / dgsemCellMeasure periodicQuadMesh2x2 κ) *
                ∑ e : EdgeSide, ∑ k : Fin 2,
                  gllRefWeights 1 k * periodicQuadMesh2x2.faceJac κ e k *
                    numericalEntropyFlux burgersFlux2D burgersSquareEntropyFlux
                      rusanovInterfaceFlux2D halfSq 0 1
                      (U κ (edgeNode 1 e k).1 (edgeNode 1 e k).2)
                      (outerTrace periodicQuadMesh2x2 U κ e k)
                      (periodicQuadMesh2x2.faceNormal κ e k)) ∧
    ((∃! U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) ∧
        IsBackwardEulerDGSEMSolution periodicQuadMesh2x2 burgersFlux2D
          (centralFlux burgersFlux2D) rusanovInterfaceFlux2D 1 dHalf nonconstUPrev U) ∧
      ∀ U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
        (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) →
        IsBackwardEulerDGSEMSolution periodicQuadMesh2x2 burgersFlux2D
          (centralFlux burgersFlux2D) rusanovInterfaceFlux2D 1 dHalf nonconstUPrev U →
        ∀ κ : Fin 2 × Fin 2,
          dgsemCellAverage periodicQuadMesh2x2 κ (fun κ' i j ↦ halfSq (U κ' i j)) ≤
            dgsemCellAverage periodicQuadMesh2x2 κ (fun κ' i j ↦ halfSq (nonconstUPrev κ' i j)) -
              (1 / dgsemCellMeasure periodicQuadMesh2x2 κ) *
                ∑ e : EdgeSide, ∑ k : Fin 2,
                  gllRefWeights 1 k * periodicQuadMesh2x2.faceJac κ e k *
                    numericalEntropyFlux burgersFlux2D burgersSquareEntropyFlux
                      rusanovInterfaceFlux2D halfSq 0 1
                      (U κ (edgeNode 1 e k).1 (edgeNode 1 e k).2)
                      (outerTrace periodicQuadMesh2x2 U κ e k)
                      (periodicQuadMesh2x2.faceNormal κ e k)) := by
  intro d dHalf
  have hLu_le : entropyRatioBound halfSq 0 1 ≤ 1 := entropyRatioBound_halfSq_le_one 0 1
  have hd : ∀ κ, 4 * 1 * entropyRatioBound halfSq 0 1 * maxOffDiagDiffRatio 1 ≤ d κ :=
    fun κ ↦ by
      calc 4 * 1 * entropyRatioBound halfSq 0 1 * maxOffDiagDiffRatio 1
          ≤ 4 * 1 * 1 * maxOffDiagDiffRatio 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by norm_num))
              (maxOffDiagDiffRatio_nonneg 1)
        _ = d κ := by dsimp only [d]; ring
  have hdHalf : ∀ κ, 2 * 1 * maxOffDiagDiffRatio 1 ≤ dHalf κ := fun κ ↦ by
    dsimp only [dHalf]; ring_nf; rfl
  have hSq := backwardEuler_squareEntropy_threshold periodicQuadMesh2x2
    isFluxLipschitzOn_burgersFlux2D isMonotoneInterfaceFlux_rusanovInterfaceFlux2D
    zero_lt_one dHalf hdHalf nonconstUPrev nonconstUPrev_mem_Icc
  have hCent := backwardEuler_centralFlux_existUnique_and_es periodicQuadMesh2x2
    isFluxLipschitzOn_burgersFlux2D isMonotoneInterfaceFlux_rusanovInterfaceFlux2D
    zero_lt_one dHalf hdHalf nonconstUPrev nonconstUPrev_mem_Icc
  refine ⟨existsUnique_backwardEulerDGSEMSolution periodicQuadMesh2x2
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_lt_one d hd nonconstUPrev
      nonconstUPrev_mem_Icc,
    fun U hU_mem hSol ↦ ⟨backwardEulerDGSEMSolution_entropy_ineq_global periodicQuadMesh2x2
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D burgersSquareEntropyPair zero_lt_one
      d hd nonconstUPrev_mem_Icc hU_mem hSol, fun Kval ↦
    backwardEulerDGSEMSolution_kruzkov_ineq_global periodicQuadMesh2x2
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_lt_one d hd nonconstUPrev_mem_Icc
      hU_mem hSol Kval⟩,
    ⟨hSq.1, fun U hU_mem hSol κ ↦ hSq.2 U hU_mem hSol halfSq burgersSquareEntropyFlux
      burgersSquareEntropyPair κ⟩,
    ⟨hCent.1, fun U hU_mem hSol κ ↦ hCent.2 U hU_mem hSol halfSq burgersSquareEntropyFlux
      burgersSquareEntropyPair κ⟩⟩

end BurgersWitness

/-! ### 3. Section 2.3.2 Case-1 CFL Counterexample and Sharp Repair -/

section InterfaceCFLRepair

/-- **Section 2.3.2 Case-1 Counterexample (`arXiv:2406.14317`, L527–537)**: for the zero physical
flux `f = 0` (`Lf = 0` on `[0, 1]`) and the Rusanov interface flux `rusanovDirFlux f 1`
(`L₁ = L₂ = 1 / 2`, so `L₁ + L₂ = 1 ≥ Lf`), choosing `α = 1 / 4 ≥ Lf` violates the invariant
domain `[0, 1]`: `threePointStep (rusanovDirFlux f 1) 0 1 0 e₀ (1 / 4) = -1 ∉ [0, 1]`. -/
theorem interfaceFlux_cfl_alpha_ge_Lf_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ‖e₀‖ = 1 ∧
      IsFluxLipschitzOn f 0 1 0 ∧
      IsMonotoneInterfaceFlux f 0 1 (1 / 2) (1 / 2) (rusanovDirFlux f 1) ∧
      (0 : ℝ) ≤ 1 / 4 ∧
      threePointStep (rusanovDirFlux f 1) 0 1 0 e₀ (1 / 4) = -1 ∧
      threePointStep (rusanovDirFlux f 1) 0 1 0 e₀ (1 / 4) ∉ Set.Icc (0 : ℝ) 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e₀, PiLp.single_apply]
    nlinarith [norm_nonneg e₀]
  have hf_lip : IsFluxLipschitzOn f 0 1 0 := by
    rw [isFluxLipschitzOn_iff]
    exact ⟨le_rfl, fun uL _ uR _ n _ ↦ by simp [f]⟩
  have hMono : IsMonotoneInterfaceFlux f 0 1 (1 / 2) (1 / 2) (rusanovDirFlux f 1) := by
    have hLip : LipschitzOnWith 0 f (Set.Icc 0 1) :=
      lipschitzOnWith_iff_norm_sub_le.mpr fun _ _ _ _ ↦ by simp [f]
    have hSc : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
        IsMonotoneConservativeFlux f (rusanovDirFlux f 1) 0 1 (1 / 2) (1 / 2) n :=
      fun n hn ↦ by
        have h := isMonotoneConservativeFlux_rusanovDirFlux_of_mul_norm hLip (α := 1) (n := n)
          (by norm_num)
        simpa [hn] using h
    rw [isMonotoneInterfaceFlux_iff]
    exact ⟨by norm_num, by norm_num,
      fun u hu n hn ↦ (hSc n hn).consistent hu,
      fun uL huL uR huR n hn ↦ (hSc n hn).conservative huL huR,
      fun n hn uR huR u₁ h1 u₂ h2 hle ↦ (hSc n hn).mono_left h1 h2 huR hle,
      fun n hn uL huL u₁ h1 u₂ h2 hle ↦ (hSc n hn).anti_right huL h1 h2 hle,
      fun n hn u₁ h1 u₂ h2 uR huR ↦ (hSc n hn).lip_left h1 h2 huR,
      fun n hn uL huL u₁ h1 u₂ h2 ↦ (hSc n hn).lip_right huL h1 h2⟩
  have hval : threePointStep (rusanovDirFlux f 1) 0 1 0 e₀ (1 / 4) = -1 := by
    rw [threePointStep_apply, rusanovDirFlux_def]
    simp [f]
    norm_num
  exact ⟨he₀_norm, hf_lip, hMono, by norm_num, hval, by rw [hval, Set.mem_Icc]; norm_num⟩

/-- Formal refutation of the literal `α ≥ L_f` invariant-domain statement in Section 2.3.2
(L527–537). -/
theorem not_threePointStep_mem_Icc_of_alpha_ge_Lf :
    ¬ (∀ (f : ℝ → EuclideanSpace ℝ (Fin 2))
        (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (m M Lf L₁ L₂ α : ℝ),
        IsFluxLipschitzOn f m M Lf →
        IsMonotoneInterfaceFlux f m M L₁ L₂ hIf →
        Lf ≤ L₁ + L₂ → 0 < α → Lf ≤ α →
        ∀ uL ∈ Set.Icc m M, ∀ u ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          threePointStep hIf uL u uR n α ∈ Set.Icc m M) := by
  intro hall
  obtain ⟨he₀_norm, hf_lip, hMono, hα_ge, _, hnot⟩ := interfaceFlux_cfl_alpha_ge_Lf_counterexample
  exact hnot (hall (fun _ ↦ 0) (rusanovDirFlux (fun _ ↦ 0) 1) 0 1 0 (1 / 2) (1 / 2) (1 / 4)
    hf_lip hMono (by norm_num) (by norm_num) hα_ge 0 (by norm_num) 1 (by norm_num) 0
    (by norm_num) (EuclideanSpace.single 0 (1 : ℝ)) he₀_norm)

/-- **Section 2.3.2 Sharp CFL Repair (`eq:MPP_interface_flux`–`eq:ES_interface_flux`)**: under the
sharp CFL condition `(L₁ + L₂) / 2 ≤ α` (`0 < α`), the three-point interface update preserves the
invariant domain `[m, M]` and satisfies both the smooth convex entropy inequality and Kružkov's
entropy inequality. -/
theorem interfaceFlux_sharp_cfl_repair
    {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M L₁ L₂ α : ℝ}
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hα_pos : 0 < α) (hCFL : (L₁ + L₂) / 2 ≤ α)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M)
    (huR : uR ∈ Set.Icc m M)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    threePointStep hIf uL u uR n α ∈ Set.Icc m M ∧
      (∀ (η : ℝ → ℝ) (qFlux : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContDiff ℝ 2 η → (∀ w ∈ Set.Icc m M, 0 ≤ deriv (deriv η) w) →
        η (threePointStep hIf uL u uR n α) ≤
          η u - (numericalEntropyFlux f qFlux hIf η m M u uR n -
            numericalEntropyFlux f qFlux hIf η m M uL u n) / (2 * α)) ∧
      (∀ Kval : ℝ,
        |threePointStep hIf uL u uR n α - Kval| ≤
          |u - Kval| - (kruzkovNumericalFlux hIf Kval u uR n -
            kruzkovNumericalFlux hIf Kval uL u n) / (2 * α)) := by
  have hSc := hMono.toScalar hn
  have h2α : L₁ + L₂ ≤ 2 * α := by linarith
  exact ⟨threePointStep_mem_Icc hSc hα_pos h2α huL hu huR,
    fun η qFlux hη_cd hη'' ↦
      threePointStep_entropy_le_of_contDiff hSc hα_pos h2α hη_cd hη'' huL hu huR,
    fun Kval ↦ threePointStep_kruzkov_le hSc hα_pos h2α huL hu huR Kval⟩

end InterfaceCFLRepair

/-! ### 4. Concrete Sparse Low-Order Space-Time DGSEM Non-Vacuity Witness -/

section SparseSpaceTimeWitness

/-- Concrete non-degenerate periodic `2 × 2` Cartesian `P¹` sparse low-order DGSEM mesh on
`[0, 2]²` lifted from `periodicQuadMesh2x2`. -/
noncomputable def periodicQuadSparseMesh2x2 : SparseDGSEMMesh (Fin 2 × Fin 2) 1 :=
  SparseDGSEMMesh.ofDGSEMMesh periodicQuadMesh2x2 fun κ i j ↦ by
    simp only [periodicQuadMesh2x2]
    rw [← Finset.sum_smul, sparseDiffMatrix_row_sum, zero_smul,
      ← Finset.sum_smul, sparseDiffMatrix_row_sum, zero_smul, add_zero]

/-- **Joint Non-Vacuity Theorem (Sparse Low-Order Space-Time DGSEM, `rk:sparse_low_order`)**:
on `periodicQuadSparseMesh2x2` with 2D inviscid Burgers flux, Rusanov interface flux, square
entropy `halfSq`, non-constant initial data `nonconstUPrev`, `dt = 1`,
`d = 4 * sparseMaxOffDiagDiffRatio 1`, and `dn = 2 * sparseMaxOffDiagDiffRatio 1`, a unique
`[0, 1]`-valued sparse space-time solution exists and satisfies both global smooth square-entropy
stability and global Kružkov entropy stability for every threshold `Kval : ℝ`. -/
theorem nonvacuity_sparse_spaceTime :
    let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 4 * sparseMaxOffDiagDiffRatio 1
    let dn : ℝ := 2 * sparseMaxOffDiagDiffRatio 1
    (∃! U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc (0 : ℝ) 1) ∧
        IsSparseSpaceTimeDGSEMSolution periodicQuadSparseMesh2x2 1 burgersFlux2D
          (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D (ecTimeFlux halfSq)
          1 dn d nonconstUPrev U) ∧
    (∀ U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc (0 : ℝ) 1) →
      IsSparseSpaceTimeDGSEMSolution periodicQuadSparseMesh2x2 1 burgersFlux2D
        (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D (ecTimeFlux halfSq)
        1 dn d nonconstUPrev U →
      (∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
          sparseCellAverage periodicQuadSparseMesh2x2 κ
            (fun κ' i j ↦ halfSq (U κ' i j (Fin.last 1))) ≤
        ∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
          sparseCellAverage periodicQuadSparseMesh2x2 κ
            (fun κ' i j ↦ halfSq (nonconstUPrev κ' i j))) ∧
      (∀ Kval : ℝ,
        ∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
            sparseCellAverage periodicQuadSparseMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last 1))) ≤
          ∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
            sparseCellAverage periodicQuadSparseMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (nonconstUPrev κ' i j)))) := by
  intro d dn
  have hLu_le : entropyRatioBound halfSq 0 1 ≤ 1 := entropyRatioBound_halfSq_le_one 0 1
  have hd : ∀ κ, 4 * 1 * entropyRatioBound halfSq 0 1 * sparseMaxOffDiagDiffRatio 1 ≤ d κ :=
    fun κ ↦ by
      calc 4 * 1 * entropyRatioBound halfSq 0 1 * sparseMaxOffDiagDiffRatio 1
          ≤ 4 * 1 * 1 * sparseMaxOffDiagDiffRatio 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by norm_num))
              (sparseMaxOffDiagDiffRatio_nonneg 1)
        _ = d κ := by dsimp only [d]; ring
  have hdn : 2 * entropyRatioBound halfSq 0 1 * sparseMaxOffDiagDiffRatio 1 ≤ dn := by
    calc 2 * entropyRatioBound halfSq 0 1 * sparseMaxOffDiagDiffRatio 1
        ≤ 2 * 1 * sparseMaxOffDiagDiffRatio 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by norm_num))
            (sparseMaxOffDiagDiffRatio_nonneg 1)
      _ = dn := by dsimp only [dn]; ring
  refine ⟨existsUnique_sparseSpaceTimeDGSEMSolution periodicQuadSparseMesh2x2 le_rfl
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_lt_one d hd hdn nonconstUPrev
      nonconstUPrev_mem_Icc,
    fun U hU_mem hSol ↦ ⟨sparseSpaceTime_entropy_ineq_global periodicQuadSparseMesh2x2 le_rfl
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D burgersSquareEntropyPair zero_le_one
      d hd hdn nonconstUPrev_mem_Icc hU_mem hSol, fun Kval ↦
    sparseSpaceTime_kruzkov_ineq_global periodicQuadSparseMesh2x2 le_rfl
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_le_one d hd hdn nonconstUPrev_mem_Icc
      hU_mem hSol Kval⟩⟩

/-- **Joint Non-Vacuity Theorem (Sparse Low-Order Backward Euler DGSEM, `rk:sparse_low_order`)**:
on `periodicQuadSparseMesh2x2` with 2D inviscid Burgers flux, Rusanov interface flux, square
entropy `halfSq`, non-constant initial data `nonconstUPrev`, `dt = 1`, and
`d = 4 * sparseMaxOffDiagDiffRatio 1`, a unique `[0, 1]`-valued sparse backward Euler solution
exists and satisfies both global smooth square-entropy stability and global Kružkov entropy
stability for every threshold `Kval : ℝ`. -/
theorem nonvacuity_sparse_backwardEuler :
    let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 4 * sparseMaxOffDiagDiffRatio 1
    (∃! U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) ∧
        IsSparseBackwardEulerDGSEMSolution periodicQuadSparseMesh2x2 burgersFlux2D
          (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D 1 d nonconstUPrev U) ∧
    (∀ U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc (0 : ℝ) 1) →
      IsSparseBackwardEulerDGSEMSolution periodicQuadSparseMesh2x2 burgersFlux2D
        (ecFlux halfSq burgersFlux2D) rusanovInterfaceFlux2D 1 d nonconstUPrev U →
      (∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
          sparseCellAverage periodicQuadSparseMesh2x2 κ (fun κ' i j ↦ halfSq (U κ' i j)) ≤
        ∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
          sparseCellAverage periodicQuadSparseMesh2x2 κ
            (fun κ' i j ↦ halfSq (nonconstUPrev κ' i j))) ∧
      (∀ Kval : ℝ,
        ∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
            sparseCellAverage periodicQuadSparseMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
          ∑ κ : Fin 2 × Fin 2, sparseCellMeasure periodicQuadSparseMesh2x2 κ *
            sparseCellAverage periodicQuadSparseMesh2x2 κ
              (fun κ' i j ↦ kruzkovEntropy Kval (nonconstUPrev κ' i j)))) := by
  intro d
  have hLu_le : entropyRatioBound halfSq 0 1 ≤ 1 := entropyRatioBound_halfSq_le_one 0 1
  have hd : ∀ κ, 4 * 1 * entropyRatioBound halfSq 0 1 * sparseMaxOffDiagDiffRatio 1 ≤ d κ :=
    fun κ ↦ by
      calc 4 * 1 * entropyRatioBound halfSq 0 1 * sparseMaxOffDiagDiffRatio 1
          ≤ 4 * 1 * 1 * sparseMaxOffDiagDiffRatio 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by norm_num))
              (sparseMaxOffDiagDiffRatio_nonneg 1)
        _ = d κ := by dsimp only [d]; ring
  refine ⟨sparseBackwardEuler_exist_uniq_mem_Icc periodicQuadSparseMesh2x2
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_lt_one d hd nonconstUPrev
      nonconstUPrev_mem_Icc,
    fun U hU_mem hSol ↦ ⟨sparseBackwardEuler_entropy_ineq_global periodicQuadSparseMesh2x2
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D burgersSquareEntropyPair zero_lt_one
      d hd nonconstUPrev_mem_Icc hU_mem hSol, fun Kval ↦
    sparseBackwardEuler_kruzkov_ineq_global periodicQuadSparseMesh2x2
      isStrictConvexEntropy_halfSq isFluxLipschitzOn_burgersFlux2D
      isMonotoneInterfaceFlux_rusanovInterfaceFlux2D zero_lt_one d hd nonconstUPrev_mem_Icc
      hU_mem hSol Kval⟩⟩

end SparseSpaceTimeWitness

end Papers.arxiv_2406_14317
