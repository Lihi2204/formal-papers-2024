module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, James R. Maddison, and
   John W. Pearson, "Automatic Differentiation for All-at-once Systems Arising in Certain
   PDE-Constrained Optimization Problems", arXiv:2408.17312 (v1, Control_Class.tex),
   https://arxiv.org/abs/2408.17312. Original paper copyright (c) 2024 Santolo Leveque,
   James R. Maddison, and John W. Pearson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stationary Optimal Control and Discretized KKT Systems

Formalization of Section 2 (stationary distributed PDE-constrained optimal control and its
discretized KKT formulation) of Santolo Leveque, James R. Maddison, and John W. Pearson,
*Automatic Differentiation for All-at-once Systems Arising in Certain PDE-Constrained
Optimization Problems* (`arXiv:2408.17312v1`, `Control_Class.tex`):

1. **Continuous stationary distributed optimal control**:
   - Concrete $L^2(\Omega)$ tracking-plus-regularization cost
   `stationaryCostL2` on
     `MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)` for
     `Ω : Set (EuclideanSpace ℝ (Fin d))`.
   - Abstract real inner-product / Hilbert-space cost
   `hilbertControlCost`, exact
     quadratic variation identity under the continuous state and adjoint equations, global
     constrained optimality, and strict uniqueness when the state embedding `ιV : V →L[ℝ] H` is
     injective.
2. **Discretized stationary optimal control and KKT conditions**:
   - General two-mass discrete cost `discreteStationaryCostGen`,
   same-FE-space cost
     `discreteStationaryCost`, discrete PDE constraint
     `IsDiscreteStationaryFeasible`, discrete Lagrangian
     `discreteStationaryLagrangian`, KKT conditions
     `IsStationaryKKTSol`,
     and stabilized saddle-point all-at-once system `stationaryKKTMatrix`
     and
     `stationaryKKTRhs`.
3. **Saddle-point well-posedness, variational equivalence, and global optimality**:
   - Symmetry, Schur-complement positive definiteness
   (`posDef_stationaryKKTSchur`),
     invertibility (`isUnit_stationaryKKTMatrix`), and unique solvability
     for arbitrary
     discretization matrices `D : Matrix n n ℝ`.
   - Exact directional perturbation identities, `HasDerivAt`/`deriv` first-variation formulas,
     and equivalence between vanishing first variations of the Lagrangian and the KKT system.
   - Global constrained optimality and strict uniqueness
     (`isLeast_discreteStationaryCost_iff_isStationaryKKTSol`,
     `existsUnique_stationary_optimal_control`), plus the general two-mass
     KKT
     characterization (`isLeast_discreteStationaryCostGen_iff`) and its
     specialization
     to equal mass matrices.
4. **Non-degenerate witnesses**:
   - Concrete `Fin 2` witness with non-diagonal SPD mass matrix `Mv` and non-symmetric `D`
     (`D ≠ Dᵀ`), plus a continuous `Lp ℝ 2` witness on a unit ball.

## Main declarations

- Continuous formulation: `hilbertControlCost`, `hilbertControlCost_def`,
  `hilbertControlCost_self_zero`, `hilbertControlCost_nonneg`, `hilbertControlCost_eq_zero_iff`,
  `stationaryCostL2`, `stationaryCostL2_def`, `stationaryCostL2_self_zero`,
  `stationaryCostL2_nonneg`, `stationaryCostL2_eq_zero_iff`,
  `stationaryCostL2_eq_hilbertControlCost`, `hilbertControlCost_eq_add_of_kkt`,
  `hilbertControlCost_le_of_kkt`, `hilbertControlCost_lt_of_kkt`,
  `hilbertControlCost_unique_minimizer_of_kkt`, `stationaryCostL2_eq_add_of_kkt`,
  `stationaryCostL2_le_of_kkt`, `stationaryCostL2_lt_of_kkt`.
- Discretized formulation & block system: `discreteStationaryCostGen`,
  `discreteStationaryCostGen_def`, `discreteStationaryCostGen_self_zero`,
  `discreteStationaryCostGen_nonneg`, `discreteStationaryCostGen_eq_zero_iff`,
  `discreteStationaryCost`, `discreteStationaryCost_def`, `discreteStationaryCost_eq`,
  `discreteStationaryCost_self_zero`, `discreteStationaryCost_nonneg`,
  `discreteStationaryCost_eq_zero_iff`, `IsDiscreteStationaryFeasible`,
  `isDiscreteStationaryFeasible_def`, `isDiscreteStationaryFeasible_iff`,
  `discreteStationaryLagrangian`, `discreteStationaryLagrangian_def`,
  `discreteStationaryLagrangian_eq_cost_of_feasible`, `IsStationaryKKTSol`,
  `isStationaryKKTSol_def`, `isStationaryKKTSol_iff`, `stationaryKKTMatrix`,
  `stationaryKKTMatrix_def`, `stationaryKKTMatrix_mulVec_sumElim`, `stationaryKKTRhs`,
  `stationaryKKTRhs_def`.
- Solvability, variations, and optimality: `stationaryKKTMatrix_mulVec_iff_isStationaryKKTSol`,
  `isSymm_stationaryKKTMatrix`, `posDef_stationaryKKTSchur`, `isUnit_stationaryKKTMatrix`,
  `det_stationaryKKTMatrix`, `existsUnique_isStationaryKKTSol`,
  `isDiscreteStationaryFeasible_iff_eq_inv_mulVec`,
  `existsUnique_control_isDiscreteStationaryFeasible`,
  `discreteStationaryLagrangian_add_smul_state`, `discreteStationaryLagrangian_add_smul_control`,
  `discreteStationaryLagrangian_add_smul_adjoint`, `hasDerivAt_discreteStationaryLagrangian_state`,
  `hasDerivAt_discreteStationaryLagrangian_control`,
  `hasDerivAt_discreteStationaryLagrangian_adjoint`, `deriv_discreteStationaryLagrangian_state`,
  `deriv_discreteStationaryLagrangian_control`, `deriv_discreteStationaryLagrangian_adjoint`,
  `firstVariation_discreteStationaryLagrangian_eq_zero_iff`,
  `isSaddlePoint_discreteStationaryLagrangian_iff`, `discreteStationaryCostGen_eq_add_of_kkt`,
  `discreteStationaryCost_eq_add_of_isStationaryKKTSol`,
  `discreteStationaryCost_lt_of_isStationaryKKTSol`, `isLeast_discreteStationaryCostGen_iff`,
  `twoMassKKT_eq_isStationaryKKTSol_iff`, `isLeast_discreteStationaryCost_iff_isStationaryKKTSol`,
  `existsUnique_stationary_optimal_control`.
- Witnesses: `exists_nonDiag_stationaryKKT_fin_two_witness`,
  `exists_continuous_stationaryCostL2_optimal_witness`.
## Source correspondence

- Corresponds to `Control_Class.tex`, Section 2:
- Eqs. (1) and (2): `stationaryCostL2`, `hilbertControlCost`, `hilbertControlCost_eq_add_of_kkt`,
  `hilbertControlCost_le_of_kkt`, `hilbertControlCost_lt_of_kkt`, `stationaryCostL2_eq_add_of_kkt`,
  `stationaryCostL2_le_of_kkt`, `stationaryCostL2_lt_of_kkt`.
- Two-mass discretization (`Control_Class.tex`, lines 314–323): `discreteStationaryCostGen`,
  `discreteStationaryCostGen_eq_add_of_kkt`, `isLeast_discreteStationaryCostGen_iff`,
  `twoMassKKT_eq_isStationaryKKTSol_iff`.
- Equal-space discretization and Eq. (5): `discreteStationaryCost`,
  `IsDiscreteStationaryFeasible`, `discreteStationaryLagrangian`, `IsStationaryKKTSol`,
  `firstVariation_discreteStationaryLagrangian_eq_zero_iff`,
  `isSaddlePoint_discreteStationaryLagrangian_iff`,
  `isLeast_discreteStationaryCost_iff_isStationaryKKTSol`,
  `existsUnique_stationary_optimal_control`.
- All-at-once saddle-point block system (Eq. (8), stationary case):
  `stationaryKKTMatrix`, `stationaryKKTRhs`, `stationaryKKTMatrix_mulVec_iff_isStationaryKKTSol`,
  `isSymm_stationaryKKTMatrix`, `posDef_stationaryKKTSchur`, `isUnit_stationaryKKTMatrix`,
  `existsUnique_isStationaryKKTSol`.
-/

public section

namespace Papers.arxiv_2408_17312

open Matrix MeasureTheory

/-! ### Private Algebraic and Calculus Helpers -/

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma posDef_quad_pos {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hx

private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)

private lemma posDef_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit)

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] {w : n → ℝ} :
    w ⬝ᵥ w = 0 ↔ w = 0 := by
  simpa only [star_trivial] using (dotProduct_star_self_eq_zero (v := w))

private lemma mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma quadForm_add_smul {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * t * (y ⬝ᵥ (M *ᵥ x)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
  have hcross : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  rw [mulVec_add, mulVec_smul]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
  ring

private lemma eq_zero_of_forall_add_sq_nonneg {r c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * r + (1 / 2 : ℝ) * t ^ 2 * c) : r = 0 := by
  by_contra hr
  let d : ℝ := |c| + 1
  have hd : 0 < d := by positivity
  have hc_lt : (1 / 2 : ℝ) * c - d < 0 := by
    have hcle : c ≤ |c| := le_abs_self c
    have hnonneg : 0 ≤ |c| := abs_nonneg c
    dsimp only [d]
    linarith
  have hsq : 0 < (r / d) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hr hd.ne')
  have hval := h (-r / d)
  have hrew : (-r / d) * r + (1 / 2 : ℝ) * (-r / d) ^ 2 * c =
      (r / d) ^ 2 * ((1 / 2 : ℝ) * c - d) := by
    field_simp [hd.ne']
    ring
  rw [hrew] at hval
  have hneg : (r / d) ^ 2 * ((1 / 2 : ℝ) * c - d) < 0 := mul_neg_of_pos_of_neg hsq hc_lt
  linarith

private lemma hasDerivAt_quadratic_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + t * b + (1 / 2 : ℝ) * t ^ 2 * c) b 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa only [zero_add, one_mul] using
      (hasDerivAt_const 0 a).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const b)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 * c) 0 0 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simpa using ((hsq.const_mul (1 / 2 : ℝ)).mul_const c)
  simpa only [add_zero] using h1.fun_add h2

private lemma dotProduct_inv_mul_left_cancel {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (x y : n → ℝ) :
    (M⁻¹ *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
  rw [mulVec_dotProduct, transpose_nonsing_inv, hM.isHermitian.isSymm.eq, mulVec_mulVec,
    posDef_inv_mul hM, one_mulVec]

private lemma twoMass_mv_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M₂ : Matrix n n ℝ} (hM₂ : M₂.PosDef) (Mv : Matrix n n ℝ) (β : ℝ)
    {u ζ : n → ℝ} (hctrl : M₂ *ᵥ u = (1 / β) • (Mv *ᵥ ζ)) :
    Mv *ᵥ u = (1 / β) • ((Mv * M₂⁻¹ * Mv) *ᵥ ζ) := by
  have hu : u = (1 / β) • (M₂⁻¹ *ᵥ (Mv *ᵥ ζ)) := by
    calc u = (M₂⁻¹ * M₂) *ᵥ u := by rw [posDef_inv_mul hM₂, one_mulVec]
      _ = M₂⁻¹ *ᵥ (M₂ *ᵥ u) := (mulVec_mulVec _ _ _).symm
      _ = (1 / β) • (M₂⁻¹ *ᵥ (Mv *ᵥ ζ)) := by rw [hctrl, mulVec_smul]
  calc Mv *ᵥ u = (1 / β) • (Mv *ᵥ (M₂⁻¹ *ᵥ (Mv *ᵥ ζ))) := by rw [hu, mulVec_smul]
    _ = (1 / β) • ((Mv * M₂⁻¹ * Mv) *ᵥ ζ) := by simp only [mulVec_mulVec, Matrix.mul_assoc]

/-! ### 1. Continuous Stationary Distributed Optimal Control -/

section ContinuousCost

/-- Abstract inner-product / Hilbert-space distributed optimal control cost functional
`(1 / 2) * ‖vH - vd‖ ^ 2 + (β / 2) * ‖u‖ ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def hilbertControlCost {H : Type*} [NormedAddCommGroup H] (vd : H) (β : ℝ)
    (vH u : H) : ℝ :=
  (1 / 2 : ℝ) * ‖vH - vd‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional unfolding of `hilbertControlCost`. -/
theorem hilbertControlCost_def {H : Type*} [NormedAddCommGroup H] (vd : H) (β : ℝ)
    (vH u : H) :
    hilbertControlCost vd β vH u = (1 / 2 : ℝ) * ‖vH - vd‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2 := by
  rfl

@[simp]
theorem hilbertControlCost_self_zero {H : Type*} [NormedAddCommGroup H] (vd : H) (β : ℝ) :
    hilbertControlCost vd β vd 0 = 0 := by
  simp only [hilbertControlCost_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- Nonnegativity of `hilbertControlCost` for `0 ≤ β`. -/
theorem hilbertControlCost_nonneg {H : Type*} [NormedAddCommGroup H] (vd : H) {β : ℝ}
    (hβ : 0 ≤ β) (vH u : H) :
    0 ≤ hilbertControlCost vd β vH u := by
  rw [hilbertControlCost_def]
  positivity

/-- For `0 < β`, `hilbertControlCost vd β vH u = 0` if and only if `vH = vd` and `u = 0`. -/
theorem hilbertControlCost_eq_zero_iff {H : Type*} [NormedAddCommGroup H] (vd : H) {β : ℝ}
    (hβ : 0 < β) (vH u : H) :
    hilbertControlCost vd β vH u = 0 ↔ vH = vd ∧ u = 0 := by
  rw [hilbertControlCost_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖vH - vd‖ ^ 2 := by positivity
  have h2 : 0 ≤ (β / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
  constructor
  · intro hsum
    have hz1 : (1 / 2 : ℝ) * ‖vH - vd‖ ^ 2 = 0 := by linarith
    have hz2 : (β / 2 : ℝ) * ‖u‖ ^ 2 = 0 := by linarith
    have hv : ‖vH - vd‖ = 0 := by nlinarith
    have hu : ‖u‖ = 0 := by
      have hu2 : ‖u‖ ^ 2 = 0 := (mul_eq_zero.mp hz2).resolve_left (by positivity)
      exact sq_eq_zero_iff.mp hu2
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hv), norm_eq_zero.mp hu⟩
  · rintro ⟨rfl, rfl⟩
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]

/-- Continuous $L^2(\Omega)$ stationary optimal control cost functional
`J(v, u) = (1 / 2) * ‖v - vd‖ ^ 2 + (β / 2) * ‖u‖ ^ 2` on
`MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)`. -/
@[nolint defsWithUnderscore]
noncomputable def stationaryCostL2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (vd : Lp ℝ 2 (volume.restrict Ω)) (β : ℝ) (v u : Lp ℝ 2 (volume.restrict Ω)) : ℝ :=
  (1 / 2 : ℝ) * ‖v - vd‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional unfolding of `stationaryCostL2`. -/
theorem stationaryCostL2_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (vd : Lp ℝ 2 (volume.restrict Ω)) (β : ℝ) (v u : Lp ℝ 2 (volume.restrict Ω)) :
    stationaryCostL2 Ω vd β v u = (1 / 2 : ℝ) * ‖v - vd‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2 := by
  rfl

@[simp]
theorem stationaryCostL2_self_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (vd : Lp ℝ 2 (volume.restrict Ω)) (β : ℝ) :
    stationaryCostL2 Ω vd β vd 0 = 0 := by
  simp only [stationaryCostL2_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- Specialization identity: `stationaryCostL2` coincides with `hilbertControlCost` on
`Lp ℝ 2 (volume.restrict Ω)`. -/
theorem stationaryCostL2_eq_hilbertControlCost {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (vd : Lp ℝ 2 (volume.restrict Ω)) (β : ℝ) (v u : Lp ℝ 2 (volume.restrict Ω)) :
    stationaryCostL2 Ω vd β v u = hilbertControlCost vd β v u := by
  rw [stationaryCostL2_def, hilbertControlCost_def]

/-- Nonnegativity of `stationaryCostL2` for `0 ≤ β`. -/
theorem stationaryCostL2_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (vd : Lp ℝ 2 (volume.restrict Ω)) {β : ℝ} (hβ : 0 ≤ β)
    (v u : Lp ℝ 2 (volume.restrict Ω)) :
    0 ≤ stationaryCostL2 Ω vd β v u := by
  rw [stationaryCostL2_eq_hilbertControlCost]
  exact hilbertControlCost_nonneg vd hβ v u

/-- For `0 < β`, `stationaryCostL2 Ω vd β v u = 0` if and only if `v = vd` and `u = 0`. -/
theorem stationaryCostL2_eq_zero_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (vd : Lp ℝ 2 (volume.restrict Ω)) {β : ℝ} (hβ : 0 < β)
    (v u : Lp ℝ 2 (volume.restrict Ω)) :
    stationaryCostL2 Ω vd β v u = 0 ↔ v = vd ∧ u = 0 := by
  rw [stationaryCostL2_eq_hilbertControlCost]
  exact hilbertControlCost_eq_zero_iff vd hβ v u

end ContinuousCost

section HilbertVariation

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Hilbert-space quadratic variation identity**: if `(vStar, uStar, ζStar)` satisfies the
continuous adjoint, control, and state equations for `D v = u + f` with `0 < β`, then for every
feasible `(v, u)` satisfying `D v = u + f`, the cost `hilbertControlCost vd β (ιV v) u` splits
exactly into the optimal cost plus a nonnegative quadratic excess. -/
theorem hilbertControlCost_eq_add_of_kkt (ιV D : V →L[ℝ] H) (vd f : H)
    {β : ℝ} (hβ : 0 < β) {vStar : V} {uStar ζStar : H}
    (hadj : ∀ δv : V, inner ℝ (ιV vStar - vd) (ιV δv) + inner ℝ ζStar (D δv) = 0)
    (hctrl : uStar = (1 / β) • ζStar) (hstateStar : D vStar = uStar + f)
    {v : V} {u : H} (hstate : D v = u + f) :
    hilbertControlCost vd β (ιV v) u =
      hilbertControlCost vd β (ιV vStar) uStar +
        ((1 / 2 : ℝ) * ‖ιV (v - vStar)‖ ^ 2 + (β / 2 : ℝ) * ‖u - uStar‖ ^ 2) := by
  have hD_diff : D (v - vStar) = u - uStar := by
    rw [map_sub, hstate, hstateStar]
    abel
  have hι_split : ιV v - vd = (ιV vStar - vd) + ιV (v - vStar) := by
    rw [map_sub]
    abel
  have hu_split : u = uStar + (u - uStar) := (add_sub_cancel uStar u).symm
  have hnorm1 : ‖ιV v - vd‖ ^ 2 =
      ‖ιV vStar - vd‖ ^ 2 + 2 * inner ℝ (ιV vStar - vd) (ιV (v - vStar)) +
        ‖ιV (v - vStar)‖ ^ 2 := by
    conv_lhs => rw [hι_split, norm_add_sq_real]
  have hnorm2 : ‖u‖ ^ 2 =
      ‖uStar‖ ^ 2 + 2 * inner ℝ uStar (u - uStar) + ‖u - uStar‖ ^ 2 := by
    conv_lhs => rw [hu_split, norm_add_sq_real]
  have hcross_u : β * inner ℝ uStar (u - uStar) = inner ℝ ζStar (D (v - vStar)) := by
    rw [← hD_diff, hctrl, inner_smul_left, RCLike.conj_to_real]
    have hβne : β ≠ 0 := hβ.ne'
    field_simp [hβne]
  have hcross_zero :
      inner ℝ (ιV vStar - vd) (ιV (v - vStar)) + β * inner ℝ uStar (u - uStar) = 0 := by
    rw [hcross_u]
    exact hadj (v - vStar)
  rw [hilbertControlCost_def, hilbertControlCost_def, hnorm1, hnorm2]
  linarith

/-- **Global Hilbert-space constrained optimality**: any `(vStar, uStar, ζStar)` satisfying the
continuous KKT equations with `0 < β` minimizes `hilbertControlCost vd β (ιV v) u` over all
feasible `(v, u)` satisfying `D v = u + f`. -/
theorem hilbertControlCost_le_of_kkt (ιV D : V →L[ℝ] H) (vd f : H)
    {β : ℝ} (hβ : 0 < β) {vStar : V} {uStar ζStar : H}
    (hadj : ∀ δv : V, inner ℝ (ιV vStar - vd) (ιV δv) + inner ℝ ζStar (D δv) = 0)
    (hctrl : uStar = (1 / β) • ζStar) (hstateStar : D vStar = uStar + f)
    {v : V} {u : H} (hstate : D v = u + f) :
    hilbertControlCost vd β (ιV vStar) uStar ≤ hilbertControlCost vd β (ιV v) u := by
  rw [hilbertControlCost_eq_add_of_kkt ιV D vd f hβ hadj hctrl hstateStar hstate]
  have hexcess : 0 ≤ (1 / 2 : ℝ) * ‖ιV (v - vStar)‖ ^ 2 + (β / 2 : ℝ) * ‖u - uStar‖ ^ 2 := by
    positivity
  linarith

/-- **Strict Hilbert-space constrained optimality**: if the embedding `ιV : V →L[ℝ] H` is
injective and `0 < β`, then any feasible `(v, u) ≠ (vStar, uStar)` has strictly larger cost than
the KKT solution `(vStar, uStar)`. -/
theorem hilbertControlCost_lt_of_kkt (ιV D : V →L[ℝ] H) (hι : Function.Injective ιV)
    (vd f : H) {β : ℝ} (hβ : 0 < β) {vStar : V} {uStar ζStar : H}
    (hadj : ∀ δv : V, inner ℝ (ιV vStar - vd) (ιV δv) + inner ℝ ζStar (D δv) = 0)
    (hctrl : uStar = (1 / β) • ζStar) (hstateStar : D vStar = uStar + f)
    {v : V} {u : H} (hstate : D v = u + f) (hne : (v, u) ≠ (vStar, uStar)) :
    hilbertControlCost vd β (ιV vStar) uStar < hilbertControlCost vd β (ιV v) u := by
  rw [hilbertControlCost_eq_add_of_kkt ιV D vd f hβ hadj hctrl hstateStar hstate]
  have hexcess_pos :
      0 < (1 / 2 : ℝ) * ‖ιV (v - vStar)‖ ^ 2 + (β / 2 : ℝ) * ‖u - uStar‖ ^ 2 := by
    have hcases : v ≠ vStar ∨ u ≠ uStar := by
      by_contra hboth
      apply hne
      push Not at hboth
      exact Prod.ext hboth.1 hboth.2
    rcases hcases with hv | hu
    · have hvsub : v - vStar ≠ 0 := sub_ne_zero.mpr hv
      have hιne : ιV (v - vStar) ≠ 0 := fun h0 ↦ hvsub (hι (by simpa only [map_zero] using h0))
      have hn1 : 0 < (1 / 2 : ℝ) * ‖ιV (v - vStar)‖ ^ 2 := by positivity
      have hn2 : 0 ≤ (β / 2 : ℝ) * ‖u - uStar‖ ^ 2 := by positivity
      linarith
    · have husub : u - uStar ≠ 0 := sub_ne_zero.mpr hu
      have hn1 : 0 ≤ (1 / 2 : ℝ) * ‖ιV (v - vStar)‖ ^ 2 := by positivity
      have hn2 : 0 < (β / 2 : ℝ) * ‖u - uStar‖ ^ 2 := by positivity
      linarith
  linarith

/-- **Uniqueness of Hilbert-space constrained minimizers**: when `ιV` is injective and `0 < β`,
any feasible `(v, u)` whose cost does not exceed that of a KKT solution `(vStar, uStar)` must
equal `(vStar, uStar)`. -/
theorem hilbertControlCost_unique_minimizer_of_kkt (ιV D : V →L[ℝ] H)
    (hι : Function.Injective ιV) (vd f : H) {β : ℝ} (hβ : 0 < β)
    {vStar : V} {uStar ζStar : H}
    (hadj : ∀ δv : V, inner ℝ (ιV vStar - vd) (ιV δv) + inner ℝ ζStar (D δv) = 0)
    (hctrl : uStar = (1 / β) • ζStar) (hstateStar : D vStar = uStar + f)
    {v : V} {u : H} (hstate : D v = u + f)
    (hle : hilbertControlCost vd β (ιV v) u ≤ hilbertControlCost vd β (ιV vStar) uStar) :
    (v, u) = (vStar, uStar) := by
  by_contra hne
  have hlt := hilbertControlCost_lt_of_kkt ιV D hι vd f hβ hadj hctrl hstateStar hstate hne
  linarith

end HilbertVariation

section L2Specialization

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Specialization of the Hilbert-space quadratic variation identity to
`H = Lp ℝ 2 (volume.restrict Ω)`. -/
theorem stationaryCostL2_eq_add_of_kkt (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ιV D : V →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) (vd f : Lp ℝ 2 (volume.restrict Ω))
    {β : ℝ} (hβ : 0 < β) {vStar : V} {uStar ζStar : Lp ℝ 2 (volume.restrict Ω)}
    (hadj : ∀ δv : V, inner ℝ (ιV vStar - vd) (ιV δv) + inner ℝ ζStar (D δv) = 0)
    (hctrl : uStar = (1 / β) • ζStar) (hstateStar : D vStar = uStar + f)
    {v : V} {u : Lp ℝ 2 (volume.restrict Ω)} (hstate : D v = u + f) :
    stationaryCostL2 Ω vd β (ιV v) u =
      stationaryCostL2 Ω vd β (ιV vStar) uStar +
        ((1 / 2 : ℝ) * ‖ιV (v - vStar)‖ ^ 2 + (β / 2 : ℝ) * ‖u - uStar‖ ^ 2) := by
  simpa only [stationaryCostL2_eq_hilbertControlCost] using
    hilbertControlCost_eq_add_of_kkt ιV D vd f hβ hadj hctrl hstateStar hstate

/-- Specialization of global constrained optimality to `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem stationaryCostL2_le_of_kkt (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ιV D : V →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) (vd f : Lp ℝ 2 (volume.restrict Ω))
    {β : ℝ} (hβ : 0 < β) {vStar : V} {uStar ζStar : Lp ℝ 2 (volume.restrict Ω)}
    (hadj : ∀ δv : V, inner ℝ (ιV vStar - vd) (ιV δv) + inner ℝ ζStar (D δv) = 0)
    (hctrl : uStar = (1 / β) • ζStar) (hstateStar : D vStar = uStar + f)
    {v : V} {u : Lp ℝ 2 (volume.restrict Ω)} (hstate : D v = u + f) :
    stationaryCostL2 Ω vd β (ιV vStar) uStar ≤ stationaryCostL2 Ω vd β (ιV v) u := by
  simpa only [stationaryCostL2_eq_hilbertControlCost] using
    hilbertControlCost_le_of_kkt ιV D vd f hβ hadj hctrl hstateStar hstate

/-- Specialization of strict global constrained optimality to `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem stationaryCostL2_lt_of_kkt (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ιV D : V →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) (hι : Function.Injective ιV)
    (vd f : Lp ℝ 2 (volume.restrict Ω)) {β : ℝ} (hβ : 0 < β)
    {vStar : V} {uStar ζStar : Lp ℝ 2 (volume.restrict Ω)}
    (hadj : ∀ δv : V, inner ℝ (ιV vStar - vd) (ιV δv) + inner ℝ ζStar (D δv) = 0)
    (hctrl : uStar = (1 / β) • ζStar) (hstateStar : D vStar = uStar + f)
    {v : V} {u : Lp ℝ 2 (volume.restrict Ω)} (hstate : D v = u + f)
    (hne : (v, u) ≠ (vStar, uStar)) :
    stationaryCostL2 Ω vd β (ιV vStar) uStar < stationaryCostL2 Ω vd β (ιV v) u := by
  simpa only [stationaryCostL2_eq_hilbertControlCost] using
    hilbertControlCost_lt_of_kkt ιV D hι vd f hβ hadj hctrl hstateStar hstate hne

end L2Specialization

/-! ### 2. Discretized Stationary Optimal Control and KKT System -/

section DiscreteDefinitions

/-- General two-mass discretized stationary optimal control cost functional
`(1 / 2) * ((v - vd) ⬝ᵥ (M₁ *ᵥ (v - vd))) + (β / 2) * (u ⬝ᵥ (M₂ *ᵥ u))`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteStationaryCostGen {n m : Type*} [Fintype n] [Fintype m]
    (M₁ : Matrix n n ℝ) (M₂ : Matrix m m ℝ) (vd : n → ℝ) (β : ℝ)
    (v : n → ℝ) (u : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((v - vd) ⬝ᵥ (M₁ *ᵥ (v - vd))) + (β / 2 : ℝ) * (u ⬝ᵥ (M₂ *ᵥ u))

/-- Definitional unfolding of `discreteStationaryCostGen`. -/
theorem discreteStationaryCostGen_def {n m : Type*} [Fintype n] [Fintype m]
    (M₁ : Matrix n n ℝ) (M₂ : Matrix m m ℝ) (vd : n → ℝ) (β : ℝ)
    (v : n → ℝ) (u : m → ℝ) :
    discreteStationaryCostGen M₁ M₂ vd β v u =
      (1 / 2 : ℝ) * ((v - vd) ⬝ᵥ (M₁ *ᵥ (v - vd))) + (β / 2 : ℝ) * (u ⬝ᵥ (M₂ *ᵥ u)) := by
  rfl

@[simp]
theorem discreteStationaryCostGen_self_zero {n m : Type*} [Fintype n] [Fintype m]
    (M₁ : Matrix n n ℝ) (M₂ : Matrix m m ℝ) (vd : n → ℝ) (β : ℝ) :
    discreteStationaryCostGen M₁ M₂ vd β vd 0 = 0 := by
  simp only [discreteStationaryCostGen_def, sub_self, mulVec_zero, dotProduct_zero, mul_zero,
    add_zero]

/-- Nonnegativity of `discreteStationaryCostGen` when `M₁`, `M₂` are positive semidefinite and
`0 ≤ β`. -/
theorem discreteStationaryCostGen_nonneg {n m : Type*} [Fintype n] [Fintype m]
    {M₁ : Matrix n n ℝ} {M₂ : Matrix m m ℝ} (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (vd : n → ℝ) {β : ℝ} (hβ : 0 ≤ β) (v : n → ℝ) (u : m → ℝ) :
    0 ≤ discreteStationaryCostGen M₁ M₂ vd β v u := by
  rw [discreteStationaryCostGen_def]
  have h1 := posSemidef_quad_nonneg hM₁ (v - vd)
  have h2 := posSemidef_quad_nonneg hM₂ u
  positivity

/-- For `M₁.PosDef`, `M₂.PosDef`, and `0 < β`, `discreteStationaryCostGen M₁ M₂ vd β v u = 0`
if and only if `v = vd` and `u = 0`. -/
theorem discreteStationaryCostGen_eq_zero_iff {n m : Type*} [Fintype n] [Fintype m]
    {M₁ : Matrix n n ℝ} {M₂ : Matrix m m ℝ} (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    (vd : n → ℝ) {β : ℝ} (hβ : 0 < β) (v : n → ℝ) (u : m → ℝ) :
    discreteStationaryCostGen M₁ M₂ vd β v u = 0 ↔ v = vd ∧ u = 0 := by
  rw [discreteStationaryCostGen_def]
  have h1 := posSemidef_quad_nonneg hM₁.posSemidef (v - vd)
  have h2 := posSemidef_quad_nonneg hM₂.posSemidef u
  have ht1 : 0 ≤ (1 / 2 : ℝ) * ((v - vd) ⬝ᵥ (M₁ *ᵥ (v - vd))) := by positivity
  have ht2 : 0 ≤ (β / 2 : ℝ) * (u ⬝ᵥ (M₂ *ᵥ u)) := by positivity
  constructor
  · intro hsum
    have hq1 : (v - vd) ⬝ᵥ (M₁ *ᵥ (v - vd)) = 0 := by linarith
    have hq2 : u ⬝ᵥ (M₂ *ᵥ u) = 0 := by nlinarith
    have hv : v - vd = 0 := by
      by_contra hne
      linarith [posDef_quad_pos hM₁ hne]
    have hu : u = 0 := by
      by_contra hne
      linarith [posDef_quad_pos hM₂ hne]
    exact ⟨sub_eq_zero.mp hv, hu⟩
  · rintro ⟨rfl, rfl⟩
    simp only [sub_self, mulVec_zero, dotProduct_zero, mul_zero, add_zero]

/-- Same-FE-space discretized stationary optimal control cost functional (`M₁ = M₂ = Mv`). -/
@[nolint defsWithUnderscore]
noncomputable def discreteStationaryCost {n : Type*} [Fintype n] (Mv : Matrix n n ℝ)
    (vd : n → ℝ) (β : ℝ) (v u : n → ℝ) : ℝ :=
  discreteStationaryCostGen Mv Mv vd β v u

/-- Definitional unfolding of `discreteStationaryCost` via
`discreteStationaryCostGen`. -/
theorem discreteStationaryCost_def {n : Type*} [Fintype n] (Mv : Matrix n n ℝ) (vd : n → ℝ)
    (β : ℝ) (v u : n → ℝ) :
    discreteStationaryCost Mv vd β v u = discreteStationaryCostGen Mv Mv vd β v u := by
  rfl

/-- Explicit quadratic-form expression for `discreteStationaryCost`. -/
theorem discreteStationaryCost_eq {n : Type*} [Fintype n] (Mv : Matrix n n ℝ) (vd : n → ℝ)
    (β : ℝ) (v u : n → ℝ) :
    discreteStationaryCost Mv vd β v u =
      (1 / 2 : ℝ) * ((v - vd) ⬝ᵥ (Mv *ᵥ (v - vd))) + (β / 2 : ℝ) * (u ⬝ᵥ (Mv *ᵥ u)) := by
  rw [discreteStationaryCost_def, discreteStationaryCostGen_def]

@[simp]
theorem discreteStationaryCost_self_zero {n : Type*} [Fintype n] (Mv : Matrix n n ℝ)
    (vd : n → ℝ) (β : ℝ) :
    discreteStationaryCost Mv vd β vd 0 = 0 := by
  rw [discreteStationaryCost_def, discreteStationaryCostGen_self_zero]

/-- Nonnegativity of `discreteStationaryCost` when `Mv.PosSemidef` and `0
≤ β`. -/
theorem discreteStationaryCost_nonneg {n : Type*} [Fintype n] {Mv : Matrix n n ℝ}
    (hMv : Mv.PosSemidef) (vd : n → ℝ) {β : ℝ} (hβ : 0 ≤ β) (v u : n → ℝ) :
    0 ≤ discreteStationaryCost Mv vd β v u := by
  rw [discreteStationaryCost_def]
  exact discreteStationaryCostGen_nonneg hMv hMv vd hβ v u

/-- For `Mv.PosDef` and `0 < β`, `discreteStationaryCost Mv vd β v u = 0` if and only if
`v = vd` and `u = 0`. -/
theorem discreteStationaryCost_eq_zero_iff {n : Type*} [Fintype n] {Mv : Matrix n n ℝ}
    (hMv : Mv.PosDef) (vd : n → ℝ) {β : ℝ} (hβ : 0 < β) (v u : n → ℝ) :
    discreteStationaryCost Mv vd β v u = 0 ↔ v = vd ∧ u = 0 := by
  rw [discreteStationaryCost_def]
  exact discreteStationaryCostGen_eq_zero_iff hMv hMv vd hβ v u

/-- Discretized stationary PDE constraint `D *ᵥ v = Mv *ᵥ u + f`. -/
@[nolint defsWithUnderscore]
def IsDiscreteStationaryFeasible {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (f v u : n → ℝ) : Prop :=
  D *ᵥ v = Mv *ᵥ u + f

/-- Definitional unfolding of `IsDiscreteStationaryFeasible`. -/
theorem isDiscreteStationaryFeasible_def {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (f v u : n → ℝ) :
    IsDiscreteStationaryFeasible Mv D f v u ↔ D *ᵥ v = Mv *ᵥ u + f := by
  rfl

@[grind =]
theorem isDiscreteStationaryFeasible_iff {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (f v u : n → ℝ) :
    IsDiscreteStationaryFeasible Mv D f v u ↔ D *ᵥ v = Mv *ᵥ u + f := by
  rfl

/-- Discrete Lagrangian for the stationary optimal control problem with adjoint variable `ζ`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteStationaryLagrangian {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (vd f : n → ℝ) (β : ℝ) (v u ζ : n → ℝ) : ℝ :=
  discreteStationaryCost Mv vd β v u + ζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f)

/-- Definitional unfolding of `discreteStationaryLagrangian`. -/
theorem discreteStationaryLagrangian_def {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (vd f : n → ℝ) (β : ℝ) (v u ζ : n → ℝ) :
    discreteStationaryLagrangian Mv D vd f β v u ζ =
      discreteStationaryCost Mv vd β v u + ζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f) := by
  rfl

/-- On feasible pairs `(v, u)`, the Lagrangian equals the discrete cost for every multiplier `ζ`. -/
theorem discreteStationaryLagrangian_eq_cost_of_feasible {n : Type*} [Fintype n]
    {Mv D : Matrix n n ℝ} {vd f v u : n → ℝ} (β : ℝ) (ζ : n → ℝ)
    (hfeas : IsDiscreteStationaryFeasible Mv D f v u) :
    discreteStationaryLagrangian Mv D vd f β v u ζ = discreteStationaryCost Mv vd β v u := by
  rw [discreteStationaryLagrangian_def, (isDiscreteStationaryFeasible_iff ..).mp hfeas]
  simp only [add_sub_cancel_left, sub_self, dotProduct_zero, add_zero]

/-- Discretized stationary KKT conditions
`Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ = 0 ∧ D *ᵥ v - (1 / β) • (Mv *ᵥ ζ) - f = 0`. -/
@[nolint defsWithUnderscore]
def IsStationaryKKTSol {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ) (vd f : n → ℝ)
    (β : ℝ) (v ζ : n → ℝ) : Prop :=
  Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ = 0 ∧ D *ᵥ v - (1 / β) • (Mv *ᵥ ζ) - f = 0

/-- Definitional unfolding of `IsStationaryKKTSol`. -/
theorem isStationaryKKTSol_def {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ) (vd f : n → ℝ)
    (β : ℝ) (v ζ : n → ℝ) :
    IsStationaryKKTSol Mv D vd f β v ζ ↔
      Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ = 0 ∧ D *ᵥ v - (1 / β) • (Mv *ᵥ ζ) - f = 0 := by
  rfl

@[grind =]
theorem isStationaryKKTSol_iff {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ) (vd f : n → ℝ)
    (β : ℝ) (v ζ : n → ℝ) :
    IsStationaryKKTSol Mv D vd f β v ζ ↔
      Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ = 0 ∧ D *ᵥ v - (1 / β) • (Mv *ᵥ ζ) - f = 0 := by
  rfl

/-- All-at-once stationary KKT block saddle-point matrix
`[[Mv, Dᵀ], [D, -(1 / β) • Mv]]` formed via `Matrix.stabilizedSaddleMatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def stationaryKKTMatrix {n : Type*} (Mv D : Matrix n n ℝ) (β : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  stabilizedSaddleMatrix Mv D ((1 / β) • Mv)

/-- Definitional unfolding of `stationaryKKTMatrix`. -/
theorem stationaryKKTMatrix_def {n : Type*} (Mv D : Matrix n n ℝ) (β : ℝ) :
    stationaryKKTMatrix Mv D β = stabilizedSaddleMatrix Mv D ((1 / β) • Mv) := by
  rfl

@[simp, grind =]
theorem stationaryKKTMatrix_apply₁₁ {n : Type*} (Mv D : Matrix n n ℝ) (β : ℝ) (i j : n) :
    stationaryKKTMatrix Mv D β (Sum.inl i) (Sum.inl j) = Mv i j := by
  rw [stationaryKKTMatrix_def, stabilizedSaddleMatrix_apply₁₁]

@[simp, grind =]
theorem stationaryKKTMatrix_apply₁₂ {n : Type*} (Mv D : Matrix n n ℝ) (β : ℝ) (i j : n) :
    stationaryKKTMatrix Mv D β (Sum.inl i) (Sum.inr j) = D j i := by
  rw [stationaryKKTMatrix_def, stabilizedSaddleMatrix_apply₁₂]

@[simp, grind =]
theorem stationaryKKTMatrix_apply₂₁ {n : Type*} (Mv D : Matrix n n ℝ) (β : ℝ) (i j : n) :
    stationaryKKTMatrix Mv D β (Sum.inr i) (Sum.inl j) = D i j := by
  rw [stationaryKKTMatrix_def, stabilizedSaddleMatrix_apply₂₁]

@[simp, grind =]
theorem stationaryKKTMatrix_apply₂₂ {n : Type*} (Mv D : Matrix n n ℝ) (β : ℝ) (i j : n) :
    stationaryKKTMatrix Mv D β (Sum.inr i) (Sum.inr j) = -(β⁻¹ * Mv i j) := by
  rw [stationaryKKTMatrix_def, stabilizedSaddleMatrix_apply₂₂, Matrix.smul_apply, smul_eq_mul,
    one_div]

/-- Block matrix-vector multiplication for `stationaryKKTMatrix`. -/
theorem stationaryKKTMatrix_mulVec_sumElim {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (β : ℝ) (v ζ : n → ℝ) :
    stationaryKKTMatrix Mv D β *ᵥ Sum.elim v ζ =
      Sum.elim (Mv *ᵥ v + Dᵀ *ᵥ ζ) (D *ᵥ v - (1 / β) • (Mv *ᵥ ζ)) := by
  rw [stationaryKKTMatrix_def, stabilizedSaddleMatrix_mulVec_sumElim, smul_mulVec]

/-- Right-hand side block vector `Sum.elim (Mv *ᵥ vd) f` for
`stationaryKKTMatrix`. -/
@[nolint defsWithUnderscore]
def stationaryKKTRhs {n : Type*} [Fintype n] (Mv : Matrix n n ℝ) (vd f : n → ℝ) :
    n ⊕ n → ℝ :=
  Sum.elim (Mv *ᵥ vd) f

/-- Definitional unfolding of `stationaryKKTRhs`. -/
theorem stationaryKKTRhs_def {n : Type*} [Fintype n] (Mv : Matrix n n ℝ) (vd f : n → ℝ) :
    stationaryKKTRhs Mv vd f = Sum.elim (Mv *ᵥ vd) f := by
  rfl

@[simp, grind =]
theorem stationaryKKTRhs_inl {n : Type*} [Fintype n] (Mv : Matrix n n ℝ) (vd f : n → ℝ) (i : n) :
    stationaryKKTRhs Mv vd f (Sum.inl i) = (Mv *ᵥ vd) i := by
  rw [stationaryKKTRhs_def, Sum.elim_inl]

@[simp, grind =]
theorem stationaryKKTRhs_inr {n : Type*} [Fintype n] (Mv : Matrix n n ℝ) (vd f : n → ℝ) (i : n) :
    stationaryKKTRhs Mv vd f (Sum.inr i) = f i := by
  rw [stationaryKKTRhs_def, Sum.elim_inr]

end DiscreteDefinitions

/-! ### 3. Saddle-Point Properties, Schur Complement, and KKT Solvability -/

section DiscreteSolvability

/-- The all-at-once block linear system `stationaryKKTMatrix Mv D β *ᵥ Sum.elim v ζ =
stationaryKKTRhs Mv vd f` is equivalent to `IsStationaryKKTSol Mv D vd f β v ζ`. -/
theorem stationaryKKTMatrix_mulVec_iff_isStationaryKKTSol {n : Type*} [Fintype n]
    (Mv D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ) (v ζ : n → ℝ) :
    stationaryKKTMatrix Mv D β *ᵥ Sum.elim v ζ = stationaryKKTRhs Mv vd f ↔
      IsStationaryKKTSol Mv D vd f β v ζ := by
  rw [stationaryKKTMatrix_mulVec_sumElim, stationaryKKTRhs_def, isStationaryKKTSol_iff]
  constructor
  · intro heq
    have h1 : Mv *ᵥ v + Dᵀ *ᵥ ζ = Mv *ᵥ vd := by
      ext i
      simpa only [Sum.elim_inl] using congrFun heq (Sum.inl i)
    have h2 : D *ᵥ v - (1 / β) • (Mv *ᵥ ζ) = f := by
      ext i
      simpa only [Sum.elim_inr] using congrFun heq (Sum.inr i)
    refine ⟨?_, ?_⟩
    · rw [mulVec_sub]
      linear_combination h1
    · linear_combination h2
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · simp only [Sum.elim_inl]
      have h1' : Mv *ᵥ v + Dᵀ *ᵥ ζ = Mv *ᵥ vd := by
        rw [mulVec_sub] at h1
        linear_combination h1
      exact congrFun h1' i
    · simp only [Sum.elim_inr]
      have h2' : D *ᵥ v - (1 / β) • (Mv *ᵥ ζ) = f := by
        linear_combination h2
      exact congrFun h2' i

/-- Symmetry of the all-at-once stationary KKT matrix when `Mv` is positive definite
(for arbitrary `D` and `β`). -/
theorem isSymm_stationaryKKTMatrix {n : Type*} {Mv : Matrix n n ℝ}
    (hMv : Mv.PosDef) (D : Matrix n n ℝ) (β : ℝ) :
    (stationaryKKTMatrix Mv D β).IsSymm := by
  have hsymm : Mv.IsSymm := hMv.isHermitian.isSymm
  rw [stationaryKKTMatrix_def]
  exact isSymm_stabilizedSaddleMatrix hsymm (hsymm.smul (1 / β)) D

/-- For `Mv.PosDef` and `0 < β`, the stabilized Schur complement
`stabilizedSchur Mv D ((1 / β) • Mv)` is positive definite for **arbitrary** `D : Matrix n n ℝ`. -/
theorem posDef_stationaryKKTSchur {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {β : ℝ} (hβ : 0 < β) :
    (stabilizedSchur Mv D ((1 / β) • Mv)).PosDef := by
  have hS_pd : ((1 / β) • Mv).PosDef := hMv.smul (one_div_pos.mpr hβ)
  exact (hMv.posDef_stabilizedSchur_iff hS_pd.posSemidef).mpr fun _ _ hSq ↦
    hS_pd.mulVec_injective (by simpa only [mulVec_zero] using hSq)

/-- For `Mv.PosDef` and `0 < β`, the all-at-once matrix `stationaryKKTMatrix Mv D β` is
invertible for **arbitrary** `D : Matrix n n ℝ`. -/
theorem isUnit_stationaryKKTMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {β : ℝ} (hβ : 0 < β) :
    IsUnit (stationaryKKTMatrix Mv D β) := by
  rw [stationaryKKTMatrix_def, isUnit_stabilizedSaddleMatrix_iff D ((1 / β) • Mv) hMv.isUnit]
  exact (posDef_stationaryKKTSchur hMv D hβ).isUnit

/-- Determinant factorization of `stationaryKKTMatrix Mv D β` via the stabilized Schur complement
when `Mv` is positive definite. -/
theorem det_stationaryKKTMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (β : ℝ) :
    (stationaryKKTMatrix Mv D β).det =
      Mv.det * (-stabilizedSchur Mv D ((1 / β) • Mv)).det := by
  rw [stationaryKKTMatrix_def]
  exact det_stabilizedSaddleMatrix D ((1 / β) • Mv) hMv.isUnit

/-- **Unique KKT solvability**: for `Mv.PosDef`, `0 < β`, and arbitrary `D`, `vd`, `f`, there
exists a unique pair `(v, ζ)` satisfying `IsStationaryKKTSol Mv D vd f β v ζ`. -/
theorem existsUnique_isStationaryKKTSol {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    ∃! p : (n → ℝ) × (n → ℝ), IsStationaryKKTSol Mv D vd f β p.1 p.2 := by
  have hS_pd : ((1 / β) • Mv).PosDef := hMv.smul (one_div_pos.mpr hβ)
  have hker : ∀ q : n → ℝ, Dᵀ *ᵥ q = 0 → ((1 / β) • Mv) *ᵥ q = 0 → q = 0 :=
    fun _ _ hSq ↦ hS_pd.mulVec_injective (by simpa only [mulVec_zero] using hSq)
  obtain ⟨x, hx, hxuniq⟩ := existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef
    hMv hS_pd.posSemidef hker (Mv *ᵥ vd) f
  let v₀ : n → ℝ := fun i ↦ x (Sum.inl i)
  let ζ₀ : n → ℝ := fun i ↦ x (Sum.inr i)
  have hx_elim : Sum.elim v₀ ζ₀ = x := by
    ext (i | i) <;> rfl
  have hsol₀ : IsStationaryKKTSol Mv D vd f β v₀ ζ₀ := by
    rw [← stationaryKKTMatrix_mulVec_iff_isStationaryKKTSol, stationaryKKTMatrix_def,
      stationaryKKTRhs_def, hx_elim]
    exact hx
  refine ⟨(v₀, ζ₀), hsol₀, ?_⟩
  rintro ⟨v, ζ⟩ hsol
  have hmul : stabilizedSaddleMatrix Mv D ((1 / β) • Mv) *ᵥ Sum.elim v ζ =
      Sum.elim (Mv *ᵥ vd) f := by
    rw [← stationaryKKTMatrix_def, ← stationaryKKTRhs_def,
      stationaryKKTMatrix_mulVec_iff_isStationaryKKTSol]
    exact hsol
  have heq_elim : Sum.elim v ζ = x := hxuniq (Sum.elim v ζ) hmul
  rw [← hx_elim] at heq_elim
  ext i
  · exact congrFun heq_elim (Sum.inl i)
  · exact congrFun heq_elim (Sum.inr i)

/-- Explicit formula for the unique feasible control `u = Mv⁻¹ *ᵥ (D *ᵥ v - f)` associated
with any state `v` when `Mv.PosDef`. -/
theorem isDiscreteStationaryFeasible_iff_eq_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (f v u : n → ℝ) :
    IsDiscreteStationaryFeasible Mv D f v u ↔ u = Mv⁻¹ *ᵥ (D *ᵥ v - f) := by
  rw [isDiscreteStationaryFeasible_iff]
  constructor
  · intro hfeas
    have hmul : Mv *ᵥ u = D *ᵥ v - f := by linear_combination -hfeas
    calc u = (Mv⁻¹ * Mv) *ᵥ u := by rw [posDef_inv_mul hMv, one_mulVec]
      _ = Mv⁻¹ *ᵥ (Mv *ᵥ u) := (mulVec_mulVec _ _ _).symm
      _ = Mv⁻¹ *ᵥ (D *ᵥ v - f) := by rw [hmul]
  · intro hu
    rw [hu, mulVec_mulVec, posDef_mul_inv hMv, one_mulVec]
    abel

/-- For every state `v : n → ℝ`, there exists a unique control `u : n → ℝ` such that
`IsDiscreteStationaryFeasible Mv D f v u`. -/
theorem existsUnique_control_isDiscreteStationaryFeasible {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (f v : n → ℝ) :
    ∃! u : n → ℝ, IsDiscreteStationaryFeasible Mv D f v u := by
  classical
  refine ⟨Mv⁻¹ *ᵥ (D *ᵥ v - f), ?_, ?_⟩
  · exact (isDiscreteStationaryFeasible_iff_eq_inv_mulVec hMv D f v _).mpr rfl
  · intro u hu
    exact (isDiscreteStationaryFeasible_iff_eq_inv_mulVec hMv D f v u).mp hu

end DiscreteSolvability

/-! ### 4. Lagrangian Perturbations, First Variations, and Saddle-Point Equivalence -/

section LagrangianVariations

/-- Exact directional perturbation identity for `discreteStationaryLagrangian` in the state `v`
when `Mv` is symmetric. -/
theorem discreteStationaryLagrangian_add_smul_state {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm) (D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ)
    (v δv u ζ : n → ℝ) (t : ℝ) :
    discreteStationaryLagrangian Mv D vd f β (v + t • δv) u ζ -
      discreteStationaryLagrangian Mv D vd f β v u ζ =
      t * (δv ⬝ᵥ (Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ)) +
        (1 / 2 : ℝ) * t ^ 2 * (δv ⬝ᵥ (Mv *ᵥ δv)) := by
  have hsplit : v + t • δv - vd = (v - vd) + t • δv := by abel
  have hquad := quadForm_add_smul hMv (v - vd) δv t
  have hcon : ζ ⬝ᵥ (D *ᵥ (v + t • δv) - Mv *ᵥ u - f) -
      ζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f) = t * (δv ⬝ᵥ (Dᵀ *ᵥ ζ)) := by
    have hlin : D *ᵥ (v + t • δv) - Mv *ᵥ u - f - (D *ᵥ v - Mv *ᵥ u - f) =
        t • (D *ᵥ δv) := by
      rw [mulVec_add, mulVec_smul]
      abel
    rw [← dotProduct_sub, hlin, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
      mulVec_transpose, dotProduct_comm]
  rw [discreteStationaryLagrangian_def, discreteStationaryLagrangian_def,
    discreteStationaryCost_eq, discreteStationaryCost_eq, hsplit, hquad, dotProduct_add]
  linarith

/-- Exact directional perturbation identity for `discreteStationaryLagrangian` in the control `u`
when `Mv` is symmetric. -/
theorem discreteStationaryLagrangian_add_smul_control {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm) (D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ)
    (v u δu ζ : n → ℝ) (t : ℝ) :
    discreteStationaryLagrangian Mv D vd f β v (u + t • δu) ζ -
      discreteStationaryLagrangian Mv D vd f β v u ζ =
      t * (δu ⬝ᵥ (Mv *ᵥ (β • u - ζ))) +
        (β / 2 : ℝ) * t ^ 2 * (δu ⬝ᵥ (Mv *ᵥ δu)) := by
  have hquad := quadForm_add_smul hMv u δu t
  have hcon : ζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ (u + t • δu) - f) -
      ζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f) = -(t * (δu ⬝ᵥ (Mv *ᵥ ζ))) := by
    have hlin : D *ᵥ v - Mv *ᵥ (u + t • δu) - f - (D *ᵥ v - Mv *ᵥ u - f) =
        -(t • (Mv *ᵥ δu)) := by
      rw [mulVec_add, mulVec_smul]
      abel
    rw [← dotProduct_sub, hlin, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec, ← mulVec_transpose, hMv.eq, dotProduct_comm]
  have hdiff_dot : δu ⬝ᵥ (Mv *ᵥ (β • u - ζ)) =
      β * (δu ⬝ᵥ (Mv *ᵥ u)) - δu ⬝ᵥ (Mv *ᵥ ζ) := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [discreteStationaryLagrangian_def, discreteStationaryLagrangian_def,
    discreteStationaryCost_eq, discreteStationaryCost_eq, hquad, hdiff_dot]
  linarith

/-- Exact directional perturbation identity for `discreteStationaryLagrangian` in the
adjoint `ζ`. -/
theorem discreteStationaryLagrangian_add_smul_adjoint {n : Type*} [Fintype n]
    (Mv D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ) (v u ζ δζ : n → ℝ) (t : ℝ) :
    discreteStationaryLagrangian Mv D vd f β v u (ζ + t • δζ) -
      discreteStationaryLagrangian Mv D vd f β v u ζ =
      t * (δζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f)) := by
  rw [discreteStationaryLagrangian_def, discreteStationaryLagrangian_def]
  have hdot : (ζ + t • δζ) ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f) =
      ζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f) + t * (δζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f)) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

/-- First-order directional derivative (`HasDerivAt`) of `discreteStationaryLagrangian` with
respect to the state `v` at `t = 0`. -/
theorem hasDerivAt_discreteStationaryLagrangian_state {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm) (D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ)
    (v δv u ζ : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β (v + t • δv) u ζ)
      (δv ⬝ᵥ (Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ)) 0 := by
  have hfun : (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β (v + t • δv) u ζ) =
      fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v u ζ +
        t * (δv ⬝ᵥ (Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ)) +
        (1 / 2 : ℝ) * t ^ 2 * (δv ⬝ᵥ (Mv *ᵥ δv)) := by
    ext t
    linarith [discreteStationaryLagrangian_add_smul_state hMv D vd f β v δv u ζ t]
  rw [hfun]
  exact hasDerivAt_quadratic_zero _ _ _

/-- First-order directional derivative (`HasDerivAt`) of `discreteStationaryLagrangian` with
respect to the control `u` at `t = 0`. -/
theorem hasDerivAt_discreteStationaryLagrangian_control {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm) (D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ)
    (v u δu ζ : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v (u + t • δu) ζ)
      (δu ⬝ᵥ (Mv *ᵥ (β • u - ζ))) 0 := by
  have hfun : (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v (u + t • δu) ζ) =
      fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v u ζ +
        t * (δu ⬝ᵥ (Mv *ᵥ (β • u - ζ))) +
        (1 / 2 : ℝ) * t ^ 2 * (β * (δu ⬝ᵥ (Mv *ᵥ δu))) := by
    ext t
    linarith [discreteStationaryLagrangian_add_smul_control hMv D vd f β v u δu ζ t]
  rw [hfun]
  exact hasDerivAt_quadratic_zero _ _ _

/-- First-order directional derivative (`HasDerivAt`) of `discreteStationaryLagrangian` with
respect to the adjoint variable `ζ` at `t = 0`. -/
theorem hasDerivAt_discreteStationaryLagrangian_adjoint {n : Type*} [Fintype n]
    (Mv D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ) (v u ζ δζ : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v u (ζ + t • δζ))
      (δζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f)) 0 := by
  have hfun : (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v u (ζ + t • δζ)) =
      fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v u ζ +
        t * (δζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f)) + (1 / 2 : ℝ) * t ^ 2 * 0 := by
    ext t
    linarith [discreteStationaryLagrangian_add_smul_adjoint Mv D vd f β v u ζ δζ t]
  rw [hfun]
  exact hasDerivAt_quadratic_zero _ _ 0

/-- Exact `deriv` evaluation at `t = 0` for state variations of `discreteStationaryLagrangian`. -/
theorem deriv_discreteStationaryLagrangian_state {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm) (D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ)
    (v δv u ζ : n → ℝ) :
    deriv (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β (v + t • δv) u ζ) 0 =
      δv ⬝ᵥ (Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ) :=
  (hasDerivAt_discreteStationaryLagrangian_state hMv D vd f β v δv u ζ).deriv

/-- Exact `deriv` evaluation at `t = 0` for control variations of
`discreteStationaryLagrangian`. -/
theorem deriv_discreteStationaryLagrangian_control {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm) (D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ)
    (v u δu ζ : n → ℝ) :
    deriv (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v (u + t • δu) ζ) 0 =
      δu ⬝ᵥ (Mv *ᵥ (β • u - ζ)) :=
  (hasDerivAt_discreteStationaryLagrangian_control hMv D vd f β v u δu ζ).deriv

/-- Exact `deriv` evaluation at `t = 0` for adjoint variations of
`discreteStationaryLagrangian`. -/
theorem deriv_discreteStationaryLagrangian_adjoint {n : Type*} [Fintype n]
    (Mv D : Matrix n n ℝ) (vd f : n → ℝ) (β : ℝ) (v u ζ δζ : n → ℝ) :
    deriv (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v u (ζ + t • δζ)) 0 =
      δζ ⬝ᵥ (D *ᵥ v - Mv *ᵥ u - f) :=
  (hasDerivAt_discreteStationaryLagrangian_adjoint Mv D vd f β v u ζ δζ).deriv

/-- **Lagrangian first-variation equivalence**: for `Mv.PosDef` and `0 < β`, `(v, u, ζ)` has
vanishing linear first variations of `discreteStationaryLagrangian` in all directions `(δv, δu, δζ)`
if and only if `u = (1 / β) • ζ` and `(v, ζ)` satisfies `IsStationaryKKTSol Mv D vd f β v ζ`. -/
theorem firstVariation_discreteStationaryLagrangian_eq_zero_iff {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    {β : ℝ} (hβ : 0 < β) (v u ζ : n → ℝ) :
    ((∀ δv : n → ℝ,
        deriv (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β (v + t • δv) u ζ) 0 = 0) ∧
      (∀ δu : n → ℝ,
        deriv (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v (u + t • δu) ζ) 0 = 0) ∧
      (∀ δζ : n → ℝ,
        deriv (fun t : ℝ ↦ discreteStationaryLagrangian Mv D vd f β v u (ζ + t • δζ)) 0 = 0)) ↔
      u = (1 / β) • ζ ∧ IsStationaryKKTSol Mv D vd f β v ζ := by
  have hsymm : Mv.IsSymm := hMv.isHermitian.isSymm
  simp only [deriv_discreteStationaryLagrangian_state hsymm,
    deriv_discreteStationaryLagrangian_control hsymm,
    deriv_discreteStationaryLagrangian_adjoint, isStationaryKKTSol_iff]
  constructor
  · rintro ⟨hv, hu, hζ⟩
    have h1 : Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ = 0 :=
      dotProduct_self_eq_zero_iff.mp (hv (Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ))
    have h2 : Mv *ᵥ (β • u - ζ) = 0 :=
      dotProduct_self_eq_zero_iff.mp (hu (Mv *ᵥ (β • u - ζ)))
    have h3 : D *ᵥ v - Mv *ᵥ u - f = 0 :=
      dotProduct_self_eq_zero_iff.mp (hζ (D *ᵥ v - Mv *ᵥ u - f))
    have hβu : β • u - ζ = 0 :=
      hMv.mulVec_injective (by simpa only [mulVec_zero] using h2)
    have hu_eq : u = (1 / β) • ζ := by
      have hβeq : β • u = ζ := sub_eq_zero.mp hβu
      rw [← hβeq, smul_smul, one_div, inv_mul_cancel₀ hβ.ne', one_smul]
    have h3' : D *ᵥ v - (1 / β) • (Mv *ᵥ ζ) - f = 0 := by
      rwa [hu_eq, mulVec_smul] at h3
    exact ⟨hu_eq, h1, h3'⟩
  · rintro ⟨hu_eq, h1, h3⟩
    refine ⟨fun δv ↦ by rw [h1, dotProduct_zero], fun δu ↦ ?_, fun δζ ↦ ?_⟩
    · have hβu : β • u - ζ = 0 := by
        rw [hu_eq, smul_smul, one_div, mul_inv_cancel₀ hβ.ne', one_smul, sub_self]
      rw [hβu, mulVec_zero, dotProduct_zero]
    · have h3' : D *ᵥ v - Mv *ᵥ u - f = 0 := by
        rwa [hu_eq, mulVec_smul]
      rw [h3', dotProduct_zero]

/-- **Global saddle-point equivalence**: for `Mv.PosDef` and `0 < β`, `(v, u, ζ)` is a global
saddle point of `discreteStationaryLagrangian` if and only if `u = (1 / β) • ζ` and
`IsStationaryKKTSol Mv D vd f β v ζ`. -/
theorem isSaddlePoint_discreteStationaryLagrangian_iff {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    {β : ℝ} (hβ : 0 < β) (v u ζ : n → ℝ) :
    (∀ v' u' ζ' : n → ℝ,
        discreteStationaryLagrangian Mv D vd f β v u ζ' ≤
          discreteStationaryLagrangian Mv D vd f β v u ζ ∧
        discreteStationaryLagrangian Mv D vd f β v u ζ ≤
          discreteStationaryLagrangian Mv D vd f β v' u' ζ) ↔
      u = (1 / β) • ζ ∧ IsStationaryKKTSol Mv D vd f β v ζ := by
  have hsymm : Mv.IsSymm := hMv.isHermitian.isSymm
  rw [← firstVariation_discreteStationaryLagrangian_eq_zero_iff hMv D vd f hβ v u ζ]
  simp only [deriv_discreteStationaryLagrangian_state hsymm,
    deriv_discreteStationaryLagrangian_control hsymm,
    deriv_discreteStationaryLagrangian_adjoint]
  constructor
  · intro hsaddle
    refine ⟨fun δv ↦ ?_, fun δu ↦ ?_, fun δζ ↦ ?_⟩
    · refine eq_zero_of_forall_add_sq_nonneg (c := δv ⬝ᵥ (Mv *ᵥ δv)) fun t ↦ ?_
      have hle := (hsaddle (v + t • δv) u ζ).2
      have hdiff := discreteStationaryLagrangian_add_smul_state hsymm D vd f β v δv u ζ t
      linarith
    · refine eq_zero_of_forall_add_sq_nonneg (c := β * (δu ⬝ᵥ (Mv *ᵥ δu))) fun t ↦ ?_
      have hle := (hsaddle v (u + t • δu) ζ).2
      have hdiff := discreteStationaryLagrangian_add_smul_control hsymm D vd f β v u δu ζ t
      linarith
    · set w : n → ℝ := D *ᵥ v - Mv *ᵥ u - f
      suffices hw : w = 0 by
        change δζ ⬝ᵥ w = 0
        rw [hw, dotProduct_zero]
      refine (dotProduct_self_eq_zero_iff (w := w)).mp ?_
      have hle1 := (hsaddle v u (ζ + (1 : ℝ) • w)).1
      have hle2 := (hsaddle v u (ζ + (-1 : ℝ) • w)).1
      have hd1 := discreteStationaryLagrangian_add_smul_adjoint Mv D vd f β v u ζ w 1
      have hd2 := discreteStationaryLagrangian_add_smul_adjoint Mv D vd f β v u ζ w (-1)
      have hge0 : 0 ≤ w ⬝ᵥ w := by linarith
      have hle0 : w ⬝ᵥ w ≤ 0 := by linarith
      linarith
  · rintro ⟨hv, hu, hζ⟩ v' u' ζ'
    constructor
    · have hζ' : ζ' = ζ + (1 : ℝ) • (ζ' - ζ) := by simp only [one_smul, add_sub_cancel]
      have hd := discreteStationaryLagrangian_add_smul_adjoint Mv D vd f β v u ζ (ζ' - ζ) 1
      rw [← hζ', hζ (ζ' - ζ)] at hd
      linarith
    · have hv' : v' = v + (1 : ℝ) • (v' - v) := by simp only [one_smul, add_sub_cancel]
      have hu' : u' = u + (1 : ℝ) • (u' - u) := by simp only [one_smul, add_sub_cancel]
      have hd1 := discreteStationaryLagrangian_add_smul_state hsymm D vd f β v (v' - v) u ζ 1
      have hd2 := discreteStationaryLagrangian_add_smul_control hsymm D vd f β v' u (u' - u) ζ 1
      have hquad_v : 0 ≤ (v' - v) ⬝ᵥ (Mv *ᵥ (v' - v)) :=
        posSemidef_quad_nonneg hMv.posSemidef (v' - v)
      have hquad_u : 0 ≤ (u' - u) ⬝ᵥ (Mv *ᵥ (u' - u)) :=
        posSemidef_quad_nonneg hMv.posSemidef (u' - u)
      have hlin_v : (v' - v) ⬝ᵥ (Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ) = 0 := hv (v' - v)
      have hlin_u : (u' - u) ⬝ᵥ (Mv *ᵥ (β • u - ζ)) = 0 := hu (u' - u)
      have hcross_v : (v' - v) ⬝ᵥ (Mv *ᵥ (v' - vd) + Dᵀ *ᵥ ζ) =
          (v' - v) ⬝ᵥ (Mv *ᵥ (v - vd) + Dᵀ *ᵥ ζ) +
            (v' - v) ⬝ᵥ (Mv *ᵥ (v' - v)) := by
        have hsub : v' - vd = (v - vd) + (v' - v) := by abel
        rw [hsub, mulVec_add, add_assoc, add_comm (Mv *ᵥ (v' - v)), ← add_assoc, dotProduct_add]
      have h1 : discreteStationaryLagrangian Mv D vd f β v u ζ ≤
          discreteStationaryLagrangian Mv D vd f β v' u ζ := by
        rw [← hv'] at hd1
        linarith
      have h2 : discreteStationaryLagrangian Mv D vd f β v' u ζ ≤
          discreteStationaryLagrangian Mv D vd f β v' u' ζ := by
        rw [← hu'] at hd2
        nlinarith [hβ]
      exact le_trans h1 h2

end LagrangianVariations

/-! ### 5. Global Constrained Optimality, Strict Uniqueness, and Two-Mass KKT Theorem -/

section OptimalityAndTwoMass

/-- **General two-mass quadratic variation identity**: if `M₁, M₂, Mv` are symmetric, `0 < β`,
and `(vStar, uStar, ζStar)` satisfies the two-mass KKT equations for `D *ᵥ v = Mv *ᵥ u + f`,
then for every feasible `(v, u)`, `discreteStationaryCostGen M₁ M₂ vd β v u` splits into the
optimal cost plus a quadratic excess in `v - vStar` and `u - uStar`. -/
theorem discreteStationaryCostGen_eq_add_of_kkt {n : Type*} [Fintype n]
    {M₁ M₂ Mv : Matrix n n ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm) (hMv : Mv.IsSymm)
    (D : Matrix n n ℝ) (vd f : n → ℝ) {β : ℝ} (hβ : 0 < β) {vStar uStar ζStar : n → ℝ}
    (hctrl : M₂ *ᵥ uStar = (1 / β) • (Mv *ᵥ ζStar))
    (hadj : M₁ *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar = 0)
    (hfeasStar : IsDiscreteStationaryFeasible Mv D f vStar uStar)
    {v u : n → ℝ} (hfeas : IsDiscreteStationaryFeasible Mv D f v u) :
    discreteStationaryCostGen M₁ M₂ vd β v u =
      discreteStationaryCostGen M₁ M₂ vd β vStar uStar +
        ((1 / 2 : ℝ) * ((v - vStar) ⬝ᵥ (M₁ *ᵥ (v - vStar))) +
          (β / 2 : ℝ) * ((u - uStar) ⬝ᵥ (M₂ *ᵥ (u - uStar)))) := by
  have hv_split : v - vd = (vStar - vd) + (1 : ℝ) • (v - vStar) := by simp
  have hu_split : u = uStar + (1 : ℝ) • (u - uStar) := by simp
  have hq1 := quadForm_add_smul hM₁ (vStar - vd) (v - vStar) 1
  have hq2 := quadForm_add_smul hM₂ uStar (u - uStar) 1
  have hD_diff : D *ᵥ (v - vStar) = Mv *ᵥ (u - uStar) := by
    rw [mulVec_sub, mulVec_sub, (isDiscreteStationaryFeasible_iff ..).mp hfeas,
      (isDiscreteStationaryFeasible_iff ..).mp hfeasStar]
    abel
  have hcross_u : β * ((u - uStar) ⬝ᵥ (M₂ *ᵥ uStar)) = (v - vStar) ⬝ᵥ (Dᵀ *ᵥ ζStar) := by
    rw [hctrl, dotProduct_smul, smul_eq_mul]
    have hβcancel : β * (1 / β * ((u - uStar) ⬝ᵥ (Mv *ᵥ ζStar))) =
        (u - uStar) ⬝ᵥ (Mv *ᵥ ζStar) := by
      field_simp [hβ.ne']
    rw [hβcancel, dotProduct_mulVec, ← mulVec_transpose, hMv.eq, dotProduct_comm, ← hD_diff,
      dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hcross_zero :
      (v - vStar) ⬝ᵥ (M₁ *ᵥ (vStar - vd)) + β * ((u - uStar) ⬝ᵥ (M₂ *ᵥ uStar)) = 0 := by
    rw [hcross_u, ← dotProduct_add, hadj, dotProduct_zero]
  rw [discreteStationaryCostGen_def, discreteStationaryCostGen_def, hv_split]
  conv_lhs => rw [hu_split]
  rw [hq1, hq2]
  linarith

/-- **Same-FE-space quadratic variation identity**: for `Mv.PosDef`, `0 < β`, and a KKT
solution `(vStar, uStar, ζStar)`, every feasible `(v, u)` satisfies the exact quadratic excess
formula for `discreteStationaryCost`. -/
theorem discreteStationaryCost_eq_add_of_isStationaryKKTSol {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    {β : ℝ} (hβ : 0 < β) {vStar uStar ζStar v u : n → ℝ}
    (huStar : uStar = (1 / β) • ζStar)
    (hKKT : IsStationaryKKTSol Mv D vd f β vStar ζStar)
    (hfeas : IsDiscreteStationaryFeasible Mv D f v u) :
    discreteStationaryCost Mv vd β v u =
      discreteStationaryCost Mv vd β vStar uStar +
        ((1 / 2 : ℝ) * ((v - vStar) ⬝ᵥ (Mv *ᵥ (v - vStar))) +
          (β / 2 : ℝ) * ((u - uStar) ⬝ᵥ (Mv *ᵥ (u - uStar)))) := by
  have hsymm : Mv.IsSymm := hMv.isHermitian.isSymm
  have hctrl : Mv *ᵥ uStar = (1 / β) • (Mv *ᵥ ζStar) := by rw [huStar, mulVec_smul]
  have hfeasStar : IsDiscreteStationaryFeasible Mv D f vStar uStar := by
    rw [isDiscreteStationaryFeasible_iff, huStar, mulVec_smul]
    linear_combination ((isStationaryKKTSol_iff ..).mp hKKT).2
  rw [discreteStationaryCost_def, discreteStationaryCost_def]
  exact discreteStationaryCostGen_eq_add_of_kkt hsymm hsymm hsymm D vd f hβ hctrl
    ((isStationaryKKTSol_iff ..).mp hKKT).1 hfeasStar hfeas

/-- **Strict global constrained optimality**: for `Mv.PosDef` and `0 < β`, every feasible
`(v, u) ≠ (vStar, uStar)` achieves strictly greater `discreteStationaryCost` than the KKT
optimal pair `(vStar, uStar)`. -/
theorem discreteStationaryCost_lt_of_isStationaryKKTSol {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    {β : ℝ} (hβ : 0 < β) {vStar uStar ζStar v u : n → ℝ}
    (huStar : uStar = (1 / β) • ζStar)
    (hKKT : IsStationaryKKTSol Mv D vd f β vStar ζStar)
    (hfeas : IsDiscreteStationaryFeasible Mv D f v u)
    (hne : (v, u) ≠ (vStar, uStar)) :
    discreteStationaryCost Mv vd β vStar uStar < discreteStationaryCost Mv vd β v u := by
  rw [discreteStationaryCost_eq_add_of_isStationaryKKTSol hMv D vd f hβ huStar hKKT hfeas]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ((v - vStar) ⬝ᵥ (Mv *ᵥ (v - vStar))) := by
    have := posSemidef_quad_nonneg hMv.posSemidef (v - vStar)
    positivity
  have h2 : 0 ≤ (β / 2 : ℝ) * ((u - uStar) ⬝ᵥ (Mv *ᵥ (u - uStar))) := by
    have := posSemidef_quad_nonneg hMv.posSemidef (u - uStar)
    positivity
  have hcases : v ≠ vStar ∨ u ≠ uStar := by
    by_contra hboth
    apply hne
    push Not at hboth
    exact Prod.ext hboth.1 hboth.2
  rcases hcases with hv | hu
  · have hpos := posDef_quad_pos hMv (sub_ne_zero.mpr hv)
    linarith
  · have hpos := posDef_quad_pos hMv (sub_ne_zero.mpr hu)
    nlinarith [hβ]

/-- **General two-mass KKT optimality theorem**: for `M₁.PosDef`, `M₂.PosDef`, `Mv.PosDef`, and
`0 < β`, `(vStar, uStar)` is a global constrained minimizer of
`discreteStationaryCostGen M₁ M₂ vd β` subject to `D *ᵥ v = Mv *ᵥ u + f` if and only if there
exists `ζStar` satisfying the two-mass KKT conditions `M₂ *ᵥ uStar = (1 / β) • (Mv *ᵥ ζStar)`,
`M₁ *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar = 0`, and
`D *ᵥ vStar - (1 / β) • ((Mv * M₂⁻¹ * Mv) *ᵥ ζStar) - f = 0`. -/
theorem isLeast_discreteStationaryCostGen_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M₁ M₂ Mv : Matrix n n ℝ} (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (vd f : n → ℝ) {β : ℝ} (hβ : 0 < β) (vStar uStar : n → ℝ) :
    (IsDiscreteStationaryFeasible Mv D f vStar uStar ∧
      ∀ v u : n → ℝ, IsDiscreteStationaryFeasible Mv D f v u →
        discreteStationaryCostGen M₁ M₂ vd β vStar uStar ≤
          discreteStationaryCostGen M₁ M₂ vd β v u) ↔
      ∃ ζStar : n → ℝ,
        M₂ *ᵥ uStar = (1 / β) • (Mv *ᵥ ζStar) ∧
        M₁ *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar = 0 ∧
        D *ᵥ vStar - (1 / β) • ((Mv * M₂⁻¹ * Mv) *ᵥ ζStar) - f = 0 := by
  have hS₁ : M₁.IsSymm := hM₁.isHermitian.isSymm
  have hS₂ : M₂.IsSymm := hM₂.isHermitian.isSymm
  have hSv : Mv.IsSymm := hMv.isHermitian.isSymm
  constructor
  · rintro ⟨hfeas, hmin⟩
    let ζStar : n → ℝ := β • (Mv⁻¹ *ᵥ (M₂ *ᵥ uStar))
    have hctrl : M₂ *ᵥ uStar = (1 / β) • (Mv *ᵥ ζStar) := by
      dsimp only [ζStar]
      rw [mulVec_smul, mulVec_mulVec, posDef_mul_inv hMv, one_mulVec, smul_smul, one_div,
        inv_mul_cancel₀ hβ.ne', one_smul]
    have hstate : D *ᵥ vStar - (1 / β) • ((Mv * M₂⁻¹ * Mv) *ᵥ ζStar) - f = 0 := by
      rw [← twoMass_mv_mulVec_eq hM₂ Mv β hctrl, (isDiscreteStationaryFeasible_iff ..).mp hfeas]
      abel
    have hadj : M₁ *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar = 0 := by
      refine dotProduct_self_eq_zero_iff.mp ?_
      have hfirst : ∀ δv : n → ℝ, δv ⬝ᵥ (M₁ *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar) = 0 := by
        intro δv
        let δu : n → ℝ := Mv⁻¹ *ᵥ (D *ᵥ δv)
        refine eq_zero_of_forall_add_sq_nonneg
          (c := δv ⬝ᵥ (M₁ *ᵥ δv) + β * (δu ⬝ᵥ (M₂ *ᵥ δu))) fun t ↦ ?_
        have hfeas_t : IsDiscreteStationaryFeasible Mv D f (vStar + t • δv) (uStar + t • δu) := by
          rw [isDiscreteStationaryFeasible_iff, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
            (isDiscreteStationaryFeasible_iff ..).mp hfeas]
          have hMvδu : Mv *ᵥ δu = D *ᵥ δv := by
            dsimp only [δu]
            rw [mulVec_mulVec, posDef_mul_inv hMv, one_mulVec]
          rw [hMvδu]
          abel
        have hle := hmin (vStar + t • δv) (uStar + t • δu) hfeas_t
        have hdiff_v : vStar + t • δv - vd = (vStar - vd) + t • δv := by abel
        have hq1 := quadForm_add_smul hS₁ (vStar - vd) δv t
        have hq2 := quadForm_add_smul hS₂ uStar δu t
        have hcross_u : β * (δu ⬝ᵥ (M₂ *ᵥ uStar)) = δv ⬝ᵥ (Dᵀ *ᵥ ζStar) := by
          rw [hctrl, dotProduct_smul, smul_eq_mul]
          have hβcancel : β * (1 / β * (δu ⬝ᵥ (Mv *ᵥ ζStar))) = δu ⬝ᵥ (Mv *ᵥ ζStar) := by
            field_simp [hβ.ne']
          rw [hβcancel]
          dsimp only [δu]
          rw [dotProduct_inv_mul_left_cancel hMv (D *ᵥ δv) ζStar, mulVec_dotProduct]
        have hlin :
            discreteStationaryCostGen M₁ M₂ vd β (vStar + t • δv) (uStar + t • δu) -
              discreteStationaryCostGen M₁ M₂ vd β vStar uStar =
              t * (δv ⬝ᵥ (M₁ *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar)) +
                (1 / 2 : ℝ) * t ^ 2 * (δv ⬝ᵥ (M₁ *ᵥ δv) + β * (δu ⬝ᵥ (M₂ *ᵥ δu))) := by
          rw [discreteStationaryCostGen_def, discreteStationaryCostGen_def, hdiff_v, hq1, hq2,
            dotProduct_add]
          linear_combination t * hcross_u
        linarith
      exact hfirst (M₁ *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar)
    exact ⟨ζStar, hctrl, hadj, hstate⟩
  · rintro ⟨ζStar, hctrl, hadj, hstate⟩
    have hfeasStar : IsDiscreteStationaryFeasible Mv D f vStar uStar := by
      rw [isDiscreteStationaryFeasible_iff, twoMass_mv_mulVec_eq hM₂ Mv β hctrl]
      linear_combination hstate
    refine ⟨hfeasStar, fun v u hfeas ↦ ?_⟩
    rw [discreteStationaryCostGen_eq_add_of_kkt hS₁ hS₂ hSv D vd f hβ hctrl hadj hfeasStar hfeas]
    have hq1 : 0 ≤ (1 / 2 : ℝ) * ((v - vStar) ⬝ᵥ (M₁ *ᵥ (v - vStar))) := by
      have := posSemidef_quad_nonneg hM₁.posSemidef (v - vStar)
      positivity
    have hq2 : 0 ≤ (β / 2 : ℝ) * ((u - uStar) ⬝ᵥ (M₂ *ᵥ (u - uStar))) := by
      have := posSemidef_quad_nonneg hM₂.posSemidef (u - uStar)
      positivity
    linarith

/-- Specialization of the general two-mass KKT conditions to `M₁ = M₂ = Mv`: the two-mass
KKT equations collapse to `uStar = (1 / β) • ζStar ∧ IsStationaryKKTSol Mv D vd f β vStar ζStar`.
-/
theorem twoMassKKT_eq_isStationaryKKTSol_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    (β : ℝ) (vStar uStar ζStar : n → ℝ) :
    (Mv *ᵥ uStar = (1 / β) • (Mv *ᵥ ζStar) ∧
      Mv *ᵥ (vStar - vd) + Dᵀ *ᵥ ζStar = 0 ∧
      D *ᵥ vStar - (1 / β) • ((Mv * Mv⁻¹ * Mv) *ᵥ ζStar) - f = 0) ↔
      uStar = (1 / β) • ζStar ∧ IsStationaryKKTSol Mv D vd f β vStar ζStar := by
  have hMv_mul : Mv * Mv⁻¹ * Mv = Mv := by
    rw [posDef_mul_inv hMv, Matrix.one_mul]
  have hctrl_iff : Mv *ᵥ uStar = (1 / β) • (Mv *ᵥ ζStar) ↔ uStar = (1 / β) • ζStar := by
    rw [← mulVec_smul]
    exact hMv.mulVec_injective.eq_iff
  rw [hMv_mul, hctrl_iff, isStationaryKKTSol_iff]

/-- **Global constrained optimality equivalence**: for `Mv.PosDef` and `0 < β`, `(vStar, uStar)`
minimizes `discreteStationaryCost Mv vd β` subject to `D *ᵥ v = Mv *ᵥ u + f` if and only if there
exists `ζStar` with `uStar = (1 / β) • ζStar` and `IsStationaryKKTSol Mv D vd f β vStar ζStar`.
-/
theorem isLeast_discreteStationaryCost_iff_isStationaryKKTSol {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    {β : ℝ} (hβ : 0 < β) (vStar uStar : n → ℝ) :
    (IsDiscreteStationaryFeasible Mv D f vStar uStar ∧
      ∀ v u : n → ℝ, IsDiscreteStationaryFeasible Mv D f v u →
        discreteStationaryCost Mv vd β vStar uStar ≤ discreteStationaryCost Mv vd β v u) ↔
      ∃ ζStar : n → ℝ, uStar = (1 / β) • ζStar ∧ IsStationaryKKTSol Mv D vd f β vStar ζStar := by
  classical
  simp only [discreteStationaryCost_def]
  rw [isLeast_discreteStationaryCostGen_iff hMv hMv hMv D vd f hβ vStar uStar]
  exact exists_congr fun ζStar ↦
    twoMassKKT_eq_isStationaryKKTSol_iff hMv D vd f β vStar uStar ζStar

/-- **Existence and uniqueness of the discrete optimal control**: for `Mv.PosDef`, `0 < β`, and
arbitrary `D`, `vd`, `f`, there exists a unique global minimizer `(vStar, uStar)` of
`discreteStationaryCost Mv vd β` subject to `D *ᵥ v = Mv *ᵥ u + f`. -/
theorem existsUnique_stationary_optimal_control {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) (vd f : n → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    ∃! p : (n → ℝ) × (n → ℝ),
      IsDiscreteStationaryFeasible Mv D f p.1 p.2 ∧
        ∀ v u : n → ℝ, IsDiscreteStationaryFeasible Mv D f v u →
          discreteStationaryCost Mv vd β p.1 p.2 ≤ discreteStationaryCost Mv vd β v u := by
  obtain ⟨⟨vStar, ζStar⟩, hKKT, huniq⟩ := existsUnique_isStationaryKKTSol hMv D vd f hβ
  let uStar : n → ℝ := (1 / β) • ζStar
  have hopt : IsDiscreteStationaryFeasible Mv D f vStar uStar ∧
      ∀ v u : n → ℝ, IsDiscreteStationaryFeasible Mv D f v u →
        discreteStationaryCost Mv vd β vStar uStar ≤ discreteStationaryCost Mv vd β v u :=
    (isLeast_discreteStationaryCost_iff_isStationaryKKTSol hMv D vd f hβ vStar uStar).mpr
      ⟨ζStar, rfl, hKKT⟩
  refine ⟨(vStar, uStar), hopt, ?_⟩
  rintro ⟨v, u⟩ hvu
  obtain ⟨ζ, hu, hKKT'⟩ :=
    (isLeast_discreteStationaryCost_iff_isStationaryKKTSol hMv D vd f hβ v u).mp hvu
  have hp : (v, ζ) = (vStar, ζStar) := huniq (v, ζ) hKKT'
  have hv : v = vStar := congrArg Prod.fst hp
  have hζ : ζ = ζStar := congrArg Prod.snd hp
  ext i
  · exact congrFun hv i
  · rw [hu, hζ]

end OptimalityAndTwoMass

/-! ### 6. Non-Degenerate Concrete Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity witness**: there exist a non-diagonal symmetric positive
definite mass matrix `Mv`, a non-symmetric operator matrix `D ≠ Dᵀ`, regularization `β > 0`,
data `vd, f`, and a unique solution `(vStar, uStar, ζStar)` satisfying all KKT, Schur-complement,
saddle-point invertibility, and strict constrained optimality conclusions simultaneously. -/
theorem exists_nonDiag_stationaryKKT_fin_two_witness :
    ∃ (Mv D : Matrix (Fin 2) (Fin 2) ℝ) (vd f vStar uStar ζStar : Fin 2 → ℝ) (β : ℝ),
      Mv.PosDef ∧ Mv 0 1 ≠ 0 ∧ D ≠ Dᵀ ∧ 0 < β ∧
        uStar = (1 / β) • ζStar ∧
        IsStationaryKKTSol Mv D vd f β vStar ζStar ∧
        stationaryKKTMatrix Mv D β *ᵥ Sum.elim vStar ζStar = stationaryKKTRhs Mv vd f ∧
        (stabilizedSchur Mv D ((1 / β) • Mv)).PosDef ∧
        IsUnit (stationaryKKTMatrix Mv D β) ∧
        IsDiscreteStationaryFeasible Mv D f vStar uStar ∧
        (∀ v u : Fin 2 → ℝ, IsDiscreteStationaryFeasible Mv D f v u →
          discreteStationaryCost Mv vd β vStar uStar ≤ discreteStationaryCost Mv vd β v u) ∧
        (∀ v u : Fin 2 → ℝ, IsDiscreteStationaryFeasible Mv D f v u → (v, u) ≠ (vStar, uStar) →
          discreteStationaryCost Mv vd β vStar uStar < discreteStationaryCost Mv vd β v u) := by
  let Mv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else
      if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 0 else 1
  let vd : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 3
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then (-5 : ℝ) else -3
  let vStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
  let uStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 : ℝ) else 0
  let ζStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 : ℝ) else 0
  let β : ℝ := 1
  have hMv_symm : Mv.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Mv]
  have hMv_pd : Mv.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hMv_symm, fun x hx ↦ ?_⟩
    have hsum : star x ⬝ᵥ (Mv *ᵥ x) =
        x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [Mv, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      apply hx
      push Not at h0
      ext i
      fin_cases i <;> simp [h0.1, h0.2]
    rcases hne with hx0 | hx1
    · have hpos := sq_pos_of_ne_zero hx0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have hpos := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hMv_nondiag : Mv 0 1 ≠ 0 := by
    simp [Mv]
  have hD_nonsymm : D ≠ Dᵀ := by
    intro heq
    have h01 : D 0 1 = Dᵀ 0 1 := congrFun (congrFun heq 0) 1
    simp [D] at h01
  have hβ : (0 : ℝ) < β := by norm_num [β]
  have huStar : uStar = (1 / β) • ζStar := by
    simp [uStar, ζStar, β]
  have hKKT : IsStationaryKKTSol Mv D vd f β vStar ζStar := by
    rw [isStationaryKKTSol_iff]
    constructor
    · ext i
      fin_cases i <;> simp [Mv, D, vd, vStar, ζStar, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i
      fin_cases i
      · simp [Mv, D, f, vStar, ζStar, β, mulVec, dotProduct]
        norm_num
      · simp [Mv, D, f, vStar, ζStar, β, mulVec, dotProduct]
  have hmul : stationaryKKTMatrix Mv D β *ᵥ Sum.elim vStar ζStar = stationaryKKTRhs Mv vd f :=
    (stationaryKKTMatrix_mulVec_iff_isStationaryKKTSol Mv D vd f β vStar ζStar).mpr hKKT
  have hSchur : (stabilizedSchur Mv D ((1 / β) • Mv)).PosDef :=
    posDef_stationaryKKTSchur hMv_pd D hβ
  have hUnit : IsUnit (stationaryKKTMatrix Mv D β) :=
    isUnit_stationaryKKTMatrix hMv_pd D hβ
  have hopt := (isLeast_discreteStationaryCost_iff_isStationaryKKTSol hMv_pd D vd f hβ vStar
    uStar).mpr ⟨ζStar, huStar, hKKT⟩
  have hstrict : ∀ v u : Fin 2 → ℝ, IsDiscreteStationaryFeasible Mv D f v u →
      (v, u) ≠ (vStar, uStar) →
      discreteStationaryCost Mv vd β vStar uStar < discreteStationaryCost Mv vd β v u :=
    fun v u hfeas hne ↦
      discreteStationaryCost_lt_of_isStationaryKKTSol hMv_pd D vd f hβ huStar hKKT hfeas hne
  exact ⟨Mv, D, vd, f, vStar, uStar, ζStar, β, hMv_pd, hMv_nondiag, hD_nonsymm, hβ, huStar,
    hKKT, hmul, hSchur, hUnit, hopt.1, hopt.2, hstrict⟩

/-- **Continuous $L^2$ non-vacuity witness**: on the 1D unit ball `Ω = Metric.ball 0 1`, with
`ιV = D = id` on `Lp ℝ 2 (volume.restrict Ω)`, `β = 1`, `f = 0`, and nonzero desired state
`vd = 1_Ω`, the unique constrained minimizer `(vStar, uStar) = ((1 / 2) • vd, (1 / 2) • vd)` is
nonzero and strictly minimizes `stationaryCostL2 Ω vd 1`. -/
theorem exists_continuous_stationaryCostL2_optimal_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let H := Lp ℝ 2 (volume.restrict Ω)
    ∃ (vd vStar uStar ζStar : H),
      vd ≠ 0 ∧ vStar ≠ 0 ∧ uStar ≠ 0 ∧
        uStar = (1 / (1 : ℝ)) • ζStar ∧
        ContinuousLinearMap.id ℝ H vStar = uStar + 0 ∧
        (∀ δv : H, inner ℝ (vStar - vd) δv + inner ℝ ζStar δv = 0) ∧
        (∀ v u : H, ContinuousLinearMap.id ℝ H v = u + 0 →
          stationaryCostL2 Ω vd 1 vStar uStar ≤ stationaryCostL2 Ω vd 1 v u) ∧
        (∀ v u : H, ContinuousLinearMap.id ℝ H v = u + 0 → (v, u) ≠ (vStar, uStar) →
          stationaryCostL2 Ω vd 1 vStar uStar < stationaryCostL2 Ω vd 1 v u) := by
  intro Ω H
  have hmeas : MeasurableSet Ω := measurableSet_ball
  have hvol_lt : volume.restrict Ω Ω < ⊤ := by
    rw [Measure.restrict_apply_self]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top
  have hvol_pos : 0 < volume.restrict Ω Ω := by
    rw [Measure.restrict_apply_self]
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let vd : H := indicatorConstLp 2 hmeas hvol_lt.ne (1 : ℝ)
  let vStar : H := (1 / 2 : ℝ) • vd
  let uStar : H := (1 / 2 : ℝ) • vd
  let ζStar : H := (1 / 2 : ℝ) • vd
  have hvd_ne : vd ≠ 0 := by
    intro h0
    have hnorm : ‖vd‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    have hsq : ‖vd‖ ^ 2 = (volume.restrict Ω).real Ω := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [vd] using
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (μ := volume.restrict Ω)
          hmeas hmeas hvol_lt.ne hvol_lt.ne
    rw [hsq] at hnorm
    have hpos_real : 0 < (volume.restrict Ω).real Ω :=
      ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
    linarith
  have hv_ne : vStar ≠ 0 := smul_ne_zero (by norm_num) hvd_ne
  have hu_ne : uStar ≠ 0 := smul_ne_zero (by norm_num) hvd_ne
  have hctrl : uStar = (1 / (1 : ℝ)) • ζStar := by simp [uStar, ζStar]
  have hstate : ContinuousLinearMap.id ℝ H vStar = uStar + 0 := by simp [vStar, uStar]
  have hadj : ∀ δv : H, inner ℝ (vStar - vd) δv + inner ℝ ζStar δv = 0 := fun δv ↦ by
    have hsum : (vStar - vd) + ζStar = 0 := by
      dsimp only [vStar, ζStar]
      module
    rw [← inner_add_left, hsum, inner_zero_left]
  refine ⟨vd, vStar, uStar, ζStar, hvd_ne, hv_ne, hu_ne, hctrl, hstate, hadj, ?_, ?_⟩
  · intro v u hfeas
    exact stationaryCostL2_le_of_kkt Ω (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)
      vd 0 one_pos hadj hctrl hstate hfeas
  · intro v u hfeas hne
    exact stationaryCostL2_lt_of_kkt Ω (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)
      Function.injective_id vd 0 one_pos hadj hctrl hstate hfeas hne

end Witnesses

end Papers.arxiv_2408_17312
