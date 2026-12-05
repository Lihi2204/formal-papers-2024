module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roland Becker, Stéphane P. A. Bordas, Franz
   Chouly, Pascal Omnes, "A short perspective on a posteriori error control and adaptive
   discretizations", arXiv:2407.07768, https://arxiv.org/abs/2407.07768, DOI:
   https://doi.org/10.1016/bs.aams.2024.03.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import Papers.arxiv_2407_07768.ErrorEstimation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive Refinement Loop, Pythagorean Reduction, Dörfler Contraction, and Local Efficiency

Formalization of Section 2.4 ("Error estimators and mesh refinement") of Becker–Bordas–Chouly–Omnes
(`arXiv:2407.07768`):

* The four-stage AFEM cycle (`FiniteElement.AFEMStage`: `solve → estimate → mark → refine`) and
  global estimator aggregation `aggregatedEstimator K_mesh η = √(∑ K ∈ K_mesh, η K ^ 2)`
  (`\eqref{eq:eta_somme_des_etaK}`).
* Pythagorean error reduction `‖u - u_{ℓ+1}‖ ^ 2 = ‖u - u_ℓ‖ ^ 2 - ‖u_{ℓ+1} - u_ℓ‖ ^ 2` under
  Galerkin orthogonality (and energy-norm reduction for nested symmetric coercive Ritz–Galerkin
  discretizations).
* Geometric convergence `e_{ℓ+1} ≤ √(1 - 1 / β^2) e_ℓ` from `e_ℓ ≤ β ‖u_{ℓ+1} - u_ℓ‖`
  (`\eqref{eq:simplearg}`).
* Derivation of `\eqref{eq:simplearg}` with `β = C c / θ` from global reliability
  `\eqref{upperbound}`, Dörfler bulk marking `\eqref{eq:marking}` (`FiniteElement.IsDorflerMarked`),
  and the discrete-difference local lower bound `\eqref{eq:assumedlowerbound}`, yielding geometric
  contraction.
* Concrete 1D `L^2((0, 1))` / `P_1` finite element separation witness demonstrating that local
  efficiency `\eqref{efficiencyloc}` does not imply the discrete-difference local lower bound
  `\eqref{eq:assumedlowerbound}` (lines 452–464).

## Main declarations

* `Papers.arxiv_2407_07768.aggregatedEstimator`
* `Papers.arxiv_2407_07768.aggregatedEstimator_sq`
* `Papers.arxiv_2407_07768.error_sq_succ_eq_sub_of_inner_eq_zero`
* `Papers.arxiv_2407_07768.galerkinSolution_energy_sq_succ_eq_sub`
* `Papers.arxiv_2407_07768.error_le_sqrt_contraction_of_simplearg`
* `Papers.arxiv_2407_07768.geom_convergence_of_simplearg`
* `Papers.arxiv_2407_07768.le_mul_norm_sub_of_dorfler_marking`
* `Papers.arxiv_2407_07768.geom_contraction_of_dorfler_marking`
* `Papers.arxiv_2407_07768.unitIntervalCellL2Norm`
* `Papers.arxiv_2407_07768.exists_unitInterval_localEfficiency_not_assumedLowerBound`

## Source correspondence

* `ch1arXiv.tex` (Section 2.4):
  * AFEM loop (`Solve → Estimate → Mark → Adapt`): `FiniteElement.AFEMStage`,
    `FiniteElement.afemNextStage`
  * `\eqref{eq:eta_somme_des_etaK}`: `aggregatedEstimator`, `aggregatedEstimator_sq`
  * Galerkin orthogonality & Pythagorean identity: `error_sq_succ_eq_sub_of_inner_eq_zero`,
    `galerkinSolution_energy_sq_succ_eq_sub`
  * `\eqref{eq:simplearg}` & geometric convergence: `error_le_sqrt_contraction_of_simplearg`,
    `geom_convergence_of_simplearg`
  * `\eqref{eq:assumedlowerbound}`, `\eqref{eq:marking}` & `β = C c / θ`:
    `le_mul_norm_sub_of_dorfler_marking`, `geom_contraction_of_dorfler_marking`
  * `\eqref{efficiencyloc}` non-implication of `\eqref{eq:assumedlowerbound}`:
    `exists_unitInterval_localEfficiency_not_assumedLowerBound`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07768

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Local Indicator Aggregation -/

section Aggregation

variable {α : Type*}

/-- Global error estimator assembled from elementwise indicators `η : α → ℝ` over a mesh
`K_mesh : Finset α`: `η_ℓ = (∑ K ∈ K_mesh, η_K ^ 2) ^ (1 / 2)`. -/
noncomputable def aggregatedEstimator (K_mesh : Finset α) (η : α → ℝ) : ℝ :=
  Real.sqrt (∑ K ∈ K_mesh, (η K) ^ 2)

/-- Definitional unfolding of `aggregatedEstimator`. -/
theorem aggregatedEstimator_def (K_mesh : Finset α) (η : α → ℝ) :
    aggregatedEstimator K_mesh η = Real.sqrt (∑ K ∈ K_mesh, (η K) ^ 2) := rfl

/-- Nonnegativity of `aggregatedEstimator`. -/
theorem aggregatedEstimator_nonneg (K_mesh : Finset α) (η : α → ℝ) :
    0 ≤ aggregatedEstimator K_mesh η := Real.sqrt_nonneg _

/-- On the empty mesh, `aggregatedEstimator` equals `0`. -/
@[simp, grind =]
theorem aggregatedEstimator_empty (η : α → ℝ) :
    aggregatedEstimator (∅ : Finset α) η = 0 := by
  simp [aggregatedEstimator_def]

/-- Squared identity `(aggregatedEstimator K_mesh η) ^ 2 = ∑ K ∈ K_mesh, (η K) ^ 2`. -/
@[simp, grind =]
theorem aggregatedEstimator_sq (K_mesh : Finset α) (η : α → ℝ) :
    (aggregatedEstimator K_mesh η) ^ 2 = ∑ K ∈ K_mesh, (η K) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Aggregation

/-! ### 2. Galerkin Orthogonality, Pythagorean Error Identity, and Geometric Contraction -/

section PythagoreanAndContraction

section InnerProductPythagorean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Pythagorean error reduction identity**: if the next-level error `u - u_next` is orthogonal to
the increment `u_next - u_cur`, then `‖u - u_next‖ ^ 2 = ‖u - u_cur‖ ^ 2 - ‖u_next - u_cur‖ ^ 2`.
-/
theorem error_sq_succ_eq_sub_of_inner_eq_zero {u u_cur u_next : V}
    (horth : ⟪u - u_next, u_next - u_cur⟫_ℝ = 0) :
    ‖u - u_next‖ ^ 2 = ‖u - u_cur‖ ^ 2 - ‖u_next - u_cur‖ ^ 2 := by
  have hsplit : u - u_cur = (u - u_next) + (u_next - u_cur) := by abel
  have hpyth := norm_add_sq_real (u - u_next) (u_next - u_cur)
  rw [← hsplit, horth, mul_zero, add_zero] at hpyth
  linarith

/-- Monotone error decay `‖u - u_next‖ ≤ ‖u - u_cur‖` from the Pythagorean error identity. -/
theorem error_le_of_inner_eq_zero {u u_cur u_next : V}
    (horth : ⟪u - u_next, u_next - u_cur⟫_ℝ = 0) :
    ‖u - u_next‖ ≤ ‖u - u_cur‖ := by
  have hsq := error_sq_succ_eq_sub_of_inner_eq_zero horth
  have hle : ‖u - u_next‖ ^ 2 ≤ ‖u - u_cur‖ ^ 2 := by linarith [sq_nonneg ‖u_next - u_cur‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- For a symmetric coercive bilinear form `B` and nested complete subspaces `V_cur ≤ V_next`,
the Ritz–Galerkin solutions satisfy the `B`-energy Pythagorean reduction identity without extra
orthogonality assumptions. -/
theorem galerkinSolution_energy_sq_succ_eq_sub [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (hSymm : ∀ x y : V, B x y = B y x)
    {V_cur V_next : Submodule ℝ V} [CompleteSpace V_cur] [CompleteSpace V_next]
    (hsub : V_cur ≤ V_next) (ℓ : StrongDual ℝ V) :
    let u := hB.solutionOfFunctional ℓ
    let u_cur : V := (hB.galerkinSolution V_cur ℓ : V)
    let u_next : V := (hB.galerkinSolution V_next ℓ : V)
    B (u - u_next) (u - u_next) =
      B (u - u_cur) (u - u_cur) - B (u_next - u_cur) (u_next - u_cur) := by
  intro u u_cur u_next
  have hmem : u_cur ∈ V_next := hsub (hB.galerkinSolution V_cur ℓ).2
  have hproj : u_next = hB.galerkinProjector V_next u :=
    hB.coe_galerkinSolution_eq_galerkinProjector V_next ℓ
  have hpyth := hB.apply_sub_self_eq_add_of_symm V_next hSymm u hmem
  rw [← hproj] at hpyth
  linarith

end InnerProductPythagorean

section NormContraction

variable {V : Type*} [SeminormedAddCommGroup V]

/-- **Geometric contraction step**: from `e_{ℓ+1}^2 = e_ℓ^2 - ‖u_{ℓ+1} - u_ℓ‖^2` and
`e_ℓ ≤ β * ‖u_{ℓ+1} - u_ℓ‖` (`0 < β`), one obtains `e_{ℓ+1} ≤ √(1 - 1 / β^2) * e_ℓ`. -/
theorem error_le_sqrt_contraction_of_simplearg {u u_cur u_next : V} {β : ℝ}
    (hβ : 0 < β) (hpyth : ‖u - u_next‖ ^ 2 = ‖u - u_cur‖ ^ 2 - ‖u_next - u_cur‖ ^ 2)
    (hbound : ‖u - u_cur‖ ≤ β * ‖u_next - u_cur‖) :
    ‖u - u_next‖ ≤ Real.sqrt (1 - 1 / β ^ 2) * ‖u - u_cur‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (u - u_cur)) with h0 | hpos
  · have h0' : ‖u - u_cur‖ ^ 2 = 0 := by rw [← h0]; norm_num
    have hnext0 : ‖u - u_next‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖u_next - u_cur‖]
    have hnext : ‖u - u_next‖ = 0 := by nlinarith [sq_nonneg ‖u - u_next‖, norm_nonneg (u - u_next)]
    rw [hnext, ← h0, mul_zero]
  · have hdiv : ‖u - u_cur‖ / β ≤ ‖u_next - u_cur‖ := by
      rw [div_le_iff₀ hβ]; linarith
    have hsq_div : (‖u - u_cur‖ / β) ^ 2 ≤ ‖u_next - u_cur‖ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hβ.le) hdiv 2
    have hsq_le : ‖u - u_next‖ ^ 2 ≤ (1 - 1 / β ^ 2) * ‖u - u_cur‖ ^ 2 := by
      have hid : (1 - 1 / β ^ 2) * ‖u - u_cur‖ ^ 2 = ‖u - u_cur‖ ^ 2 - (‖u - u_cur‖ / β) ^ 2 := by
        field_simp [hβ.ne']
      linarith
    have hrhs_nn : 0 ≤ (1 - 1 / β ^ 2) * ‖u - u_cur‖ ^ 2 :=
      (sq_nonneg ‖u - u_next‖).trans hsq_le
    have hcoef_nn : 0 ≤ 1 - 1 / β ^ 2 := by
      nlinarith [sq_pos_of_pos hpos]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hcoef_nn]
    exact hsq_le

/-- **Iterated geometric convergence**: when `1 ≤ β` and every step satisfies Pythagorean error
reduction and `e_ℓ ≤ β * ‖u_{ℓ+1} - u_ℓ‖`, `e_ℓ ≤ ρ ^ ℓ * e_0` with
`ρ = √(1 - 1 / β ^ 2) < 1`, so `e_ℓ → 0` as `ℓ → ∞`. -/
theorem geom_convergence_of_simplearg {u : V} {uSeq : ℕ → V} {β : ℝ}
    (hβ : 1 ≤ β)
    (hpyth : ∀ ℓ : ℕ, ‖u - uSeq (ℓ + 1)‖ ^ 2 = ‖u - uSeq ℓ‖ ^ 2 - ‖uSeq (ℓ + 1) - uSeq ℓ‖ ^ 2)
    (hbound : ∀ ℓ : ℕ, ‖u - uSeq ℓ‖ ≤ β * ‖uSeq (ℓ + 1) - uSeq ℓ‖) :
    (∀ ℓ : ℕ, ‖u - uSeq ℓ‖ ≤ (Real.sqrt (1 - 1 / β ^ 2)) ^ ℓ * ‖u - uSeq 0‖) ∧
      Tendsto (fun ℓ ↦ ‖u - uSeq ℓ‖) atTop (nhds 0) := by
  have hβpos : 0 < β := lt_of_lt_of_le one_pos hβ
  set ρ : ℝ := Real.sqrt (1 - 1 / β ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hβsq : 1 ≤ β ^ 2 := by nlinarith
  have h1_lt : 1 - 1 / β ^ 2 < 1 := by
    have hpos : 0 < 1 / β ^ 2 := by positivity
    linarith
  have hρ_lt : ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using h1_lt
  have hrate : ∀ ℓ : ℕ, ‖u - uSeq ℓ‖ ≤ ρ ^ ℓ * ‖u - uSeq 0‖ := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      have hstep := error_le_sqrt_contraction_of_simplearg hβpos (hpyth ℓ) (hbound ℓ)
      calc ‖u - uSeq (ℓ + 1)‖ ≤ ρ * ‖u - uSeq ℓ‖ := hstep
        _ ≤ ρ * (ρ ^ ℓ * ‖u - uSeq 0‖) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (ℓ + 1) * ‖u - uSeq 0‖ := by rw [pow_succ']; ring
  refine ⟨hrate, squeeze_zero (fun _ ↦ norm_nonneg _) hrate ?_⟩
  have ht : Tendsto (fun ℓ : ℕ ↦ ρ ^ ℓ * ‖u - uSeq 0‖) atTop (nhds (0 * ‖u - uSeq 0‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const _
  simpa using ht

end NormContraction

end PythagoreanAndContraction

/-! ### 3. Dörfler Marking and Local Lower Bound Contraction -/

section DorflerContraction

section DorflerNorm

variable {α V : Type*} [SeminormedAddCommGroup V]

/-- **Dörfler marking + local lower bound implication**: combining global reliability
`e_ℓ ≤ C * η_ℓ`, Dörfler marking `θ^2 ∑_{K ∈ K_ℓ} η_K^2 ≤ ∑_{K ∈ R_ℓ} η_K^2`, the
discrete-difference local lower bound `η_K ≤ c ‖u_{ℓ+1} - u_ℓ‖_K`, and local-to-global norm
superadditivity `∑_{K ∈ R_ℓ} ‖w‖_K^2 ≤ ‖w‖_V^2`, one obtains `e_ℓ ≤ (C c / θ) ‖u_{ℓ+1} - u_ℓ‖`.
-/
theorem le_mul_norm_sub_of_dorfler_marking {K_mesh R_mesh : Finset α} {η : α → ℝ}
    {locNorm : α → V → ℝ} {u u_cur u_next : V} {C c θ : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hθ : 0 < θ)
    (hrel : ‖u - u_cur‖ ≤ C * aggregatedEstimator K_mesh η)
    (hdorfler : FiniteElement.IsDorflerMarked K_mesh R_mesh η (θ ^ 2))
    (hloc : ∀ K ∈ R_mesh, 0 ≤ η K ∧ η K ≤ c * locNorm K (u_next - u_cur))
    (hsum_norm : ∑ K ∈ R_mesh, (locNorm K (u_next - u_cur)) ^ 2 ≤ ‖u_next - u_cur‖ ^ 2) :
    ‖u - u_cur‖ ≤ (C * c / θ) * ‖u_next - u_cur‖ := by
  have hsq1 : ‖u - u_cur‖ ^ 2 ≤ C ^ 2 * ∑ K ∈ K_mesh, (η K) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hrel 2
    rwa [mul_pow, aggregatedEstimator_sq] at h1
  have hsq2 : C ^ 2 * ∑ K ∈ K_mesh, (η K) ^ 2 ≤ (C ^ 2 / θ ^ 2) * ∑ K ∈ R_mesh, (η K) ^ 2 := by
    have hθsq : 0 < θ ^ 2 := sq_pos_of_pos hθ
    rw [div_mul_eq_mul_div, le_div_iff₀ hθsq]
    have hd := mul_le_mul_of_nonneg_left hdorfler.2 (sq_nonneg C)
    linarith
  have hsq3 : ∑ K ∈ R_mesh, (η K) ^ 2 ≤ c ^ 2 * ∑ K ∈ R_mesh, (locNorm K (u_next - u_cur)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun K hK ↦ ?_
    have hpow := pow_le_pow_left₀ (hloc K hK).1 (hloc K hK).2 2
    rwa [mul_pow] at hpow
  have hsq4 : (C ^ 2 / θ ^ 2) * ∑ K ∈ R_mesh, (η K) ^ 2 ≤
      ((C * c / θ) * ‖u_next - u_cur‖) ^ 2 := by
    have hcsq : ∑ K ∈ R_mesh, (η K) ^ 2 ≤ c ^ 2 * ‖u_next - u_cur‖ ^ 2 :=
      hsq3.trans (mul_le_mul_of_nonneg_left hsum_norm (sq_nonneg c))
    calc (C ^ 2 / θ ^ 2) * ∑ K ∈ R_mesh, (η K) ^ 2
        ≤ (C ^ 2 / θ ^ 2) * (c ^ 2 * ‖u_next - u_cur‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcsq (div_nonneg (sq_nonneg C) (sq_nonneg θ))
      _ = ((C * c / θ) * ‖u_next - u_cur‖) ^ 2 := by ring
  have htot : ‖u - u_cur‖ ^ 2 ≤ ((C * c / θ) * ‖u_next - u_cur‖) ^ 2 :=
    (hsq1.trans hsq2).trans hsq4
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg hC hc) hθ.le) (norm_nonneg _))).mp htot

end DorflerNorm

section DorflerInner

variable {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Full Dörfler geometric contraction theorem**: combining Galerkin orthogonality, global
reliability, Dörfler bulk marking, and the discrete-difference local lower bound yields geometric
error contraction `‖u - u_next‖ ≤ √(1 - (θ / (C * c)) ^ 2) * ‖u - u_cur‖`. -/
theorem geom_contraction_of_dorfler_marking {K_mesh R_mesh : Finset α} {η : α → ℝ}
    {locNorm : α → V → ℝ} {u u_cur u_next : V} {C c θ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hθ : 0 < θ)
    (horth : ⟪u - u_next, u_next - u_cur⟫_ℝ = 0)
    (hrel : ‖u - u_cur‖ ≤ C * aggregatedEstimator K_mesh η)
    (hdorfler : FiniteElement.IsDorflerMarked K_mesh R_mesh η (θ ^ 2))
    (hloc : ∀ K ∈ R_mesh, 0 ≤ η K ∧ η K ≤ c * locNorm K (u_next - u_cur))
    (hsum_norm : ∑ K ∈ R_mesh, (locNorm K (u_next - u_cur)) ^ 2 ≤ ‖u_next - u_cur‖ ^ 2) :
    ‖u - u_next‖ ≤ Real.sqrt (1 - (θ / (C * c)) ^ 2) * ‖u - u_cur‖ := by
  have hβ : 0 < C * c / θ := div_pos (mul_pos hC hc) hθ
  have hsimple := le_mul_norm_sub_of_dorfler_marking hC.le hc.le hθ hrel hdorfler hloc hsum_norm
  have hstep := error_le_sqrt_contraction_of_simplearg hβ
    (error_sq_succ_eq_sub_of_inner_eq_zero horth) hsimple
  rwa [show 1 / (C * c / θ) ^ 2 = (θ / (C * c)) ^ 2 by field_simp] at hstep

end DorflerInner

end DorflerContraction

/-! ### 4. Local Efficiency Does Not Imply the Discrete-Difference Lower Bound -/

section NonImplicationWitness

/-- Elementwise `L^2(S)` seminorm of a function `f ∈ UnitIntervalL2` on a measurable subinterval
`S ⊆ (0, 1)`. -/
noncomputable def unitIntervalCellL2Norm (S : Set ℝ) (f : UnitIntervalL2) : ℝ :=
  Real.sqrt (∫ x in S, (f x) ^ 2)

/-- Definitional unfolding of `unitIntervalCellL2Norm`. -/
theorem unitIntervalCellL2Norm_def (S : Set ℝ) (f : UnitIntervalL2) :
    unitIntervalCellL2Norm S f = Real.sqrt (∫ x in S, (f x) ^ 2) := rfl

/-- Nonnegativity of `unitIntervalCellL2Norm`. -/
theorem unitIntervalCellL2Norm_nonneg (S : Set ℝ) (f : UnitIntervalL2) :
    0 ≤ unitIntervalCellL2Norm S f := Real.sqrt_nonneg _

private lemma integral_cos_eight_pi_mul_affine (k : ℕ) (a b : ℝ) :
    ∫ x in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4),
      Real.cos (8 * Real.pi * x) * (a * x + b) = 0 := by
  have hpi : (8 * Real.pi) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    (a * x + b) * Real.sin (8 * Real.pi * x) / (8 * Real.pi) +
      a * Real.cos (8 * Real.pi * x) / ((8 * Real.pi) ^ 2)
  have hderiv : ∀ x ∈ uIcc ((k : ℝ) / 4) (((k + 1 : ℕ) : ℝ) / 4),
      HasDerivAt F (Real.cos (8 * Real.pi * x) * (a * x + b)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ (a * t + b) * Real.sin (8 * Real.pi * t) / (8 * Real.pi))
        ((a * Real.sin (8 * Real.pi * x) +
          (a * x + b) * (Real.cos (8 * Real.pi * x) * (8 * Real.pi))) / (8 * Real.pi)) x := by
      have hlin : HasDerivAt (fun t ↦ a * t + b) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const b
      have hsin : HasDerivAt (fun t ↦ Real.sin (8 * Real.pi * t))
          (Real.cos (8 * Real.pi * x) * (8 * Real.pi)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (8 * Real.pi)).sin
      exact (hlin.mul hsin).div_const (8 * Real.pi)
    have h2 : HasDerivAt (fun t ↦ a * Real.cos (8 * Real.pi * t) / ((8 * Real.pi) ^ 2))
        (a * (-Real.sin (8 * Real.pi * x) * (8 * Real.pi)) / ((8 * Real.pi) ^ 2)) x := by
      have hcos : HasDerivAt (fun t ↦ Real.cos (8 * Real.pi * t))
          (-Real.sin (8 * Real.pi * x) * (8 * Real.pi)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (8 * Real.pi)).cos
      exact (hcos.const_mul a).div_const ((8 * Real.pi) ^ 2)
    convert h1.add h2 using 1
    field_simp [hpi]; ring
  have hcont : Continuous (fun x ↦ Real.cos (8 * Real.pi * x) * (a * x + b)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hval : ∀ m : ℕ, F ((m : ℝ) / 4) = a / ((8 * Real.pi) ^ 2) := fun m ↦ by
    have harg : 8 * Real.pi * ((m : ℝ) / 4) = ((2 * m : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    simp only [F, harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow]; ring
  rw [hval (k + 1), hval k, sub_self]

private lemma integral_cos_eight_pi_mul_hatBasisFun_four (j : Fin 3) (k : Fin 2) :
    ∫ x in ((k.1 : ℝ) / 4)..(((k.1 + 1 : ℕ) : ℝ) / 4),
      Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 4 (j.1 + 1) x = 0 := by
  have hstep : Real.uniformMeshStep 0 1 4 = 1 / 4 := by
    rw [Real.uniformMeshStep_def]; norm_num
  have hnode : ∀ r : ℕ, Real.uniformMeshNode 0 1 4 r = (r : ℝ) / 4 := fun r ↦ by
    rw [Real.uniformMeshNode_def, hstep]; ring
  have haux : ∀ (a b : ℝ),
      (∀ x ∈ Icc ((k.1 : ℝ) / 4) (((k.1 + 1 : ℕ) : ℝ) / 4),
        Real.hatBasisFun 0 1 4 (j.1 + 1) x = a * x + b) →
      ∫ x in ((k.1 : ℝ) / 4)..(((k.1 + 1 : ℕ) : ℝ) / 4),
        Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 4 (j.1 + 1) x = 0 := by
    intro a b hab
    have hle : (k.1 : ℝ) / 4 ≤ (((k.1 + 1 : ℕ) : ℝ) / 4) := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ _)
    rw [intervalIntegral.integral_congr fun x hx ↦
      congrArg (Real.cos (8 * Real.pi * x) * ·) (hab x (uIcc_of_le hle ▸ hx))]
    exact integral_cos_eight_pi_mul_affine k.1 a b
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  interval_cases j <;> interval_cases k
  · refine haux 4 0 fun x hx ↦ ?_
    norm_num at hx
    rw [Real.hatBasisFun_def, hstep, hnode]; norm_num
    rw [abs_of_nonpos (by linarith [hx.2])]
    exact (max_eq_right (by linarith [hx.1])).trans (by ring)
  · refine haux (-4) 2 fun x hx ↦ ?_
    norm_num at hx
    rw [Real.hatBasisFun_def, hstep, hnode]; norm_num
    rw [abs_of_nonneg (by linarith [hx.1])]
    exact (max_eq_right (by linarith [hx.2])).trans (by ring)
  · refine haux 0 0 fun x hx ↦ ?_
    rw [zero_mul, zero_add]
    exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (by norm_num) (by norm_num)
      (by rw [hnode]; norm_num at hx ⊢; exact hx.2)
  · refine haux 4 (-1) fun x hx ↦ ?_
    norm_num at hx
    rw [Real.hatBasisFun_def, hstep, hnode]; norm_num
    rw [abs_of_nonpos (by linarith [hx.2])]
    exact (max_eq_right (by linarith [hx.1])).trans (by ring)
  · refine haux 0 0 fun x hx ↦ ?_
    rw [zero_mul, zero_add]
    exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (by norm_num) (by norm_num)
      (by rw [hnode]; norm_num at hx ⊢; linarith [hx.2])
  · refine haux 0 0 fun x hx ↦ ?_
    rw [zero_mul, zero_add]
    exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (by norm_num) (by norm_num)
      (by rw [hnode]; norm_num at hx ⊢; exact hx.2)

private lemma integral_cos_eight_pi_mul_hatBasisFun_two :
    ∫ x in (0 : ℝ)..(1 / 2),
      Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 2 1 x = 0 := by
  have hstep : Real.uniformMeshStep 0 1 2 = 1 / 2 := by
    rw [Real.uniformMeshStep_def]; norm_num
  have hnode1 : Real.uniformMeshNode 0 1 2 1 = 1 / 2 := by
    rw [Real.uniformMeshNode_def, hstep]; norm_num
  have hcongr : ∀ x ∈ uIcc (0 : ℝ) (1 / 2),
      Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 2 1 x =
        Real.cos (8 * Real.pi * x) * (2 * x + 0) := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx
    congr 1
    rw [Real.hatBasisFun_def, hstep, hnode1, abs_of_nonpos (by linarith [hx.2])]
    exact (max_eq_right (by linarith [hx.1])).trans (by ring)
  have hc : Continuous fun x ↦ Real.cos (8 * Real.pi * x) * (2 * x + 0) := by fun_prop
  rw [intervalIntegral.integral_congr hcongr,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / 4)) (hc.intervalIntegrable (1 / 4) (1 / 2))]
  have h0 := integral_cos_eight_pi_mul_affine 0 2 0
  have h1 := integral_cos_eight_pi_mul_affine 1 2 0
  norm_num at h0 h1
  simp only [add_zero]
  linarith

/-- **Non-implication between local efficiency and discrete-difference lower bounds**: on
`UnitIntervalL2 = L^2((0, 1))` with coarse and fine conforming `P_1` spaces `unitP1Submodule 1`
(`h = 1/2`, cells `K₀ = (0, 1/2)` and `K₁ = (1/2, 1)`) and `unitP1Submodule 3` (`h = 1/4`), there
exist `u ∈ L^2((0, 1))` and positive cell indicators `η` such that `η` satisfies local efficiency
(`η_k ≤ ‖u - u₀‖_{K_k}`, even on single-cell patches) while the discrete-difference lower bound
`η_0 ≤ c ‖u₁ - u₀‖_{K₀}` fails for every constant `c : ℝ`. -/
theorem exists_unitInterval_localEfficiency_not_assumedLowerBound :
    ∃ (u : UnitIntervalL2) (u₀ u₁ : UnitIntervalL2) (η : Fin 2 → ℝ),
      u₀ = (unitP1Proj 1 u : UnitIntervalL2) ∧
      u₁ = (unitP1Proj 3 u : UnitIntervalL2) ∧
      (∀ k : Fin 2, 0 ≤ η k ∧
        η k ≤ 1 * unitIntervalCellL2Norm
          (if k = 0 then Ioo (0 : ℝ) (1 / 2) else Ioo (1 / 2 : ℝ) 1) (u - u₀)) ∧
      0 < η 0 ∧
      ∀ c : ℝ, ¬ (η 0 ≤ c * unitIntervalCellL2Norm (Ioo (0 : ℝ) (1 / 2)) (u₁ - u₀)) := by
  let uFun : ℝ → ℝ := fun x ↦ if x < 1 / 2 then Real.cos (8 * Real.pi * x) else 0
  have hm_u : AEStronglyMeasurable uFun (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const).aestronglyMeasurable
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hu_mem : MemLp uFun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound hm_u 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [uFun]; split_ifs
      · simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _
      · norm_num)
  let u : UnitIntervalL2 := hu_mem.toLp uFun
  have hu_ae : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] uFun := hu_mem.coeFn_toLp
  have hu_orth_3 : ∀ j : Fin 3, ⟪u, unitP1HatL2 3 j⟫_ℝ = 0 := by
    intro j
    rw [unitP1HatL2_def]
    have hc4 : Continuous fun x ↦
        Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 4 (j.1 + 1) x :=
      (by fun_prop : Continuous fun x ↦ Real.cos (8 * Real.pi * x)).mul
        (Real.continuous_hatBasisFun 0 1 4 (j.1 + 1))
    have h1 := inner_toLp_unitInterval hu_mem
      (memLp_unitInterval_of_continuousOn
        (Real.continuous_hatBasisFun 0 1 4 (j.1 + 1)).continuousOn)
    change ⟪u, _⟫_ℝ = _ at h1
    rw [h1]
    have hsplit : (∫ x in (0 : ℝ)..1, uFun x * Real.hatBasisFun 0 1 4 (j.1 + 1) x) =
        (∫ x in (0 : ℝ)..(1 / 4), Real.cos (8 * Real.pi * x) *
          Real.hatBasisFun 0 1 4 (j.1 + 1) x) +
        (∫ x in (1 / 4 : ℝ)..(1 / 2), Real.cos (8 * Real.pi * x) *
          Real.hatBasisFun 0 1 4 (j.1 + 1) x) := by
      have hi1 : IntervalIntegrable (fun x ↦ uFun x * Real.hatBasisFun 0 1 4 (j.1 + 1) x)
          volume 0 (1 / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
        refine ((hc4.intervalIntegrable 0 (1 / 2)).1.mono_set Ioo_subset_Ioc_self).congr_fun
          (fun x hx ↦ ?_) measurableSet_Ioo
        simp only [uFun, hx.2, ↓reduceIte]
      have hi2 : IntervalIntegrable (fun x ↦ uFun x * Real.hatBasisFun 0 1 4 (j.1 + 1) x)
          volume (1 / 2) 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
        refine (integrableOn_zero (μ := volume) (s := Ioo (1 / 2 : ℝ) 1)).congr_fun
          (fun x hx ↦ ?_) measurableSet_Ioo
        simp only [uFun, not_lt.mpr hx.1.le, ↓reduceIte, zero_mul]
      have h01 := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have htail : ∫ x in (1 / 2 : ℝ)..1, uFun x * Real.hatBasisFun 0 1 4 (j.1 + 1) x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le (by norm_num)] at hx
        simp only [uFun, not_lt.mpr hx.1, ↓reduceIte, zero_mul]
      have hhead : ∫ x in (0 : ℝ)..(1 / 2), uFun x * Real.hatBasisFun 0 1 4 (j.1 + 1) x =
          (∫ x in (0 : ℝ)..(1 / 4), Real.cos (8 * Real.pi * x) *
            Real.hatBasisFun 0 1 4 (j.1 + 1) x) +
          (∫ x in (1 / 4 : ℝ)..(1 / 2), Real.cos (8 * Real.pi * x) *
            Real.hatBasisFun 0 1 4 (j.1 + 1) x) := by
        have ha : ∫ x in (0 : ℝ)..(1 / 2), uFun x * Real.hatBasisFun 0 1 4 (j.1 + 1) x =
            ∫ x in (0 : ℝ)..(1 / 2),
              Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 4 (j.1 + 1) x := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num),
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            simp only [uFun, hx.2, ↓reduceIte]
        rw [ha]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hc4.intervalIntegrable 0 (1 / 4)) (hc4.intervalIntegrable (1 / 4) (1 / 2))).symm
      rw [h01, htail, add_zero, hhead]
    have hz0 := integral_cos_eight_pi_mul_hatBasisFun_four j 0
    have hz1 := integral_cos_eight_pi_mul_hatBasisFun_four j 1
    norm_num at hz0 hz1
    rw [hsplit, hz0, hz1, add_zero]
  have hu_orth_1 : ⟪u, unitP1HatL2 1 0⟫_ℝ = 0 := by
    rw [unitP1HatL2_def]
    simp only [Fin.val_zero, Nat.reduceAdd]
    have hc2 : Continuous fun x ↦
        Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 2 1 x :=
      (by fun_prop : Continuous fun x ↦ Real.cos (8 * Real.pi * x)).mul
        (Real.continuous_hatBasisFun 0 1 2 1)
    have h1 := inner_toLp_unitInterval hu_mem
      (memLp_unitInterval_of_continuousOn
        (Real.continuous_hatBasisFun 0 1 2 1).continuousOn)
    change ⟪u, _⟫_ℝ = _ at h1
    rw [h1]
    have hi1 : IntervalIntegrable (fun x ↦ uFun x * Real.hatBasisFun 0 1 2 1 x)
        volume 0 (1 / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      refine ((hc2.intervalIntegrable 0 (1 / 2)).1.mono_set Ioo_subset_Ioc_self).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioo
      simp only [uFun, hx.2, ↓reduceIte]
    have hi2 : IntervalIntegrable (fun x ↦ uFun x * Real.hatBasisFun 0 1 2 1 x)
        volume (1 / 2) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      refine (integrableOn_zero (μ := volume) (s := Ioo (1 / 2 : ℝ) 1)).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioo
      simp only [uFun, not_lt.mpr hx.1.le, ↓reduceIte, zero_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have htail : ∫ x in (1 / 2 : ℝ)..1, uFun x * Real.hatBasisFun 0 1 2 1 x = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (by norm_num)] at hx
      simp only [uFun, not_lt.mpr hx.1, ↓reduceIte, zero_mul]
    have hhead : ∫ x in (0 : ℝ)..(1 / 2), uFun x * Real.hatBasisFun 0 1 2 1 x =
        ∫ x in (0 : ℝ)..(1 / 2), Real.cos (8 * Real.pi * x) * Real.hatBasisFun 0 1 2 1 x := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        simp only [uFun, hx.2, ↓reduceIte]
    rw [hhead, htail, add_zero, integral_cos_eight_pi_mul_hatBasisFun_two]
  have hp1_zero : (unitP1Proj 1 u : UnitIntervalL2) = 0 := by
    have hzero : unitP1Proj 1 u = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_unitP1Proj_eq, inner_zero_left]
      set w : UnitIntervalL2 := (v : UnitIntervalL2)
      have hv : w ∈ unitP1Submodule 1 := v.2
      rw [unitP1Submodule_def] at hv
      refine Submodule.span_induction (p := fun y _ ↦ ⟪u, y⟫_ℝ = 0) ?_ (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
      rintro _ ⟨j, rfl⟩
      fin_cases j
      exact hu_orth_1
    rw [hzero, Submodule.coe_zero]
  have hp3_zero : (unitP1Proj 3 u : UnitIntervalL2) = 0 := by
    have hzero : unitP1Proj 3 u = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_unitP1Proj_eq, inner_zero_left]
      set w : UnitIntervalL2 := (v : UnitIntervalL2)
      have hv : w ∈ unitP1Submodule 3 := v.2
      rw [unitP1Submodule_def] at hv
      refine Submodule.span_induction (p := fun y _ ↦ ⟪u, y⟫_ℝ = 0) ?_ (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
      rintro _ ⟨j, rfl⟩
      exact hu_orth_3 j
    rw [hzero, Submodule.coe_zero]
  let η : Fin 2 → ℝ := fun k ↦
    unitIntervalCellL2Norm (if k = 0 then Ioo (0 : ℝ) (1 / 2) else Ioo (1 / 2 : ℝ) 1) (u - 0)
  have hK₀_sub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hnorm_pos : 0 < η 0 := by
    dsimp only [η]
    simp only [↓reduceIte, sub_zero, unitIntervalCellL2Norm_def]
    have hae_K₀ : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] uFun :=
      ae_mono (Measure.restrict_mono hK₀_sub le_rfl) hu_ae
    have hint_eq : ∫ x in Ioo (0 : ℝ) (1 / 2), ((u : ℝ → ℝ) x) ^ 2 =
        ∫ x in Ioo (0 : ℝ) (1 / 2), (uFun x) ^ 2 :=
      integral_congr_ae (by filter_upwards [hae_K₀] with x hx; rw [hx])
    have hcos_sq : ∫ x in Ioo (0 : ℝ) (1 / 2), (uFun x) ^ 2 =
        ∫ x in (0 : ℝ)..(1 / 2), (Real.cos (8 * Real.pi * x)) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        simp only [uFun, hx.2, ↓reduceIte]
    have hval : ∫ x in (0 : ℝ)..(1 / 2), (Real.cos (8 * Real.pi * x)) ^ 2 = 1 / 4 := by
      let G : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (16 * Real.pi * x) / (32 * Real.pi)
      have hG : ∀ x ∈ uIcc (0 : ℝ) (1 / 2),
          HasDerivAt G ((Real.cos (8 * Real.pi * x)) ^ 2) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t ↦ t / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const 2
        have h2 : HasDerivAt (fun t ↦ Real.sin (16 * Real.pi * t) / (32 * Real.pi))
            (Real.cos (16 * Real.pi * x) * (16 * Real.pi) / (32 * Real.pi)) x := by
          have hsin : HasDerivAt (fun t ↦ Real.sin (16 * Real.pi * t))
              (Real.cos (16 * Real.pi * x) * (16 * Real.pi)) x := by
            simpa [mul_comm] using ((hasDerivAt_id x).const_mul (16 * Real.pi)).sin
          exact hsin.div_const (32 * Real.pi)
        convert h1.add h2 using 1
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hdouble : Real.cos (16 * Real.pi * x) = 2 * (Real.cos (8 * Real.pi * x)) ^ 2 - 1 := by
          rw [show 16 * Real.pi * x = 2 * (8 * Real.pi * x) by ring, Real.cos_two_mul]
        rw [hdouble]; field_simp [hpi]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        ((by fun_prop : Continuous fun x ↦ (Real.cos (8 * Real.pi * x)) ^ 2).intervalIntegrable
          0 (1 / 2))]
      simp only [G, mul_zero, Real.sin_zero, zero_div, add_zero,
        show 16 * Real.pi * (1 / 2) = ((8 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
      norm_num
    rw [hint_eq, hcos_sq, hval]
    positivity
  refine ⟨u, (unitP1Proj 1 u : UnitIntervalL2), (unitP1Proj 3 u : UnitIntervalL2), η,
    rfl, rfl, fun k ↦ ⟨unitIntervalCellL2Norm_nonneg _ _, ?_⟩, hnorm_pos, fun c hle ↦ ?_⟩
  · rw [hp1_zero, one_mul]
  · have hdiff0 : (unitP1Proj 3 u : UnitIntervalL2) - (unitP1Proj 1 u : UnitIntervalL2) = 0 := by
      rw [hp3_zero, hp1_zero, sub_zero]
    have hcell0 : unitIntervalCellL2Norm (Ioo (0 : ℝ) (1 / 2))
        ((unitP1Proj 3 u : UnitIntervalL2) - (unitP1Proj 1 u : UnitIntervalL2)) = 0 := by
      rw [hdiff0, unitIntervalCellL2Norm_def]
      have hz : ∫ x in Ioo (0 : ℝ) (1 / 2), ((0 : UnitIntervalL2) x) ^ 2 = 0 := by
        have hz' : (fun x ↦ ((0 : UnitIntervalL2) x) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_mono (Measure.restrict_mono hK₀_sub le_rfl)
            (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))] with x hx
          rw [hx, Pi.zero_apply]; norm_num
        rw [integral_congr_ae hz', integral_zero]
      rw [hz, Real.sqrt_zero]
    rw [hcell0, mul_zero] at hle
    linarith

end NonImplicationWitness

end Papers.arxiv_2407_07768
