module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v1),
   https://arxiv.org/abs/2406.06514v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06514.ConfidenceBounds
public import Papers.arxiv_2406_06514.PerturbationBounds

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Papers.arxiv_2406_06514.CertificateControl
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Repaired Proposition 2 and End-to-End `RF-CCF-SOCP` Safety

Formalization of the assembled Proposition 2 bounds (,
`root.tex:855–938`), end-to-end probabilistic `RF-CCF-SOCP` safety guarantees, and
unconditional non-degenerate joint witnesses (`N = 2`, `D = 2`, `H = EuclideanSpace ℝ (Fin 2)`,
non-constant kernel/RF maps, control-dependent dynamics, and i.i.d. Rademacher noise on
`Measure.infinitePi`) of `arXiv:2406.06514v1` (*Random Features Approximation for Control-Affine
Systems*, Kazemian–Sattar–Dean, L4DC 2024) in Lean with standard axioms. The
componentwise-to-compound ADP and AD safety theorems live in
`Papers/arxiv_2406_06514/CompoundSafetyBounds.lean`.

## Main declarations

* `prop2PolyNu`, `prop2PolyIota`, `prop2PolyDelta`, `prop2UncondCVar`, `prop2UncondNu`,
  `prop2UncondDelta`, `abs_target_sub_rfPosteriorMean_le_prop2_repaired`,
  `abs_target_sub_rfPosteriorMean_le_prop2_of_one_le_std_add`,
  `abs_target_sub_rfPosteriorMean_le_prop2_poly`,
  `abs_target_sub_rfPosteriorMean_le_prop2_uncond_poly`,
  `abs_target_sub_rfPosteriorMean_le_prop2_paperParams`.
* `prop2Beta`, `prop2DataBound`, `rfCcfSocp_probabilistic_safety`,
  `rfCcfSocp_probabilistic_safety_srinivas`, `rfCcfSocp_probabilistic_safety_poly`,
  `rfCcfSocp_probabilistic_safety_uncond_poly`,
  `rfCcfSocp_probabilistic_safety_srinivas_uncond_poly`,
  `rfCcfSocp_probabilistic_safety_union_bound`.
* `prop2_joint_domain_inhabited`, `rfCcfSocp_probabilistic_safety_joint_witness`,
  `rfCcfSocp_probabilistic_safety_union_bound_witness`.
-/

public section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2406_06514

/-! ### 1. Repaired Proposition 2 Polynomial Bounds and Paper Parameterization -/

section RepairedPropositionTwoPoly

/-- Linear-in-`‖uTest‖` coefficient `ν` in the polynomial Proposition 2 error bound. -/
noncomputable def prop2PolyNu {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (reg β B_z κ : ℝ) : ℝ :=
  (2 * β * κ * reg⁻¹ + B_z * reg⁻¹) * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ))

/-- Unfolding equation for `prop2PolyNu`. -/
lemma prop2PolyNu_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m)) (reg β B_z κ : ℝ) :
    prop2PolyNu u reg β B_z κ =
      (2 * β * κ * reg⁻¹ + B_z * reg⁻¹) * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) := by
  unfold prop2PolyNu; rfl

/-- Quadratic-in-`‖uTest‖` coefficient `ι` in the polynomial Proposition 2 error bound. -/
noncomputable def prop2PolyIota {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (reg β ε : ℝ) : ℝ :=
  β * (1 + ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) * reg⁻¹)

/-- Unfolding equation for `prop2PolyIota`. -/
lemma prop2PolyIota_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m)) (reg β ε : ℝ) :
    prop2PolyIota u reg β ε = β * (1 + ε * ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) * reg⁻¹) := by
  unfold prop2PolyIota; rfl

/-- Constant term `Δ` in the polynomial Proposition 2 error bound. -/
noncomputable def prop2PolyDelta {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (reg β ε B_z κ : ℝ) : ℝ :=
  let B_U := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
  let r := Real.sqrt B_U
  β * (1 + ε * B_U * reg⁻¹ + 2 * κ * reg⁻¹ * r + κ ^ 2 * reg⁻¹ ^ 2 * B_U) +
    B_z * reg⁻¹ * r + B_z * κ * reg⁻¹ ^ 2 * B_U

/-- Unfolding equation for `prop2PolyDelta`. -/
lemma prop2PolyDelta_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m)) (reg β ε B_z κ : ℝ) :
    prop2PolyDelta u reg β ε B_z κ =
      let B_U := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
      let r := Real.sqrt B_U
      β * (1 + ε * B_U * reg⁻¹ + 2 * κ * reg⁻¹ * r + κ ^ 2 * reg⁻¹ ^ 2 * B_U) +
        B_z * reg⁻¹ * r + B_z * κ * reg⁻¹ ^ 2 * B_U := by
  unfold prop2PolyDelta; rfl

/-- Square-root variance factor `c_var` in the unconditional affine Proposition 2 bound. -/
noncomputable def prop2UncondCVar {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (reg ε κ : ℝ) : ℝ :=
  let B_U := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
  Real.sqrt (ε * (1 + ε * B_U * reg⁻¹ + 2 * κ * reg⁻¹ * Real.sqrt B_U +
    κ ^ 2 * reg⁻¹ ^ 2 * B_U))

/-- Unfolding equation for `prop2UncondCVar`. -/
lemma prop2UncondCVar_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m)) (reg ε κ : ℝ) :
    prop2UncondCVar u reg ε κ =
      let B_U := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
      Real.sqrt (ε * (1 + ε * B_U * reg⁻¹ + 2 * κ * reg⁻¹ * Real.sqrt B_U +
        κ ^ 2 * reg⁻¹ ^ 2 * B_U)) := by
  unfold prop2UncondCVar; rfl

/-- Linear-in-`‖uTest‖` coefficient `ν₀` in the unconditional affine Proposition 2 bound. -/
noncomputable def prop2UncondNu {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (reg β ε B_z κ : ℝ) : ℝ :=
  β * prop2UncondCVar u reg ε κ +
    ε * B_z * reg⁻¹ * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ))

/-- Unfolding equation for `prop2UncondNu`. -/
lemma prop2UncondNu_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m)) (reg β ε B_z κ : ℝ) :
    prop2UncondNu u reg β ε B_z κ =
      β * prop2UncondCVar u reg ε κ +
        ε * B_z * reg⁻¹ * Real.sqrt ((∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)) := by
  unfold prop2UncondNu; rfl

/-- Constant term `Δ₀` in the unconditional affine Proposition 2 bound. -/
noncomputable def prop2UncondDelta {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (reg β ε B_z κ : ℝ) : ℝ :=
  let B_U := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
  β * prop2UncondCVar u reg ε κ + ε * B_z * reg⁻¹ * Real.sqrt B_U +
    ε * B_z * κ * reg⁻¹ ^ 2 * B_U

/-- Unfolding equation for `prop2UncondDelta`. -/
lemma prop2UncondDelta_def {N m : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m)) (reg β ε B_z κ : ℝ) :
    prop2UncondDelta u reg β ε B_z κ =
      let B_U := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
      β * prop2UncondCVar u reg ε κ + ε * B_z * reg⁻¹ * Real.sqrt B_U +
        ε * B_z * κ * reg⁻¹ ^ 2 * B_U := by
  unfold prop2UncondDelta; rfl

/-- Repaired deterministic Proposition 2 (, `root.tex:855–938`). -/
theorem abs_target_sub_rfPosteriorMean_le_prop2_repaired {X H : Type*} {N m D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X × EuclideanSpace ℝ (Fin m) → H)
    (k : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) (w : H) {reg β ε B_z κ : ℝ}
    (hreg : 0 < reg) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hz : ‖WithLp.toLp 2 z‖ ≤ B_z)
    (hκ : ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    (hgp_ci : |⟪w, φ (xTest, uTest)⟫_ℝ -
      gpPosteriorMean k (fun i ↦ (x i, u i)) z reg (xTest, uTest)| ≤
      β * gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest)) :
    let s := fun i ↦ (x i, u i)
    |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      β * rfPosteriorStd φHat s reg (xTest, uTest) +
        β * Real.sqrt (prop2DeltaVar u uTest reg ε κ) + prop2DeltaMean u uTest reg ε B_z κ := by
  intro s
  obtain ⟨hv_gp, hv_rf, hmean_pert, hvar_pert⟩ := prop2_mean_var_pert φ k hk φHat x u z xTest uTest
    hreg hε hz hκ happrox_train happrox_cross happrox_self
  have hstd_pert : |gpPosteriorStd k s reg (xTest, uTest) -
    rfPosteriorStd φHat s reg (xTest, uTest)| ≤
      Real.sqrt (prop2DeltaVar u uTest reg ε κ) := by
    rw [gpPosteriorStd_def, rfPosteriorStd_def]
    exact (abs_sqrt_sub_sqrt_le_sqrt_abs_sub hv_gp hv_rf).trans (Real.sqrt_le_sqrt hvar_pert)
  exact prop2_target_le_of_mean_std φ k φHat s z xTest uTest w hβ hgp_ci hstd_pert hmean_pert

/-- Linear-variance RF-GP perturbation bound under `1 ≤ gpPosteriorStd + rfPosteriorStd`. -/
theorem abs_target_sub_rfPosteriorMean_le_prop2_of_one_le_std_add {X H : Type*} {N m D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X × EuclideanSpace ℝ (Fin m) → H)
    (k : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) (w : H) {reg β ε B_z κ : ℝ}
    (hreg : 0 < reg) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hz : ‖WithLp.toLp 2 z‖ ≤ B_z)
    (hκ : ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    (hgp_ci : |⟪w, φ (xTest, uTest)⟫_ℝ -
      gpPosteriorMean k (fun i ↦ (x i, u i)) z reg (xTest, uTest)| ≤
      β * gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest))
    (hstd_sum : 1 ≤ gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest) +
      rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest)) :
    let s := fun i ↦ (x i, u i)
    |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      β * rfPosteriorStd φHat s reg (xTest, uTest) +
        β * prop2DeltaVar u uTest reg ε κ + prop2DeltaMean u uTest reg ε B_z κ := by
  intro s
  obtain ⟨hv_gp, hv_rf, hmean_pert, hvar_pert⟩ := prop2_mean_var_pert φ k hk φHat x u z xTest uTest
    hreg hε hz hκ happrox_train happrox_cross happrox_self
  have hstd_pert : |gpPosteriorStd k s reg (xTest, uTest) -
    rfPosteriorStd φHat s reg (xTest, uTest)| ≤
      prop2DeltaVar u uTest reg ε κ := by
    rw [gpPosteriorStd_def, rfPosteriorStd_def] at hstd_sum ⊢
    exact (abs_sqrt_sub_sqrt_le_of_one_le_add hv_gp hv_rf hstd_sum).trans hvar_pert
  exact prop2_target_le_of_mean_std φ k φHat s z xTest uTest w hβ hgp_ci hstd_pert hmean_pert

/-- Explicit `uTest`-independent polynomial RF-GP error bound under `1 ≤ σ + σ̂`. -/
theorem abs_target_sub_rfPosteriorMean_le_prop2_poly {X H : Type*} {N m D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X × EuclideanSpace ℝ (Fin m) → H)
    (k : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) (w : H) {reg β ε B_z κ : ℝ}
    (hreg : 0 < reg) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hz : ‖WithLp.toLp 2 z‖ ≤ B_z)
    (hκ : ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    (hgp_ci : |⟪w, φ (xTest, uTest)⟫_ℝ -
      gpPosteriorMean k (fun i ↦ (x i, u i)) z reg (xTest, uTest)| ≤
      β * gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest))
    (hstd_sum : 1 ≤ gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest) +
      rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest)) :
    let s := fun i ↦ (x i, u i)
    |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      β * rfPosteriorStd φHat s reg (xTest, uTest) + ε * (prop2PolyNu u reg β B_z κ * ‖uTest‖ +
        prop2PolyIota u reg β ε * ‖uTest‖ ^ 2 + prop2PolyDelta u reg β ε B_z κ) := by
  intro s
  have hbase := abs_target_sub_rfPosteriorMean_le_prop2_of_one_le_std_add φ k hk φHat x u z xTest
    uTest w hreg hβ hε hz hκ happrox_train happrox_cross happrox_self hgp_ci hstd_sum
  dsimp only at hbase
  let B_U : ℝ := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
  let r : ℝ := Real.sqrt B_U
  let γ_u : ℝ := Real.sqrt (‖uTest‖ ^ 2 + 1)
  have hB_U0 : 0 ≤ B_U := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
  have hB_z0 : 0 ≤ B_z := (norm_nonneg _).trans hz
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have hr_sq : r ^ 2 = B_U := Real.sq_sqrt hB_U0
  have hγ_sq : γ_u ^ 2 = ‖uTest‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hγ_le : γ_u ≤ ‖uTest‖ + 1 := sqrt_norm_sq_add_one_le uTest
  have hν0 : 0 ≤ (2 * β * κ * reg⁻¹ + B_z * reg⁻¹) * r :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hcomb : β * prop2DeltaVar u uTest reg ε κ + prop2DeltaMean u uTest reg ε B_z κ ≤
      ε * (prop2PolyNu u reg β B_z κ * ‖uTest‖ + prop2PolyIota u reg β ε * ‖uTest‖ ^ 2 +
        prop2PolyDelta u reg β ε B_z κ) := by
    rw [prop2DeltaVar_def, prop2DeltaMean_def, prop2PolyNu_def, prop2PolyIota_def,
      prop2PolyDelta_def]; dsimp only
    have hsplit :
        β * (ε * γ_u ^ 2 + (2 * κ + ε * r * γ_u) * reg⁻¹ * (ε * r * γ_u) +
            κ ^ 2 * reg⁻¹ ^ 2 * (ε * B_U)) +
          (B_z * reg⁻¹ * (ε * r * γ_u) + B_z * κ * reg⁻¹ ^ 2 * (ε * B_U)) =
        ε * β * (1 + ε * B_U * reg⁻¹) * γ_u ^ 2 + ε ^ 2 * β * reg⁻¹ * (r ^ 2 - B_U) * γ_u ^ 2 +
          ε * (((2 * β * κ * reg⁻¹ + B_z * reg⁻¹) * r) * γ_u +
            (β * κ ^ 2 * reg⁻¹ ^ 2 * B_U + B_z * κ * reg⁻¹ ^ 2 * B_U)) := by ring
    change β * (ε * γ_u ^ 2 + (2 * κ + ε * r * γ_u) * reg⁻¹ * (ε * r * γ_u) +
        κ ^ 2 * reg⁻¹ ^ 2 * (ε * B_U)) +
      (B_z * reg⁻¹ * (ε * r * γ_u) + B_z * κ * reg⁻¹ ^ 2 * (ε * B_U)) ≤ _
    rw [hsplit, hr_sq, sub_self, mul_zero, zero_mul, add_zero, hγ_sq]
    have hlin := mul_le_mul_of_nonneg_left hγ_le hν0
    nlinarith
  linarith

/-- Unconditional `uTest`-independent affine-in-`‖uTest‖` RF-GP error bound. -/
theorem abs_target_sub_rfPosteriorMean_le_prop2_uncond_poly {X H : Type*} {N m D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X × EuclideanSpace ℝ (Fin m) → H)
    (k : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) (w : H) {reg β ε B_z κ : ℝ}
    (hreg : 0 < reg) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hz : ‖WithLp.toLp 2 z‖ ≤ B_z)
    (hκ : ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    (hgp_ci : |⟪w, φ (xTest, uTest)⟫_ℝ -
      gpPosteriorMean k (fun i ↦ (x i, u i)) z reg (xTest, uTest)| ≤
      β * gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest)) :
    let s := fun i ↦ (x i, u i)
    |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      β * rfPosteriorStd φHat s reg (xTest, uTest) +
        (prop2UncondNu u reg β ε B_z κ * ‖uTest‖ + prop2UncondDelta u reg β ε B_z κ) := by
  intro s
  have hbase := abs_target_sub_rfPosteriorMean_le_prop2_repaired φ k hk φHat x u z xTest uTest w
    hreg hβ hε hz hκ happrox_train happrox_cross happrox_self hgp_ci
  dsimp only at hbase
  let B_U : ℝ := (∑ i : Fin N, ‖u i‖ ^ 2) + (N : ℝ)
  let r : ℝ := Real.sqrt B_U
  let γ_u : ℝ := Real.sqrt (‖uTest‖ ^ 2 + 1)
  let A : ℝ := ε * (1 + ε * B_U * reg⁻¹ + 2 * κ * reg⁻¹ * r + κ ^ 2 * reg⁻¹ ^ 2 * B_U)
  let c_var : ℝ := Real.sqrt A
  have hB_U0 : 0 ≤ B_U := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
  have hB_z0 : 0 ≤ B_z := (norm_nonneg _).trans hz
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hγ0 : 0 ≤ γ_u := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = B_U := Real.sq_sqrt hB_U0
  have h1_le_γ_sq : 1 ≤ γ_u ^ 2 := by
    dsimp only [γ_u]; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖uTest‖]
  have hγ_le_sq : γ_u ≤ γ_u ^ 2 := by
    have h1 : 1 ≤ γ_u := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖uTest‖]); nlinarith
  have hγ_le : γ_u ≤ ‖uTest‖ + 1 := sqrt_norm_sq_add_one_le uTest
  have hA0 : 0 ≤ A := mul_nonneg hε (by positivity)
  have hΔ_var_le : ε * γ_u ^ 2 + (2 * κ + ε * r * γ_u) * reg⁻¹ * (ε * r * γ_u) +
      κ ^ 2 * reg⁻¹ ^ 2 * (ε * B_U) ≤ (c_var * γ_u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA0]
    have hsplit : ε * γ_u ^ 2 + (2 * κ + ε * r * γ_u) * reg⁻¹ * (ε * r * γ_u) +
          κ ^ 2 * reg⁻¹ ^ 2 * (ε * B_U) =
        ε * γ_u ^ 2 + ε ^ 2 * reg⁻¹ * B_U * γ_u ^ 2 + ε ^ 2 * reg⁻¹ * (r ^ 2 - B_U) * γ_u ^ 2 +
          (2 * ε * κ * reg⁻¹ * r) * γ_u + (ε * κ ^ 2 * reg⁻¹ ^ 2 * B_U) * 1 := by ring
    rw [hsplit, hr_sq, sub_self, mul_zero, zero_mul, add_zero]
    have h1 := mul_le_mul_of_nonneg_left hγ_le_sq (by positivity : 0 ≤ 2 * ε * κ * reg⁻¹ * r)
    have h2 := mul_le_mul_of_nonneg_left h1_le_γ_sq (by positivity : 0 ≤
      ε * κ ^ 2 * reg⁻¹ ^ 2 * B_U)
    have hrhs : A * γ_u ^ 2 = ε * γ_u ^ 2 + ε ^ 2 * reg⁻¹ * B_U * γ_u ^ 2 +
        (2 * ε * κ * reg⁻¹ * r) * γ_u ^ 2 + (ε * κ ^ 2 * reg⁻¹ ^ 2 * B_U) * γ_u ^ 2 := by
      dsimp only [A]; ring
    linarith
  have hsqrt_Δ_var : Real.sqrt (ε * γ_u ^ 2 + (2 * κ + ε * r * γ_u) * reg⁻¹ * (ε * r * γ_u) +
      κ ^ 2 * reg⁻¹ ^ 2 * (ε * B_U)) ≤ c_var * (‖uTest‖ + 1) :=
    (Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hγ0, hΔ_var_le⟩).trans
      (mul_le_mul_of_nonneg_left hγ_le (Real.sqrt_nonneg _))
  have hcomb : β * Real.sqrt (prop2DeltaVar u uTest reg ε κ) + prop2DeltaMean u uTest reg ε B_z κ ≤
      prop2UncondNu u reg β ε B_z κ * ‖uTest‖ + prop2UncondDelta u reg β ε B_z κ := by
    rw [prop2DeltaVar_def, prop2DeltaMean_def, prop2UncondNu_def, prop2UncondDelta_def,
      prop2UncondCVar_def]; dsimp only
    have h1 := mul_le_mul_of_nonneg_left hsqrt_Δ_var hβ
    have h2 := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ ε * B_z * reg⁻¹ * r)
    change β * Real.sqrt (ε * γ_u ^ 2 + (2 * κ + ε * r * γ_u) * reg⁻¹ * (ε * r * γ_u) +
        κ ^ 2 * reg⁻¹ ^ 2 * (ε * B_U)) +
      (B_z * reg⁻¹ * (ε * r * γ_u) + B_z * κ * reg⁻¹ ^ 2 * (ε * B_U)) ≤ _
    linarith
  linarith

/-- Paper-parameterized corollary (`root.tex:858, 915`: `B_z = √N * σ_n`, `‖k_s‖₂ ≤ √N * κ`,
`reg = N * lam`). -/
theorem abs_target_sub_rfPosteriorMean_le_prop2_paperParams {X H : Type*} {N m D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X × EuclideanSpace ℝ (Fin m) → H)
    (k : X × EuclideanSpace ℝ (Fin m) → X × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : X × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → X) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : X) (uTest : EuclideanSpace ℝ (Fin m)) (w : H) {lam β ε σ_n κ : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hz : ‖WithLp.toLp 2 z‖ ≤ Real.sqrt N * σ_n)
    (hκ : ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ Real.sqrt N * κ)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    (hgp_ci : |⟪w, φ (xTest, uTest)⟫_ℝ -
        gpPosteriorMean k (fun i ↦ (x i, u i)) z ((N : ℝ) * lam) (xTest, uTest)| ≤
      β * gpPosteriorStd k (fun i ↦ (x i, u i)) ((N : ℝ) * lam) (xTest, uTest))
    (hstd_sum : 1 ≤ gpPosteriorStd k (fun i ↦ (x i, u i)) ((N : ℝ) * lam) (xTest, uTest) +
      rfPosteriorStd φHat (fun i ↦ (x i, u i)) ((N : ℝ) * lam) (xTest, uTest)) :
    let s := fun i ↦ (x i, u i)
    let reg := (N : ℝ) * lam
    |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat s z reg (xTest, uTest)| ≤
      β * rfPosteriorStd φHat s reg (xTest, uTest) +
        ε * (prop2PolyNu u reg β (Real.sqrt N * σ_n) (Real.sqrt N * κ) * ‖uTest‖ +
          prop2PolyIota u reg β ε * ‖uTest‖ ^ 2 +
          prop2PolyDelta u reg β ε (Real.sqrt N * σ_n) (Real.sqrt N * κ)) :=
  abs_target_sub_rfPosteriorMean_le_prop2_poly φ k hk φHat x u z xTest uTest w
    (mul_pos (Nat.cast_pos.mpr hN) hlam) hβ hε hz hκ happrox_train happrox_cross happrox_self
    hgp_ci hstd_sum

end RepairedPropositionTwoPoly

/-! ### 2. End-to-End Probabilistic `RF-CCF-SOCP` Safety Theorems -/

section ProbabilisticSafety

/-- Frequentist GP confidence radius `β` for bounded independent noise. -/
noncomputable def prop2Beta {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (B σN reg δ : ℝ) : ℝ :=
  B + σN * Real.sqrt (reg⁻¹ * (2 * infoGain k reg s +
    2 * Real.sqrt (2 * infoGain k reg s * Real.log (1 / δ)) + 2 * Real.log (1 / δ)))

/-- Unfolding equation for `prop2Beta`. -/
lemma prop2Beta_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S) (B σN reg δ : ℝ) :
    prop2Beta k s B σN reg δ = B + σN * Real.sqrt (reg⁻¹ * (2 * infoGain k reg s +
      2 * Real.sqrt (2 * infoGain k reg s * Real.log (1 / δ)) + 2 * Real.log (1 / δ))) := by
  unfold prop2Beta; rfl

/-- Deterministic high-probability Euclidean norm bound `B_z` on noisy observations `z`. -/
noncomputable def prop2DataBound {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (B σN : ℝ) : ℝ :=
  B * Real.sqrt (∑ i : Fin N, k (s i) (s i)) + Real.sqrt N * σN

/-- Unfolding equation for `prop2DataBound`. -/
lemma prop2DataBound_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S) (B σN : ℝ) :
    prop2DataBound k s B σN = B * Real.sqrt (∑ i : Fin N, k (s i) (s i)) + Real.sqrt N * σN := by
  unfold prop2DataBound; rfl

private lemma norm_data_le_of_bounded {S H : Type*} {N : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (s : Fin N → S) (w : H) {B σN : ℝ} (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN)
    {ηv : Fin N → ℝ} (hη : ∀ i, ηv i ∈ Set.Icc (-σN) σN) :
    ‖WithLp.toLp 2 (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ηv i)‖ ≤ prop2DataBound k s B σN := by
  rw [prop2DataBound_def]
  let v₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ⟪w, φ (s i)⟫_ℝ)
  let v₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ηv
  have hsum_nn : 0 ≤ ∑ i : Fin N, k (s i) (s i) :=
    Finset.sum_nonneg fun i _ ↦ by rw [← hk, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hv₁ : ‖v₁‖ ≤ B * Real.sqrt (∑ i : Fin N, k (s i) (s i)) := by
    have hsq : ‖v₁‖ ^ 2 ≤ (B * Real.sqrt (∑ i : Fin N, k (s i) (s i))) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum_nn, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [v₁, Real.norm_eq_abs, sq_abs]
      have hcs := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm w (φ (s i))).trans
        (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) 2
      rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, hk] at hcs; exact hcs
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))).mp hsq
  have hv₂ : ‖v₂‖ ≤ Real.sqrt N * σN := by
    have hsq : ‖v₂‖ ^ 2 ≤ (Real.sqrt N * σN) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      calc ∑ i : Fin N, ‖v₂.ofLp i‖ ^ 2 = ∑ i : Fin N, ηv i ^ 2 := by
            simp [v₂, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _ : Fin N, σN ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (ηv i)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hη i)) 2
        _ = N * σN ^ 2 := by simp
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hσN)).mp hsq
  change ‖v₁ + v₂‖ ≤ _
  exact (norm_add_le v₁ v₂).trans (add_le_add hv₁ hv₂)

private lemma measureReal_inter_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (good goodAE : Set Ω) (hAE : ∀ᵐ ω ∂P, ω ∈ goodAE) :
    P.real (good ∩ goodAE) = P.real good := by
  have hzero : P (good ∩ goodAEᶜ) = 0 := measure_mono_null Set.inter_subset_right (ae_iff.mp hAE)
  have hunion : P good ≤ P (good ∩ goodAE) + P (good ∩ goodAEᶜ) := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hb : ω ∈ goodAE <;> [exact Or.inl ⟨hω, hb⟩; exact Or.inr ⟨hω, hb⟩]
  rw [hzero, add_zero] at hunion
  simp only [measureReal_def, le_antisymm (measure_mono Set.inter_subset_left) hunion]

private lemma prop2_probabilistic_base {S H Ω : Type*} {N : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (s : Fin N → S) (w : H) {B σN reg δ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    1 - δ ≤ P.real {ω : Ω |
      (∀ sTest : S, |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg sTest -
          ⟪w, φ sTest⟫_ℝ| ≤ prop2Beta k s B σN reg δ * gpPosteriorStd k s reg sTest) ∧
      ‖WithLp.toLp 2 (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω)‖ ≤ prop2DataBound k s B σN} := by
  have hgp := abs_gpPosteriorMean_sub_inner_le_of_iIndep_bounded φ k hk s w hB hw hσN hreg hδ0 hδ1
    hindep hmeas hbdd hmean
  simp_rw [← prop2Beta_def] at hgp
  rw [← measureReal_inter_ae _ {ω : Ω | ∀ i : Fin N, η i ω ∈ Set.Icc (-σN) σN}
    (ae_all_iff.mpr hbdd)] at hgp
  exact hgp.trans (measureReal_mono fun ω ⟨h1, h2⟩ ↦
    ⟨h1, norm_data_le_of_bounded φ k hk s w hB hw hσN h2⟩)

private lemma srinivas_compl_measure_le {H Ω : Type*} {n m N : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (s : Fin N → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (w : H) {B σN reg δ κ_diag : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ_diag : ∀ p, k p p ≤ κ_diag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
      (Real.log (((N : ℝ) + 1) / δ)) ^ 3)
    P {ω : Ω | ∀ sTest : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
        β * gpPosteriorStd k s reg sTest}ᶜ ≤ ENNReal.ofReal δ := by
  intro β
  let S := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let goodGP : Set Ω := {ω : Ω | ∀ sTest : S,
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      β * gpPosteriorStd k s reg sTest}
  let G : Set (Fin N → ℝ) := ⋂ sTest : S, {v : Fin N → ℝ |
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + v i) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      β * gpPosteriorStd k s reg sTest}
  have hG_closed : IsClosed G := by
    refine isClosed_iInter fun sTest ↦ ?_
    let c : Fin N → ℝ := (kernelGramMatrix k s + reg • 1)⁻¹ *ᵥ kernelEvalVec k s sTest
    have hmean_cont : Continuous (fun v : Fin N → ℝ ↦
        gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + v i) reg sTest) := by
      simp_rw [gpPosteriorMean_def]
      change Continuous (fun v : Fin N → ℝ ↦ ∑ i : Fin N, (⟪w, φ (s i)⟫_ℝ + v i) * c i)
      exact continuous_finsetSum _ fun i _ ↦ (continuous_const.add (continuous_apply i)).mul
        continuous_const
    exact isClosed_Iic.preimage (hmean_cont.sub continuous_const).abs
  have hpre : goodGP = (fun ω i ↦ η i ω) ⁻¹' G := by
    ext ω; simp only [goodGP, G, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
  have hgood_null : NullMeasurableSet goodGP P :=
    hpre ▸ hG_closed.measurableSet.nullMeasurableSet.preimage
      (aemeasurable_pi_iff.mpr hmeas).quasiMeasurePreserving
  have hsum_real : P.real goodGP + P.real goodGPᶜ = 1 := by
    have hsum : P goodGP + P goodGPᶜ = 1 := by
      simpa [measure_univ] using measure_add_measure_compl₀ hgood_null
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top P _)
      (measure_ne_top P _), hsum, ENNReal.toReal_one]
  have hsrin := abs_gpPosteriorMean_sub_inner_le_srinivas φ k hk s w hB hw hσN hreg hσ_reg
    hκ_diag hδ0 hδ1 hindep hmeas hbdd hmean
  rw [← ENNReal.ofReal_toReal (measure_ne_top P goodGPᶜ), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : P Aᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real A := by
  have h1 : (1 : ℝ≥0∞) ≤ P A + P Aᶜ :=
    (measure_univ.symm.le.trans (measure_mono fun ω _ ↦ em (ω ∈ A))).trans (measure_union_le A Aᶜ)
  have h1r : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P Aᶜ⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Aᶜ), ENNReal.toReal_one] at h
    simpa only [measureReal_def] using h
  have hbad : P.real Aᶜ ≤ δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  linarith

/-- End-to-end probabilistic Proposition 2 safety theorem without global diagonal bounds. -/
theorem rfCcfSocp_probabilistic_safety {H Ω : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n)) (w : H) {B σN reg δ ε : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε) (hlie : ∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i uTest, |k (x i, u i) (xTest, uTest) -
      ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : ∀ uTest, |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    1 - δ ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      |lieDeriv C dyn xTest uTest - rfPosteriorMean φHat (fun i ↦ (x i, u i))
          (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg (xTest, uTest)| ≤
        prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ *
          rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) +
          prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ * Real.sqrt (prop2DeltaVar u uTest reg ε κ) +
          prop2DeltaMean u uTest reg ε (prop2DataBound k (fun i ↦ (x i, u i)) B σN) κ ∧
      (rfPosteriorMean φHat (fun i ↦ (x i, u i)) (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg
          (xTest, uTest) + prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ *
          rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) +
          prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ * Real.sqrt (prop2DeltaVar u uTest reg ε κ) +
          prop2DeltaMean u uTest reg ε (prop2DataBound k (fun i ↦ (x i, u i)) B σN) κ +
          α (C xTest) ≤ 0 → uTest ∈ ccfQpFeasible C α dyn xTest)} := by
  have hbase := prop2_probabilistic_base φ k hk (fun i ↦ (x i, u i)) w hB hw hσN hreg hδ0 hδ1
    hindep hmeas hbdd hmean
  have hβ0 : 0 ≤ prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ := by rw [prop2Beta_def]; positivity
  refine hbase.trans (measureReal_mono fun ω ⟨hgp, hbz⟩ uTest κ hκ ↦ ?_)
  have hprop2 := abs_target_sub_rfPosteriorMean_le_prop2_repaired φ k hk φHat x u
    (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) xTest uTest w hreg hβ0 hε hbz hκ
    happrox_train (fun i ↦ happrox_cross i uTest) (happrox_self uTest)
    (by rw [abs_sub_comm]; exact hgp (xTest, uTest))
  rw [hlie uTest] at hprop2
  exact ⟨hprop2, fun _ ↦ by rw [mem_ccfQpFeasible_iff]; linarith [(abs_sub_le_iff.mp hprop2).1]⟩

/-- Srinivas–Krause–Kakade–Seeger `maxInfoGain` variant of `rfCcfSocp_probabilistic_safety`. -/
theorem rfCcfSocp_probabilistic_safety_srinivas {H Ω : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n)) (w : H) {B σN reg δ ε κ_diag : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ_diag : ∀ p, k p p ≤ κ_diag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hlie : ∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i uTest, |k (x i, u i) (xTest, uTest) -
      ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : ∀ uTest, |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
      (Real.log (((N : ℝ) + 1) / δ)) ^ 3)
    1 - δ ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      |lieDeriv C dyn xTest uTest - rfPosteriorMean φHat (fun i ↦ (x i, u i))
          (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg (xTest, uTest)| ≤
        β * rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) +
          β * Real.sqrt (prop2DeltaVar u uTest reg ε κ) +
          prop2DeltaMean u uTest reg ε (prop2DataBound k (fun i ↦ (x i, u i)) B σN) κ ∧
      (rfPosteriorMean φHat (fun i ↦ (x i, u i)) (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg
          (xTest, uTest) + β * rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) +
          β * Real.sqrt (prop2DeltaVar u uTest reg ε κ) +
          prop2DeltaMean u uTest reg ε (prop2DataBound k (fun i ↦ (x i, u i)) B σN) κ +
          α (C xTest) ≤ 0 → uTest ∈ ccfQpFeasible C α dyn xTest)} := by
  intro β
  have hsrin := abs_gpPosteriorMean_sub_inner_le_srinivas φ k hk (fun i ↦ (x i, u i)) w hB hw hσN
    hreg hσ_reg hκ_diag hδ0 hδ1 hindep hmeas hbdd hmean
  rw [← measureReal_inter_ae _ {ω : Ω | ∀ i : Fin N, η i ω ∈ Set.Icc (-σN) σN}
    (ae_all_iff.mpr hbdd)] at hsrin
  refine hsrin.trans (measureReal_mono fun ω ⟨hgp, hω_bdd⟩ uTest κ hκ ↦ ?_)
  have hbz := norm_data_le_of_bounded φ k hk (fun i ↦ (x i, u i)) w hB hw hσN hω_bdd
  have hprop2 := abs_target_sub_rfPosteriorMean_le_prop2_repaired φ k hk φHat x u
    (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) xTest uTest w hreg (Real.sqrt_nonneg _) hε hbz hκ
    happrox_train (fun i ↦ happrox_cross i uTest) (happrox_self uTest)
    (by rw [abs_sub_comm]; exact hgp (xTest, uTest))
  rw [hlie uTest] at hprop2
  exact ⟨hprop2, fun _ ↦ by rw [mem_ccfQpFeasible_iff]; linarith [(abs_sub_le_iff.mp hprop2).1]⟩

/-- Polynomial `RF-CCF-SOCP` probabilistic safety theorem under `1 ≤ σ + σ̂`. -/
theorem rfCcfSocp_probabilistic_safety_poly {H Ω : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n)) (w : H) {B σN reg δ ε : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε) (hlie : ∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i uTest, |k (x i, u i) (xTest, uTest) -
      ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : ∀ uTest, |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ
    let B_z := prop2DataBound k (fun i ↦ (x i, u i)) B σN
    1 - δ ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      1 ≤ gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest) +
        rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean φHat (fun i ↦ (x i, u i))
          (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, u'))
        β ε (prop2PolyNu u reg β B_z κ) (prop2PolyIota u reg β ε)
        (prop2PolyDelta u reg β ε B_z κ) (α (C xTest)) → uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro β B_z
  have hbase := prop2_probabilistic_base φ k hk (fun i ↦ (x i, u i)) w hB hw hσN hreg hδ0 hδ1
    hindep hmeas hbdd hmean
  have hβ0 : 0 ≤ β := by dsimp [β]; rw [prop2Beta_def]; positivity
  refine hbase.trans (measureReal_mono fun ω ⟨hgp, hbz⟩ uTest κ hκ hstd_sum hmem ↦ ?_)
  have hprop2 := abs_target_sub_rfPosteriorMean_le_prop2_poly φ k hk φHat x u
    (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) xTest uTest w hreg hβ0 hε hbz hκ
    happrox_train (fun i ↦ happrox_cross i uTest) (happrox_self uTest)
    (by rw [abs_sub_comm]; exact hgp (xTest, uTest)) hstd_sum
  rw [hlie uTest] at hprop2
  exact mem_ccfQpFeasible_of_mem_rfCcfSocpFeasible C α dyn xTest _ _ β ε
    (prop2PolyNu u reg β B_z κ) (prop2PolyIota u reg β ε) (prop2PolyDelta u reg β ε B_z κ)
    uTest hprop2 hmem

private lemma mem_ccfQpFeasible_of_prop2_uncond_poly {H : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) (z : Fin N → ℝ)
    (xTest : EuclideanSpace ℝ (Fin n)) (uTest : EuclideanSpace ℝ (Fin m)) (w : H)
    {reg β ε B_z κ : ℝ} (hreg : 0 < reg) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hz : ‖WithLp.toLp 2 z‖ ≤ B_z)
    (hκ : ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ)
    (hlie : ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i, |k (x i, u i) (xTest, uTest) - ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    (hgp_ci : |gpPosteriorMean k (fun i ↦ (x i, u i)) z reg (xTest, uTest) -
        ⟪w, φ (xTest, uTest)⟫_ℝ| ≤
      β * gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest))
    (hmem : uTest ∈ rfCcfSocpFeasible
      (fun u' ↦ rfPosteriorMean φHat (fun i ↦ (x i, u i)) z reg (xTest, u'))
      (fun u' ↦ rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, u'))
      β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest))) :
    uTest ∈ ccfQpFeasible C α dyn xTest := by
  have hprop2 := abs_target_sub_rfPosteriorMean_le_prop2_uncond_poly φ k hk φHat x u z xTest uTest w
    hreg hβ hε hz hκ happrox_train happrox_cross happrox_self (by rw [abs_sub_comm]; exact hgp_ci)
  rw [hlie] at hprop2
  have hprop2' : |lieDeriv C dyn xTest uTest -
      rfPosteriorMean φHat (fun i ↦ (x i, u i)) z reg (xTest, uTest)| ≤
      β * rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) +
        1 * (prop2UncondNu u reg β ε B_z κ * ‖uTest‖ + 0 * ‖uTest‖ ^ 2 +
          prop2UncondDelta u reg β ε B_z κ) := by
    simpa only [one_mul, zero_mul, add_zero] using hprop2
  exact mem_ccfQpFeasible_of_mem_rfCcfSocpFeasible C α dyn xTest _ _ β 1
    (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) uTest hprop2' hmem

/-- Unconditional affine-in-`‖uTest‖` `RF-CCF-SOCP` probabilistic safety theorem. -/
theorem rfCcfSocp_probabilistic_safety_uncond_poly {H Ω : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n)) (w : H) {B σN reg δ ε : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε) (hlie : ∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i uTest, |k (x i, u i) (xTest, uTest) -
      ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : ∀ uTest, |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ
    let B_z := prop2DataBound k (fun i ↦ (x i, u i)) B σN
    1 - δ ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean φHat (fun i ↦ (x i, u i))
          (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro β B_z
  have hbase := prop2_probabilistic_base φ k hk (fun i ↦ (x i, u i)) w hB hw hσN hreg hδ0 hδ1
    hindep hmeas hbdd hmean
  have hβ0 : 0 ≤ β := by dsimp [β]; rw [prop2Beta_def]; positivity
  refine hbase.trans (measureReal_mono fun ω ⟨hgp, hbz⟩ uTest κ hκ hmem ↦ ?_)
  exact mem_ccfQpFeasible_of_prop2_uncond_poly φ k hk φHat C α dyn x u
    (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) xTest uTest w hreg hβ0 hε hbz hκ (hlie uTest)
    happrox_train (fun i ↦ happrox_cross i uTest) (happrox_self uTest) (hgp (xTest, uTest)) hmem

/-- Unconditional affine-in-`‖uTest‖` Srinivas–Krause–Kakade–Seeger `RF-CCF-SOCP` probabilistic
safety theorem combining `abs_gpPosteriorMean_sub_inner_le_srinivas` with
`abs_target_sub_rfPosteriorMean_le_prop2_uncond_poly`. -/
theorem rfCcfSocp_probabilistic_safety_srinivas_uncond_poly {H Ω : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n)) (w : H) {B σN reg δ ε κ_diag : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ_diag : ∀ p, k p p ≤ κ_diag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hlie : ∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest)
    (happrox_train : ∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1))
    (happrox_cross : ∀ i uTest, |k (x i, u i) (xTest, uTest) -
      ⟪φHat (x i, u i), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1))
    (happrox_self : ∀ uTest, |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat (xTest, uTest), φHat (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
      (Real.log (((N : ℝ) + 1) / δ)) ^ 3)
    let B_z := prop2DataBound k (fun i ↦ (x i, u i)) B σN
    1 - δ ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean φHat (fun i ↦ (x i, u i))
          (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro β B_z
  have hsrin := abs_gpPosteriorMean_sub_inner_le_srinivas φ k hk (fun i ↦ (x i, u i)) w hB hw hσN
    hreg hσ_reg hκ_diag hδ0 hδ1 hindep hmeas hbdd hmean
  rw [← measureReal_inter_ae _ {ω : Ω | ∀ i : Fin N, η i ω ∈ Set.Icc (-σN) σN}
    (ae_all_iff.mpr hbdd)] at hsrin
  refine hsrin.trans (measureReal_mono fun ω ⟨hgp, hω_bdd⟩ uTest κ hκ hmem ↦ ?_)
  have hbz := norm_data_le_of_bounded φ k hk (fun i ↦ (x i, u i)) w hB hw hσN hω_bdd
  exact mem_ccfQpFeasible_of_prop2_uncond_poly φ k hk φHat C α dyn x u
    (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) xTest uTest w hreg (Real.sqrt_nonneg _) hε hbz hκ
    (hlie uTest) happrox_train (fun i ↦ happrox_cross i uTest) (happrox_self uTest)
    (hgp (xTest, uTest)) hmem

/-- Two-event union-bound probabilistic `RF-CCF-SOCP` safety theorem (,
`root.tex:860`): combining the Srinivas–Krause–Kakade–Seeger RKHS confidence event (failure
probability at most `δ₁`) with the random-feature kernel approximation event for random
`φHat : Ω → ...` (failure probability at most `δ₂`) yields simultaneous `RF-CCF-SOCP` soundness
with probability at least `1 - (δ₁ + δ₂)`. -/
theorem rfCcfSocp_probabilistic_safety_union_bound {H Ω : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n)) (w : H) {B σN reg δ₁ δ₂ ε κ_diag : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ_diag : ∀ p, k p p ≤ κ_diag)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hδ₂ : 0 ≤ δ₂) (hε : 0 ≤ ε)
    (hlie : ∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest)
    (hbad_rf : P {ω : Ω | ¬ ((∀ i j, |k (x i, u i) (x j, u j) -
        ⟪φHat ω (x i, u i), φHat ω (x j, u j)⟫_ℝ| ≤
          ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ∧
      (∀ i uTest, |k (x i, u i) (xTest, uTest) -
        ⟪φHat ω (x i, u i), φHat ω (xTest, uTest)⟫_ℝ| ≤
          ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ∧
      (∀ uTest, |k (xTest, uTest) (xTest, uTest) -
        ⟪φHat ω (xTest, uTest), φHat ω (xTest, uTest)⟫_ℝ| ≤
          ε * (‖uTest‖ ^ 2 + 1)))} ≤ ENNReal.ofReal δ₂)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
      (Real.log (((N : ℝ) + 1) / δ₁)) ^ 3)
    let B_z := prop2DataBound k (fun i ↦ (x i, u i)) B σN
    1 - (δ₁ + δ₂) ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean (φHat ω) (fun i ↦ (x i, u i))
          (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd (φHat ω) (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro β B_z
  let s := fun i ↦ (x i, u i)
  let goodGP : Set Ω := {ω : Ω | ∀ sTest : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      β * gpPosteriorStd k s reg sTest}
  let goodBdd : Set Ω := {ω : Ω | ∀ i : Fin N, η i ω ∈ Set.Icc (-σN) σN}
  let goodRF : Set Ω := {ω : Ω |
    (∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat ω (x i, u i), φHat ω (x j, u j)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ∧
    (∀ i uTest, |k (x i, u i) (xTest, uTest) -
      ⟪φHat ω (x i, u i), φHat ω (xTest, uTest)⟫_ℝ| ≤
      ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ∧
    (∀ uTest, |k (xTest, uTest) (xTest, uTest) -
      ⟪φHat ω (xTest, uTest), φHat ω (xTest, uTest)⟫_ℝ| ≤
      ε * (‖uTest‖ ^ 2 + 1))}
  have hbad_gp : P goodGPᶜ ≤ ENNReal.ofReal δ₁ :=
    srinivas_compl_measure_le φ k hk s w hB hw hσN hreg hσ_reg hκ_diag hδ₁_pos hδ₁_le
      hindep hmeas hbdd hmean
  have hbad_bdd : P goodBddᶜ = 0 := ae_iff.mp (ae_all_iff.mpr hbdd)
  have hbad_all : P (goodGP ∩ goodBdd ∩ goodRF)ᶜ ≤ ENNReal.ofReal (δ₁ + δ₂) := by
    calc P (goodGP ∩ goodBdd ∩ goodRF)ᶜ
        = P ((goodGPᶜ ∪ goodBddᶜ) ∪ goodRFᶜ) := by rw [Set.compl_inter, Set.compl_inter]
      _ ≤ P (goodGPᶜ ∪ goodBddᶜ) + P goodRFᶜ := measure_union_le _ _
      _ ≤ P goodGPᶜ + P goodBddᶜ + P goodRFᶜ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal δ₁ + 0 + ENNReal.ofReal δ₂ := by
          rw [hbad_bdd]; exact add_le_add (add_le_add hbad_gp le_rfl) hbad_rf
      _ = ENNReal.ofReal (δ₁ + δ₂) := by
          rw [add_zero, ENNReal.ofReal_add hδ₁_pos.le hδ₂]
  have hgood_all : 1 - (δ₁ + δ₂) ≤ P.real (goodGP ∩ goodBdd ∩ goodRF) :=
    one_sub_le_measureReal_of_compl_le P (add_nonneg hδ₁_pos.le hδ₂) hbad_all
  refine hgood_all.trans (measureReal_mono fun ω ⟨⟨hgp, hω_bdd⟩, hrf⟩ uTest κ hκ hmem ↦ ?_)
  have hbz := norm_data_le_of_bounded φ k hk s w hB hw hσN hω_bdd
  exact mem_ccfQpFeasible_of_prop2_uncond_poly φ k hk (φHat ω) C α dyn x u
    (fun i ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) xTest uTest w hreg (Real.sqrt_nonneg _) hε hbz hκ
    (hlie uTest) hrf.1 (fun i ↦ hrf.2.1 i uTest) (hrf.2.2 uTest) (hgp (xTest, uTest)) hmem

end ProbabilisticSafety

/-! ### 3. Unconditional Non-Degenerate Joint Witnesses -/

section JointWitnesses

private abbrev WPt := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

private lemma norm_inv_gram_add_smul_one_mulVec_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) (y : Fin N → ℝ) :
    ‖WithLp.toLp 2 ((K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y)‖ ≤
      reg⁻¹ * ‖WithLp.toLp 2 y‖ := by
  let M : Matrix (Fin N) (Fin N) ℝ := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hInv : Invertible M := (posDef_gram_add_smul_one hK hreg).isUnit.invertible
  let v : Fin N → ℝ := M⁻¹ *ᵥ y
  have hMv : M *ᵥ v = y := by simp [v, Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv]
  have hK_nn : 0 ≤ dotProduct v (K *ᵥ v) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg v
  have hEq : dotProduct v y = dotProduct v (K *ᵥ v) + reg * dotProduct v v := by
    rw [← hMv]; simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hsq : dotProduct v v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hcs : dotProduct v y ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 y‖ := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 y))).2
  rw [inv_mul_eq_div, le_div_iff₀' hreg]
  rcases (norm_nonneg (WithLp.toLp 2 v)).eq_or_lt with hv0 | _ <;>
    [(rw [← hv0, mul_zero]; exact norm_nonneg _); nlinarith]
private lemma gpPosteriorVar_ge_diag_sub {S : Type*} {N : ℕ} (k : S → S → ℝ)
    (hk : Matrix.PosSemidef k) (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (p : S) :
    k p p - reg⁻¹ * ‖WithLp.toLp 2 (kernelEvalVec k s p)‖ ^ 2 ≤ gpPosteriorVar k s reg p := by
  rw [gpPosteriorVar_def]
  let y : Fin N → ℝ := kernelEvalVec k s p
  let v : Fin N → ℝ := (kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y
  have hv : ‖WithLp.toLp 2 v‖ ≤ reg⁻¹ * ‖WithLp.toLp 2 y‖ :=
    norm_inv_gram_add_smul_one_mulVec_le (hk.submatrix s) hreg y
  have hle := (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 v))).2
  rw [show ⟪WithLp.toLp 2 y, WithLp.toLp 2 v⟫_ℝ = dotProduct y v by
    simp [PiLp.inner_apply, dotProduct, mul_comm]] at hle
  nlinarith [norm_nonneg (WithLp.toLp 2 y)]
private lemma abs_rfPosteriorMean_le {S : Type*} {N D : ℕ}
    (φHat : S → EuclideanSpace ℝ (Fin D)) (s : Fin N → S) (z : Fin N → ℝ)
    {reg : ℝ} (hreg : 0 < reg) (p : S) :
    |rfPosteriorMean φHat s z reg p| ≤
      ‖WithLp.toLp 2 z‖ * reg⁻¹ *
        ‖WithLp.toLp 2 (kernelEvalVec (fun a b ↦ ⟪φHat a, φHat b⟫_ℝ) s p)‖ := by
  let kHat : S → S → ℝ := fun a b ↦ ⟪φHat a, φHat b⟫_ℝ
  rw [rfPosteriorMean_eq_gpPosteriorMean φHat kHat (fun _ _ ↦ rfl) s z hreg p, gpPosteriorMean_def]
  let y : Fin N → ℝ := kernelEvalVec kHat s p
  let v : Fin N → ℝ := (kernelGramMatrix kHat s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y
  have hi : dotProduct z v = ⟪WithLp.toLp 2 z, WithLp.toLp 2 v⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simpa [← hi, mul_assoc] using (abs_real_inner_le_norm (WithLp.toLp 2 z) (WithLp.toLp 2 v)).trans
    (mul_le_mul_of_nonneg_left (norm_inv_gram_add_smul_one_mulVec_le
      ((TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl).submatrix s) hreg y) (norm_nonneg _))

private noncomputable def witnessPhi (p : WPt) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 - (1 / 4) * Real.sin (p.1.ofLp 0) * Real.cos (p.2.ofLp 0),
    (1 / 4) * Real.sin (p.1.ofLp 0) * Real.cos (p.2.ofLp 0)]
private noncomputable def witnessK (a b : WPt) : ℝ := ⟪witnessPhi a, witnessPhi b⟫_ℝ
private lemma witnessK_psd : Matrix.PosSemidef witnessK :=
  TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl
private noncomputable def witnessPhiHat (sgn : ℝ) (p : WPt) : EuclideanSpace ℝ (Fin 2) :=
  (sgn * (24 / 25)) • witnessPhi p
private def witnessX : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![(i.1 : ℝ) + 1, 0]
private def witnessU : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 ![(i.1 : ℝ) + 1]
private abbrev witnessS : Fin 2 → WPt := fun i ↦ (witnessX i, witnessU i)
private noncomputable def witnessW : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
private noncomputable def witnessC (x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (x'.ofLp 0) + x'.ofLp 1
private noncomputable def witnessDyn : ControlAffineDynamics 2 1 :=
  { drift := fun x' ↦ WithLp.toLp 2 ![0, Real.cos (x'.ofLp 0)]
    actuation := fun _ ↦ Matrix.of ![![1], ![0]] }
private noncomputable def witnessA0 : WPt := (0, 0)
private noncomputable def witnessA1 : WPt := (WithLp.toLp 2 ![Real.pi / 2, 0], 0)

private lemma witnessK_diag_le (p : WPt) : witnessK p p ≤ 6 := by
  let t : ℝ := (1 / 4 : ℝ) * Real.sin (p.1.ofLp 0) * Real.cos (p.2.ofLp 0)
  have ht_abs : |t| ≤ 1 / 4 := by
    rw [show t = (1 / 4 : ℝ) * (Real.sin (p.1.ofLp 0) * Real.cos (p.2.ofLp 0)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    have hs := Real.abs_sin_le_one (p.1.ofLp 0); have hc := Real.abs_cos_le_one (p.2.ofLp 0)
    nlinarith [abs_nonneg (Real.sin (p.1.ofLp 0)), abs_nonneg (Real.cos (p.2.ofLp 0))]
  have ht := abs_le.mp ht_abs
  have hdiag : witnessK p p = (2 - t) ^ 2 + t ^ 2 := by
    simp only [witnessK, witnessPhi, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, t]
    ring
  rw [hdiag]; nlinarith
private lemma abs_witnessK_le (a b : WPt) : |witnessK a b| ≤ 6 := by
  have h1 : |witnessK a b| ^ 2 ≤ witnessK a a * witnessK b b := by
    simpa [witnessK, real_inner_self_eq_norm_sq, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (witnessPhi a) (witnessPhi b)) 2
  nlinarith [abs_nonneg (witnessK a b), witnessK_diag_le a, witnessK_diag_le b,
    show 0 ≤ witnessK a a from real_inner_self_nonneg]
private lemma witnessK_zero_left_self (u' : EuclideanSpace ℝ (Fin 1)) :
    witnessK (0, u') (0, u') = 4 := by
  rw [witnessK, PiLp.inner_apply, Fin.sum_univ_two]; simp [witnessPhi]; norm_num
private lemma witnessK_nonconst : witnessK witnessA0 witnessA0 ≠ witnessK witnessA0 witnessA1 := by
  have h00 : witnessK witnessA0 witnessA0 = 4 := witnessK_zero_left_self 0
  have h01 : witnessK witnessA0 witnessA1 = 7 / 2 := by
    rw [witnessK, PiLp.inner_apply, Fin.sum_univ_two]; simp [witnessPhi, witnessA0, witnessA1]
    norm_num
  rw [h00, h01]; norm_num
private lemma witnessPhiHat_nonconst {sgn : ℝ} (hsgn : sgn ≠ 0) :
    witnessPhiHat sgn witnessA0 ≠ witnessPhiHat sgn witnessA1 := fun h ↦ by
  suffices sgn = 0 from hsgn this
  simpa [witnessPhiHat, witnessPhi, witnessA0, witnessA1] using
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
private lemma witnessPhiHat_inner {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (a b : WPt) :
    ⟪witnessPhiHat sgn a, witnessPhiHat sgn b⟫_ℝ = (576 / 625 : ℝ) * witnessK a b := by
  simp only [witnessPhiHat, real_inner_smul_left, real_inner_smul_right]
  change _ = (576 / 625 : ℝ) * ⟪witnessPhi a, witnessPhi b⟫_ℝ
  linear_combination (576 / 625 : ℝ) * ⟪witnessPhi a, witnessPhi b⟫_ℝ * hsgn
private lemma witness_kHat_le {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (a b : WPt) :
    |⟪witnessPhiHat sgn a, witnessPhiHat sgn b⟫_ℝ| ≤ 6 := by
  rw [witnessPhiHat_inner hsgn, abs_mul, abs_of_nonneg (by norm_num)]
  linarith [abs_witnessK_le a b]
private lemma witnessPhiHat_approx {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (a b : WPt) :
    |witnessK a b - ⟪witnessPhiHat sgn a, witnessPhiHat sgn b⟫_ℝ| ≤
      (1 / 2 : ℝ) * Real.sqrt (‖a.2‖ ^ 2 + 1) * Real.sqrt (‖b.2‖ ^ 2 + 1) := by
  rw [witnessPhiHat_inner hsgn]
  have hdiff : |witnessK a b - (576 / 625 : ℝ) * witnessK a b| ≤ 1 / 2 := by
    rw [show witnessK a b - (576 / 625 : ℝ) * witnessK a b = (49 / 625 : ℝ) * witnessK a b by
      ring, abs_mul, abs_of_nonneg (by norm_num)]
    nlinarith [abs_witnessK_le a b]
  nlinarith [Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖a.2‖] : (1 : ℝ) ≤ ‖a.2‖ ^ 2 + 1),
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖b.2‖] : (1 : ℝ) ≤ ‖b.2‖ ^ 2 + 1)]
private lemma witnessPhiHat_approx_self {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (a : WPt) :
    |witnessK a a - ⟪witnessPhiHat sgn a, witnessPhiHat sgn a⟫_ℝ| ≤
      (1 / 2 : ℝ) * (‖a.2‖ ^ 2 + 1) := by
  simpa [mul_assoc, Real.mul_self_sqrt (by positivity : 0 ≤ ‖a.2‖ ^ 2 + 1)] using
    witnessPhiHat_approx hsgn a a

private lemma witnessX_ne : witnessX 0 ≠ witnessX 1 := fun h ↦ by
  simpa [witnessX] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
private lemma witnessU_ne (i : Fin 2) : witnessU i ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
  fin_cases i <;> simp [witnessU] at this
private lemma witness_uTest_ne : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ≠ 0 :=
  fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
private lemma sum_norm_sq_witnessU_add_two :
    (∑ i : Fin 2, ‖witnessU i‖ ^ 2) + ((2 : ℕ) : ℝ) = 7 := by
  rw [Fin.sum_univ_two]; simp [PiLp.norm_sq_eq_of_L2, witnessU]; norm_num
private lemma witnessW_ne : witnessW ≠ 0 := fun h ↦ by
  simpa [witnessW] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
private lemma norm_witnessW_le : ‖witnessW‖ ≤ 1 := by
  nlinarith [norm_nonneg witnessW, show ‖witnessW‖ ^ 2 ≤ 1 ^ 2 by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, witnessW]; norm_num]
private lemma witnessW_inner_phi (p : WPt) : ⟪witnessW, witnessPhi p⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [witnessW, witnessPhi]; ring
private lemma witness_act_ne (x' : EuclideanSpace ℝ (Fin 2)) : witnessDyn.actuation x' ≠ 0 :=
  fun h ↦ by simpa [witnessDyn] using congrFun (congrFun h 0) 0

private lemma hasGradientAt_witnessC (x' : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessC (WithLp.toLp 2 ![-Real.sin (x'.ofLp 0), 1]) x' := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y.ofLp 0))
      (-(Real.sin (x'.ofLp 0) • p0)) x' := by
    simpa [Function.comp_def, p0] using
      (Real.hasDerivAt_cos (p0 x')).comp_hasFDerivAt x' p0.hasFDerivAt
  have hgrad : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![-Real.sin (x'.ofLp 0), 1]) = -(Real.sin (x'.ofLp 0) • p0) + p1 := by
    ext v; simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt, hgrad]; exact hcos.add p1.hasFDerivAt
private lemma witness_lie (uTest : EuclideanSpace ℝ (Fin 1)) :
    ⟪witnessW, witnessPhi (0, uTest)⟫_ℝ = lieDeriv witnessC witnessDyn 0 uTest := by
  rw [witnessW_inner_phi, lieDeriv_eq_inner_add, (hasGradientAt_witnessC 0).gradient]
  have hact : (witnessDyn.actuation 0)ᵀ *ᵥ (WithLp.toLp 2
      ![-Real.sin ((0 : EuclideanSpace ℝ (Fin 2)).ofLp 0), 1] : EuclideanSpace ℝ (Fin 2)).ofLp =
      0 := by ext i; fin_cases i; simp [witnessDyn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hact, WithLp.toLp_zero, inner_zero_left, zero_add, PiLp.inner_apply, Fin.sum_univ_two]
  simp [witnessDyn]
private lemma witness_lie_nontrivial :
    ∃ x' u₁ u₂, lieDeriv witnessC witnessDyn x' u₁ ≠ lieDeriv witnessC witnessDyn x' u₂ := by
  refine ⟨witnessX 0, 0, WithLp.toLp 2 ![1], ?_⟩
  rw [lieDeriv_eq_inner_add, lieDeriv_eq_inner_add, (hasGradientAt_witnessC (witnessX 0)).gradient]
  have hact : ⟪WithLp.toLp 2 ((witnessDyn.actuation (witnessX 0))ᵀ *ᵥ (WithLp.toLp 2 ![-Real.sin
      ((witnessX 0).ofLp 0), 1] : EuclideanSpace ℝ (Fin 2)).ofLp),
      (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))⟫_ℝ = -Real.sin 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [witnessDyn, witnessX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [inner_zero_right, zero_add, hact]
  exact fun h ↦ (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
    (by linarith)

private lemma infinitePi_rademacher_noise_two :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let η : Fin 2 → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i.1 + 1)
    iIndepFun η P ∧ (∀ i, AEMeasurable (η i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, ∫ ω, η i ω ∂P = 0) ∧
      (∀ᵐ ω ∂P, ω 0 = 1 ∨ ω 0 = -1) := by
  intro P η; let μ : ℕ → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  have hae (k : ℕ) : ∀ᵐ ω ∂P, ω k = 1 ∨ ω k = -1 :=
    (measurePreserving_eval_infinitePi μ k).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure)))
  refine ⟨(ProbabilityTheory.iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).precomp fun i j h ↦ Fin.ext (by omega),
    fun i ↦ (measurable_pi_apply (i.1 + 1)).aemeasurable, fun i ↦ ?_, fun i ↦ ?_, hae 0⟩
  · filter_upwards [hae (i.1 + 1)] with ω hω
    rcases hω with h | h <;> rw [show η i ω = _ from h] <;> constructor <;> norm_num
  · have hint := integral_map (measurable_pi_apply (i.1 + 1)).aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable (μ := P)
    rw [(measurePreserving_eval_infinitePi μ (i.1 + 1)).map_eq] at hint
    exact hint.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
private lemma log_two_pow_lt {k : ℕ} (hk : k ≠ 0) : Real.log ((2 : ℝ) ^ k) < k := by
  have hp := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] :
    (2 : ℝ) < Real.exp 1) (by norm_num) hk
  rw [← Real.exp_nat_mul, mul_one] at hp
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hp

private lemma witness_norm_evalVec_le (kHat : WPt → WPt → ℝ) (hkHat : ∀ a b, |kHat a b| ≤ 6)
    (p : WPt) : ‖WithLp.toLp 2 (kernelEvalVec kHat witnessS p)‖ ≤ 9 := by
  have hsq : ‖WithLp.toLp 2 (kernelEvalVec kHat witnessS p)‖ ^ 2 ≤ 9 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, kernelEvalVec_apply]
    have h (i : Fin 2) := (sq_abs (kHat (witnessS i) p)).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hkHat (witnessS i) p) 2)
    linarith [h 0, h 1]
  nlinarith [norm_nonneg (WithLp.toLp 2 (kernelEvalVec kHat witnessS p))]
private lemma witness_dataBound_le :
    0 ≤ prop2DataBound witnessK witnessS 1 1 ∧ prop2DataBound witnessK witnessS 1 1 ≤ 6 ∧
      0 ≤ Real.sqrt 7 ∧ Real.sqrt 7 ≤ 3 := by
  rw [prop2DataBound_def]
  have hrt1 := Real.sqrt_le_iff.mpr ⟨by norm_num, (Finset.sum_le_sum fun i _ ↦
    witnessK_diag_le (witnessS i)).trans (by norm_num : (∑ _ : Fin 2, (6 : ℝ)) ≤ 4 ^ 2)⟩
  push_cast; exact ⟨by positivity, by linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ :
    Real.sqrt 2 ≤ 2)], Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
private lemma witness_gp_std_gt_one :
    1 < gpPosteriorStd witnessK witnessS 100 (0, WithLp.toLp 2 ![1]) := by
  rw [gpPosteriorStd_def, Real.lt_sqrt (by norm_num)]
  have hge := gpPosteriorVar_ge_diag_sub witnessK witnessK_psd witnessS
    (by norm_num : (0 : ℝ) < 100) (0, WithLp.toLp 2 ![1])
  have hnorm := pow_le_pow_left₀ (norm_nonneg _)
    (witness_norm_evalVec_le witnessK abs_witnessK_le (0, WithLp.toLp 2 ![1])) 2
  rw [witnessK_zero_left_self _] at hge; linarith
private lemma witness_rf_std_mean_le {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (z : Fin 2 → ℝ) (hz : ‖WithLp.toLp 2 z‖ ≤ 3) :
    let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    0 ≤ rfPosteriorStd (witnessPhiHat sgn) witnessS 100 (0, uTest) ∧
      rfPosteriorStd (witnessPhiHat sgn) witnessS 100 (0, uTest) ≤ 3 ∧
      |rfPosteriorMean (witnessPhiHat sgn) witnessS z 100 (0, uTest)| ≤ 1 := by
  intro uTest; let kHat : WPt → WPt → ℝ := fun a b ↦ ⟪witnessPhiHat sgn a, witnessPhiHat sgn b⟫_ℝ
  refine ⟨by rw [rfPosteriorStd_def]; exact Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [rfPosteriorStd_def, rfPosteriorVar_eq_gpPosteriorVar (witnessPhiHat sgn) kHat
      (fun _ _ ↦ rfl) witnessS (by norm_num) (0, uTest)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, (gpPosteriorVar_le_kernel_diag
      (TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl) witnessS (by norm_num) _).trans
      (by linarith [(abs_le.mp (witness_kHat_le hsgn (0, uTest) (0, uTest))).2])⟩
  · have h1 := abs_rfPosteriorMean_le (witnessPhiHat sgn) witnessS z
      (by norm_num : (0 : ℝ) < 100) (0, uTest)
    have h2 := witness_norm_evalVec_le kHat (witness_kHat_le hsgn) (0, uTest)
    nlinarith [norm_nonneg (WithLp.toLp 2 z),
      norm_nonneg (WithLp.toLp 2 (kernelEvalVec kHat witnessS (0, uTest)))]

private lemma witness_socp_finish {sgn β ε ν ι Δ : ℝ} (hsgn : sgn ^ 2 = 1)
    (hβ0 : 0 ≤ β) (hbound : 1 + 3 * β + ε * (ν + ι + Δ) ≤ 999)
    (ηv : Fin 2 → ℝ) (hη : ∀ i, ηv i ∈ Set.Icc (-1 : ℝ) 1) :
    (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ rfCcfSocpFeasible
      (fun u' ↦ rfPosteriorMean (witnessPhiHat sgn) witnessS
        (fun i ↦ ⟪witnessW, witnessPhi (witnessS i)⟫_ℝ + ηv i) 100 (0, u'))
      (fun u' ↦ rfPosteriorStd (witnessPhiHat sgn) witnessS 100 (0, u'))
      β ε ν ι Δ (witnessC 0 - 1000) := by
  let v : Fin 2 → ℝ := fun i ↦ ⟪witnessW, witnessPhi (witnessS i)⟫_ℝ + ηv i
  have hz : ‖WithLp.toLp 2 v‖ ≤ 3 := by
    have : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, witnessW_inner_phi]; nlinarith [(hη 0).1, (hη 0).2, (hη 1).1, (hη 1).2]
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  obtain ⟨_, hstd3, hmean1⟩ := witness_rf_std_mean_le hsgn _ hz
  have huT : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp [PiLp.norm_eq_of_L2]
  have hC0 : witnessC 0 - 1000 = -999 := by simp [witnessC]; norm_num
  rw [mem_rfCcfSocpFeasible_iff, huT, hC0]; simp only [mul_one, one_pow]
  linarith [mul_le_mul_of_nonneg_left hstd3 hβ0, (abs_le.mp hmean1).2]
private lemma witness_poly_mem_socp (ηv : Fin 2 → ℝ) (hη : ∀ i, ηv i ∈ Set.Icc (-1 : ℝ) 1) :
    let β := prop2Beta witnessK witnessS 1 1 100 (1 / 16)
    let B_z := prop2DataBound witnessK witnessS 1 1
    let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    1 < gpPosteriorStd witnessK witnessS 100 (0, uTest) +
        rfPosteriorStd (witnessPhiHat 1) witnessS 100 (0, uTest) ∧
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean (witnessPhiHat 1) witnessS
          (fun i ↦ ⟪witnessW, witnessPhi (witnessS i)⟫_ℝ + ηv i) 100 (0, u'))
        (fun u' ↦ rfPosteriorStd (witnessPhiHat 1) witnessS 100 (0, u'))
        β (1 / 2) (prop2PolyNu witnessU 100 β B_z 9) (prop2PolyIota witnessU 100 β (1 / 2))
        (prop2PolyDelta witnessU 100 β (1 / 2) B_z 9) (witnessC 0 - 1000) := by
  intro β B_z uTest
  refine ⟨by rw [rfPosteriorStd_def]; linarith [witness_gp_std_gt_one,
    Real.sqrt_nonneg (rfPosteriorVar (witnessPhiHat 1) witnessS 100 (0, uTest))], ?_⟩
  have hβ_nn : 0 ≤ β := by dsimp [β]; rw [prop2Beta_def]; positivity
  have hβ_le : β ≤ 2 := by
    have hi0 := infoGain_nonneg witnessK_psd 100 (by norm_num) witnessS
    have hi1 := infoGain_le_half_sum_diag witnessK_psd 100 (by norm_num) witnessS
    have hs := (Finset.sum_le_sum fun i _ ↦ witnessK_diag_le (witnessS i)).trans
      (by norm_num : (∑ _ : Fin 2, (6 : ℝ)) ≤ 12)
    have hl0 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hl1 : Real.log 16 ≤ 4 := by
      simpa [show (16 : ℝ) = 2 ^ 4 by norm_num] using (log_two_pow_lt (by norm_num : 4 ≠ 0)).le
    have hsq3 := Real.sqrt_le_iff.mpr ⟨by positivity,
      (by nlinarith : 2 * infoGain witnessK 100 witnessS * Real.log 16 ≤ 3 ^ 2)⟩
    dsimp only [β]; rw [prop2Beta_def, show (1 / (1 / 16 : ℝ)) = (16 : ℝ) by norm_num]
    linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by linarith : (100 : ℝ)⁻¹ * (2 * infoGain
      witnessK 100 witnessS + 2 * Real.sqrt (2 * infoGain witnessK 100 witnessS * Real.log 16) +
      2 * Real.log 16) ≤ 1 ^ 2)⟩]
  obtain ⟨hB_z_nn, hB_z_le, hrt7_nn, hrt7⟩ := witness_dataBound_le
  refine witness_socp_finish (one_pow 2) hβ_nn ?_ ηv hη
  rw [prop2PolyNu_def, prop2PolyIota_def, prop2PolyDelta_def, sum_norm_sq_witnessU_add_two]
  dsimp only; nlinarith
private lemma witness_union_mem_socp {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (ηv : Fin 2 → ℝ) (hη : ∀ i, ηv i ∈ Set.Icc (-1 : ℝ) 1) :
    let β := Real.sqrt (2 * (1 : ℝ) ^ 2 + 300 * maxInfoGain witnessK 100 (2 + 1) +
      (Real.log (((2 : ℝ) + 1) / (1 / 64))) ^ 3)
    let B_z := prop2DataBound witnessK witnessS 1 1
    let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    uTest ∈ rfCcfSocpFeasible
      (fun u' ↦ rfPosteriorMean (witnessPhiHat sgn) witnessS
        (fun i ↦ ⟪witnessW, witnessPhi (witnessS i)⟫_ℝ + ηv i) 100 (0, u'))
      (fun u' ↦ rfPosteriorStd (witnessPhiHat sgn) witnessS 100 (0, u'))
      β 1 (prop2UncondNu witnessU 100 β (1 / 2) B_z 9) 0
      (prop2UncondDelta witnessU 100 β (1 / 2) B_z 9) (witnessC 0 - 1000) := by
  intro β B_z uTest
  have hmax : 0 ≤ maxInfoGain witnessK 100 (2 + 1) ∧ maxInfoGain witnessK 100 (2 + 1) ≤ 1 := by
    rw [maxInfoGain_def]
    refine ⟨(infoGain_nonneg witnessK_psd 100 (by norm_num) (fun _ : Fin 3 ↦ (0, 0))).trans
      (le_csSup (bddAbove_range_infoGain witnessK_psd (by norm_num) witnessK_diag_le 3)
        ⟨_, rfl⟩), csSup_le (Set.range_nonempty _) ?_⟩
    rintro _ ⟨t, rfl⟩
    linarith [infoGain_le_half_sum_diag witnessK_psd 100 (by norm_num) t,
      (Finset.sum_le_sum fun i _ ↦ witnessK_diag_le (t i)).trans
        (by norm_num : (∑ _ : Fin 3, (6 : ℝ)) ≤ 18)]
  have hβ_le : β ≤ 30 := by
    have hlog_cube := pow_le_pow_left₀ (Real.log_nonneg (by norm_num))
      ((Real.log_le_log (by norm_num) (by norm_num : ((2 : ℝ) + 1) / (1 / 64) ≤ 2 ^ 8)).trans_lt
        (log_two_pow_lt (by norm_num : 8 ≠ 0))).le 3
    dsimp only [β]; rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith⟩
  obtain ⟨hB_z_nn, hB_z_le, hrt7_nn, hrt7⟩ := witness_dataBound_le
  have hcvar : 0 ≤ prop2UncondCVar witnessU 100 (1 / 2) 9 ∧
      prop2UncondCVar witnessU 100 (1 / 2) 9 ≤ 2 := by
    rw [prop2UncondCVar_def, sum_norm_sq_witnessU_add_two]; dsimp only
    exact ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩⟩
  refine witness_socp_finish hsgn (Real.sqrt_nonneg _) ?_ ηv hη
  rw [prop2UncondNu_def, prop2UncondDelta_def, sum_norm_sq_witnessU_add_two]
  dsimp only [β] at hβ_le; dsimp only [β, B_z]; nlinarith
private lemma witness_bad_rf_le :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
    P {ω : ℕ → ℝ | ¬ ((∀ i j : Fin 2, |witnessK (witnessS i) (witnessS j) -
          ⟪witnessPhiHat (ω 0) (witnessS i), witnessPhiHat (ω 0) (witnessS j)⟫_ℝ| ≤
        (1 / 2 : ℝ) * Real.sqrt (‖witnessU i‖ ^ 2 + 1) * Real.sqrt (‖witnessU j‖ ^ 2 + 1)) ∧
      (∀ (i : Fin 2) uT, |witnessK (witnessS i) (0, uT) -
          ⟪witnessPhiHat (ω 0) (witnessS i), witnessPhiHat (ω 0) (0, uT)⟫_ℝ| ≤
        (1 / 2 : ℝ) * Real.sqrt (‖witnessU i‖ ^ 2 + 1) * Real.sqrt (‖uT‖ ^ 2 + 1)) ∧
      (∀ uT, |witnessK (0, uT) (0, uT) -
          ⟪witnessPhiHat (ω 0) (0, uT), witnessPhiHat (ω 0) (0, uT)⟫_ℝ| ≤
        (1 / 2 : ℝ) * (‖uT‖ ^ 2 + 1)))} ≤ ENNReal.ofReal (1 / 4) := by
  intro P; refine (le_of_eq ?_).trans zero_le
  rw [← ae_iff]; filter_upwards [infinitePi_rademacher_noise_two.2.2.2.2] with ω hω
  have hsq : (ω 0) ^ 2 = 1 := by rcases hω with h | h <;> rw [h] <;> norm_num
  exact ⟨fun _ _ ↦ witnessPhiHat_approx hsq _ _, fun _ _ ↦ witnessPhiHat_approx hsq _ _,
    fun uT ↦ witnessPhiHat_approx_self hsq (0, uT)⟩

/-- Unconditional non-degenerate joint domain witness for
`abs_target_sub_rfPosteriorMean_le_prop2_poly` with `N = 2`, `D = 2`,
`H = EuclideanSpace ℝ (Fin 2)`, distinct training states `x 0 ≠ x 1`, nonzero controls
`∀ i, u i ≠ 0` and `uTest ≠ 0`, and non-constant `witnessK` and `witnessPhiHat 1`. -/
theorem prop2_joint_domain_inhabited :
    ∃ (N D : ℕ) (_ : NeZero N)
      (φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (k : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (φHat : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin D))
      (x : Fin N → EuclideanSpace ℝ (Fin 2)) (u : Fin N → EuclideanSpace ℝ (Fin 1))
      (z : Fin N → ℝ) (xTest : EuclideanSpace ℝ (Fin 2)) (uTest : EuclideanSpace ℝ (Fin 1))
      (w : EuclideanSpace ℝ (Fin 2)) (reg β ε B_z κ : ℝ)
      (a₀ a₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      2 ≤ N ∧ 2 ≤ D ∧ x 0 ≠ x 1 ∧ (∀ i, u i ≠ 0) ∧ uTest ≠ 0 ∧
      k a₀ a₀ ≠ k a₀ a₁ ∧ φHat a₀ ≠ φHat a₁ ∧
      0 < reg ∧ 0 ≤ β ∧ 0 ≤ ε ∧ 0 < ε ∧ w ≠ 0 ∧ (∀ a b, ⟪φ a, φ b⟫_ℝ = k a b) ∧
      ‖WithLp.toLp 2 z‖ ≤ B_z ∧
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ ∧
      (∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat (x i, u i), φHat (x j, u j)⟫_ℝ| ≤
        ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ∧
      1 < gpPosteriorStd k (fun i ↦ (x i, u i)) reg (xTest, uTest) +
        rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) ∧
      |⟪w, φ (xTest, uTest)⟫_ℝ - rfPosteriorMean φHat (fun i ↦ (x i, u i)) z reg (xTest, uTest)| ≤
        β * rfPosteriorStd φHat (fun i ↦ (x i, u i)) reg (xTest, uTest) +
          ε * (prop2PolyNu u reg β B_z κ * ‖uTest‖ + prop2PolyIota u reg β ε * ‖uTest‖ ^ 2 +
            prop2PolyDelta u reg β ε B_z κ) := by
  let z : Fin 2 → ℝ := ![1, 2]; let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hz : ‖WithLp.toLp 2 z‖ ≤ 3 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 z), show ‖WithLp.toLp 2 z‖ ^ 2 ≤ 3 ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z]; norm_num]
  have hκ := witness_norm_evalVec_le witnessK abs_witnessK_le (0, uTest)
  have hgp_mean_le : |gpPosteriorMean witnessK witnessS z 100 (0, uTest)| ≤ 1 := by
    have hm := abs_rfPosteriorMean_le witnessPhi witnessS z (by norm_num : (0 : ℝ) < 100)
      (0, uTest)
    rw [rfPosteriorMean_eq_gpPosteriorMean witnessPhi witnessK (fun _ _ ↦ rfl) witnessS z
      (by norm_num) (0, uTest)] at hm
    change _ ≤ ‖WithLp.toLp 2 z‖ * (100 : ℝ)⁻¹ *
      ‖WithLp.toLp 2 (kernelEvalVec witnessK witnessS (0, uTest))‖ at hm
    nlinarith [norm_nonneg (WithLp.toLp 2 z),
      norm_nonneg (WithLp.toLp 2 (kernelEvalVec witnessK witnessS (0, uTest)))]
  have hgp_ci : |⟪witnessW, witnessPhi (0, uTest)⟫_ℝ -
      gpPosteriorMean witnessK witnessS z 100 (0, uTest)| ≤
      2 * gpPosteriorStd witnessK witnessS 100 (0, uTest) := by
    rw [witnessW_inner_phi]; have := abs_le.mp hgp_mean_le
    nlinarith [witness_gp_std_gt_one, abs_le.mpr (⟨by linarith, by linarith⟩ :
      (-2 : ℝ) ≤ 1 - gpPosteriorMean witnessK witnessS z 100 (0, uTest) ∧ _)]
  have hstd := (witness_poly_mem_socp (fun _ ↦ 0) fun _ ↦ ⟨by norm_num, by norm_num⟩).1
  exact ⟨2, 2, inferInstance, witnessPhi, witnessK, witnessPhiHat 1, witnessX, witnessU, z, 0,
    uTest, witnessW, 100, 2, 1 / 2, 3, 9, witnessA0, witnessA1, le_rfl, le_rfl, witnessX_ne,
    witnessU_ne, witness_uTest_ne, witnessK_nonconst, witnessPhiHat_nonconst one_ne_zero,
    by norm_num, by norm_num, by norm_num, by norm_num, witnessW_ne, fun _ _ ↦ rfl, hz, hκ,
    fun _ _ ↦ witnessPhiHat_approx (one_pow 2) _ _, hstd,
    abs_target_sub_rfPosteriorMean_le_prop2_poly witnessPhi witnessK (fun _ _ ↦ rfl)
      (witnessPhiHat 1) witnessX witnessU z 0 uTest witnessW (by norm_num) (by norm_num)
      (by norm_num) hz hκ (fun _ _ ↦ witnessPhiHat_approx (one_pow 2) _ _)
      (fun _ ↦ witnessPhiHat_approx (one_pow 2) _ _)
      (witnessPhiHat_approx_self (one_pow 2) (0, uTest)) hgp_ci hstd.le⟩

/-- Unconditional non-degenerate joint witness for `rfCcfSocp_probabilistic_safety_poly` with
`N = 2`, `D = 2`, `H = EuclideanSpace ℝ (Fin 2)`, non-constant `witnessK` and `witnessPhiHat 1`,
control-dependent `witnessC` and `witnessDyn`, and i.i.d. Rademacher noise on `Measure.infinitePi`.
-/
theorem rfCcfSocp_probabilistic_safety_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N D : ℕ) (_ : NeZero N)
      (φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (k : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (φHat : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin D))
      (C : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics 2 1)
      (x : Fin N → EuclideanSpace ℝ (Fin 2)) (u : Fin N → EuclideanSpace ℝ (Fin 1))
      (xTest : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))
      (B σN reg δ ε κ : ℝ) (η : Fin N → Ω → ℝ)
      (a₀ a₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      2 ≤ N ∧ 2 ≤ D ∧ x 0 ≠ x 1 ∧ (∀ i, u i ≠ 0) ∧
      k a₀ a₀ ≠ k a₀ a₁ ∧ φHat a₀ ≠ φHat a₁ ∧
      (∃ x' u₁ u₂, lieDeriv C dyn x' u₁ ≠ lieDeriv C dyn x' u₂) ∧
      (∀ a b, ⟪φ a, φ b⟫_ℝ = k a b) ∧
      0 ≤ B ∧ ‖w‖ ≤ B ∧ w ≠ 0 ∧ 0 ≤ σN ∧ 0 < σN ∧ 0 < reg ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      (∀ x', dyn.actuation x' ≠ 0) ∧
      (∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest) ∧
      iIndepFun η P ∧ (∀ i, AEMeasurable (η i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) ∧ (∀ i, ∫ ω, η i ω ∂P = 0) ∧
      let s := fun i ↦ (x i, u i)
      let β := prop2Beta k s B σN reg δ
      let B_z := prop2DataBound k s B σN
      let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      uTest ≠ 0 ∧
      ‖WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest))‖ ≤ κ ∧
      1 < gpPosteriorStd k s reg (xTest, uTest) + rfPosteriorStd φHat s reg (xTest, uTest) ∧
      1 - δ ≤ P.real {ω : Ω |
        uTest ∈ rfCcfSocpFeasible
          (fun u' ↦ rfPosteriorMean φHat s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg (xTest, u'))
          (fun u' ↦ rfPosteriorStd φHat s reg (xTest, u'))
          β ε (prop2PolyNu u reg β B_z κ) (prop2PolyIota u reg β ε)
          (prop2PolyDelta u reg β ε B_z κ) (α (C xTest)) ∧
        uTest ∈ ccfQpFeasible C α dyn xTest} := by
  obtain ⟨hindep, hmeas, hbdd, hmean, _⟩ := infinitePi_rademacher_noise_two
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let η : Fin 2 → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i.1 + 1)
  let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, 2, 2, inferInstance, witnessPhi, witnessK,
    witnessPhiHat 1, witnessC, (fun r ↦ r - 1000), witnessDyn, witnessX, witnessU, 0, witnessW,
    1, 1, 100, 1 / 16, 1 / 2, 9, η, witnessA0, witnessA1, le_rfl, le_rfl, witnessX_ne,
    witnessU_ne, witnessK_nonconst, witnessPhiHat_nonconst one_ne_zero, witness_lie_nontrivial,
    fun _ _ ↦ rfl, by norm_num, norm_witnessW_le, witnessW_ne, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, witness_act_ne, witness_lie, hindep,
    hmeas, hbdd, hmean, witness_uTest_ne, witness_norm_evalVec_le witnessK abs_witnessK_le
      (0, uTest), (witness_poly_mem_socp (fun _ ↦ 0) fun _ ↦ ⟨by norm_num, by norm_num⟩).1, ?_⟩
  have hsafety := rfCcfSocp_probabilistic_safety_poly witnessPhi witnessK (fun _ _ ↦ rfl)
    (witnessPhiHat 1) witnessC (fun r ↦ r - 1000) witnessDyn witnessX witnessU 0 witnessW (B := 1)
    (σN := 1) (reg := 100) (δ := 1 / 16) (ε := 1 / 2) (by norm_num) norm_witnessW_le (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) witness_lie
    (fun _ _ ↦ witnessPhiHat_approx (one_pow 2) _ _)
    (fun _ _ ↦ witnessPhiHat_approx (one_pow 2) _ _)
    (fun uT ↦ witnessPhiHat_approx_self (one_pow 2) (0, uT)) hindep hmeas hbdd hmean
  dsimp only at hsafety ⊢
  rw [← measureReal_inter_ae _ {ω : ℕ → ℝ | ∀ i : Fin 2, η i ω ∈ Set.Icc (-1 : ℝ) 1}
    (ae_all_iff.mpr hbdd)] at hsafety
  refine hsafety.trans (measureReal_mono fun ω ⟨hω_safe, hω_bdd⟩ ↦ ?_)
  obtain ⟨hstd_sum, hmem⟩ := witness_poly_mem_socp (fun i ↦ η i ω) hω_bdd
  exact ⟨hmem, hω_safe uTest 9 (witness_norm_evalVec_le witnessK abs_witnessK_le (0, uTest))
    hstd_sum.le hmem⟩

/-- Unconditional non-degenerate joint witness for `rfCcfSocp_probabilistic_safety_union_bound`
with `N = 2`, `D = 2`, `H = EuclideanSpace ℝ (Fin 2)`, non-constant kernel `witnessK` and
Rademacher-sign random features `φHat ω = witnessPhiHat (ω 0)` on `Measure.infinitePi`,
control-dependent `witnessC` and `witnessDyn`, `0 < δ₁`, `0 < δ₂`, `δ₁ + δ₂ < 1`, `w ≠ 0`,
`dyn.actuation ≠ 0`, and `uTest ≠ 0`. -/
theorem rfCcfSocp_probabilistic_safety_union_bound_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N D : ℕ) (_ : NeZero N)
      (φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (k : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (φHat : Ω → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin D))
      (C : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics 2 1)
      (x : Fin N → EuclideanSpace ℝ (Fin 2)) (u : Fin N → EuclideanSpace ℝ (Fin 1))
      (xTest : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))
      (B σN reg δ₁ δ₂ ε κ_diag κ : ℝ) (η : Fin N → Ω → ℝ)
      (a₀ a₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      2 ≤ N ∧ 2 ≤ D ∧ x 0 ≠ x 1 ∧ (∀ i, u i ≠ 0) ∧
      k a₀ a₀ ≠ k a₀ a₁ ∧ (∀ᵐ ω ∂P, φHat ω a₀ ≠ φHat ω a₁) ∧
      (∃ x' u₁ u₂, lieDeriv C dyn x' u₁ ≠ lieDeriv C dyn x' u₂) ∧
      (∀ a b, ⟪φ a, φ b⟫_ℝ = k a b) ∧
      0 ≤ B ∧ ‖w‖ ≤ B ∧ w ≠ 0 ∧ 0 ≤ σN ∧ 0 < σN ∧ 0 < reg ∧ σN ^ 2 ≤ reg ∧
      (∀ p, k p p ≤ κ_diag) ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧ 0 < δ₂ ∧ δ₁ + δ₂ < 1 ∧ 0 < ε ∧
      (∀ x', dyn.actuation x' ≠ 0) ∧
      (∀ uTest, ⟪w, φ (xTest, uTest)⟫_ℝ = lieDeriv C dyn xTest uTest) ∧
      P {ω : Ω | ¬ ((∀ i j, |k (x i, u i) (x j, u j) -
          ⟪φHat ω (x i, u i), φHat ω (x j, u j)⟫_ℝ| ≤
            ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ∧
        (∀ i uTest, |k (x i, u i) (xTest, uTest) -
          ⟪φHat ω (x i, u i), φHat ω (xTest, uTest)⟫_ℝ| ≤
            ε * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ∧
        (∀ uTest, |k (xTest, uTest) (xTest, uTest) -
          ⟪φHat ω (xTest, uTest), φHat ω (xTest, uTest)⟫_ℝ| ≤
            ε * (‖uTest‖ ^ 2 + 1)))} ≤ ENNReal.ofReal δ₂ ∧
      iIndepFun η P ∧ (∀ i, AEMeasurable (η i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) ∧ (∀ i, ∫ ω, η i ω ∂P = 0) ∧
      let s := fun i ↦ (x i, u i)
      let β := Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
        (Real.log (((N : ℝ) + 1) / δ₁)) ^ 3)
      let B_z := prop2DataBound k s B σN
      let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      uTest ≠ 0 ∧
      ‖WithLp.toLp 2 (kernelEvalVec k s (xTest, uTest))‖ ≤ κ ∧
      1 - (δ₁ + δ₂) ≤ P.real {ω : Ω |
        uTest ∈ rfCcfSocpFeasible
          (fun u' ↦ rfPosteriorMean (φHat ω) s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg (xTest, u'))
          (fun u' ↦ rfPosteriorStd (φHat ω) s reg (xTest, u'))
          β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest)) ∧
        uTest ∈ ccfQpFeasible C α dyn xTest} := by
  obtain ⟨hindep, hmeas, hbdd, hmean, hae0⟩ := infinitePi_rademacher_noise_two
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let η : Fin 2 → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i.1 + 1)
  let φHat : (ℕ → ℝ) → WPt → EuclideanSpace ℝ (Fin 2) := fun ω ↦ witnessPhiHat (ω 0)
  let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hae_nonconst : ∀ᵐ ω ∂P, φHat ω witnessA0 ≠ φHat ω witnessA1 :=
    hae0.mono fun ω h ↦ witnessPhiHat_nonconst (by rcases h with h | h <;> rw [h] <;> norm_num)
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, 2, 2, inferInstance, witnessPhi, witnessK,
    φHat, witnessC, (fun r ↦ r - 1000), witnessDyn, witnessX, witnessU, 0, witnessW, 1, 1, 100,
    1 / 64, 1 / 4, 1 / 2, 6, 9, η, witnessA0, witnessA1, le_rfl, le_rfl, witnessX_ne,
    witnessU_ne, witnessK_nonconst, hae_nonconst, witness_lie_nontrivial, fun _ _ ↦ rfl,
    by norm_num, norm_witnessW_le, witnessW_ne, by norm_num, by norm_num, by norm_num, by norm_num,
    witnessK_diag_le, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    witness_act_ne, witness_lie, witness_bad_rf_le, hindep, hmeas, hbdd, hmean, witness_uTest_ne,
    witness_norm_evalVec_le witnessK abs_witnessK_le (0, uTest), ?_⟩
  have hsafety := rfCcfSocp_probabilistic_safety_union_bound witnessPhi witnessK (fun _ _ ↦ rfl)
    φHat witnessC (fun r ↦ r - 1000) witnessDyn witnessX witnessU 0 witnessW (B := 1) (σN := 1)
    (reg := 100) (δ₁ := 1 / 64) (δ₂ := 1 / 4) (ε := 1 / 2) (κ_diag := 6) (by norm_num)
    norm_witnessW_le (by norm_num) (by norm_num) (by norm_num) witnessK_diag_le (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) witness_lie witness_bad_rf_le hindep hmeas hbdd hmean
  dsimp only at hsafety ⊢; push_cast at hsafety ⊢
  rw [← measureReal_inter_ae _ {ω : ℕ → ℝ | (ω 0 = 1 ∨ ω 0 = -1) ∧
    (∀ i : Fin 2, η i ω ∈ Set.Icc (-1 : ℝ) 1)} (hae0.and (ae_all_iff.mpr hbdd))] at hsafety
  refine hsafety.trans (measureReal_mono fun ω ⟨hω_safe, hω_pm, hω_bdd⟩ ↦ ?_)
  have hmem := witness_union_mem_socp (sgn := ω 0)
    (by rcases hω_pm with h1 | h1 <;> rw [h1] <;> norm_num) (fun i ↦ η i ω) hω_bdd
  exact ⟨hmem, hω_safe uTest 9 (witness_norm_evalVec_le witnessK abs_witnessK_le (0, uTest)) hmem⟩

end JointWitnesses

end Papers.arxiv_2406_06514
