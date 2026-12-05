module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Papers.arxiv_2407_03905.Defs
public import Papers.arxiv_2407_03905.LocalClearance
public import Papers.arxiv_2407_03905.Microscopic
public import Papers.arxiv_2407_03905.SizeDependent

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Printed Source Expressions

Formal standard-axiom counterexamples to printed algebraic, spectral, steady-state, graph
Laplacian, network closure, and interval-targeting formulas in Georgia S. Brennan and Alain
Goriely, *A network aggregation model for the dynamics and treatment of neurodegenerative diseases
at the brain scale* (`arXiv:2407.03905v1`).

## Main declarations

- **Microscopic moments (`\eqref{PP1}`–`\eqref{m}`)**: `IsVitroMomentSolPrinted`,
  `isVitroMomentSolPrinted_def`, `vitroMomentPrinted_counterexample`,
  `vitroMomentPrinted_fails_of_ne_one`.
- **In vivo moments (`\eqref{M}`)**: `IsVivoMomentSolPrinted`, `isVivoMomentSolPrinted_def`,
  `vivoMomentPrinted_counterexample`.
- **Fixed point and linearization (`\eqref{eq:fp_agg2}`, line 327, `\eqref{eq:Lcrit}`)**:
  `paperAggEq_not_quadratic_eq`, `printed_linear_eigenvalue_ne_zero`,
  `printed_linear_eigenvalue_false`, `printedLcrit`, `printedLcrit_def`,
  `printedLcrit_gt_critClearance`, `printedLcrit_not_steadyCond3`.
- **Size-dependent critical clearance (line 405, `\eqref{eq:lcrit_decreasing_cl}`)**:
  `printedLinearCrit`, `printedLinearCrit_def`, `printedLinearCrit_counterexample`,
  `printedInvCrit`, `printedInvCrit_def`, `printedInvCrit_quad_identity`,
  `printedInvCrit_vs_invCritClearance`.
- **Connectome Laplacian and network closure (line 474, `\eqref{eq:brainwide_M}`–`\eqref{Mj}`)**:
  `printedGraphLaplacian`, `printedGraphLaplacian_def`, `printedGraphLaplacian_apply`,
  `printedLaplacian_counterexample`, `networkMomentClosure_counterexample`.
- **Interval clearance (Section 4.1)**: `intervalMomentPrinted_counterexample`,
  `geomIntervalRemoval_counterexample`, `printedIntervalFormula_offByOne_counterexample`.
-/

public section

namespace Papers.arxiv_2407_03905

open Filter PaperLib Topology

private lemma halfPow_weighted_summable' :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + 2))) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
  have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have heq : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + 2))) =
      fun k : ℕ ↦ (1 / 4 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; push_cast; ring
  rw [heq]
  exact (h1.const_smul (1 / 4 : ℝ)).add (h2.const_smul (1 / 2 : ℝ))

private noncomputable def halfPowAgg' (_t : ℝ) (i : ℕ) : ℝ :=
  if 2 ≤ i then (1 / 2 : ℝ) ^ i else 0

private lemma halfPowAgg_spec' :
    IsVitroMicroSol 0 1 1 1 (fun _ ↦ 0) halfPowAgg' ∧
    0 < aggMass (halfPowAgg' 0) ∧
    (∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * halfPowAgg' t (k + 2))) ∧
    (∀ t₀ : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ k : ℕ,
        |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ halfPowAgg' s (k + 2)) t| ≤ u k) := by
  refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ⟨1, one_pos, 0, summable_zero, ?_⟩⟩
  · rw [isVitroMicroSol_def]
    intro t
    refine ⟨?_, ?_, fun i _ ↦ ?_⟩
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa [halfPowAgg'] using hasDerivAt_const t (halfPowAgg' t 2)
    · simpa [halfPowAgg'] using hasDerivAt_const t (halfPowAgg' t i)
  · rw [aggMass_def]
    have hs : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * halfPowAgg' 0 (k + 2)) := by
      simpa [halfPowAgg'] using halfPow_weighted_summable'
    rw [hs.tsum_eq_zero_add]
    have htail : 0 ≤ ∑' k : ℕ, ((k + 1 + 2 : ℕ) : ℝ) * halfPowAgg' 0 (k + 1 + 2) :=
      tsum_nonneg fun k ↦ mul_nonneg (by positivity) (by simp [halfPowAgg'])
    have h0 : (0 : ℝ) < ((0 + 2 : ℕ) : ℝ) * halfPowAgg' 0 (0 + 2) := by norm_num [halfPowAgg']
    linarith
  · simpa [halfPowAgg'] using halfPow_weighted_summable'
  · intro t _ k
    simp [halfPowAgg']

/-- Source formula for the closed microscopic moment system omitting the factor `m^2` in the
secondary nucleation terms. -/
def IsVitroMomentSolPrinted (kN k2 Km kPlus : ℝ) (m P M : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt P (kN + k2 * satFactor Km (m t) * M t) t ∧
    HasDerivAt M (2 * kN + 2 * kPlus * m t * P t +
      2 * k2 * satFactor Km (m t) * M t) t ∧
    HasDerivAt m (-2 * kN - 2 * kPlus * m t * P t -
      2 * k2 * satFactor Km (m t) * M t) t

theorem isVitroMomentSolPrinted_def (kN k2 Km kPlus : ℝ) (m P M : ℝ → ℝ) :
    IsVitroMomentSolPrinted kN k2 Km kPlus m P M =
      (∀ t : ℝ,
        HasDerivAt P (kN + k2 * satFactor Km (m t) * M t) t ∧
        HasDerivAt M (2 * kN + 2 * kPlus * m t * P t +
          2 * k2 * satFactor Km (m t) * M t) t ∧
        HasDerivAt m (-2 * kN - 2 * kPlus * m t * P t -
          2 * k2 * satFactor Km (m t) * M t) t) := by
  rfl

/-- Concrete microscopic ODE solution witnessing that the printed moment system without the
`m^2` secondary nucleation factor fails to match the true aggregate number derivative. -/
theorem vitroMomentPrinted_counterexample :
    ∃ (m : ℝ → ℝ) (p : ℝ → ℕ → ℝ),
      IsVitroMicroSol 0 1 1 1 m p ∧
      0 < aggMass (p 0) ∧
      (∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2))) ∧
      (∀ t₀ : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ k : ℕ,
          |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t| ≤ u k) ∧
      ¬ IsVitroMomentSolPrinted 0 1 1 1 m
        (fun t ↦ aggNumber (p t)) (fun t ↦ aggMass (p t)) := by
  refine ⟨fun _ ↦ 0, halfPowAgg', halfPowAgg_spec'.1, halfPowAgg_spec'.2.1,
    halfPowAgg_spec'.2.2.1, halfPowAgg_spec'.2.2.2, fun hpr ↦ ?_⟩
  have hmom := vitro_moment_closure halfPowAgg_spec'.1 halfPowAgg_spec'.2.2.1 halfPowAgg_spec'.2.2.2
  rw [isVitroMomentSol_def] at hmom; rw [isVitroMomentSolPrinted_def] at hpr
  have heq := (hmom 0).1.unique (hpr 0).1
  simp only [satFactor_zero, one_ne_zero, ↓reduceIte, zero_pow two_ne_zero, mul_zero,
    zero_add, mul_one, one_mul] at heq
  linarith [halfPowAgg_spec'.2.1]

/-- Whenever `m 0 = m0 > 0` with `m0 ≠ 1`, `k2 > 0`, `Km > 0`, and `aggMass (p 0) > 0`, any
microscopic ODE solution satisfying moment closure violates the printed moment equations
without `m^2`. -/
theorem vitroMomentPrinted_fails_of_ne_one {kN k2 Km kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hKm : 0 < Km) (hm0_pos : 0 < m0) (hm0_ne : m0 ≠ 1)
    {m : ℝ → ℝ} {p : ℝ → ℕ → ℝ}
    (hsol : IsVitroMicroSol kN k2 Km kPlus m p)
    (hm_init : m 0 = m0) (hM_pos : 0 < aggMass (p 0))
    (hm_sum : ∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2)))
    (hbound : ∀ t₀ : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ k : ℕ,
        |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t| ≤ u k) :
    ¬ IsVitroMomentSolPrinted kN k2 Km kPlus m
      (fun t ↦ aggNumber (p t)) (fun t ↦ aggMass (p t)) := by
  intro hpr
  have hmom := vitro_moment_closure hsol hm_sum hbound
  rw [isVitroMomentSol_def] at hmom; rw [isVitroMomentSolPrinted_def] at hpr
  have heq := (hmom 0).1.unique (hpr 0).1
  rw [hm_init] at heq
  have hcoeff_pos : 0 < k2 * satFactor Km m0 * aggMass (p 0) :=
    mul_pos (mul_pos hk2 (satFactor_pos hKm m0)) hM_pos
  have hprod : k2 * satFactor Km m0 * aggMass (p 0) * ((m0 - 1) * (m0 + 1)) = 0 := by
    calc _ = (kN + k2 * satFactor Km m0 * m0 ^ 2 * aggMass (p 0)) -
          (kN + k2 * satFactor Km m0 * aggMass (p 0)) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact hcoeff_pos.ne' h0
  · rcases mul_eq_zero.mp h1 with hm1 | hp1
    · exact hm0_ne (sub_eq_zero.mp hm1)
    · linarith

/-- Printed in vivo closed moment ODE system `\eqref{eq:vivo4M}` omitting the primary-nucleation
dimer mass source `+ 2 * kN * m0 ^ 2` in `\eqref{M}`. -/
def IsVivoMomentSolPrinted (lam m0 kN k2 KM kPlus : ℝ) (P M : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt P (-lam * P t + kN * m0 ^ 2 +
      k2 * satFactor KM (M t) * m0 ^ 2 * M t) t ∧
    HasDerivAt M (-lam * M t + 2 * kPlus * m0 * P t +
      2 * k2 * satFactor KM (M t) * m0 ^ 2 * M t) t

theorem isVivoMomentSolPrinted_def (lam m0 kN k2 KM kPlus : ℝ) (P M : ℝ → ℝ) :
    IsVivoMomentSolPrinted lam m0 kN k2 KM kPlus P M =
      (∀ t : ℝ,
        HasDerivAt P (-lam * P t + kN * m0 ^ 2 +
          k2 * satFactor KM (M t) * m0 ^ 2 * M t) t ∧
        HasDerivAt M (-lam * M t + 2 * kPlus * m0 * P t +
          2 * k2 * satFactor KM (M t) * m0 ^ 2 * M t) t) := by
  rfl

/-- Concrete local in vivo ODE solution with positive primary nucleation (`kN = 1`, `m0 = 1`)
witnessing that the printed moment equation `\eqref{M}` omitting `+ 2 * kN * m0 ^ 2` fails to
match the true aggregate mass derivative from `vivo_moment_closure`. -/
theorem vivoMomentPrinted_counterexample :
    ∃ p : ℝ → ℕ → ℝ,
      IsVivoLocalSol 1 1 0 1 0 (fun _ ↦ 1) p ∧
      0 < aggMass (p 0) ∧
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p 0 (k + 2)) ∧
      (∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
          ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k) ∧
      IsVivoMomentSol 1 1 1 0 1 0
        (fun t ↦ aggNumber (p t)) (fun t ↦ aggMass (p t)) ∧
      ¬ IsVivoMomentSolPrinted 1 1 1 0 1 0
        (fun t ↦ aggNumber (p t)) (fun t ↦ aggMass (p t)) := by
  let p : ℝ → ℕ → ℝ := fun _ i ↦ if i = 2 then 1 else 0
  have hsol : IsVivoLocalSol 1 1 0 1 0 (fun _ ↦ 1) p := by
    rw [isVivoLocalSol_def]
    intro t
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa [p] using hasDerivAt_const t (1 : ℝ)
    · have hi2 : i ≠ 2 := by omega
      have hfun : (fun s ↦ p s i) = fun _ ↦ 0 := by ext s; simp [p, hi2]
      rw [hfun]
      simpa [p, hi2] using hasDerivAt_const t (0 : ℝ)
  have hm0 : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p 0 (k + 2)) := by
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [p, hk0]
  have hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k := fun _ ↦
    ⟨1, one_pos, 0, summable_zero, fun _ _ _ ↦ by simp [p]⟩
  have hM0 : aggMass (p 0) = 2 := by
    rw [aggMass_def, tsum_eq_single 0]
    · norm_num [p]
    · intro k hk
      simp [p, hk]
  have hmom := vivo_moment_closure (t₀ := 0) hsol hm0 hdom
  refine ⟨p, hsol, by rw [hM0]; norm_num, hm0, hdom, hmom, fun hpr ↦ ?_⟩
  rw [isVivoMomentSol_def] at hmom; rw [isVivoMomentSolPrinted_def] at hpr
  have heq := (hmom 0).2.unique (hpr 0).2
  norm_num at heq

/-- The printed algebraic fixed-point expressions `paperAggMassEq` and `paperAggNumEq` do not
satisfy the quadratic-saturation steady-state equation at unit parameters. -/
theorem paperAggEq_not_quadratic_eq :
    let lam : ℝ := 1
    let KM : ℝ := 1
    let k2 : ℝ := 1
    let m0 : ℝ := 1
    let kPlus : ℝ := 1
    let M2 := paperAggMassEq k2 KM kPlus m0 lam
    let P2 := paperAggNumEq k2 KM kPlus m0 lam
    0 < lam ∧ lam < critClearance k2 kPlus m0 ∧
    M2 = 3 ∧ P2 = 3 / 4 ∧
    -lam * P2 + k2 * satFactor KM M2 * m0 ^ 2 * M2 ≠ 0 := by
  intro lam KM k2 m0 kPlus M2 P2
  have hcrit : (1 : ℝ) < critClearance 1 1 1 := by
    rw [critClearance_def]
    have hrt : 0 < Real.sqrt (1 * 1 ^ 3 * (1 * 1 + 2 * 1)) := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hM2 : M2 = 3 := by dsimp [M2]; rw [paperAggMassEq_def]; norm_num [lam, KM, k2, m0, kPlus]
  have hP2 : P2 = 3 / 4 := by
    dsimp [P2]; rw [paperAggNumEq_def]; norm_num [lam, KM, k2, m0, kPlus]
  refine ⟨by norm_num [lam], hcrit, hM2, hP2, ?_⟩
  rw [hM2, hP2, satFactor_def]; norm_num [lam, k2, KM, m0]

/-- General discrepancy for the printed linearized eigenvalue expression: whenever
`1 ≤ k2 * m0 ^ 2` with `0 < k2`, `0 < m0`, `0 < kPlus`, the value
`Real.sqrt (2 * kPlus * m0) - lam` is not a root of the characteristic polynomial of
`vivoZeroJacobian lam k2 kPlus m0`. -/
theorem printed_linear_eigenvalue_ne_zero {lam k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hm0 : 0 < m0) (hkPlus : 0 < kPlus) (hprod : 1 ≤ k2 * m0 ^ 2) :
    let nu1 := Real.sqrt (2 * kPlus * m0) - lam
    Matrix.det (nu1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - vivoZeroJacobian lam k2 kPlus m0) ≠ 0 := by
  intro nu1 hdet
  have heig := (vivoMoment_jacobian_eigenvalues hk2.le hm0.le hkPlus.le nu1).2.mp hdet
  have h2k_pos : 0 < Real.sqrt (2 * kPlus * m0) := Real.sqrt_pos.2 (by positivity)
  have hrad_lt : 2 * kPlus * m0 < k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) := by
    have h1 : 2 * kPlus * m0 ≤ (k2 * m0 ^ 2) * (2 * kPlus * m0) :=
      le_mul_of_one_le_left (by positivity) hprod
    nlinarith [sq_pos_of_pos (show 0 < k2 * m0 ^ 2 by positivity)]
  have hsqrt_lt : Real.sqrt (2 * kPlus * m0) < Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) :=
    Real.sqrt_lt_sqrt (by positivity) hrad_lt
  rcases heig with hmu1 | hmu2
  · rw [critClearance_def] at hmu1; dsimp [nu1] at hmu1
    linarith [show 0 < k2 * m0 ^ 2 by positivity]
  · have hle_sqrt := Real.le_sqrt_of_sq_le
      (by nlinarith [show 0 ≤ 2 * kPlus * k2 * m0 ^ 3 by positivity] :
        (k2 * m0 ^ 2) ^ 2 ≤ k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus))
    dsimp [nu1] at hmu2; linarith

/-- Concrete unit-parameter witness showing that the printed linearized eigenvalue expression is
not an eigenvalue of `vivoZeroJacobian`. -/
theorem printed_linear_eigenvalue_false :
    let nu1 := Real.sqrt (2 * 1 * 1) - 1
    Matrix.det (nu1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - vivoZeroJacobian 1 1 1 1) ≠ 0 :=
  printed_linear_eigenvalue_ne_zero one_pos one_pos one_pos (by norm_num)

/-- Printed critical clearance expression with misplaced factor of `2` inside the square root. -/
noncomputable def printedLcrit (k2 kPlus m0 : ℝ) : ℝ :=
  k2 * m0 ^ 2 + Real.sqrt (2 * k2 * m0 ^ 3 * (k2 * m0 + kPlus))

theorem printedLcrit_def (k2 kPlus m0 : ℝ) :
    printedLcrit k2 kPlus m0 =
      k2 * m0 ^ 2 + Real.sqrt (2 * k2 * m0 ^ 3 * (k2 * m0 + kPlus)) := by
  rfl

/-- The printed critical clearance expression strictly exceeds the exact threshold
`critClearance` for all positive `k2, m0` and nonnegative `kPlus`, hence fails steady-state
existence condition `SteadyCond3`. -/
theorem printedLcrit_gt_critClearance {k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus) :
    critClearance k2 kPlus m0 < printedLcrit k2 kPlus m0 := by
  rw [critClearance_def, printedLcrit_def]
  have hdiff : k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) < 2 * k2 * m0 ^ 3 * (k2 * m0 + kPlus) := by
    have : 0 < k2 ^ 2 * m0 ^ 4 := by positivity
    linarith [show 2 * k2 * m0 ^ 3 * (k2 * m0 + kPlus) - k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) =
      k2 ^ 2 * m0 ^ 4 by ring]
  linarith [Real.sqrt_lt_sqrt (by positivity : 0 ≤ k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) hdiff]

/-- `printedLcrit` fails the infinite-dimensional steady-state existence condition `SteadyCond3`.
-/
theorem printedLcrit_not_steadyCond3 {k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    ¬ SteadyCond3 k2 kPlus m0 (fun _ ↦ printedLcrit k2 kPlus m0) := by
  have hpos : 0 < printedLcrit k2 kPlus m0 := by rw [printedLcrit_def]; positivity
  rw [constClearance_steadyCond3_iff hpos hkPlus hm0 hk2, not_lt]
  exact (printedLcrit_gt_critClearance hk2 hm0 hkPlus.le).le

/-- Printed rational critical slope expression for linearly increasing clearance
`λ_i = i λ_0`. -/
noncomputable def printedLinearCrit (k2 kPlus m0 : ℝ) : ℝ :=
  (kPlus * k2 * m0 ^ 3 - 1) / (kPlus * m0 - k2 * m0 ^ 2)

theorem printedLinearCrit_def (k2 kPlus m0 : ℝ) :
    printedLinearCrit k2 kPlus m0 =
      (kPlus * k2 * m0 ^ 3 - 1) / (kPlus * m0 - k2 * m0 ^ 2) := by
  rfl

private theorem linearClearance_one_steadyMassFactor {kPlus m0 : ℝ}
    (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * 1) = 2 + 2 * kPlus * m0 := by
  let a := 2 * kPlus * m0; let p := steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * 1)
  let T : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2 + a) * p (k + 2)
  have hC2 := (steadyCond2_def kPlus m0 (fun i ↦ (i : ℝ) * 1)) ▸
    linearClearance_steadyCond2 hkPlus hm0 one_pos
  have hT_sub : ∀ k : ℕ, T k - T (k + 1) = ((k + 2 : ℕ) : ℝ) * p (k + 2) := fun k ↦ by
    have hsucc := steadyProfile_succ kPlus m0 (fun i ↦ (i : ℝ) * 1) (i := k + 2) (by omega)
    dsimp only [T, p]; rw [show k + 1 + 2 = k + 2 + 1 by omega, hsucc, stepFactor_def]
    have hden : ((k + 2 + 1 : ℕ) : ℝ) * 1 + 2 * kPlus * m0 ≠ 0 := by positivity
    push_cast; dsimp [a]; field_simp [hden]; ring
  have hc1 := linearClearance_steadyCond1 hkPlus hm0 one_pos
  rw [steadyCond1_def, ← tendsto_add_atTop_iff_nat 2] at hc1
  have hT_tend : Tendsto T atTop (nhds 0) := by
    have ht := hC2.tendsto_atTop_zero.add ((hc1.congr fun k ↦ by rw [add_comm]).const_mul a)
    rw [mul_zero, add_zero] at ht
    exact ht.congr fun k ↦ by dsimp only [T, p, a]; rw [add_comm 2 k]; push_cast; ring
  have hS_tend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((k + 2 : ℕ) : ℝ) * p (k + 2))
      atTop (nhds (steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * 1))) := by
    rw [steadyMassFactor_def, aggMass_def]
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ mul_nonneg (by positivity)
      (steadyProfile_nonneg hkPlus.le hm0.le (fun i _ ↦ by positivity) _)) _).mp hC2.hasSum
  have hS_tend2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((k + 2 : ℕ) : ℝ) * p (k + 2))
      atTop (nhds (T 0)) := by
    rw [show (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((k + 2 : ℕ) : ℝ) * p (k + 2)) =
        fun n ↦ T 0 - T n by
      ext n; rw [Finset.sum_congr rfl fun k _ ↦ (hT_sub k).symm, Finset.sum_range_sub' T n]]
    simpa only [sub_zero] using tendsto_const_nhds.sub hT_tend
  exact (tendsto_nhds_unique hS_tend hS_tend2).trans (by simp [T, p, a])

/-- Counterexamples showing `printedLinearCrit` disagrees with `linearCritClearance`: at
`(2, 1, 1)` it is negative while `0 < linearCritClearance 2 1 1`; at `(1/2, 3, 1)` it equals
`1 / 5` where `SteadyCond3` holds so `printedLinearCrit < linearCritClearance`; at `(2, 3, 1)`
it equals `5` where `SteadyCond3` fails so `linearCritClearance < printedLinearCrit`; and at
`(1, 2, 1)` both equal `1`. -/
theorem printedLinearCrit_counterexample :
    (printedLinearCrit 2 1 1 = -1 ∧ printedLinearCrit 2 1 1 < 0 ∧
      0 < linearCritClearance 2 1 1) ∧
    (printedLinearCrit (1 / 2) 3 1 = 1 / 5 ∧
      SteadyCond3 (1 / 2) 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) ∧
      printedLinearCrit (1 / 2) 3 1 < linearCritClearance (1 / 2) 3 1) ∧
    (printedLinearCrit 2 3 1 = 5 ∧
      ¬ SteadyCond3 2 3 1 (fun i ↦ (i : ℝ) * 5) ∧
      linearCritClearance 2 3 1 < printedLinearCrit 2 3 1) ∧
    (printedLinearCrit 1 2 1 = 1 ∧ linearCritClearance 1 2 1 = 1) := by
  have h211_neg : printedLinearCrit 2 1 1 = -1 := by rw [printedLinearCrit_def]; norm_num
  have h211_pos : 0 < linearCritClearance 2 1 1 :=
    (linearCritClearance_spec (by norm_num) one_pos one_pos).1
  have hhalf_val : printedLinearCrit (1 / 2) 3 1 = 1 / 5 := by rw [printedLinearCrit_def]; norm_num
  have hhalf_c3 : SteadyCond3 (1 / 2) 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) := by
    rw [steadyCond3_def, steadyMassFactor_def, aggMass_def]
    have hsum : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        steadyProfile 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) (k + 2)) := by
      simpa only [steadyCond2_def] using
        linearClearance_steadyCond2 (by norm_num) one_pos (by norm_num : (0 : ℝ) < 1 / 5)
    have hle := Summable.sum_le_tsum (Finset.range 5) (fun k _ ↦ mul_nonneg (by positivity)
      (steadyProfile_nonneg (by norm_num) one_pos.le (fun i _ ↦ by positivity) (k + 2))) hsum
    have hs2 : steadyProfile 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) 2 = 1 := steadyProfile_two _ _ _
    have hs3 : steadyProfile 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) 3 = 10 / 11 := by
      rw [steadyProfile_succ 3 1 _ (le_refl 2), hs2, stepFactor_def]; norm_num
    have hs4 : steadyProfile 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) 4 = 150 / 187 := by
      rw [steadyProfile_succ 3 1 _ (by omega), hs3, stepFactor_def]; norm_num
    have hs5 : steadyProfile 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) 5 = 4500 / 6545 := by
      rw [steadyProfile_succ 3 1 _ (by omega), hs4, stepFactor_def]; norm_num
    have hs6 : steadyProfile 3 1 (fun i ↦ (i : ℝ) * (1 / 5)) 6 = 4500 / 7854 := by
      rw [steadyProfile_succ 3 1 _ (by omega), hs5, stepFactor_def]; norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hs2, hs3, hs4, hs5, hs6] at hle
    norm_num at hle ⊢; linarith
  have hhalf_lt : printedLinearCrit (1 / 2) 3 1 < linearCritClearance (1 / 2) 3 1 :=
    hhalf_val ▸ ((linearCritClearance_spec (by norm_num) (by norm_num) one_pos).2.2
      (1 / 5) (by norm_num)).mp hhalf_c3
  have h231_val : printedLinearCrit 2 3 1 = 5 := by rw [printedLinearCrit_def]; norm_num
  have h231_lt : linearCritClearance 2 3 1 < printedLinearCrit 2 3 1 := by
    have hhalf := (linearCritClearance_spec (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3) one_pos).2.1
    rw [critClearance_def] at hhalf; norm_num at hhalf
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hhalf
    rw [h231_val]; linarith
  have h231_not : ¬ SteadyCond3 2 3 1 (fun i ↦ (i : ℝ) * 5) := by
    rw [(linearCritClearance_spec (by norm_num) (by norm_num) one_pos).2.2 5 (by norm_num), not_lt]
    linarith [h231_val, h231_lt]
  have h121_pr : printedLinearCrit 1 2 1 = 1 := by rw [printedLinearCrit_def]; norm_num
  have h121_exact : linearCritClearance 1 2 1 = 1 := by
    obtain ⟨hC_pos, _, hiff⟩ := linearCritClearance_spec one_pos (by norm_num : (0 : ℝ) < 2) one_pos
    have hM1 : steadyMassFactor 2 1 (fun i ↦ (i : ℝ) * 1) = 6 := by
      rw [linearClearance_one_steadyMassFactor (by norm_num : (0 : ℝ) < 2) one_pos]; norm_num
    have hle1 : linearCritClearance 1 2 1 ≤ 1 := by
      have hnot1 : ¬ SteadyCond3 1 2 1 (fun i ↦ (i : ℝ) * 1) := by
        rw [steadyCond3_def, hM1]; norm_num
      rwa [hiff 1 one_pos, not_lt] at hnot1
    by_contra hne
    have hΔ := linearClearance_steadyMassFactor_strictAnti (by norm_num : (0 : ℝ) < 2) one_pos
      hC_pos one_pos (lt_of_le_of_ne hle1 hne)
    exact lt_irrefl _ ((hiff _ hC_pos).mp
      (by rw [steadyCond3_def]; simp only [Nat.cast_ofNat]; linarith [hM1]))
  exact ⟨⟨h211_neg, by linarith, h211_pos⟩, ⟨hhalf_val, hhalf_c3, hhalf_lt⟩,
    ⟨h231_val, h231_not, h231_lt⟩, ⟨h121_pr, h121_exact⟩⟩

/-- Printed rational critical clearance formula for the inverse-size clearance profile
`λ_i = λ_0 / i`. -/
noncomputable def printedInvCrit (k2 kPlus m0 : ℝ) : ℝ :=
  let a := 2 * kPlus * m0
  2 * a * (a + 4 * k2 * m0 ^ 2) / (a + k2 * m0 ^ 2)

theorem printedInvCrit_def (k2 kPlus m0 : ℝ) :
    printedInvCrit k2 kPlus m0 =
      let a := 2 * kPlus * m0
      2 * a * (a + 4 * k2 * m0 ^ 2) / (a + k2 * m0 ^ 2) := by
  rfl

/-- Exact quadratic residual identity for `printedInvCrit` in terms of `ε = k2 * m0^2 / (2k+m0)`:
its sign changes at `ε = 1 / 5`. -/
theorem printedInvCrit_quad_identity {k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    let a := 2 * kPlus * m0
    let eps := k2 * m0 ^ 2 / a
    let c := printedInvCrit k2 kPlus m0 / a
    2 < c ∧ c ^ 2 - (3 + 4 * eps) * c + 2 * (1 + eps) =
      6 * eps ^ 2 * (1 - 5 * eps) / (1 + eps) ^ 2 := by
  intro a eps c
  have ha : 0 < a := by positivity
  have heps : 0 < eps := by positivity
  have hc_eq : c = 2 * (1 + 4 * eps) / (1 + eps) := by
    dsimp [c]; rw [printedInvCrit_def]
    have hden : a + k2 * m0 ^ 2 ≠ 0 := by positivity
    have h1 : 1 + eps ≠ 0 := by positivity
    dsimp [eps, a]; field_simp [hden, ha.ne', h1]
  have h1 : 1 + eps ≠ 0 := by positivity
  exact ⟨by rw [hc_eq, lt_div_iff₀ (by positivity)]; linarith, by rw [hc_eq]; field_simp [h1]; ring⟩

private lemma invCrit_quad_factors {eps c : ℝ} (heps : 0 < eps) (hc_gt : 2 < c) :
    let D := (3 + 4 * eps) ^ 2 - 8 * (1 + eps)
    0 < D ∧ (3 + 4 * eps - Real.sqrt D) / 2 < c ∧
      c ^ 2 - (3 + 4 * eps) * c + 2 * (1 + eps) =
        (c - (3 + 4 * eps - Real.sqrt D) / 2) * (c - (3 + 4 * eps + Real.sqrt D) / 2) := by
  intro D
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hsqrt : |4 * eps - 1| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [D]; nlinarith)
  have hlow : (3 + 4 * eps - Real.sqrt D) / 2 < c :=
    (by linarith [(le_abs_self (4 * eps - 1)).trans_lt hsqrt] :
      (3 + 4 * eps - Real.sqrt D) / 2 < 2).trans hc_gt
  have hsq := Real.sq_sqrt hD_pos.le
  exact ⟨hD_pos, hlow, by nlinarith [show D = (3 + 4 * eps) ^ 2 - 8 * (1 + eps) by rfl]⟩

/-- Comparison between `printedInvCrit` and `invCritClearance`: the printed formula overestimates
(and fails `SteadyCond3`) when `5 * k2 * m0^2 < 2 * kPlus * m0`, underestimates (and still
satisfies `SteadyCond3`) when `2 * kPlus * m0 < 5 * k2 * m0^2`, and matches the first-order
asymptotic slope `6` as `k2 → 0^+`. -/
theorem printedInvCrit_vs_invCritClearance :
    (∀ {k2 kPlus m0 : ℝ}, 0 < k2 → 0 < kPlus → 0 < m0 → 5 * (k2 * m0 ^ 2) < 2 * kPlus * m0 →
      invCritClearance k2 kPlus m0 < printedInvCrit k2 kPlus m0 ∧
      ¬ SteadyCond3 k2 kPlus m0 (fun i ↦ printedInvCrit k2 kPlus m0 / (i : ℝ))) ∧
    (∀ {k2 kPlus m0 : ℝ}, 0 < k2 → 0 < kPlus → 0 < m0 → 2 * kPlus * m0 < 5 * (k2 * m0 ^ 2) →
      printedInvCrit k2 kPlus m0 < invCritClearance k2 kPlus m0 ∧
      SteadyCond3 k2 kPlus m0 (fun i ↦ printedInvCrit k2 kPlus m0 / (i : ℝ))) ∧
    (∀ {kPlus m0 : ℝ}, 0 < kPlus → 0 < m0 →
      Tendsto (fun k2 : ℝ ↦ (printedInvCrit k2 kPlus m0 - 2 * (2 * kPlus * m0)) / (k2 * m0 ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 6)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k2 kPlus m0 hk2 hkPlus hm0 hlt
    let a := 2 * kPlus * m0; let eps := k2 * m0 ^ 2 / a
    have ha : 0 < a := by positivity
    have heps : 0 < eps := by positivity
    have heps_lt : eps < 1 / 5 := by dsimp [eps, a]; rw [div_lt_div_iff₀ ha (by norm_num)]; linarith
    obtain ⟨hc_gt, hquad⟩ := printedInvCrit_quad_identity hk2 hkPlus hm0
    have h2a_lt : 2 * a < printedInvCrit k2 kPlus m0 := (lt_div_iff₀ ha).mp hc_gt
    have hlam_pos : 0 < printedInvCrit k2 kPlus m0 := by linarith
    have hq_pos : 0 < (printedInvCrit k2 kPlus m0 / a) ^ 2 -
        (3 + 4 * eps) * (printedInvCrit k2 kPlus m0 / a) + 2 * (1 + eps) := by
      rw [hquad]
      exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos heps)) (by linarith))
        (sq_pos_of_pos (by positivity))
    obtain ⟨_, hlow, hfac⟩ := invCrit_quad_factors heps hc_gt
    have hcrit_lt : invCritClearance k2 kPlus m0 < printedInvCrit k2 kPlus m0 := by
      rw [invCritClearance_def]; dsimp only
      refine (lt_div_iff₀' ha).mp (by_contra fun hle ↦ ?_)
      rw [hfac] at hq_pos
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (sub_pos.mpr hlow).le (sub_nonpos.mpr (not_lt.mp hle))]
    refine ⟨hcrit_lt, fun hC3 ↦ ?_⟩
    have hC2 := (invClearance_steadyCond2_iff hkPlus hm0 hlam_pos).mpr h2a_lt
    linarith [((invClearance_cond2_and_cond3_iff hk2 hkPlus hm0 hlam_pos).mp ⟨hC2, hC3⟩).2]
  · intro k2 kPlus m0 hk2 hkPlus hm0 hgt
    let a := 2 * kPlus * m0; let eps := k2 * m0 ^ 2 / a
    have ha : 0 < a := by positivity
    have heps : 0 < eps := by positivity
    have heps_gt : 1 / 5 < eps := by dsimp [eps, a]; rw [div_lt_div_iff₀ (by norm_num) ha]; linarith
    obtain ⟨hc_gt, hquad⟩ := printedInvCrit_quad_identity hk2 hkPlus hm0
    have h2a_lt : 2 * a < printedInvCrit k2 kPlus m0 := (lt_div_iff₀ ha).mp hc_gt
    have hlam_pos : 0 < printedInvCrit k2 kPlus m0 := by linarith
    have hq_neg : (printedInvCrit k2 kPlus m0 / a) ^ 2 -
        (3 + 4 * eps) * (printedInvCrit k2 kPlus m0 / a) + 2 * (1 + eps) < 0 := by
      rw [hquad]; exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_pos heps)) (by linarith))
        (sq_pos_of_pos (by positivity))
    obtain ⟨_, hlow, hfac⟩ := invCrit_quad_factors heps hc_gt
    have hlt_crit : printedInvCrit k2 kPlus m0 < invCritClearance k2 kPlus m0 := by
      rw [invCritClearance_def]; dsimp only; rw [← div_lt_iff₀' ha]; rw [hfac] at hq_neg
      by_contra hge
      exact absurd hq_neg
        (not_lt.mpr (mul_nonneg (sub_pos.mpr hlow).le (sub_nonneg.mpr (not_lt.mp hge))))
    exact ⟨hlt_crit, ((invClearance_cond2_and_cond3_iff hk2 hkPlus hm0 hlam_pos).mpr
      ⟨h2a_lt, hlt_crit⟩).2⟩
  · intro kPlus m0 hkPlus hm0
    let a := 2 * kPlus * m0; have ha : 0 < a := by positivity
    have hev : (fun k2 : ℝ ↦ (printedInvCrit k2 kPlus m0 - 2 * a) / (k2 * m0 ^ 2)) =ᶠ[𝓝[>] 0]
        fun k2 : ℝ ↦ 6 * a / (a + k2 * m0 ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with k2 (hk2 : 0 < k2)
      rw [printedInvCrit_def]
      have hkm : k2 * m0 ^ 2 ≠ 0 := (mul_pos hk2 (sq_pos_of_pos hm0)).ne'
      have hden : a + k2 * m0 ^ 2 ≠ 0 := by positivity
      dsimp [a] at hden ⊢; field_simp [hkm, hden]; ring
    have hcont : ContinuousAt (fun k2 : ℝ ↦ 6 * a / (a + k2 * m0 ^ 2)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by simp [ha.ne'])
    have hval : 6 * a / (a + 0 * m0 ^ 2) = 6 := by field_simp [ha.ne']; ring
    exact Tendsto.congr' hev.symm
      (by simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Source graph Laplacian expression omitting the Kronecker delta factor on the degree sum. -/
def printedGraphLaplacian {V : Type*} [Fintype V] (A : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ -A i j + ∑ k : V, A i k

theorem printedGraphLaplacian_def {V : Type*} [Fintype V] (A : V → V → ℝ) :
    printedGraphLaplacian A = Matrix.of fun i j ↦ -A i j + ∑ k : V, A i k := by
  rfl

@[simp]
theorem printedGraphLaplacian_apply {V : Type*} [Fintype V] (A : V → V → ℝ) (i j : V) :
    printedGraphLaplacian A i j = -A i j + ∑ k : V, A i k := by
  rw [printedGraphLaplacian_def, Matrix.of_apply]

/-- On `K₂`, `printedGraphLaplacian` annihilates neither the all-ones constant vector nor the
total mass under multiplication. -/
theorem printedLaplacian_counterexample :
    let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    (printedGraphLaplacian A).mulVec (fun _ ↦ 1) 0 = 1 ∧
    (printedGraphLaplacian A).mulVec (fun _ ↦ 1) 0 ≠ 0 ∧
    (∑ i : Fin 2, (printedGraphLaplacian A).mulVec (fun k ↦ if k = 0 then 1 else 0) i) = 1 ∧
    (∑ i : Fin 2, (printedGraphLaplacian A).mulVec (fun k ↦ if k = 0 then 1 else 0) i) ≠ 0 := by
  intro A
  have h1 : (printedGraphLaplacian A).mulVec (fun _ ↦ 1) 0 = 1 := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (∑ i : Fin 2, (printedGraphLaplacian A).mulVec (fun k ↦ if k = 0 then 1 else 0) i) =
      1 := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨h1, by linarith, h2, by linarith⟩

/-- Explicit two-node network aggregation solution with size-dependent diffusivity `rho 2 = 1`
and `rho 3 = 1 / 8` where the node-0 mass derivative equals `-21 / 2` while the Laplacian of
nodal mass vanishes, contradicting `-rho_j * (L M)_0` for every real scalar `rho_j`. -/
theorem networkMomentClosure_counterexample :
    let A : Fin 2 → Fin 2 → ℝ := (SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one).weight
    let rho : ℕ → ℝ := fun i ↦ if i = 2 then 1 else if i = 3 then 1 / 8 else 0
    let m : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
    let p : ℝ → ℕ → Fin 2 → ℝ := fun t i j ↦
      if i = 2 then (if j = 0 then 3 + 3 * Real.exp (-2 * t) else 3 - 3 * Real.exp (-2 * t))
      else if i = 3 then
        (if j = 0 then 2 - 2 * Real.exp (-(1 / 4 : ℝ) * t)
          else 2 + 2 * Real.exp (-(1 / 4 : ℝ) * t))
      else 0
    IsNetworkAggregationSol A rho 0 0 1 0 (fun _ _ ↦ 0) m p ∧
    (∀ t ≥ 0, ∀ i j, 0 ≤ p t i j) ∧
    (∀ t, ∀ i ≥ 4, ∀ j, p t i j = 0) ∧
    deriv (fun s ↦ aggMass (fun i ↦ p s i 0)) 0 = -21 / 2 ∧
    (∀ rho_j : ℝ,
      deriv (fun s ↦ aggMass (fun i ↦ p s i 0)) 0 ≠
        -rho_j * (connectomeLaplacian A).mulVec (fun j ↦ aggMass (fun i ↦ p 0 i j)) 0) := by
  intro A rho m p
  have hexp_d : ∀ (a b r t : ℝ),
      HasDerivAt (fun s ↦ a + b * Real.exp (r * s)) (b * r * Real.exp (r * t)) t := fun a b r t ↦
    ((hasDerivAt_const t a).add ((((hasDerivAt_id' t).const_mul r).exp).const_mul b)).congr_deriv
      (by ring)
  have hsol : IsNetworkAggregationSol A rho 0 0 1 0 (fun _ _ ↦ 0) m p := by
    rw [isNetworkAggregationSol_def]; intro t j
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · convert hasDerivAt_const t (1 : ℝ) using 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases j <;> simp [A, m, connectomeLaplacian_apply, Fin.sum_univ_two]
    · fin_cases j <;> [convert hexp_d 3 3 (-2) t using 1; convert hexp_d 3 (-3) (-2) t using 1] <;>
        first | (ext s; simp [p, sub_eq_add_neg, neg_mul]) |
          (simp [A, rho, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            connectomeLaplacian_apply]; ring)
    · rcases eq_or_lt_of_le hi with rfl | hi4
      · fin_cases j <;>
          [convert hexp_d 2 (-2) (-(1 / 4 : ℝ)) t using 1;
           convert hexp_d 2 2 (-(1 / 4 : ℝ)) t using 1] <;>
          first | (ext s; simp [p, sub_eq_add_neg, neg_mul]) |
            (simp [A, rho, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              connectomeLaplacian_apply]; ring)
      · have h0 : ∀ s k, p s i k = 0 := fun s k ↦ by
          simp [p, show i ≠ 2 by omega, show i ≠ 3 by omega]
        simpa [Matrix.mulVec, dotProduct, h0] using hasDerivAt_const t (0 : ℝ)
  have hnonneg : ∀ t ≥ 0, ∀ i j, 0 ≤ p t i j := fun t ht i j ↦ by
    rcases eq_or_ne i 2 with rfl | h2
    · have hexp := Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)
      fin_cases j <;> dsimp [p] <;> linarith [Real.exp_pos (-2 * t)]
    · rcases eq_or_ne i 3 with rfl | h3
      · have hexp := Real.exp_le_one_iff.mpr (by linarith : -(1 / 4 : ℝ) * t ≤ 0)
        fin_cases j <;> dsimp [p] <;> linarith [Real.exp_pos (-(1 / 4 : ℝ) * t)]
      · simp [p, h2, h3]
  have hmass_eq : ∀ s j, aggMass (fun i ↦ p s i j) = 2 * p s 2 j + 3 * p s 3 j := fun s j ↦ by
    rw [aggMass_def, tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat]; ring
    · intro k hk; simp only [Finset.mem_range, not_lt] at hk
      simp [p, show k ≠ 0 by omega, show k ≠ 1 by omega]
  have hderiv_val : HasDerivAt (fun s ↦ aggMass (fun i ↦ p s i 0)) (-21 / 2) 0 := by
    rw [show (fun s ↦ aggMass (fun i ↦ p s i 0)) = fun s ↦
        2 * (3 + 3 * Real.exp (-2 * s)) + 3 * (2 - 2 * Real.exp (-(1 / 4 : ℝ) * s)) by
      ext s; rw [hmass_eq s 0]; simp [p]]
    convert ((hexp_d 3 3 (-2) 0).const_mul 2).add ((hexp_d 2 (-2) (-(1 / 4)) 0).const_mul 3) using 1
    · ext s; simp only [Pi.add_apply]; ring
    · norm_num
  have hlap_zero : (connectomeLaplacian A).mulVec (fun j ↦ aggMass (fun i ↦ p 0 i j)) 0 = 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmass_eq 0 0, hmass_eq 0 1]
    simp [A, p, connectomeLaplacian_apply, Fin.sum_univ_two]; norm_num
  refine ⟨hsol, hnonneg, fun t i hi j ↦ by simp [p, show i ≠ 2 by omega, show i ≠ 3 by omega],
    hderiv_val.deriv, fun rho_j ↦ ?_⟩
  rw [hderiv_val.deriv, hlap_zero, mul_zero]; norm_num

/-- Counterexample to the index mismatch in the printed interval-clearance number moment
equation: clearing `i ∈ [2, 3]` at rate `lamA + lamDrug = 2` while summing over `i ∈ [3, 4]`
gives `-3` instead of the true derivative `-4`. -/
theorem intervalMomentPrinted_counterexample :
    let lamA : ℝ := 1
    let lamDrug : ℝ := 1
    let n0 : ℕ := 2
    let n1 : ℕ := 3
    let n2 : ℕ := 4
    let p : ℝ → ℕ → ℝ := fun t i ↦ if i = 2 ∨ i = 3 then Real.exp (-2 * t) else 0
    IsVivoLocalSol 1 0 0 1 0 (intervalClearance lamA lamDrug n0 n1) p ∧
    ¬ HasDerivAt (fun s ↦ aggNumber (p s))
        (-lamA * aggNumber (p 0) - lamDrug * ∑ i ∈ Finset.Icc n1 n2, p 0 i) 0 := by
  intro lamA lamDrug n0 n1 n2 p
  have hexp : ∀ t, HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hsol : IsVivoLocalSol 1 0 0 1 0 (intervalClearance lamA lamDrug n0 n1) p := by
    rw [isVivoLocalSol_def]; intro t
    have h2 : intervalClearance lamA lamDrug n0 n1 2 = 2 := by
      rw [intervalClearance_of_mem (by omega)]; norm_num [lamA, lamDrug]
    refine ⟨by simpa [p, h2] using hexp t, fun i hi ↦ ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hi4
    · have h3 : intervalClearance lamA lamDrug n0 n1 3 = 2 := by
        rw [intervalClearance_of_mem (by omega)]; norm_num [lamA, lamDrug]
      simpa [p, h3] using hexp t
    · have h0 : ∀ s, p s i = 0 := fun s ↦ by simp [p, show i ≠ 2 by omega, show i ≠ 3 by omega]
      simpa [h0] using hasDerivAt_const t (0 : ℝ)
  have hagg : ∀ s, aggNumber (p s) = 2 * Real.exp (-2 * s) := fun s ↦ by
    rw [aggNumber_def, tsum_eq_sum (s := Finset.range 2)]
    · simp only [p, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        ↓reduceIte, or_true, true_or]; ring
    · intro k hk; simp only [Finset.mem_range, not_lt] at hk
      simp [p, show k ≠ 0 by omega, show k ≠ 1 by omega]
  have htrue : HasDerivAt (fun s ↦ aggNumber (p s)) (-4) 0 := by
    rw [show (fun s ↦ aggNumber (p s)) = fun s ↦ 2 * Real.exp (-2 * s) from funext hagg]
    convert (hexp 0).const_mul 2 using 1; norm_num
  have hrhs : -lamA * aggNumber (p 0) - lamDrug * ∑ i ∈ Finset.Icc n1 n2, p 0 i = -3 := by
    rw [hagg 0, show n1 = 3 from rfl, show n2 = 4 from rfl,
      show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by decide)]
    simp [p, lamA, lamDrug]; norm_num
  refine ⟨hsol, fun hfalse ↦ ?_⟩
  have heq := htrue.unique hfalse; rw [hrhs] at heq; norm_num at heq

/-- Counterexample showing that for large elongation-to-clearance ratio (`a / lam = 10 > 1`),
the constant-clearance geometric mass sum over larger aggregate indices `[4, 5]` exceeds that
over smaller aggregate indices `[2, 3]`. -/
theorem geomIntervalRemoval_counterexample :
    ∑ k ∈ Finset.Icc (2 : ℕ) 3, (k : ℝ) * steadyProfile 1 5 (fun _ ↦ 1) k <
      ∑ k ∈ Finset.Icc (4 : ℕ) 5, (k : ℝ) * steadyProfile 1 5 (fun _ ↦ 1) k := by
  have hs2 : steadyProfile 1 5 (fun _ ↦ 1) 2 = 1 := steadyProfile_two _ _ _
  have hs3 : steadyProfile 1 5 (fun _ ↦ 1) 3 = 10 / 11 := by
    rw [steadyProfile_succ 1 5 _ (le_refl 2), hs2, mul_one, stepFactor_def]; norm_num
  have hs4 : steadyProfile 1 5 (fun _ ↦ 1) 4 = 100 / 121 := by
    rw [steadyProfile_succ 1 5 _ (by omega), hs3, stepFactor_def]; norm_num
  have hs5 : steadyProfile 1 5 (fun _ ↦ 1) 5 = 1000 / 1331 := by
    rw [steadyProfile_succ 1 5 _ (by omega), hs4, stepFactor_def]; norm_num
  rw [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide,
    show Finset.Icc (4 : ℕ) 5 = {4, 5} by decide,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), hs2, hs3, hs4, hs5]
  norm_num

/-- Counterexample showing the off-by-one upper summation limit in the printed geometric
interval-sum formula at `a = 1, lam = 1, n1 = 2, n2 = 3`. -/
theorem printedIntervalFormula_offByOne_counterexample :
    let a : ℝ := 1
    let lam : ℝ := 1
    let n1 : ℕ := 2
    let n2 : ℕ := 3
    ((a + lam) / lam ^ 2) *
        ((a + lam * n1) * (a / (a + lam)) ^ n1 - (a + lam * n2) * (a / (a + lam)) ^ n2) ≠
      ∑ k ∈ Finset.Icc n1 n2, (k : ℝ) * (a / (a + lam)) ^ k := by
  intro a lam n1 n2
  rw [show Finset.Icc n1 n2 = {2, 3} by decide, Finset.sum_pair (by decide)]
  norm_num [a, lam, n1, n2]

end Papers.arxiv_2407_03905
