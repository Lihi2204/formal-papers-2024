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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Constructive non-vacuity witnesses inhabiting the coupled hypothesis bundles (ODE systems,
positivity, summability, local uniform derivative bounds, and connected graph structure) for the
microscopic, local-clearance, dynamic-clearance, and connectome network models of Georgia S. Brennan
and Alain Goriely, *A network aggregation model for the dynamics and treatment of neurodegenerative
diseases at the brain scale* (`arXiv:2407.03905v1`), proved under standard Lean axioms.

## Main declarations

- `exists_vitroMicroSol_positive_monomer`: pure-monomer steady state for any `m0 > 0`.
- `exists_vitroMicroSol_positive_agg`: positive-mass geometric aggregate profile on
  `IsVitroMicroSol`.
- `exists_vivoLocalSol_nontrivial`: positive summable steady state for every subcritical `lam`.
- `exists_dynamicClearanceSol_nontrivial`: stationary witness for `IsDynamicClearanceSol`.
- `exists_networkAggregationSol_nontrivial`: spatially homogeneous witness on `weightedK2`
  jointly inhabiting network moment closure.
- `exists_networkPureTransport_diffusing_witness`: non-stationary diffusing dimer witness on
  `weightedK2` inhabiting pure-transport conservation and local derivative domination.
- `exists_vivoLocalSol_decaying_witness`: non-stationary exponentially decaying dimer witness
  for `IsVivoLocalSol` inhabiting local derivative domination.
-/

public section

namespace Papers.arxiv_2407_03905

open PaperLib

/-- For any kinetic rates `k2, Km, kPlus` and positive initial monomer concentration `m0`, the
pure-monomer equilibrium is a microscopic ODE solution satisfying summability and uniform zero
derivative domination. -/
theorem exists_vitroMicroSol_positive_monomer {k2 Km kPlus m0 : ℝ} (hm0 : 0 < m0) :
    ∃ (m : ℝ → ℝ) (p : ℝ → ℕ → ℝ),
      m 0 = m0 ∧ 0 < m 0 ∧
      IsVitroMicroSol 0 k2 Km kPlus m p ∧
      (∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2))) ∧
      (∀ t₀ : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ k : ℕ,
          |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t| ≤ u k) := by
  refine ⟨fun _ ↦ m0, fun _ _ ↦ 0, rfl, hm0, ?_, fun _ ↦ ?_, fun _ ↦ ⟨1, one_pos, 0, ?_, ?_⟩⟩
  · rw [isVitroMicroSol_def]
    intro t
    have hP0 : aggNumber (fun _ : ℕ ↦ (0 : ℝ)) = 0 := by rw [aggNumber_def]; simp
    have hM0 : aggMass (fun _ : ℕ ↦ (0 : ℝ)) = 0 := by rw [aggMass_def]; simp
    refine ⟨?_, ?_, fun i _ ↦ ?_⟩
    · simpa [hP0, hM0] using hasDerivAt_const t m0
    · simpa [hM0] using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
  · simp [summable_zero]
  · exact summable_zero
  · intro t _ k
    simp

private lemma halfPow_weighted_summable :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + 2))) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
  have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have heq : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + 2))) =
      fun k : ℕ ↦ (1 / 4 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; push_cast; ring
  rw [heq]
  exact (h1.const_smul (1 / 4 : ℝ)).add (h2.const_smul (1 / 2 : ℝ))

private noncomputable def halfPowAgg (_t : ℝ) (i : ℕ) : ℝ :=
  if 2 ≤ i then (1 / 2 : ℝ) ^ i else 0

private lemma halfPowAgg_spec :
    IsVitroMicroSol 0 1 1 1 (fun _ ↦ 0) halfPowAgg ∧
    0 < aggMass (halfPowAgg 0) ∧
    (∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * halfPowAgg t (k + 2))) ∧
    (∀ t₀ : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ k : ℕ,
        |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ halfPowAgg s (k + 2)) t| ≤ u k) := by
  refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ⟨1, one_pos, 0, summable_zero, ?_⟩⟩
  · rw [isVitroMicroSol_def]
    intro t
    refine ⟨?_, ?_, fun i _ ↦ ?_⟩
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa [halfPowAgg] using hasDerivAt_const t (halfPowAgg t 2)
    · simpa [halfPowAgg] using hasDerivAt_const t (halfPowAgg t i)
  · rw [aggMass_def]
    have hs : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * halfPowAgg 0 (k + 2)) := by
      simpa [halfPowAgg] using halfPow_weighted_summable
    rw [hs.tsum_eq_zero_add]
    have htail : 0 ≤ ∑' k : ℕ, ((k + 1 + 2 : ℕ) : ℝ) * halfPowAgg 0 (k + 1 + 2) :=
      tsum_nonneg fun k ↦ mul_nonneg (by positivity) (by simp [halfPowAgg])
    have h0 : (0 : ℝ) < ((0 + 2 : ℕ) : ℝ) * halfPowAgg 0 (0 + 2) := by norm_num [halfPowAgg]
    linarith
  · simpa [halfPowAgg] using halfPow_weighted_summable
  · intro t _ k
    simp [halfPowAgg]

/-- With zero monomer concentration and geometric aggregate profile `(1/2)^i` for `i ≥ 2`, the
microscopic system is satisfied with strictly positive aggregate mass and uniform zero derivative
domination, witnessing joint satisfiability of microscopic moment closure. -/
theorem exists_vitroMicroSol_positive_agg :
    ∃ (m : ℝ → ℝ) (p : ℝ → ℕ → ℝ),
      IsVitroMicroSol 0 1 1 1 m p ∧
      0 < aggMass (p 0) ∧
      (∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2))) ∧
      (∀ t₀ : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ k : ℕ,
          |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t| ≤ u k) :=
  ⟨fun _ ↦ 0, halfPowAgg, halfPowAgg_spec⟩

/-- For every positive subcritical constant clearance rate `lam < critClearance k2 kPlus m0`,
there exists a positive summable steady state solving the local aggregation system and jointly
inhabiting local moment closure and steady-state characterization. -/
theorem exists_vivoLocalSol_nontrivial {kPlus k2 KM m0 lam : ℝ}
    (hkPlus : 0 < kPlus) (hk2 : 0 < k2) (hKM : 0 < KM) (hm0 : 0 < m0)
    (hlam : 0 < lam) (hcrit : lam < critClearance k2 kPlus m0) :
    ∃ pStar : ℕ → ℝ,
      (∀ i ≥ 2, 0 < pStar i) ∧
      IsVivoLocalSol m0 0 k2 KM kPlus (fun _ ↦ lam) (fun _ ↦ pStar) ∧
      0 < aggMass pStar ∧
      Summable (fun k : ℕ ↦ pStar (k + 2)) ∧
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2)) ∧
      (∀ (k : ℕ) (t : ℝ),
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun _ : ℝ ↦ pStar (k + 2)) t‖ ≤ (0 : ℕ → ℝ) k) := by
  let Delta := steadyMassFactor kPlus m0 (fun _ ↦ lam)
  let p2 := Real.sqrt (KM * (-lam - 2 * kPlus * m0 + k2 * m0 ^ 2 * Delta)) /
    (Delta * Real.sqrt (lam + 2 * kPlus * m0))
  let pStar : ℕ → ℝ := fun i ↦ steadyProfile kPlus m0 (fun _ ↦ lam) i * p2
  have hC2 : SteadyCond2 kPlus m0 (fun _ ↦ lam) :=
    constClearance_steadyCond2 hlam hkPlus hm0
  have hC3 : SteadyCond3 k2 kPlus m0 (fun _ ↦ lam) :=
    (constClearance_steadyCond3_iff hlam hkPlus hm0 hk2).mpr hcrit
  have hDelta_eq : Delta = (lam + 2 * kPlus * m0) * (2 * lam + 2 * kPlus * m0) / lam ^ 2 :=
    constClearance_steadyMassFactor hlam hkPlus hm0
  have hDelta_pos : 0 < Delta := by rw [hDelta_eq]; positivity
  have hC3_pos : 0 < -lam - 2 * kPlus * m0 + k2 * m0 ^ 2 * Delta := by
    simpa [steadyCond3_def, Delta] using hC3
  have hp2_pos : 0 < p2 := by
    dsimp [p2]; exact div_pos (Real.sqrt_pos.2 (mul_pos hKM hC3_pos))
      (mul_pos hDelta_pos (Real.sqrt_pos.2 (by positivity)))
  have hp_pos : ∀ i ≥ 2, 0 < pStar i := fun i _ ↦
    mul_pos (steadyProfile_pos hkPlus hm0 (fun _ _ ↦ hlam.le) i) hp2_pos
  have hp_nn : ∀ i ≥ 2, 0 ≤ pStar i := fun i hi ↦ (hp_pos i hi).le
  have hm_sum : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2)) := by
    have hs : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        steadyProfile kPlus m0 (fun _ ↦ lam) (k + 2)) := by
      simpa [steadyCond2_def] using hC2
    have hfun : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2)) =
        fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun _ ↦ lam) (k + 2)) * p2 := by
      ext k; simp [pStar]; ring
    rw [hfun]; exact hs.mul_right p2
  have hp_sum : Summable (fun k : ℕ ↦ pStar (k + 2)) :=
    aggNumber_summable_of_aggMass hp_nn hm_sum
  have hM_pos : 0 < aggMass pStar := by
    rw [aggMass_def, hm_sum.tsum_eq_zero_add]
    have htail : 0 ≤ ∑' k : ℕ, ((k + 1 + 2 : ℕ) : ℝ) * pStar (k + 1 + 2) :=
      tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hp_nn (k + 1 + 2) (by omega))
    have h0 : 0 < ((0 + 2 : ℕ) : ℝ) * pStar (0 + 2) :=
      mul_pos (by norm_num) (hp_pos 2 (le_refl 2))
    linarith
  have hp2_eq_pStar2 : pStar 2 = p2 := by simp [pStar]
  have hsteady := (vivo_steady_state_iff (fun _ _ ↦ hlam) hkPlus hm0 hk2 hKM
    hp_nn hm_sum hM_pos).mpr ⟨hC2, hC3, fun i _ ↦ by simp [pStar], hp2_eq_pStar2⟩
  refine ⟨pStar, hp_pos, ?_, hM_pos, hp_sum, hm_sum, fun k t ↦ by simp⟩
  rw [isVivoLocalSol_def]
  intro t
  refine ⟨?_, fun i hi ↦ ?_⟩
  · convert hasDerivAt_const t (pStar 2) using 1
    linarith [hsteady.1]
  · convert hasDerivAt_const t (pStar i) using 1
    linarith [hsteady.2 i hi]

private lemma one_lt_critClearance_one : (1 : ℝ) < critClearance 1 1 1 := by
  rw [critClearance_def]
  have hrt : 0 < Real.sqrt (1 * 1 ^ 3 * (1 * 1 + 2 * 1)) := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- Constant steady-state witness for the dynamic aging-and-damage model with `beta i = 1 > 0`,
`lam t i = mu i = 1`, and strictly positive aggregate mass, jointly inhabiting monotonicity,
moment closure, and convergence to basal clearance. -/
theorem exists_dynamicClearanceSol_nontrivial :
    ∃ (m0 k2 KM kPlus : ℝ) (beta mu : ℕ → ℝ) (p lam : ℝ → ℕ → ℝ),
      0 < m0 ∧ 0 < k2 ∧ 0 < KM ∧ 0 < kPlus ∧
      (∀ i ≥ 2, 0 < beta i) ∧ (∀ i ≥ 2, 0 < mu i) ∧
      IsDynamicClearanceSol m0 0 k2 KM kPlus beta mu p lam ∧
      (∀ t : ℝ, 0 < aggMass (p t)) ∧
      (∀ i ≥ 2, mu i ≤ lam 0 i) ∧
      (∀ t : ℝ, Summable (fun k : ℕ ↦ p t (k + 2))) ∧
      (∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2))) ∧
      (∀ (k : ℕ) (t : ℝ),
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t‖ ≤ (0 : ℕ → ℝ) k) ∧
      (∀ t : ℝ, ∃ L : ℝ, ∀ i ≥ 2, |lam t i| ≤ L) := by
  obtain ⟨pStar, _, hloc, hM_pos, hp_sum, hm_sum, hdom⟩ :=
    exists_vivoLocalSol_nontrivial one_pos one_pos one_pos one_pos one_pos
      one_lt_critClearance_one
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ pStar, fun _ _ ↦ 1,
    one_pos, one_pos, one_pos, one_pos, fun _ _ ↦ one_pos, fun _ _ ↦ one_pos, ?_,
    fun _ ↦ hM_pos, fun _ _ ↦ le_rfl, fun _ ↦ hp_sum, fun _ ↦ hm_sum, hdom,
    fun _ ↦ ⟨1, fun _ _ ↦ by norm_num⟩⟩
  rw [isDynamicClearanceSol_def]
  rw [isVivoLocalSol_def] at hloc
  intro t
  rcases hloc t with ⟨h2, hi⟩
  exact ⟨h2, hi, fun _ _ ↦ by simpa using hasDerivAt_const t (1 : ℝ)⟩

/-- Uniformly valid spatially homogeneous steady-state witness for the connectome network
aggregation system on the weighted complete graph `K₂` with unit edge weight, jointly inhabiting
network moment closure with uniform positive diffusivity, weighted summability, and local
derivative domination. -/
theorem exists_networkAggregationSol_nontrivial :
    let X := SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one
    ∃ (rho : ℕ → ℝ) (rho0 kPlus k2 KM m0 lam : ℝ) (m : ℝ → Fin 2 → ℝ) (p : ℝ → ℕ → Fin 2 → ℝ),
      0 < rho0 ∧ (∀ i, rho i = rho0) ∧
      0 < kPlus ∧ 0 < k2 ∧ 0 < KM ∧ 0 < m0 ∧ 0 < lam ∧
      X.graph.Connected ∧
      (∀ t j, m t j = m0) ∧
      IsNetworkAggregationSol X.weight rho 0 k2 KM kPlus (fun _ _ ↦ lam) m p ∧
      (∀ j : Fin 2, 0 < aggMass (fun i ↦ p 0 i j)) ∧
      (∀ j : Fin 2, Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p 0 (k + 2) j) ∧
      (∀ (j : Fin 2) (t : ℝ), ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
          ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2) j) s‖ ≤ u k) := by
  obtain ⟨pStar, _, hloc, hM_pos, _, hm_sum, _⟩ := exists_vivoLocalSol_nontrivial
    one_pos one_pos one_pos one_pos one_pos one_lt_critClearance_one
  have hlap_const : ∀ (c : ℝ) (j : Fin 2),
      (connectomeLaplacian (SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one).weight).mulVec
        (fun _ ↦ c) j = 0 := fun c j ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [connectomeLaplacian_apply, Fin.sum_univ_two]
  refine ⟨fun _ ↦ 1, 1, 1, 1, 1, 1, 1, fun _ _ ↦ 1, fun _ i _ ↦ pStar i,
    one_pos, fun _ ↦ rfl,
    one_pos, one_pos, one_pos, one_pos, one_pos,
    SimpleGraph.WeightedGraph.connected_weightedK2 1 zero_lt_one,
    fun _ _ ↦ rfl, ?_, fun _ ↦ hM_pos, fun _ ↦ hm_sum,
    fun _ _ ↦ ⟨1, one_pos, 0, summable_zero, fun _ _ _ ↦ by simp⟩⟩
  rw [isNetworkAggregationSol_def]; rw [isVivoLocalSol_def] at hloc
  intro t j; rcases hloc t with ⟨h2, hi⟩
  exact ⟨by simpa [hlap_const 1 j] using hasDerivAt_const t (1 : ℝ),
    by simpa [hlap_const (pStar 2) j] using h2,
    fun i hi3 ↦ by simpa [hlap_const (pStar i) j] using hi i hi3⟩

/-- Non-stationary diffusing dimer solution on `weightedK2` under pure diffusive transport
(`kN = k2 = kPlus = 0`, `lam = 0`), witnessing that localized derivative domination admits
non-constant trajectories whose derivatives grow unboundedly as `t → -∞`. -/
theorem exists_networkPureTransport_diffusing_witness :
    let X := SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one
    ∃ (rho : ℕ → ℝ) (rho0 : ℝ) (m : ℝ → Fin 2 → ℝ) (p : ℝ → ℕ → Fin 2 → ℝ),
      0 < rho0 ∧
      X.graph.Connected ∧
      (∀ i j, X.weight i j = X.weight j i) ∧
      (∀ i ≥ 2, rho i = rho0) ∧
      IsNetworkAggregationSol X.weight rho 0 0 1 0 (fun _ _ ↦ 0) m p ∧
      (∀ j : Fin 2, Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p 0 (k + 2) j) ∧
      (∀ (j : Fin 2) (t : ℝ), ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
          ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2) j) s‖ ≤ u k) ∧
      p 0 2 0 ≠ p 1 2 0 ∧
      0 < aggMass (fun i ↦ p 0 i 0) ∧
      (∀ t ≥ 0, ∀ j : Fin 2, 0 ≤ p t 2 j) := by
  let X := SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one
  let p : ℝ → ℕ → Fin 2 → ℝ := fun t i j ↦
    if i = 2 then if j = 0 then 1 + Real.exp (-2 * t) else 1 - Real.exp (-2 * t) else 0
  have hexp_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * s)) s := fun s ↦ by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
  have hp2_deriv0 : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ p τ 2 0) (-2 * Real.exp (-2 * s)) s := fun s ↦ by
    have hfun : (fun τ : ℝ ↦ p τ 2 0) = fun τ ↦ 1 + Real.exp (-2 * τ) := by
      ext τ; simp [p]
    rw [hfun]
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hexp_deriv s)
  have hp2_deriv1 : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ p τ 2 1) (2 * Real.exp (-2 * s)) s := fun s ↦ by
    have hfun : (fun τ : ℝ ↦ p τ 2 1) = fun τ ↦ 1 - Real.exp (-2 * τ) := by
      ext τ; simp [p]
    rw [hfun]
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hexp_deriv s)
  have hlap_const : ∀ (c : ℝ) (j : Fin 2),
      (connectomeLaplacian X.weight).mulVec (fun _ ↦ c) j = 0 := fun c j ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [X, connectomeLaplacian_apply, Fin.sum_univ_two]
  have hlap_p2 : ∀ (t : ℝ) (j : Fin 2),
      (connectomeLaplacian X.weight).mulVec (p t 2) j =
        if j = 0 then 2 * Real.exp (-2 * t) else -2 * Real.exp (-2 * t) := fun t j ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [X, p, connectomeLaplacian_apply, Fin.sum_univ_two] <;> ring
  refine ⟨fun _ ↦ 1, 1, fun _ _ ↦ 1, p, one_pos,
    SimpleGraph.WeightedGraph.connected_weightedK2 1 zero_lt_one,
    fun i j ↦ X.weight_symm i j, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNetworkAggregationSol_def]
    intro t j
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · have h0 : (connectomeLaplacian
          (SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one).weight).mulVec (fun _ ↦ (1 : ℝ)) j =
          0 := hlap_const 1 j
      simpa [h0] using hasDerivAt_const t (1 : ℝ)
    · fin_cases j
      · have h0 : (connectomeLaplacian
            (SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one).weight).mulVec (p t 2) 0 =
            2 * Real.exp (-2 * t) := by simpa using hlap_p2 t 0
        simpa [h0] using hp2_deriv0 t
      · have h1 : (connectomeLaplacian
            (SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one).weight).mulVec (p t 2) 1 =
            -(2 * Real.exp (-2 * t)) := by
          have := hlap_p2 t 1
          simpa using this
        simpa [h1] using hp2_deriv1 t
    · have hi2 : i ≠ 2 := by omega
      have hfun : (fun τ : ℝ ↦ p τ i j) = fun _ ↦ 0 := by ext τ; simp [p, hi2]
      have hvec : p t i = fun _ ↦ 0 := by ext k; simp [p, hi2]
      have h0 : (connectomeLaplacian
          (SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one).weight).mulVec (fun _ ↦ (0 : ℝ)) j =
          0 := hlap_const 0 j
      rw [hfun, hvec, h0]
      simpa using hasDerivAt_const t (0 : ℝ)
  · intro j
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [p, hk0]
  · intro j t
    refine ⟨1, one_pos, fun k ↦ if k = 0 then 4 * Real.exp (-2 * (t - 1)) else 0, ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
    · intro s hs k
      cases k with
      | zero =>
        have hexp_le : Real.exp (-2 * s) ≤ Real.exp (-2 * (t - 1)) :=
          Real.exp_le_exp.mpr (by linarith [hs.1])
        fin_cases j
        · change ‖((0 + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ 2 0) s‖ ≤ _
          rw [(hp2_deriv0 s).deriv]
          simp only [Nat.reduceAdd, Nat.cast_ofNat, ↓reduceIte, Real.norm_eq_abs]
          have habs : |2 * (-2 * Real.exp (-2 * s))| = 4 * Real.exp (-2 * s) := by
            have hpos : 0 < Real.exp (-2 * s) := Real.exp_pos _
            rw [show 2 * (-2 * Real.exp (-2 * s)) = -(4 * Real.exp (-2 * s)) by ring, abs_neg,
              abs_of_pos (by positivity)]
          rw [habs]
          linarith
        · change ‖((0 + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ 2 1) s‖ ≤ _
          rw [(hp2_deriv1 s).deriv]
          simp only [Nat.reduceAdd, Nat.cast_ofNat, ↓reduceIte, Real.norm_eq_abs]
          have habs : |2 * (2 * Real.exp (-2 * s))| = 4 * Real.exp (-2 * s) := by
            have hpos : 0 < Real.exp (-2 * s) := Real.exp_pos _
            rw [show 2 * (2 * Real.exp (-2 * s)) = 4 * Real.exp (-2 * s) by ring,
              abs_of_pos (by positivity)]
          rw [habs]
          linarith
      | succ n =>
        have hfun : (fun τ : ℝ ↦ p τ (n + 1 + 2) j) = fun _ ↦ 0 := by ext τ; simp [p]
        rw [hfun]
        simp
  · simp only [p, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
    have hlt : Real.exp (-2 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at hlt
    linarith
  · rw [aggMass_def]
    have htsum : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p 0 (k + 2) 0) =
        ((0 + 2 : ℕ) : ℝ) * p 0 (0 + 2) 0 := by
      refine tsum_eq_single 0 fun k hk ↦ ?_
      simp [p, hk]
    rw [htsum]
    norm_num [p]
  · intro t ht j
    fin_cases j
    · change 0 ≤ p t 2 0
      simp only [p, ↓reduceIte]
      positivity
    · change 0 ≤ p t 2 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [p, ↓reduceIte, hne]
      have hle : Real.exp (-2 * t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_zero] at hle
      linarith

/-- Non-stationary exponentially decaying dimer solution for `IsVivoLocalSol` under unit
supercritical clearance (`lam = 1`, `m0 = 1`, `kN = k2 = kPlus = 0`, `KM = 1`), witnessing that
localized open-neighborhood derivative domination admits decaying trajectories blowing up as
`t → -∞`. -/
theorem exists_vivoLocalSol_decaying_witness :
    ∃ p : ℝ → ℕ → ℝ,
      IsVivoLocalSol 1 0 0 1 0 (fun _ ↦ 1) p ∧
      p 0 2 ≠ p 1 2 ∧
      (∀ t : ℝ, 0 < aggMass (p t)) ∧
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p 0 (k + 2)) ∧
      (∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
          ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k) := by
  let p : ℝ → ℕ → ℝ := fun t i ↦ if i = 2 then Real.exp (-t) else 0
  have hp2_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ p τ 2) (-Real.exp (-s)) s := fun s ↦ by
    have hfun : (fun τ : ℝ ↦ p τ 2) = fun τ ↦ Real.exp (-τ) := by ext τ; simp [p]
    rw [hfun]
    simpa using (hasDerivAt_id s).neg.exp
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isVivoLocalSol_def]
    intro t
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa [p] using hp2_deriv t
    · have hi2 : i ≠ 2 := by omega
      have hfun : (fun τ : ℝ ↦ p τ i) = fun _ ↦ 0 := by ext τ; simp [p, hi2]
      rw [hfun]
      simpa [p, hi2] using hasDerivAt_const t (0 : ℝ)
  · simp only [p, ↓reduceIte, neg_zero, Real.exp_zero]
    have hlt : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at hlt
    linarith
  · intro t
    rw [aggMass_def]
    have htsum : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p t (k + 2)) =
        ((0 + 2 : ℕ) : ℝ) * p t (0 + 2) := by
      refine tsum_eq_single 0 fun k hk ↦ ?_
      simp [p, hk]
    rw [htsum]
    simp only [Nat.reduceAdd, Nat.cast_ofNat, p, ↓reduceIte]
    positivity
  · refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [p, hk0]
  · intro t
    refine ⟨1, one_pos, fun k ↦ if k = 0 then 2 * Real.exp (-(t - 1)) else 0, ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
    · intro s hs k
      cases k with
      | zero =>
        rw [(hp2_deriv s).deriv]
        simp only [Nat.reduceAdd, Nat.cast_ofNat, ↓reduceIte, Real.norm_eq_abs]
        have habs : |2 * -Real.exp (-s)| = 2 * Real.exp (-s) := by
          have hpos : 0 < Real.exp (-s) := Real.exp_pos _
          rw [show 2 * -Real.exp (-s) = -(2 * Real.exp (-s)) by ring, abs_neg,
            abs_of_pos (by positivity)]
        rw [habs]
        have hexp_le : Real.exp (-s) ≤ Real.exp (-(t - 1)) :=
          Real.exp_le_exp.mpr (by linarith [hs.1])
        linarith
      | succ n =>
        have hfun : (fun τ : ℝ ↦ p τ (n + 1 + 2)) = fun _ ↦ 0 := by ext τ; simp [p]
        rw [hfun]
        simp

end Papers.arxiv_2407_03905
