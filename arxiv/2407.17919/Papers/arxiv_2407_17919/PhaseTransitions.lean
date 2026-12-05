module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Bonetto, "Bounds and Phase
   Transitions for Phonons in Complex Network Structures", arXiv:2407.17919 (v1),
   https://arxiv.org/abs/2407.17919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_17919.CirculantNetworks
public import Papers.arxiv_2407_17919.QuantumPhonons
public import Papers.arxiv_2407_17919.ThermodynamicBounds
public import Papers.arxiv_2407_17919.WienerCapacity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phonon Occupation Statistics, Specific Heat Bounds, and Phase Transitions

This module formalizes Section 3 and the analytical circulant
network formulas of Section 4 of Riccardo Bonetto,
*Bounds and Phase Transitions for Phonons in Complex Network Structures* (`arXiv:2407.17919v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17919.modeAvgPhonons`, `avgTotalPhonons`, `avgEnergy`,
  `hasDerivAt_avgEnergy`, `differentiableAt_avgEnergy`, `specificHeat`, `specificHeat_eq_sum`,
  `specificHeat_eq_sum_einstein`: Bose–Einstein phonon occupation `⟨N_i⟩ = (e^{β ω_i} - 1)⁻¹`,
  total phonon number `⟨N⟩`, thermal average energy `⟨H⟩`, and specific heat `c(β) = -β² ∂⟨H⟩/∂β`.
- `Papers.arxiv_2407_17919.avgTotalPhonons_le_sum_inv_laplacianEigenvalues`,
  `avgTotalPhonons_bound`, `mul_avgTotalPhonons_le_kirchhoffIndex`,
  `avgTotalPhonons_completeGraph_div_le`, `mul_avgTotalPhonons_completeGraph_lt`,
  `avgTotalPhonons_pathGraph_div_le`, `tendsto_pathGraph_phonon_bound_atTop`: upper bounds on
  `⟨N⟩` via average Wiener capacity and Kirchhoff index, plus `K_n` and `P_n` specializations.
- `Papers.arxiv_2407_17919.specificHeat_le_spectral_sum`, `trace_laplacianPseudoInverse_pow`,
  `trace_laplacianPseudoInverse_pow_le`, `trace_laplacianPseudoInverse_pow_lt`,
  `summable_alternating_trace_pseudoInverse_pow`, `sum_inv_laplacianEigenvalues_add_eq_tsum`:
  spectral bound on `c(β)`, power-trace formulas for `L⁺`, and alternating series expansion.
- `Papers.arxiv_2407_17919.sum_inv_laplacianEigenvalues_add_gt_alternating_sum`,
  `specificHeat_completeGraph_two_eq_claimed_bound`,
  `specificHeat_completeGraph_three_gt_claimed_bound`, `specificHeat_le_jensen_bound`,
  `specificHeat_completeGraph_eq_jensen_bound`, `specificHeat_le_wiener_bound`,
  `specificHeat_lt_wiener_bound`, `specificHeat_lt_geometric_bound`,
  `exists_beta_specificHeat_lt_claimed_bound`: counterexamples on `K_2` and `K_3` to the
  alternating-series step and `\eqref{eq:specific_heat_bound}`, plus sharp repaired bounds.
- `Papers.arxiv_2407_17919.bddAbove_avgWienerCapacity_div_of_linear`,
  `bddAbove_specificHeat_of_linear_avgWienerCapacity`, `phase_transition_boundedness_criteria`,
  `phase_transition_boundedness_criteria_affine`, `phase_transition_completeGraph_seq`:
  phase-transition boundedness criteria for graph families with linear average Wiener capacity.
- `Papers.arxiv_2407_17919.nearestNeighborCirculantFin`, `nearestNeighborCirculantFinIso`,
  `connected_nearestNeighborCirculantFin`, `avgWienerCapacity_nearestNeighborCirculantFin`,
  `avgTotalPhonons_nearestNeighborCirculantFin`, `specificHeat_nearestNeighborCirculantFin`:
  closed-form trigonometric Wiener capacity, phonon number, and specific heat for `Ci(n, l)`.

## Source correspondence

- `sections/statistics.tex`:
  - Eqs. `\eqref{eq:av_ni}`, `\eqref{eq:av_N}`, `\eqref{eq:specific_heat}` (L4–19):
    `modeAvgPhonons`, `avgTotalPhonons`, `avgEnergy`, `hasDerivAt_avgEnergy`, `specificHeat`,
    `specificHeat_eq_sum`, `specificHeat_eq_sum_einstein`.
  - Proposition `\label{prop:bound_N}`, `\eqref{eq:bound_N}`–`\eqref{eq:cap_vs_Lplus}`, and
    `K_n` / `P_n` examples (L52–129): `avgTotalPhonons_le_sum_inv_laplacianEigenvalues`,
    `avgTotalPhonons_bound`, `mul_avgTotalPhonons_le_kirchhoffIndex`,
    `avgTotalPhonons_completeGraph_div_le`, `mul_avgTotalPhonons_completeGraph_lt`,
    `avgTotalPhonons_pathGraph_div_le`, `tendsto_pathGraph_phonon_bound_atTop`.
  - Proposition `\label{prop:specific_heat}`, `\eqref{eq:specific_heat_bound}`,
    `\eqref{eq:cond_beta}` (L141–191): `specificHeat_le_spectral_sum` through
    `exists_beta_specificHeat_lt_claimed_bound`.
  - Proposition `\label{prop:criteria}` (L195–209):
    `bddAbove_avgWienerCapacity_div_of_linear`,
    `bddAbove_specificHeat_of_linear_avgWienerCapacity`,
    `phase_transition_boundedness_criteria`, `phase_transition_boundedness_criteria_affine`,
    `phase_transition_completeGraph_seq`.
- `sections/numerics.tex` (`\label{sec:numerical}`, L5–11):
  `nearestNeighborCirculantFin`, `nearestNeighborCirculantFinIso`,
  `connected_nearestNeighborCirculantFin`, `avgWienerCapacity_nearestNeighborCirculantFin`,
  `avgTotalPhonons_nearestNeighborCirculantFin`, `specificHeat_nearestNeighborCirculantFin`.

## Formalization Notes

- In Proposition `\label{prop:specific_heat}` (`arXiv:2407.17919v1`, `sections/statistics.tex`,
  L179), `\mathrm{tr}((L^+)^{k+1}) \le (\mathrm{tr}(L^+))^{k+1}` is applied termwise inside
  `\sum_{k=0}^\infty (-1)^k \varepsilon^k \mathrm{tr}((L^+)^{k+1})`. Because odd `k` carry sign
  `(-1)^k = -1`, strict subadditivity of `t \mapsto t / (1 + \varepsilon t)` reverses line 179 for
  `n \ge 3` and `\varepsilon > 0` (`sum_inv_laplacianEigenvalues_add_gt_alternating_sum`). At
  `\beta = x_* / \sqrt{n}` (`x_* = einsteinMaxPoint > 3`),
  `\beta^2 > \overline{\mathrm{cap}}(K_n)/n`
  holds, yet `K_2` attains equality in `\eqref{eq:specific_heat_bound}`
  (`specificHeat_completeGraph_two_eq_claimed_bound`, refuting `<`) and `K_3` strictly exceeds the
  claimed right-hand side (`specificHeat_completeGraph_three_gt_claimed_bound`, refuting `\le`).
  Repaired bounds proved here: concave/Jensen `1 + u / (n - 1)` (`specificHeat_le_jensen_bound`,
  tight via `specificHeat_completeGraph_eq_jensen_bound`), linear Wiener-capacity
  (`specificHeat_le_wiener_bound`, `specificHeat_lt_wiener_bound`), geometric `1 - u`
  (`specificHeat_lt_geometric_bound`), and asymptotic large-`\beta` validity of literal
  `\eqref{eq:specific_heat_bound}` (`exists_beta_specificHeat_lt_claimed_bound`).
-/

public section

namespace Papers.arxiv_2407_17919

open scoped BigOperators Matrix

private lemma mem_erase_zero_fin_one_idx {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase (0 : Fin n) := by
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
  intro h; simpa using congr_arg Fin.val h

private lemma sum_inv_laplacianEigenvalues_eq_div {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) :
    ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i)⁻¹ =
      avgWienerCapacity G hG / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← kirchhoffIndex_eq_avgWienerCapacity, kirchhoffIndex_def, mul_div_cancel_left₀ _ hn]

/-! ### 1. Bose–Einstein Phonon Occupation, Average Energy, and Specific Heat -/

section BoseEinsteinThermodynamics

/-- Bose–Einstein thermal occupation number `(e^{β ω_i} - 1)⁻¹` of the `i`-th phonon normal mode
at inverse temperature `β`. -/
noncomputable def modeAvgPhonons {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (β : ℝ) (i : Fin n) : ℝ :=
  (Real.exp (β * modeFrequency G hG i) - 1)⁻¹

/-- Definitional unfolding of `modeAvgPhonons`. -/
theorem modeAvgPhonons_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (β : ℝ) (i : Fin n) :
    modeAvgPhonons G hG β i = (Real.exp (β * modeFrequency G hG i) - 1)⁻¹ :=
  Eq.trans rfl rfl

/-- Every nonzero normal mode has strictly positive average phonon occupation for `β > 0`. -/
theorem modeAvgPhonons_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) {i : Fin n} (hi : i ≠ 0) {β : ℝ} (hβ : 0 < β) :
    0 < modeAvgPhonons G hG β i := by
  rw [modeAvgPhonons_def]
  have hexp := Real.one_lt_exp_iff.mpr (mul_pos hβ (modeFrequency_pos G hG hi))
  exact inv_pos.mpr (by linarith)

/-- Total average number of phonons `⟨N⟩ = ∑_{i ≠ 0} ⟨N_i⟩` summed over all nonzero normal modes
of a connected graph at inverse temperature `β`. -/
noncomputable def avgTotalPhonons {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (β : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase (0 : Fin n), modeAvgPhonons G hG β i

/-- Definitional unfolding of `avgTotalPhonons`. -/
theorem avgTotalPhonons_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (β : ℝ) :
    avgTotalPhonons G hG β = ∑ i ∈ Finset.univ.erase (0 : Fin n), modeAvgPhonons G hG β i :=
  Eq.trans rfl rfl

/-- Explicit Bose–Einstein sum representation of `avgTotalPhonons`. -/
theorem avgTotalPhonons_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (β : ℝ) :
    avgTotalPhonons G hG β =
      ∑ i ∈ Finset.univ.erase (0 : Fin n), (Real.exp (β * modeFrequency G hG i) - 1)⁻¹ := by
  simp only [avgTotalPhonons_def, modeAvgPhonons_def]

/-- For `β > 0`, the total average phonon number of any connected graph is nonnegative. -/
theorem avgTotalPhonons_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    0 ≤ avgTotalPhonons G hG β := by
  rw [avgTotalPhonons_def]
  exact Finset.sum_nonneg fun i hi ↦
    (modeAvgPhonons_pos G hG (Finset.mem_erase.mp hi).1 hβ).le

/-- For `n ≥ 2` and `β > 0`, the total average phonon number of a connected graph is strictly
positive. -/
theorem avgTotalPhonons_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    0 < avgTotalPhonons G hG β := by
  rw [avgTotalPhonons_def]
  have hi₁ := mem_erase_zero_fin_one_idx hn
  exact Finset.sum_pos'
    (fun i hi ↦ (modeAvgPhonons_pos G hG (Finset.mem_erase.mp hi).1 hβ).le)
    ⟨⟨1, by omega⟩, hi₁, modeAvgPhonons_pos G hG (Finset.mem_erase.mp hi₁).1 hβ⟩

/-- On a single-vertex graph (`n = 1`), the total average phonon number vanishes. -/
theorem avgTotalPhonons_fin_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
    (hG : G.Connected) (β : ℝ) :
    avgTotalPhonons G hG β = 0 := by
  rw [avgTotalPhonons_def, show Finset.univ.erase (0 : Fin 1) = ∅ by ext i; simp [Fin.eq_zero i],
    Finset.sum_empty]

/-- Thermal average energy `⟨H⟩ = ∑_{i ≠ 0} ω_i / (e^{β ω_i} - 1) + ∑_{i ≠ 0} ω_i / 2` of the
center-of-mass phonon Hamiltonian at inverse temperature `β`. -/
noncomputable def avgEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (β : ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.erase (0 : Fin n),
      modeFrequency G hG i / (Real.exp (β * modeFrequency G hG i) - 1)) +
    ∑ i ∈ Finset.univ.erase (0 : Fin n), modeFrequency G hG i / 2

/-- Definitional unfolding of `avgEnergy`. -/
theorem avgEnergy_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (β : ℝ) :
    avgEnergy G hG β =
      (∑ i ∈ Finset.univ.erase (0 : Fin n),
          modeFrequency G hG i / (Real.exp (β * modeFrequency G hG i) - 1)) +
        ∑ i ∈ Finset.univ.erase (0 : Fin n), modeFrequency G hG i / 2 :=
  Eq.trans rfl rfl

/-- Expression of `avgEnergy` in terms of `modeAvgPhonons` and zero-point energies `ω_i / 2`. -/
theorem avgEnergy_eq_sum_modeAvgPhonons {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (β : ℝ) :
    avgEnergy G hG β =
      ∑ i ∈ Finset.univ.erase (0 : Fin n),
        modeFrequency G hG i * (modeAvgPhonons G hG β i + 1 / 2) := by
  rw [avgEnergy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modeAvgPhonons_def]; ring

private lemma hasDerivAt_singleModeEnergy {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ ↦ ω / (Real.exp (b * ω) - 1))
      (-(ω ^ 2 * Real.exp (β * ω) / (Real.exp (β * ω) - 1) ^ 2)) β := by
  have hexp_pos : 0 < Real.exp (β * ω) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (mul_pos hβ hω)]
  have hden := (((hasDerivAt_id β).mul_const ω).exp).sub_const 1
  convert (hden.inv hexp_pos.ne').const_mul ω using 1
  · ext b; exact div_eq_mul_inv ω _
  · simp only [id_eq]; ring

/-- Derivative of `avgEnergy` with respect to inverse temperature `β` on `(0, ∞)`. -/
theorem hasDerivAt_avgEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (avgEnergy G hG)
      (-∑ i ∈ Finset.univ.erase (0 : Fin n),
          modeFrequency G hG i ^ 2 * Real.exp (β * modeFrequency G hG i) /
            (Real.exp (β * modeFrequency G hG i) - 1) ^ 2) β := by
  have hsum :
      HasDerivAt
        (fun b : ℝ ↦ ∑ i ∈ Finset.univ.erase (0 : Fin n),
          modeFrequency G hG i / (Real.exp (b * modeFrequency G hG i) - 1))
        (∑ i ∈ Finset.univ.erase (0 : Fin n),
          -(modeFrequency G hG i ^ 2 * Real.exp (β * modeFrequency G hG i) /
              (Real.exp (β * modeFrequency G hG i) - 1) ^ 2)) β := by
    convert HasDerivAt.sum fun i hi ↦
      hasDerivAt_singleModeEnergy (modeFrequency_pos G hG (Finset.mem_erase.mp hi).1) hβ using 1
    ext b; simp
  convert hsum.add_const (∑ i ∈ Finset.univ.erase (0 : Fin n), modeFrequency G hG i / 2) using 1
  · ext b; exact avgEnergy_def G hG b
  · rw [Finset.sum_neg_distrib]

/-- Differentiability of `avgEnergy` at any strictly positive inverse temperature `β > 0`. -/
theorem differentiableAt_avgEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    DifferentiableAt ℝ (avgEnergy G hG) β :=
  (hasDerivAt_avgEnergy G hG hβ).differentiableAt

/-- Specific heat `c(β) = -β² (d⟨H⟩ / dβ)` of the network phonon gas at inverse temperature `β`. -/
noncomputable def specificHeat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (β : ℝ) : ℝ :=
  -β ^ 2 * deriv (avgEnergy G hG) β

/-- Definitional unfolding of `specificHeat`. -/
theorem specificHeat_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (β : ℝ) :
    specificHeat G hG β = -β ^ 2 * deriv (avgEnergy G hG) β :=
  Eq.trans rfl rfl

/-- Closed-form normal-mode sum for the specific heat at `β > 0`. -/
theorem specificHeat_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    specificHeat G hG β =
      ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (β * modeFrequency G hG i) ^ 2 * Real.exp (β * modeFrequency G hG i) /
          (Real.exp (β * modeFrequency G hG i) - 1) ^ 2 := by
  rw [specificHeat_def, (hasDerivAt_avgEnergy G hG hβ).deriv, mul_neg, neg_mul, neg_neg,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Representation of `specificHeat` at `β > 0` as the sum of `einsteinFunction (β * ω_i)` over
all nonzero normal modes. -/
theorem specificHeat_eq_sum_einstein {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    specificHeat G hG β =
      ∑ i ∈ Finset.univ.erase (0 : Fin n), einsteinFunction (β * modeFrequency G hG i) := by
  rw [specificHeat_eq_sum G hG hβ]; simp_rw [einsteinFunction_def]

/-- For `β > 0`, the specific heat of any connected graph is nonnegative. -/
theorem specificHeat_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    0 ≤ specificHeat G hG β := by
  rw [specificHeat_eq_sum_einstein G hG hβ]
  exact Finset.sum_nonneg fun i hi ↦
    (einsteinFunction_pos (mul_pos hβ (modeFrequency_pos G hG (Finset.mem_erase.mp hi).1))).le

/-- For `n ≥ 2` and `β > 0`, the specific heat of a connected graph is strictly positive. -/
theorem specificHeat_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    0 < specificHeat G hG β := by
  rw [specificHeat_eq_sum_einstein G hG hβ]
  have hi₁ := mem_erase_zero_fin_one_idx hn
  exact Finset.sum_pos'
    (fun i hi ↦
      (einsteinFunction_pos (mul_pos hβ (modeFrequency_pos G hG (Finset.mem_erase.mp hi).1))).le)
    ⟨⟨1, by omega⟩, hi₁,
      einsteinFunction_pos (mul_pos hβ (modeFrequency_pos G hG (Finset.mem_erase.mp hi₁).1))⟩

/-- On a single-vertex graph (`n = 1`), the specific heat vanishes for every `β > 0`. -/
theorem specificHeat_fin_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
    (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    specificHeat G hG β = 0 := by
  rw [specificHeat_eq_sum_einstein G hG hβ,
    show Finset.univ.erase (0 : Fin 1) = ∅ by ext i; simp [Fin.eq_zero i], Finset.sum_empty]

end BoseEinsteinThermodynamics

/-! ### 2. Total Phonon Bound and Complete/Path Graph Specializations -/

section TotalPhononBound

/-- Spectral upper bound `⟨N⟩ ≤ (α_N(2) / β²) ∑_{i ≠ 0} λ_i⁻¹` on the total average phonon
number of a connected graph at inverse temperature `β > 0`. -/
theorem avgTotalPhonons_le_sum_inv_laplacianEigenvalues {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    avgTotalPhonons G hG β ≤
      (alphaN 2 / β ^ 2) *
        ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i)⁻¹ := by
  rw [avgTotalPhonons_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  refine (bose_occupation_bound (k := 2) le_rfl (mul_pos hβ (modeFrequency_pos G hG hi0))).trans_eq
    ?_
  rw [mul_pow, modeFrequency_sq G hG hi0]; ring

/-- Upper bound `⟨N⟩ ≤ α_N(2) * (cap̄(G) / (β² n))` relating the total average phonon number to
the average Wiener capacity of a connected graph on `n` vertices. -/
theorem avgTotalPhonons_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    avgTotalPhonons G hG β ≤ alphaN 2 * (avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))) := by
  refine (avgTotalPhonons_le_sum_inv_laplacianEigenvalues G hG hβ).trans_eq ?_
  rw [sum_inv_laplacianEigenvalues_eq_div G hG]; ring

/-- Kirchhoff-index reformulation `β² ⟨N⟩ ≤ α_N(2) * (R(G) / n)` of the total phonon bound for
`β > 0`. -/
theorem mul_avgTotalPhonons_le_kirchhoffIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    β ^ 2 * avgTotalPhonons G hG β ≤ alphaN 2 * (kirchhoffIndex G hG / (n : ℝ)) := by
  have hb := avgTotalPhonons_bound G hG hβ
  rw [← kirchhoffIndex_eq_avgWienerCapacity] at hb
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  refine (mul_le_mul_of_nonneg_left hb hβ2.le).trans_eq ?_
  field_simp [hβ2.ne']

/-- On the complete graph `K_n`, the rescaled total phonon number satisfies
`β² ⟨N⟩ / α_N(2) ≤ 1 - n⁻¹` for all `β > 0`. -/
theorem avgTotalPhonons_completeGraph_div_le {n : ℕ} [NeZero n]
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) {β : ℝ} (hβ : 0 < β) :
    β ^ 2 * avgTotalPhonons (⊤ : SimpleGraph (Fin n)) hG β / alphaN 2 ≤ 1 - (n : ℝ)⁻¹ := by
  have hα : 0 < alphaN 2 := alphaN_pos (k := 2) le_rfl
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  rw [div_le_iff₀ hα, ← avgWienerCapacity_completeGraph_div hG]
  refine (mul_le_mul_of_nonneg_left (avgTotalPhonons_bound _ hG hβ) hβ2.le).trans_eq ?_
  field_simp [hβ2.ne']

/-- Uniform size-independent bound `β² ⟨N⟩ < α_N(2)` for the complete graph `K_n` at `β > 0`. -/
theorem mul_avgTotalPhonons_completeGraph_lt {n : ℕ} [NeZero n]
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) {β : ℝ} (hβ : 0 < β) :
    β ^ 2 * avgTotalPhonons (⊤ : SimpleGraph (Fin n)) hG β < alphaN 2 := by
  have hα : 0 < alphaN 2 := alphaN_pos (k := 2) le_rfl
  have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  exact (div_lt_one hα).mp ((avgTotalPhonons_completeGraph_div_le hG hβ).trans_lt (by linarith))

/-- On the path graph `P_n`, the rescaled total phonon number satisfies
`β² ⟨N⟩ / α_N(2) ≤ (n² - 1) / 6` for all `β > 0`. -/
theorem avgTotalPhonons_pathGraph_div_le {n : ℕ} [NeZero n]
    (hG : (SimpleGraph.pathGraph n).Connected) {β : ℝ} (hβ : 0 < β) :
    β ^ 2 * avgTotalPhonons (SimpleGraph.pathGraph n) hG β / alphaN 2 ≤
      ((n : ℝ) ^ 2 - 1) / 6 := by
  have hα : 0 < alphaN 2 := alphaN_pos (k := 2) le_rfl
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  rw [div_le_iff₀ hα, ← avgWienerCapacity_pathGraph_div hG]
  refine (mul_le_mul_of_nonneg_left (avgTotalPhonons_bound _ hG hβ) hβ2.le).trans_eq ?_
  field_simp [hβ2.ne']

/-- The path-graph upper-bound profile `(n² - 1) / 6` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_pathGraph_phonon_bound_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ 2 - 1) / 6)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun b ↦ ⟨Nat.ceil (max 1 (6 * b + 1)), fun n hn ↦ ?_⟩
  have hle : max 1 (6 * b + 1) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  nlinarith [le_max_left 1 (6 * b + 1), le_max_right 1 (6 * b + 1)]

end TotalPhononBound

/-! ### 3. Specific Heat Bounds, Alternating Series, Counterexamples, and Sharp Repairs -/

section SpecificHeatBounds

private lemma inv_add_eq_div_one_add_mul_inv {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    (lam + ε)⁻¹ = lam⁻¹ / (1 + ε * lam⁻¹) := by
  have hd1 : 0 < lam + ε := by positivity
  have hd2 : 0 < 1 + ε * lam⁻¹ := by positivity
  field_simp [hlam.ne', hd1.ne', hd2.ne']

/-- Spectral upper bound `c(β) ≤ (α_E / β²) ∑_{i ≠ 0} (λ_i + β⁻²)⁻¹` on the specific heat at
`β > 0`. -/
theorem specificHeat_le_spectral_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    specificHeat G hG β ≤
      (alphaE / β ^ 2) *
        ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i + β⁻¹ ^ 2)⁻¹ := by
  rw [specificHeat_eq_sum_einstein G hG hβ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  refine (einstein_function_bound (mul_pos hβ (modeFrequency_pos G hG hi0))).trans_eq ?_
  have hd : 0 < laplacianEigenvalues G hG i + β⁻¹ ^ 2 := by
    have := laplacianEigenvalues_pos hG hi0
    positivity
  have hden : (β * modeFrequency G hG i) ^ 2 + 1 =
      β ^ 2 * (laplacianEigenvalues G hG i + β⁻¹ ^ 2) := by
    rw [mul_pow, modeFrequency_sq G hG hi0]; field_simp [hβ.ne']
  rw [hden]
  field_simp [hβ.ne', hd.ne']

private lemma laplacianPseudoInverse_pow_succ {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) (k : ℕ) :
    (laplacianPseudoInverse G hG) ^ (k + 1) =
      laplacianDiagOrth G hG * (laplacianPseudoDiag G hG) ^ (k + 1) *
        (laplacianDiagOrth G hG)ᵀ := by
  induction k with
  | zero => simp [laplacianPseudoInverse_def]
  | succ m ih =>
    let S := laplacianDiagOrth G hG
    calc
      (laplacianPseudoInverse G hG) ^ (m + 2)
        = (S * (laplacianPseudoDiag G hG) ^ (m + 1) * Sᵀ) *
            (S * laplacianPseudoDiag G hG * Sᵀ) := by
          rw [pow_succ _ (m + 1), ih, laplacianPseudoInverse_def]
      _ = S * ((laplacianPseudoDiag G hG) ^ (m + 1) * (Sᵀ * S) * laplacianPseudoDiag G hG) *
            Sᵀ := by simp [Matrix.mul_assoc]
      _ = S * (laplacianPseudoDiag G hG) ^ (m + 2) * Sᵀ := by
          rw [laplacianDiagOrth_transpose_mul_self G hG, Matrix.mul_one, ← pow_succ]

/-- For every `k : ℕ`, the trace of `(L⁺)^{k+1}` equals the sum of `(λ_i⁻¹)^{k+1}` over all
nonzero Laplacian eigenvalues. -/
theorem trace_laplacianPseudoInverse_pow {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (k : ℕ) :
    ((laplacianPseudoInverse G hG) ^ (k + 1)).trace =
      ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i)⁻¹ ^ (k + 1) := by
  let S := laplacianDiagOrth G hG
  have htr : ((laplacianPseudoInverse G hG) ^ (k + 1)).trace =
      ((laplacianPseudoDiag G hG) ^ (k + 1)).trace := by
    rw [laplacianPseudoInverse_pow_succ G hG k, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, laplacianDiagOrth_transpose_mul_self G hG, Matrix.mul_one]
  rw [htr, laplacianPseudoDiag_def, Matrix.diagonal_pow, Matrix.trace]
  simp only [Matrix.diag_apply, Pi.pow_apply, Matrix.diagonal_apply_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [↓reduceIte, zero_pow (Nat.succ_ne_zero k), zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

/-- Upper bound `tr((L⁺)^{k+1}) ≤ (tr(L⁺))^{k+1}` for every `k : ℕ`. -/
theorem trace_laplacianPseudoInverse_pow_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) (k : ℕ) :
    ((laplacianPseudoInverse G hG) ^ (k + 1)).trace ≤
      ((laplacianPseudoInverse G hG).trace) ^ (k + 1) := by
  rw [trace_laplacianPseudoInverse_pow, trace_laplacianPseudoInverse]
  let s := Finset.univ.erase (0 : Fin n)
  let a : Fin n → ℝ := fun i ↦ (laplacianEigenvalues G hG i)⁻¹
  have ha : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦
    inv_nonneg.mpr (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1).le
  induction k with
  | zero => simp
  | succ m ih =>
    calc
      ∑ i ∈ s, a i ^ (m + 2)
        ≤ ∑ i ∈ s, a i ^ (m + 1) * ∑ j ∈ s, a j := Finset.sum_le_sum fun i hi ↦ by
          rw [pow_succ _ (m + 1)]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum ha hi) (pow_nonneg (ha i hi) _)
      _ = (∑ i ∈ s, a i ^ (m + 1)) * ∑ j ∈ s, a j := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ j ∈ s, a j) ^ (m + 2) := by
          rw [pow_succ _ (m + 1)]
          exact mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg ha)

/-- Strict power-trace inequality `tr((L⁺)^{k+1}) < (tr(L⁺))^{k+1}` for `n ≥ 3` and `k ≥ 1`. -/
theorem trace_laplacianPseudoInverse_pow_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) (hn : 3 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    ((laplacianPseudoInverse G hG) ^ (k + 1)).trace <
      ((laplacianPseudoInverse G hG).trace) ^ (k + 1) := by
  have hprev := trace_laplacianPseudoInverse_pow_le G hG (k - 1)
  rw [trace_laplacianPseudoInverse_pow, trace_laplacianPseudoInverse,
    Nat.sub_add_cancel hk] at hprev
  rw [trace_laplacianPseudoInverse_pow, trace_laplacianPseudoInverse]
  let s := Finset.univ.erase (0 : Fin n)
  let a : Fin n → ℝ := fun i ↦ (laplacianEigenvalues G hG i)⁻¹
  have ha_pos : ∀ i ∈ s, 0 < a i := fun i hi ↦
    inv_pos.mpr (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1)
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hi₁ : i₁ ∈ s := mem_erase_zero_fin_one_idx (by omega)
  have hi₂ : i₂ ∈ s := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h; simpa [i₂] using congr_arg Fin.val h
  have hlt_sum : ∀ i ∈ s, a i < ∑ j ∈ s, a j := by
    intro i hi
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
      by_cases h1 : i = i₁
      · refine ⟨i₂, hi₂, fun h ↦ ?_⟩; simpa [i₁, i₂, h1] using congr_arg Fin.val h
      · exact ⟨i₁, hi₁, Ne.symm h1⟩
    have hrem : 0 < ∑ r ∈ s.erase i, a r :=
      lt_of_lt_of_le (ha_pos j hj) (Finset.single_le_sum
        (fun r hr ↦ (ha_pos r (Finset.mem_of_mem_erase hr)).le) (Finset.mem_erase.mpr ⟨hji, hj⟩))
    linarith [Finset.add_sum_erase s a hi]
  have hsum_pos : 0 < ∑ j ∈ s, a j := lt_trans (ha_pos i₁ hi₁) (hlt_sum i₁ hi₁)
  calc
    ∑ i ∈ s, a i ^ (k + 1)
      < ∑ i ∈ s, a i ^ k * ∑ j ∈ s, a j := Finset.sum_lt_sum_of_nonempty ⟨i₁, hi₁⟩ fun i hi ↦ by
        rw [pow_succ _ k]; exact mul_lt_mul_of_pos_left (hlt_sum i hi) (pow_pos (ha_pos i hi) k)
    _ = (∑ i ∈ s, a i ^ k) * ∑ j ∈ s, a j := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j ∈ s, a j) ^ (k + 1) := by
        rw [pow_succ _ k]; exact mul_le_mul_of_nonneg_right hprev hsum_pos.le

private lemma hasSum_alternating_trace_pseudoInverse_pow {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β)
    (hβ2 : avgWienerCapacity G hG / (n : ℝ) < β ^ 2) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * (β⁻¹ ^ 2) ^ k * ((laplacianPseudoInverse G hG) ^ (k + 1)).trace)
      (∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i + β⁻¹ ^ 2)⁻¹) := by
  let s := Finset.univ.erase (0 : Fin n)
  have htr_eq : (laplacianPseudoInverse G hG).trace = avgWienerCapacity G hG / (n : ℝ) := by
    rw [trace_laplacianPseudoInverse, sum_inv_laplacianEigenvalues_eq_div]
  have hmode : ∀ i ∈ s,
      HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (β⁻¹ ^ 2) ^ k * (laplacianEigenvalues G hG i)⁻¹ ^ (k + 1))
        ((laplacianEigenvalues G hG i + β⁻¹ ^ 2)⁻¹) := by
    intro i hi
    have hlam : 0 < laplacianEigenvalues G hG i :=
      laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1
    have hinv_lt : (laplacianEigenvalues G hG i)⁻¹ < β ^ 2 := by
      refine (le_trans ?_ htr_eq.le).trans_lt hβ2
      rw [trace_laplacianPseudoInverse]
      exact Finset.single_le_sum
        (fun j hj ↦ inv_nonneg.mpr (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hj).1).le) hi
    let r : ℝ := -(β⁻¹ ^ 2 * (laplacianEigenvalues G hG i)⁻¹)
    have hr_abs : |r| < 1 := by
      have hp : 0 < β⁻¹ ^ 2 * (laplacianEigenvalues G hG i)⁻¹ := by positivity
      rw [abs_of_neg (neg_neg_of_pos hp), neg_neg]
      exact (mul_lt_mul_of_pos_left hinv_lt (by positivity)).trans_eq (by field_simp [hβ.ne'])
    convert (hasSum_geometric_of_abs_lt_one hr_abs).mul_left (laplacianEigenvalues G hG i)⁻¹
      using 1
    · ext k; dsimp only [r]; ring
    · dsimp only [r]
      rw [sub_neg_eq_add, ← div_eq_mul_inv]
      exact inv_add_eq_div_one_add_mul_inv hlam (by positivity)
  convert hasSum_sum hmode using 1
  ext k; rw [trace_laplacianPseudoInverse_pow, Finset.mul_sum]

/-- Summability of the alternating power-trace series
`∑_{k=0}^∞ (-1)^k (β⁻²)^k tr((L⁺)^{k+1})` under `cap̄(G) / n < β²`. -/
theorem summable_alternating_trace_pseudoInverse_pow {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β)
    (hβ2 : avgWienerCapacity G hG / (n : ℝ) < β ^ 2) :
    Summable
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k * (β⁻¹ ^ 2) ^ k * ((laplacianPseudoInverse G hG) ^ (k + 1)).trace) :=
  (hasSum_alternating_trace_pseudoInverse_pow G hG hβ hβ2).summable

/-- Alternating power-trace series identity
`∑_{i ≠ 0} (λ_i + β⁻²)⁻¹ = ∑_{k=0}^∞ (-1)^k (β⁻²)^k tr((L⁺)^{k+1})` for `β > 0` satisfying
`cap̄(G) / n < β²`. -/
theorem sum_inv_laplacianEigenvalues_add_eq_tsum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β)
    (hβ2 : avgWienerCapacity G hG / (n : ℝ) < β ^ 2) :
    ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i + β⁻¹ ^ 2)⁻¹ =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (β⁻¹ ^ 2) ^ k * ((laplacianPseudoInverse G hG) ^ (k + 1)).trace :=
  (hasSum_alternating_trace_pseudoInverse_pow G hG hβ hβ2).tsum_eq.symm

private lemma rational_subadditive_diff {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    (a / (1 + ε * a) + b / (1 + ε * b)) - (a + b) / (1 + ε * (a + b)) =
      ε * a * b * (2 + ε * (a + b)) / ((1 + ε * a) * (1 + ε * b) * (1 + ε * (a + b))) := by
  have hd1 : 0 < 1 + ε * a := by positivity
  have hd2 : 0 < 1 + ε * b := by positivity
  have hd3 : 0 < 1 + ε * (a + b) := by positivity
  field_simp [hd1.ne', hd2.ne', hd3.ne']; ring

private lemma sum_rational_subadditive_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} {ε : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hε : 0 < ε) :
    (∑ i ∈ s, a i) / (1 + ε * ∑ i ∈ s, a i) ≤ ∑ i ∈ s, a i / (1 + ε * a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum_t : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg hat
    have hdiff := rational_subadditive_diff hax hsum_t hε
    have hnn : 0 ≤ ε * a x * (∑ i ∈ t, a i) * (2 + ε * (a x + ∑ i ∈ t, a i)) /
        ((1 + ε * a x) * (1 + ε * ∑ i ∈ t, a i) * (1 + ε * (a x + ∑ i ∈ t, a i))) := by
      positivity
    rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
    linarith [ih hat]

/-- For every connected graph on `n ≥ 3` vertices and every `ε > 0`, the sum of shifted inverse
Laplacian eigenvalues strictly exceeds `tr(L⁺) / (1 + ε tr(L⁺))` (reversing the alternating
power-series comparison). -/
theorem sum_inv_laplacianEigenvalues_add_gt_alternating_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (laplacianPseudoInverse G hG).trace / (1 + ε * (laplacianPseudoInverse G hG).trace) <
      ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i + ε)⁻¹ := by
  rw [trace_laplacianPseudoInverse]
  let s := Finset.univ.erase (0 : Fin n)
  let a : Fin n → ℝ := fun i ↦ (laplacianEigenvalues G hG i)⁻¹
  have hterm : ∑ i ∈ s, (laplacianEigenvalues G hG i + ε)⁻¹ = ∑ i ∈ s, a i / (1 + ε * a i) :=
    Finset.sum_congr rfl fun i hi ↦
      inv_add_eq_div_one_add_mul_inv (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1) hε
  rw [hterm]
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hi₁ : i₁ ∈ s := mem_erase_zero_fin_one_idx (by omega)
  have hi₂_er : i₂ ∈ s.erase i₁ := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · intro h; simpa [i₁, i₂] using congr_arg Fin.val h
    · intro h; simpa [i₂] using congr_arg Fin.val h
  have ha_pos : ∀ i ∈ s, 0 < a i := fun i hi ↦
    inv_pos.mpr (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1)
  have hrem_pos : 0 < ∑ i ∈ s.erase i₁, a i :=
    lt_of_lt_of_le (ha_pos i₂ (Finset.mem_of_mem_erase hi₂_er))
      (Finset.single_le_sum (fun i hi ↦ (ha_pos i (Finset.mem_of_mem_erase hi)).le) hi₂_er)
  have ha₁ : 0 < a i₁ := ha_pos i₁ hi₁
  have hdiff := rational_subadditive_diff ha₁.le hrem_pos.le hε
  have hpos : 0 < ε * a i₁ * (∑ i ∈ s.erase i₁, a i) *
      (2 + ε * (a i₁ + ∑ i ∈ s.erase i₁, a i)) /
      ((1 + ε * a i₁) * (1 + ε * ∑ i ∈ s.erase i₁, a i) *
        (1 + ε * (a i₁ + ∑ i ∈ s.erase i₁, a i))) := by positivity
  have htail := sum_rational_subadditive_le (s.erase i₁)
    (fun i hi ↦ (ha_pos i (Finset.mem_of_mem_erase hi)).le) hε
  rw [← Finset.add_sum_erase s a hi₁, ← Finset.add_sum_erase s (fun i ↦ a i / (1 + ε * a i)) hi₁]
  linarith

private lemma specificHeat_completeGraph_at_maxPoint {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) :
    specificHeat (⊤ : SimpleGraph (Fin n)) hG (einsteinMaxPoint / Real.sqrt n) =
      ((n : ℝ) - 1) * alphaE / (einsteinMaxPoint ^ 2 + 1) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [specificHeat_eq_sum_einstein _ hG (div_pos einsteinMaxPoint_pos hsqrt_pos)]
  have hconst : ∀ i ∈ Finset.univ.erase (0 : Fin n),
      einsteinFunction ((einsteinMaxPoint / Real.sqrt n) *
          modeFrequency (⊤ : SimpleGraph (Fin n)) hG i) =
        alphaE / (einsteinMaxPoint ^ 2 + 1) := fun i hi ↦ by
    rw [modeFrequency_def, laplacianEigenvalues_completeGraph_of_ne_zero hG
      (Finset.mem_erase.mp hi).1, div_mul_cancel₀ _ hsqrt_pos.ne', einstein_function_eq_at_maxPoint]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

/-- Counterexample to strict inequality in the low-temperature specific-heat bound on `K_2`: at
`β = x_* / √2`, both `β > 0` and `cap̄(K_2) / 2 < β²` hold, while `specificHeat` attains exact
equality with `α_E * (u / (1 + u))` for `u = cap̄(K_2) / (2 β²)`. -/
theorem specificHeat_completeGraph_two_eq_claimed_bound :
    let G : SimpleGraph (Fin 2) := ⊤
    let hG : G.Connected := connected_completeGraph 2
    let β : ℝ := einsteinMaxPoint / Real.sqrt 2
    0 < β ∧
      avgWienerCapacity G hG / 2 < β ^ 2 ∧
      specificHeat G hG β =
        alphaE *
          ((avgWienerCapacity G hG / (β ^ 2 * 2)) /
            (1 + avgWienerCapacity G hG / (β ^ 2 * 2))) := by
  dsimp only
  have hxs3 : 3 < einsteinMaxPoint := three_lt_einsteinMaxPoint
  have hxs_pos : 0 < einsteinMaxPoint := einsteinMaxPoint_pos
  have hβ_sq : (einsteinMaxPoint / Real.sqrt 2) ^ 2 = einsteinMaxPoint ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hcap : avgWienerCapacity (⊤ : SimpleGraph (Fin 2)) (connected_completeGraph 2) = 1 := by
    rw [avgWienerCapacity_completeGraph]; norm_num
  refine ⟨div_pos hxs_pos (Real.sqrt_pos.mpr (by norm_num)), by rw [hcap, hβ_sq]; nlinarith, ?_⟩
  have hc := specificHeat_completeGraph_at_maxPoint (n := 2) le_rfl (connected_completeGraph 2)
  simp only [Nat.cast_ofNat] at hc
  rw [hc, hcap, hβ_sq]
  have hd1 : 0 < einsteinMaxPoint ^ 2 + 1 := by positivity
  have hd2 : 0 < 1 + 1 / (einsteinMaxPoint ^ 2 / 2 * 2) := by positivity
  field_simp [hxs_pos.ne', hd1.ne', hd2.ne']; ring

/-- Counterexample refuting both strict and non-strict forms of the unadjusted specific-heat
formula on `K_3`: at `β = x_* / √3`, both `β > 0` and `cap̄(K_3) / 3 < β²` hold, while
`α_E * (u / (1 + u)) < specificHeat K_3 β` for `u = cap̄(K_3) / (3 β²)`. -/
theorem specificHeat_completeGraph_three_gt_claimed_bound :
    let G : SimpleGraph (Fin 3) := ⊤
    let hG : G.Connected := connected_completeGraph 3
    let β : ℝ := einsteinMaxPoint / Real.sqrt 3
    0 < β ∧
      avgWienerCapacity G hG / 3 < β ^ 2 ∧
      alphaE *
          ((avgWienerCapacity G hG / (β ^ 2 * 3)) /
            (1 + avgWienerCapacity G hG / (β ^ 2 * 3))) <
        specificHeat G hG β := by
  dsimp only
  have hxs3 : 3 < einsteinMaxPoint := three_lt_einsteinMaxPoint
  have hxs_pos : 0 < einsteinMaxPoint := einsteinMaxPoint_pos
  have hβ_sq : (einsteinMaxPoint / Real.sqrt 3) ^ 2 = einsteinMaxPoint ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hcap : avgWienerCapacity (⊤ : SimpleGraph (Fin 3)) (connected_completeGraph 3) = 2 := by
    rw [avgWienerCapacity_completeGraph]; norm_num
  refine ⟨div_pos hxs_pos (Real.sqrt_pos.mpr (by norm_num)), by rw [hcap, hβ_sq]; nlinarith, ?_⟩
  have hc := specificHeat_completeGraph_at_maxPoint (n := 3) (by omega) (connected_completeGraph 3)
  simp only [Nat.cast_ofNat] at hc
  rw [hc, hcap, hβ_sq]
  have hd1 : 0 < einsteinMaxPoint ^ 2 + 1 := by positivity
  have hd2 : 0 < einsteinMaxPoint ^ 2 + 2 := by positivity
  have hlhs : alphaE * ((2 / (einsteinMaxPoint ^ 2 / 3 * 3)) /
      (1 + 2 / (einsteinMaxPoint ^ 2 / 3 * 3))) = 2 * alphaE / (einsteinMaxPoint ^ 2 + 2) := by
    have hd3 : 0 < 1 + 2 / (einsteinMaxPoint ^ 2 / 3 * 3) := by positivity
    field_simp [hxs_pos.ne', hd2.ne', hd3.ne']
  rw [hlhs, show ((3 : ℝ) - 1) * alphaE = 2 * alphaE by ring]
  exact div_lt_div_of_pos_left (mul_pos (by norm_num) alphaE_pos) hd1 (by linarith)

/-- Sharp concave/Jensen upper bound on the specific heat of any connected graph on `n ≥ 2`
vertices at any `β > 0`:
`c(β) ≤ α_E * (u / (1 + u / (n - 1)))` where `u = cap̄(G) / (β² n)`. -/
theorem specificHeat_le_jensen_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    specificHeat G hG β ≤
      alphaE *
        ((avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))) /
          (1 + avgWienerCapacity G hG / (β ^ 2 * (n : ℝ) * ((n : ℝ) - 1)))) := by
  let s := Finset.univ.erase (0 : Fin n)
  let a : Fin n → ℝ := fun i ↦ (laplacianEigenvalues G hG i)⁻¹
  let ε : ℝ := β⁻¹ ^ 2
  have hε : 0 < ε := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn]
  have hcard : (s.card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let S : ℝ := ∑ i ∈ s, a i
  let abar : ℝ := S / ((n : ℝ) - 1)
  have ha_pos : ∀ i ∈ s, 0 < a i := fun i hi ↦
    inv_pos.mpr (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1)
  have hS_eq : S = avgWienerCapacity G hG / (n : ℝ) := sum_inv_laplacianEigenvalues_eq_div G hG
  have habar_pos : 0 < abar :=
    div_pos (hS_eq ▸ div_pos (avgWienerCapacity_pos hG hn) hn_pos) hm_pos
  have htangent : ∀ i ∈ s,
      a i / (1 + ε * a i) ≤ abar / (1 + ε * abar) + (a i - abar) / (1 + ε * abar) ^ 2 := by
    intro i hi
    have h1 : 0 < 1 + ε * a i := by have := ha_pos i hi; positivity
    have h2 : 0 < 1 + ε * abar := by positivity
    have hdiff : (abar / (1 + ε * abar) + (a i - abar) / (1 + ε * abar) ^ 2) -
        a i / (1 + ε * a i) = ε * (a i - abar) ^ 2 / ((1 + ε * abar) ^ 2 * (1 + ε * a i)) := by
      field_simp [h1.ne', h2.ne']; ring
    have hnn : 0 ≤ ε * (a i - abar) ^ 2 / ((1 + ε * abar) ^ 2 * (1 + ε * a i)) := by positivity
    linarith
  have hjensen_sum : ∑ i ∈ s, a i / (1 + ε * a i) ≤ S / (1 + ε * abar) := by
    refine (Finset.sum_le_sum htangent).trans_eq ?_
    have hm_abar : ((n : ℝ) - 1) * abar = S := mul_div_cancel₀ S hm_pos.ne'
    have hsum_S : ∑ i ∈ s, a i = S := rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.sum_div,
      Finset.sum_sub_distrib, hsum_S, Finset.sum_const, nsmul_eq_mul, hcard, hm_abar, sub_self,
      zero_div, add_zero, mul_div_assoc', hm_abar]
  refine (specificHeat_le_spectral_sum G hG hβ).trans ?_
  have hsum_eq : ∑ i ∈ s, (laplacianEigenvalues G hG i + ε)⁻¹ = ∑ i ∈ s, a i / (1 + ε * a i) :=
    Finset.sum_congr rfl fun i hi ↦
      inv_add_eq_div_one_add_mul_inv (laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1) hε
  change (alphaE / β ^ 2) * ∑ i ∈ s, (laplacianEigenvalues G hG i + ε)⁻¹ ≤ _
  rw [hsum_eq]
  refine (mul_le_mul_of_nonneg_left hjensen_sum (div_nonneg alphaE_pos.le (sq_nonneg β))).trans_eq
    ?_
  dsimp only [abar, ε]; rw [hS_eq]
  have hcap_pos := avgWienerCapacity_pos hG hn
  have hd1 : 0 < 1 + β⁻¹ ^ 2 * (avgWienerCapacity G hG / (n : ℝ) / ((n : ℝ) - 1)) := by positivity
  have hd2 : 0 < 1 + avgWienerCapacity G hG / (β ^ 2 * (n : ℝ) * ((n : ℝ) - 1)) := by positivity
  field_simp [hβ.ne', hn_pos.ne', hm_pos.ne', hd1.ne', hd2.ne']

/-- Tightness of `specificHeat_le_jensen_bound`: for every `n ≥ 2`, the complete graph `K_n`
attains exact equality in the Jensen rational bound at `β = x_* / √n`. -/
theorem specificHeat_completeGraph_eq_jensen_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hG : (⊤ : SimpleGraph (Fin n)).Connected) :
    let β : ℝ := einsteinMaxPoint / Real.sqrt n
    specificHeat (⊤ : SimpleGraph (Fin n)) hG β =
      alphaE *
        ((avgWienerCapacity (⊤ : SimpleGraph (Fin n)) hG / (β ^ 2 * (n : ℝ))) /
          (1 + avgWienerCapacity (⊤ : SimpleGraph (Fin n)) hG /
            (β ^ 2 * (n : ℝ) * ((n : ℝ) - 1)))) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn]
  have hxs_pos : 0 < einsteinMaxPoint := einsteinMaxPoint_pos
  have hβ_sq : (einsteinMaxPoint / Real.sqrt n) ^ 2 * (n : ℝ) = einsteinMaxPoint ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos.le, div_mul_cancel₀ _ hn_pos.ne']
  rw [specificHeat_completeGraph_at_maxPoint hn hG, avgWienerCapacity_completeGraph hG, hβ_sq]
  have hd1 : 0 < einsteinMaxPoint ^ 2 + 1 := by positivity
  have hd2 : 0 < 1 + ((n : ℝ) - 1) / (einsteinMaxPoint ^ 2 * ((n : ℝ) - 1)) := by positivity
  field_simp [hxs_pos.ne', hm_pos.ne', hd1.ne', hd2.ne']

/-- Global linear Wiener-capacity upper bound `c(β) ≤ α_E * (cap̄(G) / (β² n))` valid for all
connected graphs and all `β > 0`. -/
theorem specificHeat_le_wiener_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) :
    specificHeat G hG β ≤ alphaE * (avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))) := by
  have hsum_le :
      ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i + β⁻¹ ^ 2)⁻¹ ≤
        avgWienerCapacity G hG / (n : ℝ) := by
    rw [← sum_inv_laplacianEigenvalues_eq_div G hG]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlam := laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1
    exact inv_anti₀ hlam (by linarith [sq_nonneg β⁻¹])
  refine (specificHeat_le_spectral_sum G hG hβ).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum_le (div_nonneg alphaE_pos.le (sq_nonneg β))).trans_eq ?_
  ring

/-- Strict linear Wiener-capacity upper bound `c(β) < α_E * (cap̄(G) / (β² n))` for every
connected graph on `n ≥ 2` vertices and every `β > 0`. -/
theorem specificHeat_lt_wiener_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    specificHeat G hG β < alphaE * (avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))) := by
  have hsum_lt :
      ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i + β⁻¹ ^ 2)⁻¹ <
        avgWienerCapacity G hG / (n : ℝ) := by
    rw [← sum_inv_laplacianEigenvalues_eq_div G hG]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨1, by omega⟩, mem_erase_zero_fin_one_idx hn⟩
      fun i hi ↦ ?_
    have hlam := laplacianEigenvalues_pos hG (Finset.mem_erase.mp hi).1
    have hβinv : 0 < β⁻¹ ^ 2 := by positivity
    exact inv_strictAnti₀ hlam (by linarith)
  refine (specificHeat_le_spectral_sum G hG hβ).trans_lt ?_
  refine (mul_lt_mul_of_pos_left hsum_lt (div_pos alphaE_pos (sq_pos_of_pos hβ))).trans_eq ?_
  ring

/-- Unsigned power-series geometric upper bound
`c(β) < α_E * (u / (1 - u))` with `u = cap̄(G) / (β² n)` whenever `n ≥ 2`, `β > 0`, and
`cap̄(G) / n < β²`. -/
theorem specificHeat_lt_geometric_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β)
    (hβ2 : avgWienerCapacity G hG / (n : ℝ) < β ^ 2) :
    specificHeat G hG β <
      alphaE *
        ((avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))) /
          (1 - avgWienerCapacity G hG / (β ^ 2 * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))
  have hu_pos : 0 < u := div_pos (avgWienerCapacity_pos hG hn) (mul_pos (sq_pos_of_pos hβ) hn_pos)
  have hu_lt_one : u < 1 := by
    rw [show u = (avgWienerCapacity G hG / (n : ℝ)) / β ^ 2 by dsimp only [u]; ring,
      div_lt_one (sq_pos_of_pos hβ)]
    exact hβ2
  have hu_lt_div : u < u / (1 - u) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  exact (specificHeat_lt_wiener_bound G hG hn hβ).trans
    (mul_lt_mul_of_pos_left hu_lt_div alphaE_pos)

private lemma einsteinFunction_le_half_alphaE_div_sq {x : ℝ}
    (hx : max 2 (960 / alphaE) ≤ x) :
    einsteinFunction x ≤ (alphaE / 2) / x ^ 2 := by
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_alpha : 960 / alphaE ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hexp_ge3 : 3 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp_sq_le : (Real.exp x) ^ 2 / 4 ≤ (Real.exp x - 1) ^ 2 := by nlinarith [Real.exp_pos x]
  have hexp_pow5 : x ^ 5 / 120 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith [sq_nonneg x, pow_nonneg hx_pos.le 3, pow_nonneg hx_pos.le 4]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have he1 : einsteinFunction x ≤ 4 * x ^ 2 / Real.exp x := by
    rw [einsteinFunction_def]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_sq_le).trans_eq ?_
    field_simp [hexp_pos.ne']
  have he2 : 4 * x ^ 2 / Real.exp x ≤ 480 / x ^ 3 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_pow5).trans_eq ?_
    field_simp [hx_pos.ne']; ring
  have h480 : 480 / x ≤ alphaE / 2 := by
    rw [div_le_iff₀ hx_pos]
    linarith [(div_le_iff₀ alphaE_pos).mp hx_alpha]
  exact (he1.trans he2).trans
    ((show 480 / x ^ 3 = (480 / x) / x ^ 2 by ring) ▸ div_le_div_of_nonneg_right h480 (sq_nonneg x))

/-- Asymptotic large-`β` validity of the literal specific-heat inequality: for every connected
graph on `n ≥ 2` vertices, there exists a threshold `β₀ > 0` such that for all `β ≥ β₀`, both
`cap̄(G) / n < β²` and `c(β) < α_E * (u / (1 + u))` hold for `u = cap̄(G) / (β² n)`. -/
theorem exists_beta_specificHeat_lt_claimed_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) (hn : 2 ≤ n) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      avgWienerCapacity G hG / (n : ℝ) < β ^ 2 ∧
      specificHeat G hG β <
        alphaE *
          ((avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))) /
            (1 + avgWienerCapacity G hG / (β ^ 2 * (n : ℝ)))) := by
  let s := Finset.univ.erase (0 : Fin n)
  let W : ℝ := ∑ j ∈ s, (modeFrequency G hG j)⁻¹
  let M : ℝ := max 2 (960 / alphaE)
  let R : ℝ := Real.sqrt (avgWienerCapacity G hG / (n : ℝ)) + 1
  let β₀ : ℝ := max R (M * W)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le hR_pos (le_max_left _ _)
  refine ⟨β₀, hβ₀_pos, fun β hβ_ge ↦ ?_⟩
  have hβ : 0 < β := lt_of_lt_of_le hβ₀_pos hβ_ge
  have hR_le : R ≤ β := (le_max_left _ _).trans hβ_ge
  have hMW_le : M * W ≤ β := (le_max_right _ _).trans hβ_ge
  have hβ2_gt : avgWienerCapacity G hG / (n : ℝ) < β ^ 2 := by
    have hsq := Real.sq_sqrt (div_nonneg (avgWienerCapacity_nonneg G hG) hn_pos.le)
    have hnn := Real.sqrt_nonneg (avgWienerCapacity G hG / (n : ℝ))
    have hlt_R : avgWienerCapacity G hG / (n : ℝ) < R ^ 2 := by dsimp only [R]; nlinarith
    exact hlt_R.trans_le (pow_le_pow_left₀ hR_pos.le hR_le 2)
  refine ⟨hβ2_gt, ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have hmode_bound : ∀ i ∈ s,
      einsteinFunction (β * modeFrequency G hG i) ≤
        (alphaE / (2 * β ^ 2)) * (laplacianEigenvalues G hG i)⁻¹ := by
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hω : 0 < modeFrequency G hG i := modeFrequency_pos G hG hi0
    have hinv_le : (modeFrequency G hG i)⁻¹ ≤ W := Finset.single_le_sum
      (fun j hj ↦ inv_nonneg.mpr (modeFrequency_pos G hG (Finset.mem_erase.mp hj).1).le) hi
    have h1_le : 1 ≤ W * modeFrequency G hG i := by
      simpa [inv_mul_cancel₀ hω.ne'] using mul_le_mul_of_nonneg_right hinv_le hω.le
    have hM_le_x : M ≤ β * modeFrequency G hG i := by
      calc
        M ≤ M * (W * modeFrequency G hG i) := le_mul_of_one_le_right hM_pos.le h1_le
        _ = (M * W) * modeFrequency G hG i := (mul_assoc _ _ _).symm
        _ ≤ β * modeFrequency G hG i := mul_le_mul_of_nonneg_right hMW_le hω.le
    refine (einsteinFunction_le_half_alphaE_div_sq hM_le_x).trans_eq ?_
    rw [mul_pow, modeFrequency_sq G hG hi0]; ring
  let u : ℝ := avgWienerCapacity G hG / (β ^ 2 * (n : ℝ))
  have hu_pos : 0 < u := div_pos (avgWienerCapacity_pos hG hn) (mul_pos (sq_pos_of_pos hβ) hn_pos)
  have hu_lt_one : u < 1 := by
    rw [show u = (avgWienerCapacity G hG / (n : ℝ)) / β ^ 2 by dsimp only [u]; ring,
      div_lt_one (sq_pos_of_pos hβ)]
    exact hβ2_gt
  have hsh_le : specificHeat G hG β ≤ (alphaE / 2) * u := by
    rw [specificHeat_eq_sum_einstein G hG hβ]
    refine (Finset.sum_le_sum hmode_bound).trans_eq ?_
    rw [← Finset.mul_sum, sum_inv_laplacianEigenvalues_eq_div G hG]; dsimp only [u]; ring
  have hlt : u / 2 < u / (1 + u) := div_lt_div_of_pos_left hu_pos (by linarith) (by linarith)
  exact hsh_le.trans_lt
    ((show (alphaE / 2) * u = alphaE * (u / 2) by ring) ▸ mul_lt_mul_of_pos_left hlt alphaE_pos)

end SpecificHeatBounds

/-! ### 4. Phase-Transition Boundedness Criteria -/

section PhaseTransitionCriteria

/-- If the average Wiener capacity along a sequence of connected graphs grows at most linearly in
the vertex count, then the normalized ratios `cap̄(G_j) / n_j` are bounded above. -/
theorem bddAbove_avgWienerCapacity_div_of_linear {n : ℕ → ℕ} [∀ j, NeZero (n j)]
    (G : ∀ j, SimpleGraph (Fin (n j))) [∀ j, DecidableRel (G j).Adj]
    (hG : ∀ j, (G j).Connected)
    (hlin : ∃ C : ℝ, ∀ j : ℕ, avgWienerCapacity (G j) (hG j) ≤ C * (n j : ℝ)) :
    BddAbove (Set.range fun j : ℕ ↦ avgWienerCapacity (G j) (hG j) / (n j : ℝ)) := by
  obtain ⟨C, hC⟩ := hlin
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos (n j)))).mpr (hC j)

/-- For every fixed `β > 0`, linear upper growth of the average Wiener capacity implies uniform
boundedness of the specific heat across the entire graph sequence. -/
theorem bddAbove_specificHeat_of_linear_avgWienerCapacity {n : ℕ → ℕ} [∀ j, NeZero (n j)]
    (G : ∀ j, SimpleGraph (Fin (n j))) [∀ j, DecidableRel (G j).Adj]
    (hG : ∀ j, (G j).Connected)
    (hlin : ∃ C : ℝ, ∀ j : ℕ, avgWienerCapacity (G j) (hG j) ≤ C * (n j : ℝ))
    {β : ℝ} (hβ : 0 < β) :
    BddAbove (Set.range fun j : ℕ ↦ specificHeat (G j) (hG j) β) := by
  have hbdd := bddAbove_avgWienerCapacity_div_of_linear G hG hlin
  let S : ℝ := sSup (Set.range fun j : ℕ ↦ avgWienerCapacity (G j) (hG j) / (n j : ℝ))
  refine ⟨(alphaE / β ^ 2) * S, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine (specificHeat_le_wiener_bound (G j) (hG j) hβ).trans ?_
  rw [show alphaE * (avgWienerCapacity (G j) (hG j) / (β ^ 2 * (n j : ℝ))) =
    (alphaE / β ^ 2) * (avgWienerCapacity (G j) (hG j) / (n j : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨j, rfl⟩)
    (div_nonneg alphaE_pos.le (sq_nonneg β))

/-- Phase-transition boundedness criterion: for a strictly increasing sequence `n_0 < n_1 < ⋯`
of positive vertex counts and connected graphs `G_j` on `Fin (n_j)` whose average Wiener capacity
grows at most linearly in `n_j`, the total average phonon number is uniformly bounded for every
`β > 0`, and there exists `β > 0` at which the specific heat is uniformly bounded across `j`. -/
theorem phase_transition_boundedness_criteria {n : ℕ → ℕ} (hn : StrictMono n)
    [∀ j, NeZero (n j)] (G : ∀ j, SimpleGraph (Fin (n j))) [∀ j, DecidableRel (G j).Adj]
    (hG : ∀ j, (G j).Connected)
    (hlin : ∃ C : ℝ, ∀ j : ℕ, avgWienerCapacity (G j) (hG j) ≤ C * (n j : ℝ)) :
    (∀ β : ℝ, 0 < β → BddAbove (Set.range fun j : ℕ ↦ avgTotalPhonons (G j) (hG j) β)) ∧
      (∃ β : ℝ, 0 < β ∧ BddAbove (Set.range fun j : ℕ ↦ specificHeat (G j) (hG j) β)) := by
  have hbdd := bddAbove_avgWienerCapacity_div_of_linear G hG hlin
  let S : ℝ := sSup (Set.range fun j : ℕ ↦ avgWienerCapacity (G j) (hG j) / (n j : ℝ))
  have hS_ge : ∀ j : ℕ, avgWienerCapacity (G j) (hG j) / (n j : ℝ) ≤ S :=
    fun j ↦ le_csSup hbdd ⟨j, rfl⟩
  have hS_nonneg : 0 ≤ S :=
    (div_nonneg (avgWienerCapacity_nonneg (G 0) (hG 0)) (Nat.cast_nonneg _)).trans (hS_ge 0)
  refine ⟨fun β hβ ↦ ⟨(alphaN 2 / β ^ 2) * S, ?_⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    refine (avgTotalPhonons_bound (G j) (hG j) hβ).trans ?_
    rw [show alphaN 2 * (avgWienerCapacity (G j) (hG j) / (β ^ 2 * (n j : ℝ))) =
      (alphaN 2 / β ^ 2) * (avgWienerCapacity (G j) (hG j) / (n j : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (hS_ge j)
      (div_nonneg (alphaN_pos (k := 2) le_rfl).le (sq_nonneg β))
  · let β : ℝ := Real.sqrt (S + 1)
    have hS1_pos : 0 < S + 1 := by linarith
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr hS1_pos
    have hβ_sq : β ^ 2 = S + 1 := Real.sq_sqrt hS1_pos.le
    refine ⟨β, hβ_pos, max (specificHeat (G 0) (hG 0) β) (alphaE * S), ?_⟩
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact le_max_left _ _
    · have hn0_pos : 0 < n 0 := NeZero.pos (n 0)
      have hn0_lt : n 0 < n j := hn (Nat.pos_of_ne_zero hj0)
      have hnj2 : 2 ≤ n j := by omega
      have hgeom := specificHeat_lt_geometric_bound (G j) (hG j) hnj2 hβ_pos (by linarith [hS_ge j])
      let u : ℝ := avgWienerCapacity (G j) (hG j) / (β ^ 2 * (n j : ℝ))
      have hu_le : u ≤ S / (S + 1) := by
        have hrew : u = (avgWienerCapacity (G j) (hG j) / (n j : ℝ)) / (S + 1) := by
          dsimp only [u]; rw [hβ_sq, div_div, mul_comm (S + 1)]
        rw [hrew]; exact div_le_div_of_nonneg_right (hS_ge j) hS1_pos.le
      have h1u_pos : 0 < 1 - u := by
        linarith [(div_lt_one hS1_pos).mpr (show S < S + 1 by linarith)]
      have hfrac_le : u / (1 - u) ≤ S := by
        rw [div_le_iff₀ h1u_pos]
        have hmul : u * (S + 1) ≤ S := (le_div_iff₀ hS1_pos).mp hu_le
        nlinarith
      exact (hgeom.le.trans (mul_le_mul_of_nonneg_left hfrac_le alphaE_pos.le)).trans
        (le_max_right _ _)

/-- Affine-growth specialization of `phase_transition_boundedness_criteria`: if
`cap̄(G_j) = a n_j + b` for constants `a, b ∈ ℝ`, both the total phonon number (for every `β > 0`)
and the specific heat (at suitable `β > 0`) are uniformly bounded across `j`. -/
theorem phase_transition_boundedness_criteria_affine {n : ℕ → ℕ} (hn : StrictMono n)
    [∀ j, NeZero (n j)] (G : ∀ j, SimpleGraph (Fin (n j))) [∀ j, DecidableRel (G j).Adj]
    (hG : ∀ j, (G j).Connected)
    (haff : ∃ a b : ℝ, ∀ j : ℕ, avgWienerCapacity (G j) (hG j) = a * (n j : ℝ) + b) :
    (∀ β : ℝ, 0 < β → BddAbove (Set.range fun j : ℕ ↦ avgTotalPhonons (G j) (hG j) β)) ∧
      (∃ β : ℝ, 0 < β ∧ BddAbove (Set.range fun j : ℕ ↦ specificHeat (G j) (hG j) β)) := by
  obtain ⟨a, b, hab⟩ := haff
  refine phase_transition_boundedness_criteria hn G hG ⟨a + |b|, fun j ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (n j))
  linarith [hab j, (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) h1)]

/-- Concrete non-vacuity instantiation of `phase_transition_boundedness_criteria_affine` on the
complete-graph sequence `K_{j+2}`, whose average Wiener capacity `(j + 2) - 1` depends affinely
on the vertex count `j + 2`. -/
theorem phase_transition_completeGraph_seq :
    (∀ β : ℝ, 0 < β →
        BddAbove (Set.range fun j : ℕ ↦
          avgTotalPhonons (⊤ : SimpleGraph (Fin (j + 2))) (connected_completeGraph (j + 2)) β)) ∧
      (∃ β : ℝ, 0 < β ∧
        BddAbove (Set.range fun j : ℕ ↦
          specificHeat (⊤ : SimpleGraph (Fin (j + 2))) (connected_completeGraph (j + 2)) β)) := by
  have hn : StrictMono (fun j : ℕ ↦ j + 2) := fun _ _ h ↦ Nat.add_lt_add_right h 2
  refine phase_transition_boundedness_criteria_affine hn
    (fun j ↦ (⊤ : SimpleGraph (Fin (j + 2)))) (fun j ↦ connected_completeGraph (j + 2))
    ⟨1, -1, fun j ↦ ?_⟩
  rw [avgWienerCapacity_completeGraph]; ring

end PhaseTransitionCriteria

/-! ### 5. Closed-Form Thermodynamics of Nearest-Neighbor Circulant Graphs `Ci(n, l)` -/

section CirculantThermodynamics

/-- The nearest-neighbor circulant graph `Ci(n, l)` transported along `ZMod.finEquiv n` to the
canonical vertex set `Fin n`. -/
def nearestNeighborCirculantFin (n l : ℕ) [NeZero n] : SimpleGraph (Fin n) :=
  (nearestNeighborCirculant n l).comap (ZMod.finEquiv n)

/-- Definitional unfolding of `nearestNeighborCirculantFin`. -/
theorem nearestNeighborCirculantFin_def (n l : ℕ) [NeZero n] :
    nearestNeighborCirculantFin n l = (nearestNeighborCirculant n l).comap (ZMod.finEquiv n) := by
  rfl

/-- Adjacency characterization of `nearestNeighborCirculantFin`. -/
@[simp]
theorem nearestNeighborCirculantFin_adj (n l : ℕ) [NeZero n] (u v : Fin n) :
    (nearestNeighborCirculantFin n l).Adj u v ↔
      (nearestNeighborCirculant n l).Adj (ZMod.finEquiv n u) (ZMod.finEquiv n v) := by
  rfl

/-- Decidability of adjacency in `nearestNeighborCirculantFin n l`. -/
instance instDecidableRelNearestNeighborCirculantFinAdj (n l : ℕ) [NeZero n] :
    DecidableRel (nearestNeighborCirculantFin n l).Adj :=
  fun u v ↦ decidable_of_iff' _
    ((nearestNeighborCirculantFin_adj n l u v).trans
      (nearestNeighborCirculant_adj n l (ZMod.finEquiv n u) (ZMod.finEquiv n v)))

/-- Graph isomorphism between `nearestNeighborCirculantFin n l` on `Fin n` and
`nearestNeighborCirculant n l` on `ZMod n`. -/
noncomputable def nearestNeighborCirculantFinIso (n l : ℕ) [NeZero n] :
    nearestNeighborCirculantFin n l ≃g nearestNeighborCirculant n l where
  toEquiv := (ZMod.finEquiv n).toEquiv
  map_rel_iff' {a b} := (nearestNeighborCirculantFin_adj n l a b).symm

/-- For `1 ≤ l`, the nearest-neighbor circulant graph `Ci(n, l)` on `Fin n` is connected. -/
theorem connected_nearestNeighborCirculantFin {n l : ℕ} [NeZero n] (hl1 : 1 ≤ l) :
    (nearestNeighborCirculantFin n l).Connected := by
  have hreach0 : ∀ k : ℕ, (hk : k < n) →
      (nearestNeighborCirculantFin n l).Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin n) = 0 := Fin.ext rfl
      rw [h0]
    | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      refine (ih hm').trans (SimpleGraph.Adj.reachable ?_)
      rw [nearestNeighborCirculantFin_adj, nearestNeighborCirculant_adj]
      refine ⟨(ZMod.finEquiv n).injective.ne (fun h ↦ by
        have hv := congr_arg Fin.val h; dsimp only at hv; omega),
        1, Finset.mem_Icc.mpr ⟨le_rfl, hl1⟩, Or.inl ?_⟩
      simp only [ZMod.finEquiv_apply, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨fun u v ↦ (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)⟩

private lemma laplacianMatrix_nearestNeighborCirculantFin_eq {n l : ℕ} [NeZero n]
    (hl : 2 * l < n) :
    laplacianMatrix (nearestNeighborCirculantFin n l) =
      circulantMatrix (nnCirculantLaplacianFirstCol n l) := by
  rw [← laplacianMatrix_nearestNeighborCirculant_eq hl]
  ext i j
  rw [laplacianMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  change (nearestNeighborCirculantFin n l).lapMatrix ℝ i j =
    (nearestNeighborCirculant n l).lapMatrix ℝ (ZMod.finEquiv n i) (ZMod.finEquiv n j)
  rw [SimpleGraph.lapMatrix, SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.sub_apply,
    SimpleGraph.degMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hdeg : (nearestNeighborCirculantFin n l).degree i =
        (nearestNeighborCirculant n l).degree (ZMod.finEquiv n i) := by
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_bij (fun v _ ↦ ZMod.finEquiv n v)
        (fun v hv ↦ by
          rw [SimpleGraph.mem_neighborFinset] at hv ⊢
          exact (nearestNeighborCirculantFin_adj n l i v).mp hv)
        (fun _ _ _ _ h ↦ (ZMod.finEquiv n).injective h)
        (fun w hw ↦ ⟨(ZMod.finEquiv n).symm w, by
          rw [SimpleGraph.mem_neighborFinset] at hw
          rw [SimpleGraph.mem_neighborFinset, nearestNeighborCirculantFin_adj,
            RingEquiv.apply_symm_apply]
          exact hw,
          RingEquiv.apply_symm_apply _ _⟩)
    simp [hdeg]
  · have hne : ZMod.finEquiv n i ≠ ZMod.finEquiv n j := (ZMod.finEquiv n).injective.ne hij
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    congr 1

private lemma sum_erase_zero_laplacianEigenvalues_nearestNeighborCirculantFin {n l : ℕ} [NeZero n]
    (hl : 2 * l < n) (hG : (nearestNeighborCirculantFin n l).Connected) (F : ℝ → ℝ) :
    ∑ i ∈ Finset.univ.erase (0 : Fin n),
        F (laplacianEigenvalues (nearestNeighborCirculantFin n l) hG i) =
      ∑ j ∈ Finset.univ.erase (0 : Fin n), F (nnCirculantLaplacianEigenvalue n l j) := by
  have hchar : (laplacianMatrix (nearestNeighborCirculantFin n l)).charpoly =
      ((nearestNeighborCirculant n l).lapMatrix ℝ).charpoly := by
    rw [laplacianMatrix_nearestNeighborCirculantFin_eq hl,
      ← laplacianMatrix_nearestNeighborCirculant_eq hl,
      Matrix.charpoly_reindex ((ZMod.finEquiv n).symm : ZMod n ≃ Fin n)]
  have hroots :
      Finset.univ.val.map (laplacianEigenvalues (nearestNeighborCirculantFin n l) hG) =
        Finset.univ.val.map (nnCirculantLaplacianEigenvalue n l) := by
    rw [← roots_charpoly_laplacianMatrix _ hG, hchar,
      roots_charpoly_laplacianMatrix_nearestNeighborCirculant hl]
  have huniv : (Finset.univ : Finset (Fin n)).val =
      (0 : Fin n) ::ₘ (Finset.univ.erase (0 : Fin n)).val := by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ (0 : Fin n))]
  rw [huniv, Multiset.map_cons, Multiset.map_cons, laplacianEigenvalues_zero _ hG,
    nnCirculantLaplacianEigenvalue_zero] at hroots
  have herase :
      (Finset.univ.erase (0 : Fin n)).val.map
          (laplacianEigenvalues (nearestNeighborCirculantFin n l) hG) =
        (Finset.univ.erase (0 : Fin n)).val.map (nnCirculantLaplacianEigenvalue n l) :=
    (Multiset.cons_inj_right 0).mp hroots
  change ((Finset.univ.erase (0 : Fin n)).val.map
      (F ∘ laplacianEigenvalues (nearestNeighborCirculantFin n l) hG)).sum =
    ((Finset.univ.erase (0 : Fin n)).val.map (F ∘ nnCirculantLaplacianEigenvalue n l)).sum
  rw [← Multiset.map_map, herase, Multiset.map_map]

/-- Closed-form trigonometric evaluation of the average Wiener capacity of `Ci(n, l)` for
`2 * l < n`: `cap̄(Ci(n, l)) = n ∑_{j ≠ 0} (2l + 1 - sin(jπ(2l+1)/n)/sin(jπ/n))⁻¹`. -/
theorem avgWienerCapacity_nearestNeighborCirculantFin {n l : ℕ} [NeZero n] (hl : 2 * l < n)
    (hG : (nearestNeighborCirculantFin n l).Connected) :
    avgWienerCapacity (nearestNeighborCirculantFin n l) hG =
      (n : ℝ) * ∑ j ∈ Finset.univ.erase (0 : Fin n), (nnCirculantLaplacianEigenvalue n l j)⁻¹ := by
  rw [← kirchhoffIndex_eq_avgWienerCapacity, kirchhoffIndex_def,
    sum_erase_zero_laplacianEigenvalues_nearestNeighborCirculantFin hl hG (fun x ↦ x⁻¹)]

/-- Closed-form trigonometric evaluation of the total average phonon number `⟨N⟩` of `Ci(n, l)`
for `2 * l < n` at inverse temperature `β`. -/
theorem avgTotalPhonons_nearestNeighborCirculantFin {n l : ℕ} [NeZero n] (hl : 2 * l < n)
    (hG : (nearestNeighborCirculantFin n l).Connected) (β : ℝ) :
    avgTotalPhonons (nearestNeighborCirculantFin n l) hG β =
      ∑ j ∈ Finset.univ.erase (0 : Fin n),
        (Real.exp (β * Real.sqrt (nnCirculantLaplacianEigenvalue n l j)) - 1)⁻¹ := by
  rw [avgTotalPhonons_eq_sum]
  simp_rw [modeFrequency_def]
  exact sum_erase_zero_laplacianEigenvalues_nearestNeighborCirculantFin hl hG
    fun x ↦ (Real.exp (β * Real.sqrt x) - 1)⁻¹

/-- Closed-form trigonometric evaluation of the specific heat `c(β)` of `Ci(n, l)` for `2 * l < n`
at inverse temperature `β > 0`. -/
theorem specificHeat_nearestNeighborCirculantFin {n l : ℕ} [NeZero n] (hl : 2 * l < n)
    (hG : (nearestNeighborCirculantFin n l).Connected) {β : ℝ} (hβ : 0 < β) :
    specificHeat (nearestNeighborCirculantFin n l) hG β =
      ∑ j ∈ Finset.univ.erase (0 : Fin n),
        einsteinFunction (β * Real.sqrt (nnCirculantLaplacianEigenvalue n l j)) := by
  rw [specificHeat_eq_sum_einstein _ hG hβ]
  simp_rw [modeFrequency_def]
  exact sum_erase_zero_laplacianEigenvalues_nearestNeighborCirculantFin hl hG
    fun x ↦ einsteinFunction (β * Real.sqrt x)

end CirculantThermodynamics

end Papers.arxiv_2407_17919
