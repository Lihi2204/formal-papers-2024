module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Domenico Luongo, Alberto
   Fachechi, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2401_16114.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Deterministic Parallel Retrieval Dynamics, Stability, Attractiveness, and Gaussian Limit

This module formalizes the deterministic parallel neural retrieval dynamics, neuron stability,
pairwise and set-level attractiveness, configuration overlaps (Mattis magnetizations), Hamming
distances and balls, noisy-boundary perturbations, and the Gaussian-approximation one-step Mattis
magnetization limit from Section 4 of Elena Agliari, Alberto Fachechi, and Domenico Luongo,
*A spectral approach to Hebbian-like neural networks* (`arXiv:2401.16114v1`), proved under standard
Lean axioms.

Specifically:
1. **Deterministic parallel neural dynamics** (`neuralStep`, `neuralTrajectory`), spin-alignment
   identities (`neuralStep_mul_eq_sign`, `neuralStep_mul_eq_sign_neuronStability`), and coordinate
   spin-preservation / spin-flip criteria.
2. **Neuron stability and attractiveness** (`neuronStability`, `pairAttractiveness`,
   `setAttractiveness`), self-coincidence `pairAttractiveness_self`, finiteness and automatic lower
   boundedness of binary-spin images (`bddBelow_image_pairAttractiveness_of_binarySpin`,
   `setAttractiveness_le_pairAttractiveness`).
3. **Strict-positivity fixed-point and target-alignment theorems**
   (`neuralStep_eq_self_of_neuronStability_pos`, `neuralStep_eq_target_of_pairAttractiveness_pos`)
   together with a concrete basic-storing counterexample
   (`exists_basicCouplingMatrix_neuronStability_nonneg_not_fixedPoint`) showing that non-strict
   `≥ 0` stability fails to force a fixed point under any choice of `sgn 0`.
4. **Configuration overlaps, Hamming distance, and Gaussian-approximation Mattis magnetization**
   (`spinOverlap`, `oneStepOverlap`, `oneStepOverlap_eq_avg_sign_attractiveness`,
   `spinHammingDist`, `two_mul_prob_nonneg_sub_one_eq_erf`,
   `tendsto_ae_empiricalSign_of_gaussianApproximation`).
5. **Hamming balls and noisy-boundary attractiveness** (`spinHammingBall`, `noisyAttractiveness`,
   `noisyAttractiveness_eq_pairAttractiveness`, `noisyAttractiveness_one`, and almost-sure strong
   laws for normalized Hamming radius `(1 - p) / 2` and initial overlap `p` under i.i.d. biased
   Rademacher perturbations).

## Main declarations

* `Papers.arxiv_2401_16114.neuralStep`, `Papers.arxiv_2401_16114.neuralTrajectory`
* `Papers.arxiv_2401_16114.neuronStability`, `Papers.arxiv_2401_16114.pairAttractiveness`,
  `Papers.arxiv_2401_16114.setAttractiveness`
* `Papers.arxiv_2401_16114.neuralStep_eq_self_of_neuronStability_pos`,
  `Papers.arxiv_2401_16114.neuralStep_eq_target_of_pairAttractiveness_pos`,
  `Papers.arxiv_2401_16114.exists_basicCouplingMatrix_neuronStability_nonneg_not_fixedPoint`
* `Papers.arxiv_2401_16114.spinOverlap`, `Papers.arxiv_2401_16114.oneStepOverlap`,
  `Papers.arxiv_2401_16114.spinHammingDist`
* `Papers.arxiv_2401_16114.two_mul_prob_nonneg_sub_one_eq_erf`,
  `Papers.arxiv_2401_16114.tendsto_ae_empiricalSign_of_gaussianApproximation`
* `Papers.arxiv_2401_16114.spinHammingBall`, `Papers.arxiv_2401_16114.noisyAttractiveness`,
  `Papers.arxiv_2401_16114.tendsto_ae_spinHammingDist_of_iidBiasedRademacher`,
  `Papers.arxiv_2401_16114.tendsto_ae_spinOverlap_of_iidBiasedRademacher`

## Source correspondence

* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`), Section 4
  (`\label{sec:attractive}`, lines 348–442, and line 449):
  * `\label{eq:neural_dynamics}`, `\label{eq:fixed_point}` (lines 352–369): `neuralStep`,
    `neuralTrajectory`, `neuralStep_mul_eq_sign`, `neuralStep_apply_eq_self_of_pos`,
    `neuralStep_apply_eq_neg_of_neg`.
  * Definition 3 (`\label{eq:stability}`, lines 370–376): `neuronStability`,
    `neuralStep_mul_eq_sign_neuronStability`.
  * Definition 4 (`\label{eq:attractiveness1}`, lines 379–391):
    `pairAttractiveness`, `setAttractiveness`, `pairAttractiveness_self`,
    `bddBelow_image_pairAttractiveness_of_binarySpin`, `setAttractiveness_le_pairAttractiveness`.
  * Remark 5 (lines 393–395): `neuralStep_eq_self_of_neuronStability_pos`,
    `neuralStep_eq_target_of_pairAttractiveness_pos`, and counterexample
    `exists_basicCouplingMatrix_neuronStability_nonneg_not_fixedPoint`.
  * Overlaps and Gaussian approximation (`\label{eq:general_m1}`, lines 369, 397–422):
    `spinOverlap`, `oneStepOverlap`, `oneStepOverlap_eq_avg_sign_attractiveness`,
    `spinHammingDist`, `spinHammingDist_eq_card_ne`, `spinHammingDist_eq_half_sum_one_sub_mul`,
    `inv_mul_spinHammingDist_eq_half_one_sub_spinOverlap`, `two_mul_prob_nonneg_sub_one_eq_erf`,
    `tendsto_ae_empiricalSign_of_gaussianApproximation`.
  * Remark 6 (`\label{rem:noisyinit}`, lines 425–441 and 449):
    `spinHammingBall`, `noisyAttractiveness`, `noisyAttractiveness_eq_pairAttractiveness`,
    `noisyAttractiveness_one`, `tendsto_ae_spinHammingDist_of_iidBiasedRademacher`,
    `tendsto_ae_spinOverlap_of_iidBiasedRademacher`.

## Formalization Notes

* In Remark 5 (`AFL_RMT_2023_AMC.tex`, lines 393–395 of `arXiv:2401.16114v1`), the text writes
  non-strict inequalities `Δ_i(σ) ≥ 0` for fixed-point stability and `Δ_i(x, σ) ≥ 0` for evolution
  towards `x` (whereas line 369 earlier states strict positivity). At the tie boundary `Δ_i = 0`,
  the local field `∑_j J_{ij}(t) σ_j` vanishes; in the basic storing setting with `N = 2`, `P = 1`
  (`α = 1 / 2`), pattern `ξ = (1, 1)`, configuration `σ = (1, -1)`, and any dreaming time `t ≥ 0`,
  one has `Δ_i(σ) = 0 ≥ 0` for all `i`, yet `(i ↦ sgn(∑_j J_{ij}(t) σ_j))` is constant across `i`
  and therefore never equals `σ = (1, -1)` for *any* convention `sgn : ℝ → ℝ` at `0`
  (`exists_basicCouplingMatrix_neuronStability_nonneg_not_fixedPoint`). Strengthening `≥ 0` to
  strict positivity `> 0` restores both statements (`neuralStep_eq_self_of_neuronStability_pos`,
  `neuralStep_eq_target_of_pairAttractiveness_pos`).
-/

public section

namespace Papers.arxiv_2401_16114

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix NNReal

/-! ### Deterministic parallel neural dynamics -/

private theorem sign_mul_of_eq_neg_one_or_one (r : ℝ) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    Real.sign (r * s) = Real.sign r * s := by
  rcases hs with rfl | rfl <;> simp [Real.sign_neg]

/-- One-step deterministic parallel Hopfield update mapping spin configuration `σ` under quenched
coupling matrix `J` to `i ↦ Real.sign (∑ j, J i j * σ j)`. -/
noncomputable def neuralStep {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i ↦ Real.sign (∑ j : Fin N, J i j * σ j)

theorem neuralStep_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ) :
    neuralStep J σ = fun i ↦ Real.sign (∑ j : Fin N, J i j * σ j) := by rfl

@[simp]
theorem neuralStep_apply {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ) (i : Fin N) :
    neuralStep J σ i = Real.sign (∑ j : Fin N, J i j * σ j) := by rfl

/-- Matrix-vector product representation of `neuralStep`: `i ↦ Real.sign ((J *ᵥ σ) i)`. -/
theorem neuralStep_eq_sign_mulVec {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ) :
    neuralStep J σ = fun i ↦ Real.sign ((J *ᵥ σ) i) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Multi-step deterministic parallel neural trajectory `n ↦ (neuralStep J)^[n] σ₀` starting from
initial configuration `σ₀` under quenched coupling matrix `J`. -/
noncomputable def neuralTrajectory {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) :
    ℕ → Fin N → ℝ :=
  fun n ↦ (neuralStep J)^[n] σ₀

theorem neuralTrajectory_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) :
    neuralTrajectory J σ₀ = fun n ↦ (neuralStep J)^[n] σ₀ := by rfl

@[simp]
theorem neuralTrajectory_zero {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) :
    neuralTrajectory J σ₀ 0 = σ₀ := by rfl

@[simp]
theorem neuralTrajectory_succ {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) (n : ℕ) :
    neuralTrajectory J σ₀ (n + 1) = neuralStep J (neuralTrajectory J σ₀ n) :=
  Function.iterate_succ_apply' (neuralStep J) n σ₀

theorem neuralTrajectory_one {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) :
    neuralTrajectory J σ₀ 1 = neuralStep J σ₀ := by simp

/-- Whenever every local field `∑ j, J i j * σ j` is nonzero, the one-step updated state
`neuralStep J σ` is a binary spin configuration in `{-1, 1}^N`. -/
theorem isBinarySpin_neuralStep {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) {σ : Fin N → ℝ}
    (hne : ∀ i : Fin N, ∑ j : Fin N, J i j * σ j ≠ 0) :
    IsBinarySpin (neuralStep J σ) :=
  isBinarySpin_iff.mpr fun i ↦ Real.sign_apply_eq_of_ne_zero _ (hne i)

/-- Spin-alignment identity: for any binary spin `σ` and neuron `i`, multiplying the updated spin
`neuralStep J σ i` by `σ i` brings `σ i` inside `Real.sign`. -/
theorem neuralStep_mul_eq_sign {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) {σ : Fin N → ℝ}
    (hσ : IsBinarySpin σ) (i : Fin N) :
    neuralStep J σ i * σ i = Real.sign (∑ j : Fin N, J i j * σ j * σ i) := by
  rw [neuralStep_apply, ← Finset.sum_mul]
  exact (sign_mul_of_eq_neg_one_or_one _ (hσ.eq_neg_one_or_one i)).symm

/-- If `0 < ∑ j, J i j * σ j * σ i` for binary spin `σ`, neuron `i` preserves its state in one
step (`neuralStep J σ i = σ i`). -/
theorem neuralStep_apply_eq_self_of_pos {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) {σ : Fin N → ℝ}
    (hσ : IsBinarySpin σ) {i : Fin N} (hpos : 0 < ∑ j : Fin N, J i j * σ j * σ i) :
    neuralStep J σ i = σ i := by
  calc
    neuralStep J σ i = (neuralStep J σ i * σ i) * σ i := by
      rw [mul_assoc, hσ.mul_self_eq_one i, mul_one]
    _ = σ i := by rw [neuralStep_mul_eq_sign J hσ i, Real.sign_of_pos hpos, one_mul]

/-- If `∑ j, J i j * σ j * σ i < 0` for binary spin `σ`, neuron `i` flips its state in one step
(`neuralStep J σ i = -σ i`). -/
theorem neuralStep_apply_eq_neg_of_neg {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) {σ : Fin N → ℝ}
    (hσ : IsBinarySpin σ) {i : Fin N} (hneg : ∑ j : Fin N, J i j * σ j * σ i < 0) :
    neuralStep J σ i = -σ i := by
  calc
    neuralStep J σ i = (neuralStep J σ i * σ i) * σ i := by
      rw [mul_assoc, hσ.mul_self_eq_one i, mul_one]
    _ = -σ i := by rw [neuralStep_mul_eq_sign J hσ i, Real.sign_of_neg hneg, neg_one_mul]

/-! ### Neuron stability and attractiveness -/

/-- Stability `Δ_i(σ) = ∑ j, J i j * σ j * σ i` of the `i`-th neuron in configuration `σ` under
coupling matrix `J`. -/
noncomputable def neuronStability {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ∑ j : Fin N, J i j * σ j * σ i

theorem neuronStability_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ) (i : Fin N) :
    neuronStability J σ i = ∑ j : Fin N, J i j * σ j * σ i := by rfl

theorem neuronStability_eq_sum_mul {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ)
    (i : Fin N) :
    neuronStability J σ i = (∑ j : Fin N, J i j * σ j) * σ i := by
  rw [neuronStability_def, Finset.sum_mul]

/-- Spin-alignment identity in terms of `neuronStability`: for binary spin `σ`,
`neuralStep J σ i * σ i = Real.sign (neuronStability J σ i)`. -/
theorem neuralStep_mul_eq_sign_neuronStability {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {σ : Fin N → ℝ} (hσ : IsBinarySpin σ) (i : Fin N) :
    neuralStep J σ i * σ i = Real.sign (neuronStability J σ i) :=
  neuralStep_mul_eq_sign J hσ i

/-- Attractiveness `Δ_i(x, σ) = ∑ j, J i j * σ j * x i` of configuration `x` with respect to
reference configuration `σ` at neuron `i` under coupling matrix `J`. -/
noncomputable def pairAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (x σ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, J i j * σ j * x i

theorem pairAttractiveness_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x σ : Fin N → ℝ)
    (i : Fin N) :
    pairAttractiveness J x σ i = ∑ j : Fin N, J i j * σ j * x i := by rfl

/-- Self-attractiveness coincides with neuron stability: `Δ_i(σ, σ) = Δ_i(σ)`. -/
@[simp]
theorem pairAttractiveness_self {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ)
    (i : Fin N) :
    pairAttractiveness J σ σ i = neuronStability J σ i := by rfl

/-- Alignment of the one-step updated spin `neuralStep J σ i` with binary target `x` equals the
sign of `pairAttractiveness J x σ i`. -/
theorem target_mul_neuralStep_eq_sign_pairAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {x : Fin N → ℝ} (hx : IsBinarySpin x) (σ : Fin N → ℝ) (i : Fin N) :
    x i * neuralStep J σ i = Real.sign (pairAttractiveness J x σ i) := by
  rw [mul_comm, neuralStep_apply, pairAttractiveness_def, ← Finset.sum_mul]
  exact (sign_mul_of_eq_neg_one_or_one _ (hx.eq_neg_one_or_one i)).symm

/-- Attractiveness `Δ_i(x, S) = inf_{σ ∈ S} Δ_i(x, σ)` of configuration `x` with respect to a set
`S` of spin configurations at neuron `i` under coupling matrix `J`. -/
noncomputable def setAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ)
    (S : Set (Fin N → ℝ)) (i : Fin N) : ℝ :=
  sInf ((fun σ ↦ pairAttractiveness J x σ i) '' S)

theorem setAttractiveness_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ)
    (S : Set (Fin N → ℝ)) (i : Fin N) :
    setAttractiveness J x S i = sInf ((fun σ ↦ pairAttractiveness J x σ i) '' S) := by rfl

@[simp]
theorem setAttractiveness_singleton {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x σ : Fin N → ℝ)
    (i : Fin N) :
    setAttractiveness J x {σ} i = pairAttractiveness J x σ i := by
  simp [setAttractiveness]

/-- The hypercube `{σ : Fin N → ℝ | IsBinarySpin σ}` of binary spin vectors on `Fin N` is finite.
-/
theorem finite_setOf_isBinarySpin (N : ℕ) :
    ({σ : Fin N → ℝ | IsBinarySpin σ}).Finite := by
  classical
  refine (Set.finite_range (fun (b : Fin N → Bool) (i : Fin N) ↦ if b i then (1 : ℝ) else -1))
    |>.subset fun σ hσ ↦ ⟨fun i ↦ decide (σ i = 1), funext fun i ↦ ?_⟩
  rcases hσ.eq_neg_one_or_one i with h | h <;> simp [h, show (-1 : ℝ) ≠ 1 by norm_num]

/-- For any subset `S` of binary spin configurations on `Fin N`, the image of `S` under
`σ ↦ pairAttractiveness J x σ i` is finite and hence automatically bounded below. -/
theorem bddBelow_image_pairAttractiveness_of_binarySpin {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) {S : Set (Fin N → ℝ)} (hS : S ⊆ {σ | IsBinarySpin σ}) (i : Fin N) :
    BddBelow ((fun σ ↦ pairAttractiveness J x σ i) '' S) :=
  (((finite_setOf_isBinarySpin N).subset hS).image _).bddBelow

/-- Pointwise bound `setAttractiveness J x S i ≤ pairAttractiveness J x σ i` for `σ ∈ S` when the
image of `S` is bounded below. -/
theorem setAttractiveness_le_pairAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) {S : Set (Fin N → ℝ)} {σ : Fin N → ℝ} (hmem : σ ∈ S) {i : Fin N}
    (hbdd : BddBelow ((fun τ ↦ pairAttractiveness J x τ i) '' S)) :
    setAttractiveness J x S i ≤ pairAttractiveness J x σ i :=
  csInf_le hbdd ⟨σ, hmem, rfl⟩

/-- Unconditional pointwise bound `setAttractiveness J x S i ≤ pairAttractiveness J x σ i` for any
subset `S ⊆ {σ | IsBinarySpin σ}` and member `σ ∈ S`. -/
theorem setAttractiveness_le_pairAttractiveness_of_binarySpin {N : ℕ}
    (J : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) {S : Set (Fin N → ℝ)}
    (hS : S ⊆ {σ | IsBinarySpin σ}) {σ : Fin N → ℝ} (hmem : σ ∈ S) (i : Fin N) :
    setAttractiveness J x S i ≤ pairAttractiveness J x σ i :=
  setAttractiveness_le_pairAttractiveness J x hmem
    (bddBelow_image_pairAttractiveness_of_binarySpin J x hS i)

/-! ### Fixed-point criteria, target alignment, and tie-boundary counterexample -/

/-- Strict-positivity fixed-point theorem: if `σ` is a binary spin configuration and every neuron
has strictly positive stability `0 < neuronStability J σ i`, then `σ` is a fixed point of
`neuralStep J`. -/
theorem neuralStep_eq_self_of_neuronStability_pos {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {σ : Fin N → ℝ} (hσ : IsBinarySpin σ) (hpos : ∀ i : Fin N, 0 < neuronStability J σ i) :
    neuralStep J σ = σ :=
  funext fun i ↦ neuralStep_apply_eq_self_of_pos J hσ (hpos i)

/-- Under strictly positive neuron stability at every site, a binary spin configuration `σ` stays
invariant along the entire multi-step trajectory `neuralTrajectory J σ`. -/
theorem neuralTrajectory_eq_self_of_neuronStability_pos {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {σ : Fin N → ℝ} (hσ : IsBinarySpin σ) (hpos : ∀ i : Fin N, 0 < neuronStability J σ i)
    (n : ℕ) :
    neuralTrajectory J σ n = σ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [neuralTrajectory_succ, ih, neuralStep_eq_self_of_neuronStability_pos J hσ hpos]

/-- Strict-positivity target-alignment theorem: if `x` is a binary spin configuration and every
neuron has strictly positive attractiveness `0 < pairAttractiveness J x σ i`, then `neuralStep J σ`
reaches `x` in a single parallel update. -/
theorem neuralStep_eq_target_of_pairAttractiveness_pos {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {x σ : Fin N → ℝ} (hx : IsBinarySpin x)
    (hpos : ∀ i : Fin N, 0 < pairAttractiveness J x σ i) :
    neuralStep J σ = x := by
  ext i
  calc
    neuralStep J σ i = (x i * neuralStep J σ i) * x i := by
      rw [mul_comm (x i), mul_assoc, hx.mul_self_eq_one i, mul_one]
    _ = x i := by
      rw [target_mul_neuralStep_eq_sign_pairAttractiveness J hx σ i, Real.sign_of_pos (hpos i),
        one_mul]

/-- Set-level alignment corollary: if `S ⊆ {τ | IsBinarySpin τ}` has strictly positive set
attractiveness `0 < setAttractiveness J x S i` at every neuron `i` towards binary target `x`, then
every `σ ∈ S` updates to `x` in one step. -/
theorem neuralStep_eq_target_of_setAttractiveness_pos {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {x : Fin N → ℝ} (hx : IsBinarySpin x) {S : Set (Fin N → ℝ)}
    (hS : S ⊆ {τ | IsBinarySpin τ}) (hpos : ∀ i : Fin N, 0 < setAttractiveness J x S i)
    {σ : Fin N → ℝ} (hmem : σ ∈ S) :
    neuralStep J σ = x :=
  neuralStep_eq_target_of_pairAttractiveness_pos J hx fun i ↦
    (hpos i).trans_le (setAttractiveness_le_pairAttractiveness_of_binarySpin J x hS hmem i)

/-- Counterexample showing that non-strict stability `0 ≤ neuronStability J σ i` (and non-strict
attractiveness `0 ≤ pairAttractiveness J x σ i`) does not force `σ` to be a fixed point (or move
towards `x`), regardless of how `sgn 0` is chosen: in the basic storing setting with `N = 2`,
`P = 1` (`P / N = 1 / 2 ∈ (0, 1]`), pattern `ξ = (1, 1)`, configuration `σ = (1, -1)`, and any
dreaming time `t ≥ 0`, every local field vanishes (`neuronStability = 0`, `pairAttractiveness = 0`),
`basicCouplingMatrix ξ t` is nonzero (`1 / 2` in every entry), `neuralStep` does not fix `σ`, and
for *every* function `sgn : ℝ → ℝ` the update `i ↦ sgn (∑ j, J i j * σ j)` differs from `σ`. -/
theorem exists_basicCouplingMatrix_neuronStability_nonneg_not_fixedPoint :
    ∃ (ξ : Matrix (Fin 1) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      (∀ μ : Fin 1, IsBinarySpin (ξ μ)) ∧
      IsBinarySpin σ ∧
      ∀ t : ℝ, 0 ≤ t →
        basicCouplingMatrix ξ t ≠ 0 ∧
        (∀ i : Fin 2, neuronStability (basicCouplingMatrix ξ t) σ i = 0) ∧
        (∀ i : Fin 2, 0 ≤ neuronStability (basicCouplingMatrix ξ t) σ i) ∧
        (∀ i : Fin 2, 0 ≤ pairAttractiveness (basicCouplingMatrix ξ t) (ξ 0) σ i) ∧
        neuralStep (basicCouplingMatrix ξ t) σ ≠ σ ∧
        neuralStep (basicCouplingMatrix ξ t) σ ≠ ξ 0 ∧
        ∀ sgn : ℝ → ℝ,
          (fun i : Fin 2 ↦ sgn (∑ j : Fin 2, basicCouplingMatrix ξ t i j * σ j)) ≠ σ := by
  let ξ : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 1
  let σ : Fin 2 → ℝ := ![1, -1]
  have hξ : ∀ μ : Fin 1, IsBinarySpin (ξ μ) := fun _ ↦ isBinarySpin_const_one (Fin 2)
  have hσ : IsBinarySpin σ := by
    rw [isBinarySpin_iff]; intro i; fin_cases i <;> simp [σ]
  refine ⟨ξ, σ, hξ, hσ, fun t ht ↦ ?_⟩
  have hcol : ∀ i : Fin 2, basicCouplingMatrix ξ t i 0 = basicCouplingMatrix ξ t i 1 := by
    intro i
    rw [basicCouplingMatrix_def, dreamingCouplingMatrix_apply, dreamingCouplingMatrix_apply]
  have hfield : ∀ i : Fin 2, ∑ j : Fin 2, basicCouplingMatrix ξ t i j * σ j = 0 := by
    intro i; rw [Fin.sum_univ_two]; simp [σ, hcol i]
  have hJ00 : basicCouplingMatrix ξ t 0 0 = 1 / 2 := by
    have hC : correlationMatrix ((2 : ℕ) : ℝ) ξ = 1 := by
      ext μ ν; fin_cases μ; fin_cases ν
      rw [correlationMatrix_apply, Fin.sum_univ_two]
      norm_num [ξ]
    have hM : (1 : Matrix (Fin 1) (Fin 1) ℝ) + t • correlationMatrix ((2 : ℕ) : ℝ) ξ =
        ((1 + t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rw [hC, add_smul, one_smul]
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith
    have hMinv :
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) + t • correlationMatrix ((2 : ℕ) : ℝ) ξ)⁻¹ 0 0 =
          (1 + t)⁻¹ := by
      rw [hM]
      let _ : Invertible (1 + t) := ht1.isUnit.invertible
      have hinv : (((1 + t) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) =
          (1 + t)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ ht1, one_smul,
          Matrix.one_mul])
      simp [hinv]
    rw [basicCouplingMatrix_def, dreamingCouplingMatrix_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    change (1 / ((2 : ℕ) : ℝ)) *
      (1 * ((1 + t) * ((1 + t • correlationMatrix ((2 : ℕ) : ℝ) ξ)⁻¹ 0 0)) * 1) = 1 / 2
    rw [hMinv, mul_inv_cancel₀ ht1]
    norm_num
  have hJne : basicCouplingMatrix ξ t ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; norm_num [hJ00] at this
  have hstab : ∀ i : Fin 2, neuronStability (basicCouplingMatrix ξ t) σ i = 0 := fun i ↦ by
    rw [neuronStability_eq_sum_mul, hfield i, zero_mul]
  have hattr : ∀ i : Fin 2, 0 ≤ pairAttractiveness (basicCouplingMatrix ξ t) (ξ 0) σ i :=
    fun i ↦ by rw [pairAttractiveness_def, ← Finset.sum_mul, hfield i, zero_mul]
  have hnotfp : neuralStep (basicCouplingMatrix ξ t) σ ≠ σ := fun heq ↦ by
    have h0 := congrFun heq 0; simp [neuralStep_apply, hfield 0, σ] at h0
  have hnotξ : neuralStep (basicCouplingMatrix ξ t) σ ≠ ξ 0 := fun heq ↦ by
    have h0 := congrFun heq 0; simp [neuralStep_apply, hfield 0, ξ] at h0
  refine ⟨hJne, hstab, fun i ↦ (hstab i).symm.le, hattr, hnotfp, hnotξ, fun sgn heq ↦ ?_⟩
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [hfield, σ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

/-! ### Configuration overlaps, Hamming distance, and Gaussian-approximation limit -/

/-- Configuration overlap `m^{(0)}(x) = (1 / N) * ∑ i, x i * σ i` between reference configuration
`x` and spin configuration `σ` (Mattis magnetization at step `0` when `x` is a stored pattern). -/
noncomputable def spinOverlap {N : ℕ} (x σ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, x i * σ i

theorem spinOverlap_def {N : ℕ} (x σ : Fin N → ℝ) :
    spinOverlap x σ = (1 / (N : ℝ)) * ∑ i : Fin N, x i * σ i := by rfl

theorem spinOverlap_comm {N : ℕ} (x σ : Fin N → ℝ) : spinOverlap x σ = spinOverlap σ x := by
  simp only [spinOverlap_def, mul_comm]

/-- Self-overlap of a binary spin configuration equals `1` whenever `0 < N`. -/
theorem spinOverlap_self {N : ℕ} {σ : Fin N → ℝ} (hσ : IsBinarySpin σ) (hN : 0 < N) :
    spinOverlap σ σ = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [spinOverlap_def, hσ.mul_self_eq_one, hN0]

/-- One-step overlap `m^{(1)}(x) = spinOverlap x (neuralStep J σ₀)` between reference configuration
`x` and the one-step updated state `neuralStep J σ₀` (one-step Mattis magnetization when `x` is a
stored pattern). -/
noncomputable def oneStepOverlap {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x σ₀ : Fin N → ℝ) : ℝ :=
  spinOverlap x (neuralStep J σ₀)

theorem oneStepOverlap_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x σ₀ : Fin N → ℝ) :
    oneStepOverlap J x σ₀ = spinOverlap x (neuralStep J σ₀) := by rfl

/-- One-step overlap identity: for any binary spin target `x`, `oneStepOverlap J x σ₀` equals the
empirical average `(1 / N) * ∑ i, Real.sign (pairAttractiveness J x σ₀ i)`. -/
theorem oneStepOverlap_eq_avg_sign_attractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {x : Fin N → ℝ} (hx : IsBinarySpin x) (σ₀ : Fin N → ℝ) :
    oneStepOverlap J x σ₀ =
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.sign (pairAttractiveness J x σ₀ i) := by
  rw [oneStepOverlap_def, spinOverlap_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ target_mul_neuralStep_eq_sign_pairAttractiveness J hx σ₀ i

/-- Hamming distance `d_H(σ, σ') = (1 / 4) * ∑ i, (σ i - σ' i)^2` on spin configurations. -/
noncomputable def spinHammingDist {N : ℕ} (σ σ' : Fin N → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin N, (σ i - σ' i) ^ 2

theorem spinHammingDist_def {N : ℕ} (σ σ' : Fin N → ℝ) :
    spinHammingDist σ σ' = (1 / 4 : ℝ) * ∑ i : Fin N, (σ i - σ' i) ^ 2 := by rfl

theorem spinHammingDist_comm {N : ℕ} (σ σ' : Fin N → ℝ) :
    spinHammingDist σ σ' = spinHammingDist σ' σ := by
  rw [spinHammingDist_def, spinHammingDist_def]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp]
theorem spinHammingDist_self {N : ℕ} (σ : Fin N → ℝ) : spinHammingDist σ σ = 0 := by
  simp [spinHammingDist_def]

theorem spinHammingDist_nonneg {N : ℕ} (σ σ' : Fin N → ℝ) : 0 ≤ spinHammingDist σ σ' :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On binary spin configurations `σ, σ' ∈ {-1, 1}^N`, `spinHammingDist σ σ'` equals the exact
count of coordinates where `σ i ≠ σ' i`. -/
theorem spinHammingDist_eq_card_ne {N : ℕ} {σ σ' : Fin N → ℝ}
    [DecidablePred fun i : Fin N ↦ σ i ≠ σ' i]
    (hσ : IsBinarySpin σ) (hσ' : IsBinarySpin σ') :
    spinHammingDist σ σ' = ((Finset.univ.filter fun i : Fin N ↦ σ i ≠ σ' i).card : ℝ) := by
  rw [spinHammingDist_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hσ.eq_neg_one_or_one i with h1 | h1 <;>
    rcases hσ'.eq_neg_one_or_one i with h2 | h2 <;> norm_num [h1, h2]

/-- Bilinear expansion `spinHammingDist σ σ' = (1 / 2) * ∑ i, (1 - σ i * σ' i)` for binary spin
configurations `σ, σ' ∈ {-1, 1}^N`. -/
theorem spinHammingDist_eq_half_sum_one_sub_mul {N : ℕ} {σ σ' : Fin N → ℝ}
    (hσ : IsBinarySpin σ) (hσ' : IsBinarySpin σ') :
    spinHammingDist σ σ' = (1 / 2 : ℝ) * ∑ i : Fin N, (1 - σ i * σ' i) := by
  rw [spinHammingDist_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linear_combination (1 / 4 : ℝ) * hσ.sq_eq_one i + (1 / 4 : ℝ) * hσ'.sq_eq_one i

/-- Normalized Hamming distance `(1 / N) * spinHammingDist σ σ'` equals `(1 / 2) * (1 - m)` where
`m = spinOverlap σ σ'`, for `0 < N` and binary spin configurations `σ, σ'`. -/
theorem inv_mul_spinHammingDist_eq_half_one_sub_spinOverlap {N : ℕ} {σ σ' : Fin N → ℝ}
    (hσ : IsBinarySpin σ) (hσ' : IsBinarySpin σ') (hN : 0 < N) :
    (1 / (N : ℝ)) * spinHammingDist σ σ' = (1 / 2 : ℝ) * (1 - spinOverlap σ σ') := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [spinHammingDist_eq_half_sum_one_sub_mul hσ hσ', spinOverlap_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hN0]

/-- Fraction of flipped spins in one update step: when `σ₀` is binary spin, `0 < N`, and every
neuron has nonzero stability `neuronStability J σ₀ i ≠ 0`, the fraction of flipped neurons equals
`(1 / 2) * (1 - oneStepOverlap J σ₀ σ₀)`. -/
theorem flip_fraction_neuralStep_eq {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) {σ₀ : Fin N → ℝ}
    [DecidablePred fun i : Fin N ↦ σ₀ i ≠ neuralStep J σ₀ i]
    (hσ₀ : IsBinarySpin σ₀) (hN : 0 < N) (hne : ∀ i : Fin N, neuronStability J σ₀ i ≠ 0) :
    ((Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ neuralStep J σ₀ i).card : ℝ) / (N : ℝ) =
      (1 / 2 : ℝ) * (1 - oneStepOverlap J σ₀ σ₀) := by
  have hbin : IsBinarySpin (neuralStep J σ₀) :=
    isBinarySpin_neuralStep J fun i h0 ↦ hne i (by rw [neuronStability_eq_sum_mul, h0, zero_mul])
  rw [← spinHammingDist_eq_card_ne hσ₀ hbin, div_eq_inv_mul, ← one_div,
    inv_mul_spinHammingDist_eq_half_one_sub_spinOverlap hσ₀ hbin hN, oneStepOverlap_def]

private theorem toNNReal_sub_sq_props {μ₁ μ₂ : ℝ} (hvar : μ₁ ^ 2 < μ₂) :
    (((μ₂ - μ₁ ^ 2).toNNReal : ℝ) = μ₂ - μ₁ ^ 2) ∧ (μ₂ - μ₁ ^ 2).toNNReal ≠ 0 := by
  have hpos : 0 < μ₂ - μ₁ ^ 2 := sub_pos.mpr hvar
  have hcoe : ((μ₂ - μ₁ ^ 2).toNNReal : ℝ) = μ₂ - μ₁ ^ 2 := Real.coe_toNNReal _ hpos.le
  refine ⟨hcoe, fun h0 ↦ ?_⟩
  have : ((μ₂ - μ₁ ^ 2).toNNReal : ℝ) = 0 := by simp [h0]
  linarith

/-- Under `IsGaussianApproximation Δ μ₁ μ₂ ν`, for any index `i : ι` the single-coordinate
nonnegative-tail expression `2 * ν.real {ω | 0 ≤ Δ i ω} - 1` equals
`TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2)))`. -/
theorem two_mul_prob_nonneg_sub_one_eq_erf_apply {ι Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Δ : ι → Ω → ℝ} {μ₁ μ₂ : ℝ} (hGA : IsGaussianApproximation Δ μ₁ μ₂ ν)
    (i : ι) :
    2 * ν.real {ω | 0 ≤ Δ i ω} - 1 =
      TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2))) := by
  obtain ⟨hvar, _, hlaw_all⟩ := isGaussianApproximation_iff.mp hGA
  obtain ⟨hv_coe, hv_ne⟩ := toNNReal_sub_sq_props hvar
  set v : ℝ≥0 := (μ₂ - μ₁ ^ 2).toNNReal
  have hlaw : HasLaw (Δ i) (gaussianReal μ₁ v) ν := hlaw_all i
  have hmeas_eq : ν {ω : Ω | 0 ≤ Δ i ω} = gaussianReal μ₁ v (Set.Ici (0 : ℝ)) := by
    change ν (Δ i ⁻¹' Set.Ici (0 : ℝ)) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici, hlaw.map_eq]
  let _ : NullSingletonClass (gaussianReal μ₁ v) := nullSingletonClass_gaussianReal hv_ne
  have hIci_Ioi : gaussianReal μ₁ v (Set.Ici (0 : ℝ)) = gaussianReal μ₁ v (Set.Ioi (0 : ℝ)) :=
    (measure_congr Ioi_ae_eq_Ici).symm
  have hreal : ν.real {ω : Ω | 0 ≤ Δ i ω} = (gaussianReal μ₁ v).real (Set.Ioi (0 : ℝ)) := by
    simp only [measureReal_def, hmeas_eq, hIci_Ioi]
  rw [hreal, TauCeti.Probability.measureReal_Ioi_gaussianReal μ₁ hv_ne 0, TauCeti.Real.erfc_def,
    hv_coe]
  have herf : TauCeti.Real.erf ((0 - μ₁) / Real.sqrt (2 * (μ₂ - μ₁ ^ 2))) =
      -TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2))) := by
    rw [← TauCeti.Real.erf_neg]; congr 1; ring
  rw [herf]; ring

/-- Single-coordinate Gaussian-approximation identity at index `0`:
`2 * ν.real {ω | 0 ≤ Δ 0 ω} - 1 = TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2)))`. -/
theorem two_mul_prob_nonneg_sub_one_eq_erf {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Δ : ℕ → Ω → ℝ} {μ₁ μ₂ : ℝ} (hGA : IsGaussianApproximation Δ μ₁ μ₂ ν) :
    2 * ν.real {ω | 0 ≤ Δ 0 ω} - 1 =
      TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2))) :=
  two_mul_prob_nonneg_sub_one_eq_erf_apply hGA 0

/-- Under `IsGaussianApproximation Δ μ₁ μ₂ ν`, the expected sign `∫ ω, Real.sign (Δ i ω) ∂ν` equals
`TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2)))`. -/
theorem integral_sign_of_gaussianApproximation {ι Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Δ : ι → Ω → ℝ} {μ₁ μ₂ : ℝ} (hGA : IsGaussianApproximation Δ μ₁ μ₂ ν) (i : ι) :
    ∫ ω, Real.sign (Δ i ω) ∂ν =
      TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2))) := by
  obtain ⟨hvar, _, hlaw_all⟩ := isGaussianApproximation_iff.mp hGA
  obtain ⟨hv_coe, hv_ne⟩ := toNNReal_sub_sq_props hvar
  have hsign : HasLaw (fun ω ↦ Real.sign (Δ i ω))
      (biasedRademacherMeasure (TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2))))) ν := by
    simpa [hv_coe] using (hlaw_all i).sign_sub_gaussianReal hv_ne 0
  exact integral_of_hasLaw_biasedRademacherMeasure
    ⟨(TauCeti.Real.neg_one_lt_erf _).le, (TauCeti.Real.erf_lt_one _).le⟩ hsign

/-- Thermodynamic-limit Gaussian-approximation Mattis magnetization law: if `Δ : ℕ → Ω → ℝ`
satisfies `IsGaussianApproximation Δ μ₁ μ₂ ν`, then almost surely
`(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, Real.sign (Δ i ω)` converges as `N → ∞` to
`TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2)))`. -/
theorem tendsto_ae_empiricalSign_of_gaussianApproximation {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Δ : ℕ → Ω → ℝ} {μ₁ μ₂ : ℝ} (hGA : IsGaussianApproximation Δ μ₁ μ₂ ν) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, Real.sign (Δ i ω))
      atTop (𝓝 (TauCeti.Real.erf (μ₁ / Real.sqrt (2 * (μ₂ - μ₁ ^ 2))))) := by
  obtain ⟨hvar, hind, hlaw⟩ := isGaussianApproximation_iff.mp hGA
  obtain ⟨hv_coe, hv_ne⟩ := toNNReal_sub_sq_props hvar
  simpa [hv_coe] using
    ProbabilityTheory.tendsto_ae_empiricalMean_sign_sub_gaussianReal hv_ne 0 hind hlaw

/-! ### Hamming balls and noisy-boundary attractiveness -/

/-- Hamming ball `ℬ_R(x) = {σ | IsBinarySpin σ ∧ spinHammingDist x σ ≤ R}` of radius `R` centered
at `x` inside `{-1, 1}^N`. -/
def spinHammingBall {N : ℕ} (x : Fin N → ℝ) (R : ℝ) : Set (Fin N → ℝ) :=
  {σ | IsBinarySpin σ ∧ spinHammingDist x σ ≤ R}

theorem spinHammingBall_def {N : ℕ} (x : Fin N → ℝ) (R : ℝ) :
    spinHammingBall x R = {σ | IsBinarySpin σ ∧ spinHammingDist x σ ≤ R} := by rfl

@[simp]
theorem mem_spinHammingBall {N : ℕ} {x σ : Fin N → ℝ} {R : ℝ} :
    σ ∈ spinHammingBall x R ↔ IsBinarySpin σ ∧ spinHammingDist x σ ≤ R :=
  Iff.rfl

theorem spinHammingBall_subset_isBinarySpin {N : ℕ} (x : Fin N → ℝ) (R : ℝ) :
    spinHammingBall x R ⊆ {σ | IsBinarySpin σ} := fun _ h ↦ h.1

theorem self_mem_spinHammingBall {N : ℕ} {x : Fin N → ℝ} (hx : IsBinarySpin x) {R : ℝ}
    (hR : 0 ≤ R) : x ∈ spinHammingBall x R :=
  ⟨hx, by simp [hR]⟩

/-- At radius `R = 0`, the Hamming ball around binary spin `x` is the singleton `{x}`. -/
theorem spinHammingBall_zero {N : ℕ} {x : Fin N → ℝ} (hx : IsBinarySpin x) :
    spinHammingBall x 0 = {x} := by
  ext σ
  simp only [mem_spinHammingBall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hle⟩
    have h0 : spinHammingDist x σ = 0 := le_antisymm hle (spinHammingDist_nonneg x σ)
    rw [spinHammingDist_def] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (by linarith :
      ∑ i : Fin N, (x i - σ i) ^ 2 = 0)
    exact funext fun i ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))).symm
  · rintro rfl
    exact ⟨hx, by simp⟩

/-- Noisy-perturbation attractiveness `Δ_i(x, R) = ∑ j, J i j * x j * η j * x i` associated with
perturbing `x` multiplicatively by `η : Fin N → ℝ` (`x'_j = η_j * x_j`). -/
noncomputable def noisyAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (x η : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, J i j * x j * η j * x i

theorem noisyAttractiveness_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x η : Fin N → ℝ)
    (i : Fin N) :
    noisyAttractiveness J x η i = ∑ j : Fin N, J i j * x j * η j * x i := by rfl

/-- `noisyAttractiveness J x η i` equals `pairAttractiveness J x (fun j ↦ η j * x j) i`. -/
theorem noisyAttractiveness_eq_pairAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (x η : Fin N → ℝ) (i : Fin N) :
    noisyAttractiveness J x η i = pairAttractiveness J x (fun j ↦ η j * x j) i := by
  rw [noisyAttractiveness_def, pairAttractiveness_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At `p = 1` (noiseless `η = fun _ ↦ 1`), `noisyAttractiveness` coincides with `neuronStability`.
-/
@[simp]
theorem noisyAttractiveness_one {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ)
    (i : Fin N) :
    noisyAttractiveness J x (fun _ ↦ 1) i = neuronStability J x i := by
  simp [noisyAttractiveness_def, neuronStability_def]

/-- Whenever binary noise `η` keeps `j ↦ η j * x j` within Hamming distance `R` of binary spin `x`,
`setAttractiveness J x (spinHammingBall x R) i ≤ noisyAttractiveness J x η i`. -/
theorem setAttractiveness_spinHammingBall_le_noisyAttractiveness {N : ℕ}
    (J : Matrix (Fin N) (Fin N) ℝ) {x η : Fin N → ℝ} (hx : IsBinarySpin x) (hη : IsBinarySpin η)
    {R : ℝ} (hR : spinHammingDist x (fun j ↦ η j * x j) ≤ R) (i : Fin N) :
    setAttractiveness J x (spinHammingBall x R) i ≤ noisyAttractiveness J x η i := by
  rw [noisyAttractiveness_eq_pairAttractiveness]
  exact setAttractiveness_le_pairAttractiveness_of_binarySpin J x
    (spinHammingBall_subset_isBinarySpin x R) ⟨hη.mul hx, hR⟩ i

/-- Exact finite-`N` Hamming distance of a binary-noise perturbation `i ↦ η i * x i` from binary
spin `x`: `spinHammingDist (fun i ↦ η i * x i) x = (1 / 2) * ∑ i, (1 - η i)`. -/
theorem spinHammingDist_mul_binarySpin {N : ℕ} {x η : Fin N → ℝ} (hx : IsBinarySpin x)
    (hη : IsBinarySpin η) :
    spinHammingDist (fun i ↦ η i * x i) x = (1 / 2 : ℝ) * ∑ i : Fin N, (1 - η i) := by
  rw [spinHammingDist_eq_half_sum_one_sub_mul (hη.mul hx) hx]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_assoc, hx.mul_self_eq_one i, mul_one]

/-- Exact finite-`N` initial overlap of a multiplicative perturbation `i ↦ η i * x i` with binary
spin `x`: `spinOverlap x (fun i ↦ η i * x i) = (1 / N) * ∑ i, η i`. -/
theorem spinOverlap_mul_binarySpin {N : ℕ} {x : Fin N → ℝ} (hx : IsBinarySpin x)
    (η : Fin N → ℝ) :
    spinOverlap x (fun i ↦ η i * x i) = (1 / (N : ℝ)) * ∑ i : Fin N, η i := by
  rw [spinOverlap_def]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_left_comm, hx.mul_self_eq_one i, mul_one]

/-- Large-`N` normalized Hamming radius under i.i.d. biased Rademacher perturbations `Rad(p)`:
`(N + 1 : ℝ)⁻¹ * spinHammingDist (fun i : Fin (N + 1) ↦ η i.val ω * x (N + 1) i) (x (N + 1))`
converges almost surely to `(1 - p) / 2` as `N → ∞`. -/
theorem tendsto_ae_spinHammingDist_of_iidBiasedRademacher {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {x : ∀ N : ℕ, Fin N → ℝ} (hx : ∀ N : ℕ, IsBinarySpin (x N))
    {η : ℕ → Ω → ℝ} {p : ℝ} (hη : IsIIDBiasedRademacher η p ν) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℝ)⁻¹) *
        spinHammingDist (fun i : Fin (N + 1) ↦ η i.val ω * x (N + 1) i) (x (N + 1)))
      atTop (𝓝 ((1 - p) / 2)) := by
  obtain ⟨_, hind, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  have hslln := hind.tendsto_ae_empiricalMean_biasedRademacher hlaw
  have hbin : ∀ᵐ ω ∂ν, ∀ k : ℕ, η k ω ∈ ({(-1 : ℝ), 1} : Set ℝ) :=
    ae_all_iff.mpr fun k ↦ ae_mem_pair_of_hasLaw_biasedRademacherMeasure (hlaw k)
  filter_upwards [hslln, hbin] with ω hω hωbin
  have hlim : Tendsto
      (fun N : ℕ ↦ (1 - ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), η i ω) / 2)
      atTop (𝓝 ((1 - p) / 2)) :=
    (tendsto_const_nhds.sub (hω.comp (tendsto_add_atTop_nat 1))).div_const 2
  refine hlim.congr fun N ↦ ?_
  have hηN : IsBinarySpin (fun i : Fin (N + 1) ↦ η i.val ω) := by
    rw [isBinarySpin_iff]; intro i; simpa using hωbin i.val
  rw [spinHammingDist_mul_binarySpin (hx (N + 1)) hηN, Fin.sum_univ_eq_sum_range
    (fun k ↦ 1 - η k ω) (N + 1), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  have hNpos : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hNpos]

/-- Large-`N` initial overlap `m^{(0)}(x) → p` under i.i.d. biased Rademacher perturbations
`Rad(p)`: `spinOverlap (x (N + 1)) (fun i : Fin (N + 1) ↦ η i.val ω * x (N + 1) i)` converges
almost surely to `p` as `N → ∞`. -/
theorem tendsto_ae_spinOverlap_of_iidBiasedRademacher {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {x : ∀ N : ℕ, Fin N → ℝ} (hx : ∀ N : ℕ, IsBinarySpin (x N))
    {η : ℕ → Ω → ℝ} {p : ℝ} (hη : IsIIDBiasedRademacher η p ν) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ ↦ spinOverlap (x (N + 1)) (fun i : Fin (N + 1) ↦ η i.val ω * x (N + 1) i))
      atTop (𝓝 p) := by
  obtain ⟨_, hind, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  filter_upwards [hind.tendsto_ae_empiricalMean_biasedRademacher hlaw] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  simp only [Function.comp_apply, spinOverlap_mul_binarySpin (hx (N + 1)),
    Fin.sum_univ_eq_sum_range (fun k ↦ η k ω) (N + 1), one_div, Nat.cast_add, Nat.cast_one]

end Papers.arxiv_2401_16114
