module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v2),
   https://arxiv.org/abs/2411.02694v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.NetworkBernoulli
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Influence Kernel Estimation by Variational Inequality and Gradient Descent on Networks

Formalization of finite-memory influence-kernel parametrization, lag-rearranged four-way tensor
representation, variational inequality (VI) and gradient descent (GD) vector fields, population VI
unbiasedness, exact negative log-likelihood gradient identity, intensity ratio boundedness, and
stationary and middle-chunk low-rank spatial-temporal kernel structures on networks from Sections
5.2 and 5.4 and Appendix D.1 of:

- Xiuyuan Cheng, Tingnan Gong, and Yao Xie, *"Point processes with event time uncertainty"*,
  `arXiv:2411.02694v2`.

## Main declarations

- **Lag-rearranged spatial-temporal kernel tensor**:
  `Papers.arxiv_2411_02694.networkRearrangedPsi`,
  `Papers.arxiv_2411_02694.paramOfNetworkPsi`,
  `Papers.arxiv_2411_02694.paramOfNetworkPsi_networkRearrangedPsi`,
  `Papers.arxiv_2411_02694.networkRearrangedPsi_paramOfNetworkPsi_of_supported`,
  `Papers.arxiv_2411_02694.networkKernelOfParam`,
  `Papers.arxiv_2411_02694.networkRearrangedPsi_eq_networkKernelOfParam`.
- **History features, parametrized intensities, and log-likelihood**:
  `Papers.arxiv_2411_02694.networkEta`,
  `Papers.arxiv_2411_02694.inner_networkEta_eq`,
  `Papers.arxiv_2411_02694.networkParamIntensity`,
  `Papers.arxiv_2411_02694.networkParamIntensity_eq_networkBernoulliIntensity`,
  `Papers.arxiv_2411_02694.totalNetworkParamIntensity`,
  `Papers.arxiv_2411_02694.networkTrajectoryLogLikelihood`,
  `Papers.arxiv_2411_02694.networkAvgLogLikelihood`.
- **Network VI loss, vector field, and unbiasedness**:
  `Papers.arxiv_2411_02694.networkVIL2Loss`,
  `Papers.arxiv_2411_02694.networkVIField`,
  `Papers.arxiv_2411_02694.networkVIField_eq_glmLink`,
  `Papers.arxiv_2411_02694.integral_networkVIField_eq_zero`.
- **Network GD vector field, exact MLE gradient, and ratio stability**:
  `Papers.arxiv_2411_02694.networkGDField`,
  `Papers.arxiv_2411_02694.hasGradientAt_neg_networkTrajectoryLogLikelihood`,
  `Papers.arxiv_2411_02694.networkGDField_eq_neg_gradient`,
  `Papers.arxiv_2411_02694.hasGradientAt_neg_networkAvgLogLikelihood`,
  `Papers.arxiv_2411_02694.networkParamIntensity_div_total_mem_Icc`.
- **Stationary and concatenated middle-chunk kernel structures & joint witness**:
  `Papers.arxiv_2411_02694.stationaryNetworkKernelVec`,
  `Papers.arxiv_2411_02694.stationaryNetworkParamVec`,
  `Papers.arxiv_2411_02694.stationaryNetworkXi`,
  `Papers.arxiv_2411_02694.networkParamIntensity_stationary_eq`,
  `Papers.arxiv_2411_02694.networkConcatPsi`,
  `Papers.arxiv_2411_02694.networkMiddleChunkRow`,
  `Papers.arxiv_2411_02694.networkMiddleChunkPsi`,
  `Papers.arxiv_2411_02694.networkMiddleChunkPsi_eq_submatrix`,
  `Papers.arxiv_2411_02694.forall_row_networkMiddleChunkPsi_exists_row`,
  `Papers.arxiv_2411_02694.rank_networkMiddleChunkPsi_le`,
  `Papers.arxiv_2411_02694.exists_networkModel_witness`.

## Source correspondence

Anchored to `arxiv_2026.tex`:
- Section 5.2, `\label{eq:def-Psi-tensor}`:
  `networkRearrangedPsi`, `paramOfNetworkPsi`, `paramOfNetworkPsi_networkRearrangedPsi`,
  `networkRearrangedPsi_paramOfNetworkPsi_of_supported`, `networkKernelOfParam`,
  `networkRearrangedPsi_eq_networkKernelOfParam`.
- Section 5.4,
  `\label{eq:lambdatm-z-graph}`: `networkEta`, `inner_networkEta_eq`, `networkParamIntensity`,
  `networkParamIntensity_eq_networkBernoulliIntensity`, `totalNetworkParamIntensity`,
  `networkTrajectoryLogLikelihood`, `networkTrajectoryLogLikelihood_eq`, `networkAvgLogLikelihood`.
- Section 5.4, `\label{eq:formula-Gtheta-graph}`: `networkVIL2Loss`, `networkVIField`,
  `networkVIField_eq_glmLink`, `integral_networkVIField_eq_zero`.
- Section 5.4, `\label{eq:expression-hatFm-graph}`: `networkGDField`,
  `hasGradientAt_neg_networkTrajectoryLogLikelihood`, `networkGDField_eq_neg_gradient`,
  `hasGradientAt_neg_networkAvgLogLikelihood`, `networkParamIntensity_div_total_mem_Icc`.
- Section 5.4 & Appendix D.1,
  `\label{apdx:algorithm:train-graph}`: `stationaryNetworkKernelVec`, `stationaryNetworkParamVec`,
  `stationaryNetworkXi`, `networkParamIntensity_stationary_eq`, `networkConcatPsi`,
  `networkMiddleChunkRow`, `networkMiddleChunkPsi`, `networkMiddleChunkPsi_eq_submatrix`,
  `forall_row_networkMiddleChunkPsi_exists_row`, `rank_networkMiddleChunkPsi_le`,
  `exists_networkModel_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02694

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Gradient Matrix

/-! ### 1. Spatial-Temporal Lag Tensor Reparameterization -/

section LagTensorReparam

/-- Embeds a finite-memory causal network kernel parameter vector
`z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)` into the four-way lag-rearranged tensor
`Ψ : Fin (N + N') → Fin N' → Fin V → Fin V → ℝ` supported on the causal estimable parallelogram
`N' ≤ r.1 + l.1 + 1 < N + N'`. -/
def networkRearrangedPsi {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (r : Fin (N + N')) (l : Fin N') (u' u : Fin V) : ℝ :=
  if h1 : N' ≤ r.1 + l.1 + 1 then
    if h2 : r.1 + l.1 + 1 < N + N' then
      z (⟨r.1 + l.1 + 1 - N', by omega⟩, l, u', u)
    else 0
  else 0

/-- Definitional unfolding of `networkRearrangedPsi`. -/
theorem networkRearrangedPsi_def {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (r : Fin (N + N')) (l : Fin N') (u' u : Fin V) :
    networkRearrangedPsi z r l u' u =
      if h1 : N' ≤ r.1 + l.1 + 1 then
        if h2 : r.1 + l.1 + 1 < N + N' then
          z (⟨r.1 + l.1 + 1 - N', by omega⟩, l, u', u)
        else 0
      else 0 := by
  unfold networkRearrangedPsi; rfl

@[simp]
theorem networkRearrangedPsi_apply {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (r : Fin (N + N')) (l : Fin N') (u' u : Fin V) :
    networkRearrangedPsi z r l u' u =
      if h1 : N' ≤ r.1 + l.1 + 1 then
        if h2 : r.1 + l.1 + 1 < N + N' then
          z (⟨r.1 + l.1 + 1 - N', by omega⟩, l, u', u)
        else 0
      else 0 := by
  unfold networkRearrangedPsi; rfl

/-- Extracts the `N * N' * V^2` causal finite-memory network kernel parameter vector in
`EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)` from a lag-rearranged four-way tensor `Ψ`. -/
noncomputable def paramOfNetworkPsi {N N' V : ℕ}
    (Ψ : Fin (N + N') → Fin N' → Fin V → Fin V → ℝ) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  WithLp.toLp 2 fun idx ↦
    Ψ ⟨(N' + idx.1.1) - (idx.2.1.1 + 1), by omega⟩ idx.2.1 idx.2.2.1 idx.2.2.2

/-- Definitional unfolding of `paramOfNetworkPsi`. -/
theorem paramOfNetworkPsi_def {N N' V : ℕ}
    (Ψ : Fin (N + N') → Fin N' → Fin V → Fin V → ℝ) :
    paramOfNetworkPsi Ψ =
      WithLp.toLp 2 fun idx ↦
        Ψ ⟨(N' + idx.1.1) - (idx.2.1.1 + 1), by omega⟩ idx.2.1 idx.2.2.1 idx.2.2.2 := by
  unfold paramOfNetworkPsi; rfl

@[simp]
theorem paramOfNetworkPsi_apply {N N' V : ℕ}
    (Ψ : Fin (N + N') → Fin N' → Fin V → Fin V → ℝ)
    (idx : Fin N × Fin N' × Fin V × Fin V) :
    paramOfNetworkPsi Ψ idx =
      Ψ ⟨(N' + idx.1.1) - (idx.2.1.1 + 1), by omega⟩ idx.2.1 idx.2.2.1 idx.2.2.2 := by
  unfold paramOfNetworkPsi; rfl

/-- Entry evaluation of `networkRearrangedPsi` at the causal source row corresponding to horizon
step `t : Fin N` and lag `l : Fin N'`. -/
theorem networkRearrangedPsi_causal_entry {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) (l : Fin N') (u' u : Fin V) :
    networkRearrangedPsi z ⟨(N' + t.1) - (l.1 + 1), by omega⟩ l u' u = z (t, l, u', u) := by
  have h1 : N' ≤ ((N' + t.1) - (l.1 + 1)) + l.1 + 1 := by omega
  have h2 : ((N' + t.1) - (l.1 + 1)) + l.1 + 1 < N + N' := by omega
  have hidx : (⟨((N' + t.1) - (l.1 + 1)) + l.1 + 1 - N', by omega⟩ : Fin N) = t :=
    Fin.ext (by dsimp only; omega)
  simp [networkRearrangedPsi_apply, h1, h2, hidx]

/-- `paramOfNetworkPsi` is a left inverse to `networkRearrangedPsi` on the full `N * N' * V^2`
network kernel parameter space. -/
@[simp]
theorem paramOfNetworkPsi_networkRearrangedPsi {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    paramOfNetworkPsi (networkRearrangedPsi z) = z := by
  ext ⟨t, l, u', u⟩
  exact networkRearrangedPsi_causal_entry z t l u' u

/-- `networkRearrangedPsi` and `paramOfNetworkPsi` form a bijection with four-way tensors `Ψ`
supported on the causal horizon parallelogram `N' ≤ r.1 + l.1 + 1 < N + N'`. -/
theorem networkRearrangedPsi_paramOfNetworkPsi_of_supported {N N' V : ℕ}
    (Ψ : Fin (N + N') → Fin N' → Fin V → Fin V → ℝ)
    (hsupp : ∀ (r : Fin (N + N')) (l : Fin N') (u' u : Fin V),
      ¬(N' ≤ r.1 + l.1 + 1 ∧ r.1 + l.1 + 1 < N + N') → Ψ r l u' u = 0) :
    networkRearrangedPsi (paramOfNetworkPsi Ψ) = Ψ := by
  ext r l u' u
  rw [networkRearrangedPsi_apply]
  by_cases h1 : N' ≤ r.1 + l.1 + 1
  · by_cases h2 : r.1 + l.1 + 1 < N + N'
    · simp only [h1, h2, ↓reduceDIte, paramOfNetworkPsi_apply]
      have hr : (⟨(N' + (r.1 + l.1 + 1 - N')) - (l.1 + 1), by omega⟩ : Fin (N + N')) = r :=
        Fin.ext (by dsimp only; omega)
      rw [hr]
    · simp only [h1, h2, ↓reduceDIte]
      exact (hsupp r l u' u fun h ↦ h2 h.2).symm
  · simp only [h1, ↓reduceDIte]
    exact (hsupp r l u' u fun h ↦ h1 h.1).symm

/-- Pairwise discrete influence kernel `K_{i, j}(u', u)` on the extended grid `Fin (N' + N)`
induced by the finite-memory causal parameter vector `z`. -/
def networkKernelOfParam {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (i j : Fin (N' + N)) (u' u : Fin V) : ℝ :=
  if hj : N' ≤ j.1 then
    if hij : i.1 < j.1 then
      if hlag : j.1 - i.1 ≤ N' then
        z (⟨j.1 - N', by omega⟩, ⟨j.1 - i.1 - 1, by omega⟩, u', u)
      else 0
    else 0
  else 0

/-- Definitional unfolding of `networkKernelOfParam`. -/
theorem networkKernelOfParam_def {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (i j : Fin (N' + N)) (u' u : Fin V) :
    networkKernelOfParam z i j u' u =
      if hj : N' ≤ j.1 then
        if hij : i.1 < j.1 then
          if hlag : j.1 - i.1 ≤ N' then
            z (⟨j.1 - N', by omega⟩, ⟨j.1 - i.1 - 1, by omega⟩, u', u)
          else 0
        else 0
      else 0 := by
  unfold networkKernelOfParam; rfl

/-- Rearranged lag relation `Ψ_{i, l}(u', u) = K_{i, i + l}(u', u)` for every source index `r` and
lag `l` whose target index `r.1 + l.1 + 1` lies within the extended grid `Fin (N' + N)`. -/
theorem networkRearrangedPsi_eq_networkKernelOfParam {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (r : Fin (N + N')) (l : Fin N') (u' u : Fin V)
    (hrl : r.1 + l.1 + 1 < N + N') :
    networkRearrangedPsi z r l u' u =
      networkKernelOfParam z ⟨r.1, by omega⟩ ⟨r.1 + l.1 + 1, by omega⟩ u' u := by
  rw [networkRearrangedPsi_apply, networkKernelOfParam_def]
  have hij : r.1 < r.1 + l.1 + 1 := by omega
  have hlag : (r.1 + l.1 + 1) - r.1 ≤ N' := by omega
  by_cases h1 : N' ≤ r.1 + l.1 + 1
  · simp only [h1, hrl, hij, hlag, ↓reduceDIte]
    have hl_eq : (⟨(r.1 + l.1 + 1) - r.1 - 1, by omega⟩ : Fin N') = l :=
      Fin.ext (by dsimp only; omega)
    rw [hl_eq]
  · simp only [h1, ↓reduceDIte]

end LagTensorReparam

/-! ### 2. History Features, Parametrized Intensities, and Log-Likelihood -/

section ParametrizedLikelihood

/-- History feature vector `η_{t, u}` in `EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)`
for horizon step `t : Fin N`, target node `u : Fin V`, and trajectory
`y : Fin (N' + N) → Option (Fin V)`. -/
noncomputable def networkEta {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V)) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  WithLp.toLp 2 fun idx ↦
    if idx.1 = t ∧ idx.2.2.2 = u then
      nodeIndicator (y ⟨(N' + t.1) - (idx.2.1.1 + 1), by omega⟩) idx.2.2.1
    else 0

/-- Definitional unfolding of `networkEta`. -/
theorem networkEta_def {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V)) :
    networkEta t u y =
      WithLp.toLp 2 fun idx ↦
        if idx.1 = t ∧ idx.2.2.2 = u then
          nodeIndicator (y ⟨(N' + t.1) - (idx.2.1.1 + 1), by omega⟩) idx.2.2.1
        else 0 := by
  unfold networkEta; rfl

@[simp]
theorem networkEta_apply {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V))
    (idx : Fin N × Fin N' × Fin V × Fin V) :
    networkEta t u y idx =
      if idx.1 = t ∧ idx.2.2.2 = u then
        nodeIndicator (y ⟨(N' + t.1) - (idx.2.1.1 + 1), by omega⟩) idx.2.2.1
      else 0 := by
  unfold networkEta; rfl

/-- Inner product `⟪η_{t, u}, z⟫` equals the causal kernel sum over lags `l : Fin N'` and source
nodes `u' : Fin V`. -/
theorem inner_networkEta_eq {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    inner ℝ (networkEta t u y) z =
      ∑ l : Fin N', ∑ u' : Fin V,
        nodeIndicator (y ⟨(N' + t.1) - (l.1 + 1), by omega⟩) u' * z (t, l, u', u) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, networkEta_apply]
  rw [Fintype.sum_prod_type]
  have h1 :
      (∑ t' : Fin N, ∑ p : Fin N' × Fin V × Fin V,
        z (t', p) *
          (if t' = t ∧ p.2.2 = u then
            nodeIndicator (y ⟨(N' + t.1) - (p.1.1 + 1), by omega⟩) p.2.1
          else 0)) =
      ∑ p : Fin N' × Fin V × Fin V,
        z (t, p) *
          (if p.2.2 = u then
            nodeIndicator (y ⟨(N' + t.1) - (p.1.1 + 1), by omega⟩) p.2.1
          else 0) := by
    have hite : ∀ t' : Fin N,
        (∑ p : Fin N' × Fin V × Fin V,
          z (t', p) *
            (if t' = t ∧ p.2.2 = u then
              nodeIndicator (y ⟨(N' + t.1) - (p.1.1 + 1), by omega⟩) p.2.1
            else 0)) =
        if t' = t then
          ∑ p : Fin N' × Fin V × Fin V,
            z (t', p) *
              (if p.2.2 = u then
                nodeIndicator (y ⟨(N' + t.1) - (p.1.1 + 1), by omega⟩) p.2.1
              else 0)
        else 0 := by
      intro t'
      split_ifs with ht'
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [ht']
      · simp [ht']
    simp_rw [hite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  have h2 :
      (∑ v : Fin V, z (t, l, u', v) *
        (if v = u then nodeIndicator (y ⟨(N' + t.1) - (l.1 + 1), by omega⟩) u' else 0)) =
      z (t, l, u', u) * nodeIndicator (y ⟨(N' + t.1) - (l.1 + 1), by omega⟩) u' := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h2, mul_comm]

/-- Parametrized node intensity `Λ_t[z](u) = μ u + ⟪η_{t, u}, z⟫` at horizon step `t : Fin N`
and node `u : Fin V`. -/
noncomputable def networkParamIntensity {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) (u : Fin V) : ℝ :=
  μ u + inner ℝ (networkEta t u y) z

/-- Definitional unfolding of `networkParamIntensity`. -/
theorem networkParamIntensity_def {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) (u : Fin V) :
    networkParamIntensity μ y z t u = μ u + inner ℝ (networkEta t u y) z := by
  unfold networkParamIntensity; rfl

/-- Equivalence between `networkParamIntensity` and `networkBernoulliIntensity` evaluated under
the finite-memory kernel `networkKernelOfParam z` at horizon index `N' + t.1`. -/
theorem networkParamIntensity_eq_networkBernoulliIntensity {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) (u : Fin V) :
    networkParamIntensity μ y z t u =
      networkBernoulliIntensity μ (networkKernelOfParam z) y ⟨N' + t.1, by omega⟩ u := by
  rw [networkParamIntensity_def, inner_networkEta_eq, networkBernoulliIntensity_def]
  congr 1
  let j : Fin (N' + N) := ⟨N' + t.1, by omega⟩
  have hj : N' ≤ j.1 := by dsimp [j]; omega
  let S : Finset (Fin (N' + N)) :=
    Finset.univ.filter (fun i : Fin (N' + N) ↦ i.1 < j.1 ∧ j.1 - i.1 ≤ N')
  have hsub : S ⊆ Finset.univ.filter (· < j) := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have hfilter :
      (∑ i ∈ Finset.univ.filter (· < j),
          ∑ u' : Fin V, nodeIndicator (y i) u' * networkKernelOfParam z i j u' u) =
      ∑ i ∈ S, ∑ u' : Fin V, nodeIndicator (y i) u' * networkKernelOfParam z i j u' u := by
    refine (Finset.sum_subset hsub ?_).symm
    intro i hilt hiS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hilt hiS
    have hlag : ¬(j.1 - i.1 ≤ N') := hiS hilt
    refine Finset.sum_eq_zero fun u' _ ↦ ?_
    simp [networkKernelOfParam_def, hj, show i.1 < j.1 from hilt, hlag]
  rw [show (⟨N' + t.1, _⟩ : Fin (N' + N)) = j from rfl, hfilter]
  refine Finset.sum_bij (fun (l : Fin N') _ ↦ (⟨(N' + t.1) - (l.1 + 1), by omega⟩ : Fin (N' + N)))
    (fun l _ ↦ ?_) (fun l₁ _ l₂ _ h ↦ ?_) (fun i hi ↦ ?_) (fun l _ ↦ ?_)
  · simp only [S, j, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have hval : (N' + t.1) - (l₁.1 + 1) = (N' + t.1) - (l₂.1 + 1) := Fin.ext_iff.mp h
    exact Fin.ext (by omega)
  · obtain ⟨hij, hlag⟩ := (Finset.mem_filter.mp hi).2
    have hj_val : j.1 = N' + t.1 := rfl
    refine ⟨⟨j.1 - i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp only; omega)
  · refine Finset.sum_congr rfl fun u' _ ↦ ?_
    congr 1
    have hij : (N' + t.1) - (l.1 + 1) < j.1 := by dsimp [j]; omega
    have hlag : j.1 - ((N' + t.1) - (l.1 + 1)) ≤ N' := by dsimp [j]; omega
    simp only [networkKernelOfParam_def, hj, hij, hlag, ↓reduceDIte]
    have ht_eq : (⟨j.1 - N', by omega⟩ : Fin N) = t := Fin.ext (by dsimp [j]; omega)
    have hl_eq : (⟨j.1 - ((N' + t.1) - (l.1 + 1)) - 1, by omega⟩ : Fin N') = l :=
      Fin.ext (by dsimp [j]; omega)
    rw [ht_eq, hl_eq]

/-- Total parametrized network intensity `Λ̄_t[z] = ∑_{u : Fin V} Λ_t[z](u)` at horizon step
`t : Fin N`. -/
noncomputable def totalNetworkParamIntensity {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) : ℝ :=
  ∑ u : Fin V, networkParamIntensity μ y z t u

/-- Definitional unfolding of `totalNetworkParamIntensity`. -/
theorem totalNetworkParamIntensity_def {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) :
    totalNetworkParamIntensity μ y z t = ∑ u : Fin V, networkParamIntensity μ y z t u := by
  unfold totalNetworkParamIntensity; rfl

@[simp]
theorem totalNetworkParamIntensity_apply {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) :
    totalNetworkParamIntensity μ y z t = ∑ u : Fin V, networkParamIntensity μ y z t u := by
  unfold totalNetworkParamIntensity; rfl

/-- Per-trajectory log-likelihood `ℓ[z]` on `y : Fin (N' + N) → Option (Fin V)` over the `N`
horizon steps under step size `h` and baseline intensity `μ`. -/
noncomputable def networkTrajectoryLogLikelihood {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) : ℝ :=
  networkBernoulliLogLikelihood h (networkParamIntensity μ y z)
    (fun t : Fin N ↦ y ⟨N' + t.1, by omega⟩)

/-- Definitional unfolding of `networkTrajectoryLogLikelihood`. -/
theorem networkTrajectoryLogLikelihood_def {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkTrajectoryLogLikelihood h μ y z =
      networkBernoulliLogLikelihood h (networkParamIntensity μ y z)
        (fun t : Fin N ↦ y ⟨N' + t.1, by omega⟩) := by
  unfold networkTrajectoryLogLikelihood; rfl

/-- Explicit expansion of `networkTrajectoryLogLikelihood` in terms of `networkParamIntensity`
and `totalNetworkParamIntensity`. -/
theorem networkTrajectoryLogLikelihood_eq {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkTrajectoryLogLikelihood h μ y z =
      ∑ t : Fin N,
        (anyEventIndicator (y ⟨N' + t.1, by omega⟩) *
            Real.log ((1 - Real.exp (-h * totalNetworkParamIntensity μ y z t)) *
              ∑ u : Fin V, nodeIndicator (y ⟨N' + t.1, by omega⟩) u *
                (networkParamIntensity μ y z t u / totalNetworkParamIntensity μ y z t)) -
          (1 - anyEventIndicator (y ⟨N' + t.1, by omega⟩)) * h *
            totalNetworkParamIntensity μ y z t) := by
  rw [networkTrajectoryLogLikelihood_def, networkBernoulliLogLikelihood_def]
  rfl

/-- Multi-trajectory empirical average log-likelihood `(1 / M) * ∑ m, ℓ^{(m)}[z]` across `M`
observed network trajectories. -/
noncomputable def networkAvgLogLikelihood {N N' V M : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (ys : Fin M → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, networkTrajectoryLogLikelihood h μ (ys m) z

/-- Definitional unfolding of `networkAvgLogLikelihood`. -/
theorem networkAvgLogLikelihood_def {N N' V M : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (ys : Fin M → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkAvgLogLikelihood h μ ys z =
      (1 / (M : ℝ)) * ∑ m : Fin M, networkTrajectoryLogLikelihood h μ (ys m) z := by
  unfold networkAvgLogLikelihood; rfl

end ParametrizedLikelihood

/-! ### 3. Variational Inequality Loss, Vector Field, and Unbiasedness -/

section NetworkVI

/-- Conceptual per-trajectory `L^2` variational inequality loss
`(1 / (2 * h)) * ∑ t, ∑ u, (Φ(h Λ_t[z])_u - y_t(u))^2`. -/
noncomputable def networkVIL2Loss {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) : ℝ :=
  (1 / (2 * h)) * ∑ t : Fin N, ∑ u : Fin V,
    (networkGLMLink (fun v ↦ h * networkParamIntensity μ y z t v) u -
      nodeIndicator (y ⟨N' + t.1, by omega⟩) u) ^ 2

/-- Definitional unfolding of `networkVIL2Loss`. -/
theorem networkVIL2Loss_def {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkVIL2Loss h μ y z =
      (1 / (2 * h)) * ∑ t : Fin N, ∑ u : Fin V,
        (networkGLMLink (fun v ↦ h * networkParamIntensity μ y z t v) u -
          nodeIndicator (y ⟨N' + t.1, by omega⟩) u) ^ 2 := by
  unfold networkVIL2Loss; rfl

/-- Nonnegativity of `networkVIL2Loss` for `0 ≤ h`. -/
theorem networkVIL2Loss_nonneg {N N' V : ℕ} {h : ℝ} (hh : 0 ≤ h) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    0 ≤ networkVIL2Loss h μ y z := by
  rw [networkVIL2Loss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Per-trajectory variational inequality (VI) vector field `Ĝ[z]` on
`EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)`. -/
noncomputable def networkVIField {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  ∑ t : Fin N, ∑ u : Fin V,
    (networkGLMLink (fun v ↦ h * networkParamIntensity μ y z t v) u -
      nodeIndicator (y ⟨N' + t.1, by omega⟩) u) • networkEta t u y

/-- Definitional unfolding of `networkVIField`. -/
theorem networkVIField_def {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkVIField h μ y z =
      ∑ t : Fin N, ∑ u : Fin V,
        (networkGLMLink (fun v ↦ h * networkParamIntensity μ y z t v) u -
          nodeIndicator (y ⟨N' + t.1, by omega⟩) u) • networkEta t u y := by
  unfold networkVIField; rfl

/-- Factored scalar-link representation of `networkVIField` whenever `h ≠ 0`:
each link coordinate `Φ(h Λ_t[z])_u` equals `φ(h Λ̄_t[z]) * (Λ_t[z](u) / Λ̄_t[z])`. -/
theorem networkVIField_eq_glmLink {N N' V : ℕ} {h : ℝ} (hh : h ≠ 0) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkVIField h μ y z =
      ∑ t : Fin N, ∑ u : Fin V,
        (glmLink (h * totalNetworkParamIntensity μ y z t) *
            (networkParamIntensity μ y z t u / totalNetworkParamIntensity μ y z t) -
          nodeIndicator (y ⟨N' + t.1, by omega⟩) u) • networkEta t u y := by
  rw [networkVIField_def]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [networkGLMLink_smul_eq_glmLink_mul hh (networkParamIntensity μ y z t) u,
    totalNetworkParamIntensity_def]

private lemma networkEta_historyAdapted {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (idx : Fin N × Fin N' × Fin V × Fin V) :
    ∀ y y' : Fin (N' + N) → Option (Fin V),
      (∀ i : Fin (N' + N), i < ⟨N' + t.1, by omega⟩ → y i = y' i) →
      networkEta t u y idx = networkEta t u y' idx := by
  intro y y' hagree
  simp only [networkEta_apply]
  split_ifs
  · have hlt : (⟨(N' + t.1) - (idx.2.1.1 + 1), by omega⟩ : Fin (N' + N)) <
        ⟨N' + t.1, by omega⟩ := by
      simp only [Fin.mk_lt_mk]
      omega
    rw [hagree _ hlt]
  · rfl

/-- Population unbiasedness of the network VI vector field at the true kernel `zStar`:
`∫ y, networkVIField h μ y zStar ∂P = 0` under the generative spatial-temporal Bernoulli
process measure `P`. -/
theorem integral_networkVIField_eq_zero {N N' V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (μ : Fin V → ℝ) (zStar : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (Λtrue : (s : Fin (N' + N)) → (Fin (N' + N) → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (s : Fin (N' + N)) (y y' : Fin (N' + N) → Option (Fin V)),
      (∀ i : Fin (N' + N), i < s → y i = y' i) → Λtrue s y = Λtrue s y')
    (hpos : ∀ (s : Fin (N' + N)) (y : Fin (N' + N) → Option (Fin V)) (u : Fin V),
      0 < Λtrue s y u)
    (htrue : ∀ (t : Fin N) (y : Fin (N' + N) → Option (Fin V)) (u : Fin V),
      Λtrue ⟨N' + t.1, by omega⟩ y u = networkParamIntensity μ y zStar t u) :
    ∫ y, networkVIField h μ y zStar ∂(networkBernoulliMeasure hV hh Λtrue hadapt hpos) = 0 := by
  let P := networkBernoulliMeasure hV hh Λtrue hadapt hpos
  simp_rw [networkVIField_def]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun _ _ ↦ integrable_of_optionTrajectory P _)]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun _ _ ↦ integrable_of_optionTrajectory P _)]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  let tIdx : Fin (N' + N) := ⟨N' + t.1, by omega⟩
  let f : (Fin (N' + N) → Option (Fin V)) → ℝ := fun y ↦ nodeIndicator (y tIdx) u
  let g : (Fin (N' + N) → Option (Fin V)) → ℝ :=
    fun y ↦ networkGLMLink (fun v ↦ h * networkParamIntensity μ y zStar t v) u
  have hce : P[f | networkHistoryFiltration (N' + N) V tIdx] =ᵐ[P] g := by
    have hraw := (condExp_networkBernoulli_eq_link hV hh Λtrue hadapt hpos tIdx u).2
    refine hraw.trans (EventuallyEq.of_eq (funext fun y ↦ ?_))
    simp only [g, tIdx, htrue t y]
  ext idx
  simp only [PiLp.zero_apply]
  let coord : (Fin (N' + N) → Option (Fin V)) → ℝ := fun y ↦ networkEta t u y idx
  have hcoord_smeas :
      @StronglyMeasurable (Fin (N' + N) → Option (Fin V)) ℝ _
        (networkHistoryFiltration (N' + N) V tIdx) coord :=
    stronglyMeasurable_of_historyAdapted (networkEta_historyAdapted t u idx)
  have hmul_ce :
      P[fun y ↦ coord y * f y | networkHistoryFiltration (N' + N) V tIdx] =ᵐ[P]
        fun y ↦ coord y * g y := by
    have h1 :
        P[fun y ↦ coord y * f y | networkHistoryFiltration (N' + N) V tIdx] =ᵐ[P]
          fun y ↦ coord y * P[f | networkHistoryFiltration (N' + N) V tIdx] y :=
      MeasureTheory.condExp_mul_of_stronglyMeasurable_left hcoord_smeas
        (integrable_of_optionTrajectory P _) (integrable_of_optionTrajectory P f)
    refine h1.trans ?_
    filter_upwards [hce] with y hy
    rw [hy]
  have hint_eq : (∫ y, coord y * f y ∂P) = ∫ y, coord y * g y ∂P := by
    calc
      (∫ y, coord y * f y ∂P) =
          ∫ y, P[fun y ↦ coord y * f y | networkHistoryFiltration (N' + N) V tIdx] y ∂P :=
        (MeasureTheory.integral_condExp (networkHistoryFiltration_le (N' + N) V tIdx)).symm
      _ = ∫ y, coord y * g y ∂P := MeasureTheory.integral_congr_ae hmul_ce
  let projIdx : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj idx).comp
      (EuclideanSpace.equiv (Fin N × Fin N' × Fin V × Fin V) ℝ).toContinuousLinearMap
  have hcoord_int :
      (∫ y, (g y - f y) • networkEta t u y ∂P) idx =
        ∫ y, (g y - f y) * coord y ∂P :=
    (projIdx.integral_comp_comm (integrable_of_optionTrajectory P _)).symm
  rw [hcoord_int]
  calc
    (∫ y, (g y - f y) * coord y ∂P)
        = ∫ y, (coord y * g y - coord y * f y) ∂P := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          ring
    _ = (∫ y, coord y * g y ∂P) - ∫ y, coord y * f y ∂P :=
          MeasureTheory.integral_sub (integrable_of_optionTrajectory P _)
            (integrable_of_optionTrajectory P _)
    _ = 0 := by rw [hint_eq, sub_self]

end NetworkVI

/-! ### 4. Gradient Descent Field, Exact Gradient Identity, and Ratio Bound -/

section NetworkGD

/-- Per-trajectory gradient descent (GD) vector field `F̂(z)` for the negative network
log-likelihood `-ℓ[z]` on `EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)`. -/
noncomputable def networkGDField {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  ∑ t : Fin N, ∑ u : Fin V,
    (h * (glmLink (h * totalNetworkParamIntensity μ y z t) -
          anyEventIndicator (y ⟨N' + t.1, by omega⟩)) /
        glmLink (h * totalNetworkParamIntensity μ y z t) +
      anyEventIndicator (y ⟨N' + t.1, by omega⟩) / totalNetworkParamIntensity μ y z t -
      nodeIndicator (y ⟨N' + t.1, by omega⟩) u / networkParamIntensity μ y z t u) •
      networkEta t u y

/-- Definitional unfolding of `networkGDField`. -/
theorem networkGDField_def {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkGDField h μ y z =
      ∑ t : Fin N, ∑ u : Fin V,
        (h * (glmLink (h * totalNetworkParamIntensity μ y z t) -
              anyEventIndicator (y ⟨N' + t.1, by omega⟩)) /
            glmLink (h * totalNetworkParamIntensity μ y z t) +
          anyEventIndicator (y ⟨N' + t.1, by omega⟩) / totalNetworkParamIntensity μ y z t -
          nodeIndicator (y ⟨N' + t.1, by omega⟩) u / networkParamIntensity μ y z t u) •
          networkEta t u y := by
  unfold networkGDField; rfl

private lemma hasFDerivAt_finset_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} {A : ι → E → F}
    {A' : ι → E →L[ℝ] F} {z : E} (h : ∀ i ∈ s, HasFDerivAt (A i) (A' i) z) :
    HasFDerivAt (fun z' ↦ ∑ i ∈ s, A i z') (∑ i ∈ s, A' i) z := by
  have hsum := HasFDerivAt.sum h
  have hfn : (∑ i ∈ s, A i) = fun z' ↦ ∑ i ∈ s, A i z' := by ext z'; simp
  rwa [hfn] at hsum

private lemma hasFDerivAt_networkParamIntensity {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) (u : Fin V) :
    HasFDerivAt (fun z' ↦ networkParamIntensity μ y z' t u)
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (networkEta t u y)) z := by
  let L := InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (networkEta t u y)
  have hsum : HasFDerivAt (fun z' ↦ μ u + inner ℝ (networkEta t u y) z') (0 + L) z :=
    (hasFDerivAt_const (μ u) z).add L.hasFDerivAt
  rwa [zero_add] at hsum

private lemma hasFDerivAt_totalNetworkParamIntensity {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) :
    HasFDerivAt (fun z' ↦ totalNetworkParamIntensity μ y z' t)
      (∑ u : Fin V, InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (networkEta t u y)) z :=
  hasFDerivAt_finset_sum fun u _ ↦ hasFDerivAt_networkParamIntensity μ y z t u

private lemma glmLink_pos {x : ℝ} (hx : 0 < x) : 0 < glmLink x := by
  rw [glmLink_apply]
  have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma hasDerivAt_neg_log_one_sub_exp {h B : ℝ} (hh : 0 < h) (hB : 0 < B) :
    HasDerivAt (fun v ↦ -Real.log (1 - Real.exp (-h * v)))
      (h * (glmLink (h * B) - 1) / glmLink (h * B)) B := by
  have hhB : 0 < h * B := mul_pos hh hB
  have hφ_pos : 0 < glmLink (h * B) := glmLink_pos hhB
  have hφ_eq : 1 - Real.exp (-h * B) = glmLink (h * B) := by rw [glmLink_apply, neg_mul]
  have hlin : HasDerivAt (fun v ↦ -h * v) (-h) B :=
    ((hasDerivAt_id B).const_mul (-h)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun v ↦ 1 - Real.exp (-h * v)) (h * Real.exp (-h * B)) B :=
    ((hasDerivAt_const B (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
  have hlog : HasDerivAt (fun v ↦ -Real.log (1 - Real.exp (-h * v)))
      (-((h * Real.exp (-h * B)) / (1 - Real.exp (-h * B)))) B :=
    (hexp.log (by linarith [hφ_pos, hφ_eq])).neg
  refine hlog.congr_deriv ?_
  rw [hφ_eq, glmLink_apply, neg_mul]
  have hne : 1 - Real.exp (-h * B) ≠ 0 := by linarith [hφ_pos, hφ_eq]
  field_simp [hne]
  ring

/-- Whenever `0 < h` and every horizon node intensity `networkParamIntensity μ y z t u` is strictly
positive, the negative per-trajectory log-likelihood `-networkTrajectoryLogLikelihood h μ y` has
gradient `networkGDField h μ y z` at `z`. -/
theorem hasGradientAt_neg_networkTrajectoryLogLikelihood {N N' V : ℕ} {h : ℝ} (hh : 0 < h)
    (μ : Fin V → ℝ) (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (hpos : ∀ (t : Fin N) (u : Fin V), 0 < networkParamIntensity μ y z t u) :
    HasGradientAt (fun z' ↦ -networkTrajectoryLogLikelihood h μ y z')
      (networkGDField h μ y z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
  have hrew : (fun z' ↦ -networkTrajectoryLogLikelihood h μ y z') =
      fun z' ↦ ∑ t : Fin N,
        ((1 - anyEventIndicator (y ⟨N' + t.1, by omega⟩)) * h *
            totalNetworkParamIntensity μ y z' t -
          anyEventIndicator (y ⟨N' + t.1, by omega⟩) *
            Real.log ((1 - Real.exp (-h * totalNetworkParamIntensity μ y z' t)) *
              ∑ u : Fin V, nodeIndicator (y ⟨N' + t.1, by omega⟩) u *
                (networkParamIntensity μ y z' t u / totalNetworkParamIntensity μ y z' t))) := by
    ext z'
    rw [networkTrajectoryLogLikelihood_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hrew, networkGDField_def, map_sum D]
  refine hasFDerivAt_finset_sum fun t _ ↦ ?_
  rw [map_sum D]
  cases hy : y ⟨N' + t.1, by omega⟩ with
  | none =>
    have hterm_eq :
        (fun z' : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) ↦
          (1 - anyEventIndicator (none : Option (Fin V))) * h *
              totalNetworkParamIntensity μ y z' t -
            anyEventIndicator (none : Option (Fin V)) *
              Real.log ((1 - Real.exp (-h * totalNetworkParamIntensity μ y z' t)) *
                ∑ u : Fin V, nodeIndicator (none : Option (Fin V)) u *
                  (networkParamIntensity μ y z' t u / totalNetworkParamIntensity μ y z' t))) =
        fun z' ↦ ∑ u : Fin V, h * networkParamIntensity μ y z' t u := by
      ext z'
      simp only [anyEventIndicator_none, sub_zero, one_mul, zero_mul,
        totalNetworkParamIntensity_def, Finset.mul_sum]
    rw [hterm_eq]
    refine hasFDerivAt_finset_sum fun u _ ↦ ?_
    have hbar_pos : 0 < totalNetworkParamIntensity μ y z t :=
      Finset.sum_pos (fun v _ ↦ hpos t v) ⟨u, Finset.mem_univ u⟩
    have hφ_ne : glmLink (h * totalNetworkParamIntensity μ y z t) ≠ 0 :=
      (glmLink_pos (mul_pos hh hbar_pos)).ne'
    have hcoeff :
        h * (glmLink (h * totalNetworkParamIntensity μ y z t) -
              anyEventIndicator (none : Option (Fin V))) /
            glmLink (h * totalNetworkParamIntensity μ y z t) +
          anyEventIndicator (none : Option (Fin V)) / totalNetworkParamIntensity μ y z t -
          nodeIndicator (none : Option (Fin V)) u / networkParamIntensity μ y z t u = h := by
      simp only [anyEventIndicator_none, nodeIndicator_none, sub_zero, zero_div, add_zero]
      exact mul_div_cancel_right₀ h hφ_ne
    rw [hcoeff, map_smul D]
    exact (hasFDerivAt_networkParamIntensity μ y z t u).const_mul h
  | some u₀ =>
    have hbar_pos : 0 < totalNetworkParamIntensity μ y z t :=
      Finset.sum_pos (fun v _ ↦ hpos t v) ⟨u₀, Finset.mem_univ u₀⟩
    have hev_pos :
        ∀ᶠ z' : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) in 𝓝 z,
          ∀ v : Fin V, 0 < networkParamIntensity μ y z' t v := by
      rw [Filter.eventually_all]
      intro v
      exact (hasFDerivAt_networkParamIntensity μ y z t v).continuousAt.eventually
        (Ioi_mem_nhds (hpos t v))
    have hA := (hasDerivAt_neg_log_one_sub_exp hh hbar_pos).comp_hasFDerivAt z
      (hasFDerivAt_totalNetworkParamIntensity μ y z t)
    have hB := (Real.hasDerivAt_log hbar_pos.ne').comp_hasFDerivAt z
      (hasFDerivAt_totalNetworkParamIntensity μ y z t)
    have hC := (Real.hasDerivAt_log (hpos t u₀).ne').comp_hasFDerivAt z
      (hasFDerivAt_networkParamIntensity μ y z t u₀)
    have hABC_raw := (hA.add hB).sub hC
    have hev_eq :
        (fun z' : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) ↦
          (1 - anyEventIndicator (some u₀)) * h *
              totalNetworkParamIntensity μ y z' t -
            anyEventIndicator (some u₀) *
              Real.log ((1 - Real.exp (-h * totalNetworkParamIntensity μ y z' t)) *
                ∑ u : Fin V, nodeIndicator (some u₀) u *
                  (networkParamIntensity μ y z' t u / totalNetworkParamIntensity μ y z' t))) =ᶠ[𝓝 z]
        (((fun v ↦ -Real.log (1 - Real.exp (-h * v))) ∘
              fun z' ↦ totalNetworkParamIntensity μ y z' t) +
            (Real.log ∘ fun z' ↦ totalNetworkParamIntensity μ y z' t)) -
          (Real.log ∘ fun z' ↦ networkParamIntensity μ y z' t u₀) := by
      filter_upwards [hev_pos] with z' hz'
      dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
      have hbar_z' : 0 < totalNetworkParamIntensity μ y z' t :=
        Finset.sum_pos (fun v _ ↦ hz' v) ⟨u₀, Finset.mem_univ u₀⟩
      have hexp_z' : 0 < 1 - Real.exp (-h * totalNetworkParamIntensity μ y z' t) := by
        simpa [glmLink_apply, neg_mul] using glmLink_pos (mul_pos hh hbar_z')
      have hu₀_z' : 0 < networkParamIntensity μ y z' t u₀ := hz' u₀
      have hsum_ind :
          (∑ u : Fin V, nodeIndicator (some u₀) u *
              (networkParamIntensity μ y z' t u / totalNetworkParamIntensity μ y z' t)) =
            networkParamIntensity μ y z' t u₀ / totalNetworkParamIntensity μ y z' t := by
        simp only [nodeIndicator_some, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      simp only [anyEventIndicator_some, sub_self, zero_mul, one_mul, zero_sub, hsum_ind]
      rw [Real.log_mul hexp_z'.ne' (div_pos hu₀_z' hbar_z').ne',
        Real.log_div hu₀_z'.ne' hbar_z'.ne']
      ring
    have hABC := hABC_raw.congr_of_eventuallyEq hev_eq
    have hderiv_eq :
        ((h * (glmLink (h * totalNetworkParamIntensity μ y z t) - 1) /
              glmLink (h * totalNetworkParamIntensity μ y z t)) •
            ∑ u : Fin V, D (networkEta t u y) +
          (totalNetworkParamIntensity μ y z t)⁻¹ • ∑ u : Fin V, D (networkEta t u y) -
          (networkParamIntensity μ y z t u₀)⁻¹ • D (networkEta t u₀ y)) =
        ∑ u : Fin V,
          D ((h * (glmLink (h * totalNetworkParamIntensity μ y z t) -
                  anyEventIndicator (some u₀)) /
                glmLink (h * totalNetworkParamIntensity μ y z t) +
              anyEventIndicator (some u₀) / totalNetworkParamIntensity μ y z t -
              nodeIndicator (some u₀) u / networkParamIntensity μ y z t u) •
              networkEta t u y) := by
      have hC_sum :
          (networkParamIntensity μ y z t u₀)⁻¹ • D (networkEta t u₀ y) =
            ∑ u : Fin V,
              (nodeIndicator (some u₀) u / networkParamIntensity μ y z t u) •
                D (networkEta t u y) := by
        simp only [nodeIndicator_some, ite_div, zero_div, ite_smul, zero_smul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_div]
      rw [hC_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [anyEventIndicator_some, map_smul D, one_div]
      rw [← add_smul, ← sub_smul]
    rwa [← hderiv_eq]

/-- Exact gradient identity `∇ (-ℓ)(z) = networkGDField h μ y z` whenever `0 < h` and all horizon
node intensities `Λ_t[z](u)` are strictly positive. -/
theorem networkGDField_eq_neg_gradient {N N' V : ℕ} {h : ℝ} (hh : 0 < h)
    (μ : Fin V → ℝ) (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (hpos : ∀ (t : Fin N) (u : Fin V), 0 < networkParamIntensity μ y z t u) :
    ∇ (fun z' ↦ -networkTrajectoryLogLikelihood h μ y z') z = networkGDField h μ y z :=
  (hasGradientAt_neg_networkTrajectoryLogLikelihood hh μ y z hpos).gradient

/-- Gradient of the multi-trajectory empirical negative log-likelihood
`-networkAvgLogLikelihood h μ ys` equals the trajectory average of `networkGDField`. -/
theorem hasGradientAt_neg_networkAvgLogLikelihood {N N' V M : ℕ} {h : ℝ} (hh : 0 < h)
    (μ : Fin V → ℝ) (ys : Fin M → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (hpos : ∀ (m : Fin M) (t : Fin N) (u : Fin V), 0 < networkParamIntensity μ (ys m) z t u) :
    HasGradientAt (fun z' ↦ -networkAvgLogLikelihood h μ ys z')
      ((1 / (M : ℝ)) • ∑ m : Fin M, networkGDField h μ (ys m) z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
  have hrew : (fun z' ↦ -networkAvgLogLikelihood h μ ys z') =
      fun z' ↦ (1 / (M : ℝ)) * ∑ m : Fin M, (-networkTrajectoryLogLikelihood h μ (ys m) z') := by
    ext z'; simp [networkAvgLogLikelihood_def, Finset.sum_neg_distrib]
  rw [hrew, map_smul D, map_sum D]
  exact (hasFDerivAt_finset_sum (s := Finset.univ) fun m _ ↦
    (hasGradientAt_neg_networkTrajectoryLogLikelihood hh μ (ys m) z
      (hpos m)).hasFDerivAt).const_mul (1 / (M : ℝ))

private theorem networkIntensityRatio_mem_Icc {V : ℕ} {Λ : Fin V → ℝ}
    (hnonneg : ∀ v : Fin V, 0 ≤ Λ v) (hsum : 0 < ∑ v : Fin V, Λ v) (u : Fin V) :
    Λ u / (∑ v : Fin V, Λ v) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (hnonneg u) hsum.le,
    (div_le_one hsum).mpr (Finset.single_le_sum (fun v _ ↦ hnonneg v) (Finset.mem_univ u))⟩

/-- Uniform `[0, 1]` boundedness of the normalized node intensity ratios
`networkParamIntensity μ y z t u / totalNetworkParamIntensity μ y z t` whenever node intensities are
nonnegative and the total intensity is strictly positive. -/
theorem networkParamIntensity_div_total_mem_Icc {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (t : Fin N) (hnonneg : ∀ v : Fin V, 0 ≤ networkParamIntensity μ y z t v)
    (hsum : 0 < totalNetworkParamIntensity μ y z t) (u : Fin V) :
    networkParamIntensity μ y z t u / totalNetworkParamIntensity μ y z t ∈ Set.Icc (0 : ℝ) 1 :=
  networkIntensityRatio_mem_Icc hnonneg hsum u

end NetworkGD

/-! ### 5. Stationary and Concatenated Middle-Chunk Spatial-Temporal Kernel Structures -/

section SpecialKernelStructures

/-- Embeds a time-stationary spatial-temporal lag kernel `ψ : Fin N' → Fin V → Fin V → ℝ`
(`N' * V^2` parameters) into the full `N * N' * V^2` causal parameter space via
`z (t, l, u', u) = ψ l u' u`. -/
noncomputable def stationaryNetworkKernelVec {N N' V : ℕ}
    (ψ : Fin N' → Fin V → Fin V → ℝ) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  WithLp.toLp 2 fun idx ↦ ψ idx.2.1 idx.2.2.1 idx.2.2.2

/-- Definitional unfolding of `stationaryNetworkKernelVec`. -/
theorem stationaryNetworkKernelVec_def {N N' V : ℕ}
    (ψ : Fin N' → Fin V → Fin V → ℝ) :
    stationaryNetworkKernelVec (N := N) ψ =
      WithLp.toLp 2 fun idx ↦ ψ idx.2.1 idx.2.2.1 idx.2.2.2 := by
  unfold stationaryNetworkKernelVec; rfl

@[simp]
theorem stationaryNetworkKernelVec_apply {N N' V : ℕ}
    (ψ : Fin N' → Fin V → Fin V → ℝ)
    (idx : Fin N × Fin N' × Fin V × Fin V) :
    stationaryNetworkKernelVec (N := N) ψ idx = ψ idx.2.1 idx.2.2.1 idx.2.2.2 := by
  unfold stationaryNetworkKernelVec; rfl

/-- On every entry `(r, l)` inside the causal estimable parallelogram, the lag-rearranged tensor
`networkRearrangedPsi` of `stationaryNetworkKernelVec ψ` is independent of the time row `r` and
equals `ψ l u' u`. -/
theorem networkRearrangedPsi_stationaryNetworkKernelVec {N N' V : ℕ}
    (ψ : Fin N' → Fin V → Fin V → ℝ)
    (r : Fin (N + N')) (l : Fin N') (u' u : Fin V)
    (h1 : N' ≤ r.1 + l.1 + 1) (h2 : r.1 + l.1 + 1 < N + N') :
    networkRearrangedPsi (stationaryNetworkKernelVec (N := N) ψ) r l u' u = ψ l u' u := by
  simp [networkRearrangedPsi_apply, h1, h2]

/-- Vector representation of a stationary network kernel `ψ : Fin N' → Fin V → Fin V → ℝ` in the
reduced `N' * V^2`-dimensional parameter space `EuclideanSpace ℝ (Fin N' × Fin V × Fin V)`. -/
noncomputable def stationaryNetworkParamVec {N' V : ℕ}
    (ψ : Fin N' → Fin V → Fin V → ℝ) :
    EuclideanSpace ℝ (Fin N' × Fin V × Fin V) :=
  WithLp.toLp 2 fun p ↦ ψ p.1 p.2.1 p.2.2

/-- Definitional unfolding of `stationaryNetworkParamVec`. -/
theorem stationaryNetworkParamVec_def {N' V : ℕ}
    (ψ : Fin N' → Fin V → Fin V → ℝ) :
    stationaryNetworkParamVec ψ = WithLp.toLp 2 fun p ↦ ψ p.1 p.2.1 p.2.2 := by
  unfold stationaryNetworkParamVec; rfl

@[simp]
theorem stationaryNetworkParamVec_apply {N' V : ℕ}
    (ψ : Fin N' → Fin V → Fin V → ℝ)
    (p : Fin N' × Fin V × Fin V) :
    stationaryNetworkParamVec ψ p = ψ p.1 p.2.1 p.2.2 := by
  unfold stationaryNetworkParamVec; rfl

/-- Reduced `N' * V^2`-dimensional stationary history feature vector `ξ_{t, u}` in
`EuclideanSpace ℝ (Fin N' × Fin V × Fin V)` for horizon step `t : Fin N` and node `u : Fin V`. -/
noncomputable def stationaryNetworkXi {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V)) :
    EuclideanSpace ℝ (Fin N' × Fin V × Fin V) :=
  WithLp.toLp 2 fun p ↦
    if p.2.2 = u then
      nodeIndicator (y ⟨(N' + t.1) - (p.1.1 + 1), by omega⟩) p.2.1
    else 0

/-- Definitional unfolding of `stationaryNetworkXi`. -/
theorem stationaryNetworkXi_def {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V)) :
    stationaryNetworkXi t u y =
      WithLp.toLp 2 fun p ↦
        if p.2.2 = u then
          nodeIndicator (y ⟨(N' + t.1) - (p.1.1 + 1), by omega⟩) p.2.1
        else 0 := by
  unfold stationaryNetworkXi; rfl

@[simp]
theorem stationaryNetworkXi_apply {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V))
    (p : Fin N' × Fin V × Fin V) :
    stationaryNetworkXi t u y p =
      if p.2.2 = u then
        nodeIndicator (y ⟨(N' + t.1) - (p.1.1 + 1), by omega⟩) p.2.1
      else 0 := by
  unfold stationaryNetworkXi; rfl

/-- Inner product `⟪ξ_{t, u}, ψVec⟫` in `ℝ^{N' V^2}` equals the stationary lag-kernel sum. -/
theorem inner_stationaryNetworkXi_eq {N N' V : ℕ} (t : Fin N) (u : Fin V)
    (y : Fin (N' + N) → Option (Fin V))
    (ψ : Fin N' → Fin V → Fin V → ℝ) :
    inner ℝ (stationaryNetworkXi t u y) (stationaryNetworkParamVec ψ) =
      ∑ l : Fin N', ∑ u' : Fin V,
        nodeIndicator (y ⟨(N' + t.1) - (l.1 + 1), by omega⟩) u' * ψ l u' u := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, stationaryNetworkXi_apply,
    stationaryNetworkParamVec_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  have hsum :
      (∑ v : Fin V, ψ l u' v *
        (if v = u then nodeIndicator (y ⟨(N' + t.1) - (l.1 + 1), by omega⟩) u' else 0)) =
      ψ l u' u * nodeIndicator (y ⟨(N' + t.1) - (l.1 + 1), by omega⟩) u' := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, mul_comm]

/-- Stationary intensity reduction: `Λ_t[stationaryNetworkKernelVec ψ](u)` equals
`μ u + ⟪stationaryNetworkXi t u y, stationaryNetworkParamVec ψ⟫` on the reduced `N' * V^2`
parameter space. -/
theorem networkParamIntensity_stationary_eq {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (ψ : Fin N' → Fin V → Fin V → ℝ)
    (t : Fin N) (u : Fin V) :
    networkParamIntensity μ y (stationaryNetworkKernelVec (N := N) ψ) t u =
      μ u + inner ℝ (stationaryNetworkXi t u y) (stationaryNetworkParamVec ψ) := by
  rw [networkParamIntensity_def, inner_networkEta_eq, inner_stationaryNetworkXi_eq]
  rfl

private lemma pos_left_of_lt_mul {m n k : ℕ} (hk : k < m * n) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hk
  · exact hm

private lemma pos_of_lt_mul_sq {m V k : ℕ} (hk : k < m * (V * V)) : 0 < V := by
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · simp at hk
  · exact hV

/-- Intra-block time row index `k.1 % M` extracted from a stacked row `k : Fin (M * (V * V))`. -/
def networkConcatTimeRow {M V : ℕ} (k : Fin (M * (V * V))) : Fin M :=
  ⟨k.1 % M, Nat.mod_lt k.1 (pos_left_of_lt_mul k.2)⟩

@[simp]
theorem networkConcatTimeRow_val {M V : ℕ} (k : Fin (M * (V * V))) :
    (networkConcatTimeRow k).1 = k.1 % M := by
  unfold networkConcatTimeRow; rfl

/-- Source node index `(k.1 / M) / V` extracted from a stacked row `k : Fin (M * (V * V))`. -/
def networkConcatSourceNode {M V : ℕ} (k : Fin (M * (V * V))) : Fin V :=
  ⟨(k.1 / M) / V, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul k.2)⟩

@[simp]
theorem networkConcatSourceNode_val {M V : ℕ} (k : Fin (M * (V * V))) :
    (networkConcatSourceNode k).1 = (k.1 / M) / V := by
  unfold networkConcatSourceNode; rfl

/-- Target node index `(k.1 / M) % V` extracted from a stacked row `k : Fin (M * (V * V))`. -/
def networkConcatTargetNode {M V : ℕ} (k : Fin (M * (V * V))) : Fin V :=
  ⟨(k.1 / M) % V, Nat.mod_lt _ (pos_of_lt_mul_sq k.2)⟩

@[simp]
theorem networkConcatTargetNode_val {M V : ℕ} (k : Fin (M * (V * V))) :
    (networkConcatTargetNode k).1 = (k.1 / M) % V := by
  unfold networkConcatTargetNode; rfl

/-- Concatenated tall matrix `Ψ` of size `((N + N') * (V * V)) × N'` formed by vertically stacking
the `(N + N') × N'` lag matrices `[Ψ_{r, l}(u', u)]_{r, l}` across all node pairs
`(u', u) : Fin V × Fin V` via block row index `r.1 + (N + N') * (u'.1 * V + u.1)`. -/
def networkConcatPsi {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    Matrix (Fin ((N + N') * (V * V))) (Fin N') ℝ :=
  Matrix.of fun k l ↦
    networkRearrangedPsi z
      (networkConcatTimeRow k) l (networkConcatSourceNode k) (networkConcatTargetNode k)

/-- Definitional unfolding of `networkConcatPsi`. -/
theorem networkConcatPsi_def {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkConcatPsi z =
      Matrix.of fun k l ↦
        networkRearrangedPsi z
          (networkConcatTimeRow k) l (networkConcatSourceNode k) (networkConcatTargetNode k) := by
  unfold networkConcatPsi; rfl

@[simp]
theorem networkConcatPsi_apply {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (k : Fin ((N + N') * (V * V))) (l : Fin N') :
    networkConcatPsi z k l =
      networkRearrangedPsi z
        (networkConcatTimeRow k) l (networkConcatSourceNode k) (networkConcatTargetNode k) := by
  unfold networkConcatPsi; rfl

/-- Evaluation of `networkConcatPsi` at block row `r.1 + (N + N') * (u'.1 * V + u.1)` recovers
`networkRearrangedPsi z r l u' u`. -/
theorem networkConcatPsi_block_apply {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (r : Fin (N + N')) (l : Fin N') (u' u : Fin V) :
    networkConcatPsi z
      ⟨r.1 + (N + N') * (u'.1 * V + u.1), by
        have hpair : u'.1 * V + u.1 + 1 ≤ V * V := by nlinarith [u'.2, u.2]
        have hr_lt : r.1 < N + N' := r.2
        calc
          r.1 + (N + N') * (u'.1 * V + u.1)
              < (N + N') + (N + N') * (u'.1 * V + u.1) := by omega
          _ = (N + N') * (u'.1 * V + u.1 + 1) := by ring
          _ ≤ (N + N') * (V * V) := Nat.mul_le_mul_left (N + N') hpair⟩
      l = networkRearrangedPsi z r l u' u := by
  have hM : 0 < N + N' := Nat.zero_lt_of_lt r.2
  have hV : 0 < V := Nat.zero_lt_of_lt u.2
  rw [networkConcatPsi_apply]
  have hmod : (r.1 + (N + N') * (u'.1 * V + u.1)) % (N + N') = r.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  have hdiv : (r.1 + (N + N') * (u'.1 * V + u.1)) / (N + N') = u'.1 * V + u.1 := by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt r.2, zero_add]
  have hu' : (u'.1 * V + u.1) / V = u'.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hV, Nat.div_eq_of_lt u.2, zero_add]
  have hu : (u'.1 * V + u.1) % V = u.1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
  congr 1
  · exact Fin.ext hmod
  · exact Fin.ext (by dsimp [networkConcatSourceNode]; rw [hdiv, hu'])
  · exact Fin.ext (by dsimp [networkConcatTargetNode]; rw [hdiv, hu])

/-- Row embedding of the `((N - N' + 1) * (V * V))` concatenated middle-chunk rows into the
`((N + N') * (V * V))` rows of `networkConcatPsi` when `0 < N'` and `N' ≤ N`. -/
def networkMiddleChunkRow {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (k : Fin ((N - N' + 1) * (V * V))) : Fin ((N + N') * (V * V)) :=
  let M' := N - N' + 1
  have hb : k.1 / M' < V * V := Nat.div_lt_of_lt_mul k.2
  let r' := networkConcatTimeRow k
  ⟨((N' - 1) + r'.1) + (N + N') * (k.1 / M'), by
    have hr_lt : (N' - 1) + r'.1 < N + N' := by have := r'.2; omega
    have hb1 : k.1 / M' + 1 ≤ V * V := hb
    calc
      ((N' - 1) + r'.1) + (N + N') * (k.1 / M')
          < (N + N') + (N + N') * (k.1 / M') := by omega
      _ = (N + N') * (k.1 / M' + 1) := by ring
      _ ≤ (N + N') * (V * V) := Nat.mul_le_mul_left (N + N') hb1⟩

/-- Middle-chunk time row `(N' - 1) + (k.1 % (N - N' + 1))` inside `Fin (N + N')` for
`0 < N' ≤ N`. -/
def networkMiddleChunkTimeRow {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (k : Fin ((N - N' + 1) * (V * V))) : Fin (N + N') :=
  ⟨(N' - 1) + (networkConcatTimeRow k).1, by
    have := (networkConcatTimeRow k).2
    omega⟩

@[simp]
theorem networkMiddleChunkTimeRow_val {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (k : Fin ((N - N' + 1) * (V * V))) :
    (networkMiddleChunkTimeRow hN' hNN' k).1 = (N' - 1) + k.1 % (N - N' + 1) := by
  unfold networkMiddleChunkTimeRow networkConcatTimeRow; rfl

/-- Concatenated middle-chunk tall matrix `Ψ'` of size `((N - N' + 1) * (V * V)) × N'` formed by
stacking the causal middle-chunk rows `(N' - 1) + r'` (`r' : Fin (N - N' + 1)`) of
`networkRearrangedPsi z` across all node pairs `(u', u) : Fin V × Fin V` for `0 < N' ≤ N`. -/
def networkMiddleChunkPsi {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    Matrix (Fin ((N - N' + 1) * (V * V))) (Fin N') ℝ :=
  Matrix.of fun k l ↦
    networkRearrangedPsi z
      (networkMiddleChunkTimeRow hN' hNN' k) l
      (networkConcatSourceNode k) (networkConcatTargetNode k)

/-- Definitional unfolding of `networkMiddleChunkPsi`. -/
theorem networkMiddleChunkPsi_def {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkMiddleChunkPsi hN' hNN' z =
      Matrix.of fun k l ↦
        networkRearrangedPsi z
          (networkMiddleChunkTimeRow hN' hNN' k) l
          (networkConcatSourceNode k) (networkConcatTargetNode k) := by
  unfold networkMiddleChunkPsi; rfl

@[simp]
theorem networkMiddleChunkPsi_apply {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (k : Fin ((N - N' + 1) * (V * V))) (l : Fin N') :
    networkMiddleChunkPsi hN' hNN' z k l =
      networkRearrangedPsi z
        (networkMiddleChunkTimeRow hN' hNN' k) l
        (networkConcatSourceNode k) (networkConcatTargetNode k) := by
  unfold networkMiddleChunkPsi; rfl

/-- `networkMiddleChunkPsi` is the exact row submatrix of `networkConcatPsi` extracted via
`networkMiddleChunkRow`. -/
theorem networkMiddleChunkPsi_eq_submatrix {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkMiddleChunkPsi hN' hNN' z =
      (networkConcatPsi z).submatrix (networkMiddleChunkRow hN' hNN') id := by
  ext k l
  rw [Matrix.submatrix_apply, id_eq, networkMiddleChunkPsi_apply, networkConcatPsi_apply]
  have hr_lt : (N' - 1) + (networkConcatTimeRow k).1 < N + N' :=
    (networkMiddleChunkTimeRow hN' hNN' k).2
  have hM : 0 < N + N' := by omega
  have hmod :
      (((N' - 1) + (networkConcatTimeRow k).1) + (N + N') * (k.1 / (N - N' + 1))) % (N + N') =
        (N' - 1) + (networkConcatTimeRow k).1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
  have hdiv :
      (((N' - 1) + (networkConcatTimeRow k).1) + (N + N') * (k.1 / (N - N' + 1))) / (N + N') =
        k.1 / (N - N' + 1) := by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hr_lt, zero_add]
  congr 1
  · exact Fin.ext (by
      dsimp [networkMiddleChunkTimeRow, networkConcatTimeRow, networkMiddleChunkRow]
      exact hmod.symm)
  · exact Fin.ext (by dsimp [networkConcatSourceNode, networkMiddleChunkRow]; rw [hdiv])
  · exact Fin.ext (by dsimp [networkConcatTargetNode, networkMiddleChunkRow]; rw [hdiv])

/-- Every row of the concatenated middle-chunk matrix `networkMiddleChunkPsi` is a row of the full
concatenated matrix `networkConcatPsi`. -/
theorem forall_row_networkMiddleChunkPsi_exists_row {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (k : Fin ((N - N' + 1) * (V * V))) :
    ∃ k_full : Fin ((N + N') * (V * V)),
      ∀ l : Fin N', networkMiddleChunkPsi hN' hNN' z k l = networkConcatPsi z k_full l :=
  ⟨networkMiddleChunkRow hN' hNN' k, fun l ↦ by
    rw [networkMiddleChunkPsi_eq_submatrix hN' hNN' z, Matrix.submatrix_apply, id_eq]⟩

/-- The rank of `networkMiddleChunkPsi` never exceeds the rank of `networkConcatPsi`. -/
theorem rank_networkMiddleChunkPsi_le {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    (networkMiddleChunkPsi hN' hNN' z).rank ≤ (networkConcatPsi z).rank := by
  rw [networkMiddleChunkPsi_eq_submatrix hN' hNN' z]
  exact Matrix.rank_submatrix_le (networkConcatPsi z) (networkMiddleChunkRow hN' hNN') id

end SpecialKernelStructures

/-! ### 6. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on a `V = 2` node network with horizon `N = 2`, lag memory
`N' = 1`, step size `h = 1`, strictly positive baseline `μ`, and nonzero kernel `zStar`, jointly
realizing `condExp_networkBernoulli_eq_link`, `integral_networkVIField_eq_zero`, and
`networkGDField_eq_neg_gradient`. -/
theorem exists_networkModel_witness :
    ∃ (μ : Fin 2 → ℝ)
      (zStar : EuclideanSpace ℝ (Fin 2 × Fin 1 × Fin 2 × Fin 2))
      (Λtrue : (s : Fin (1 + 2)) → (Fin (1 + 2) → Option (Fin 2)) → Fin 2 → ℝ)
      (hadapt : ∀ (s : Fin (1 + 2)) (y y' : Fin (1 + 2) → Option (Fin 2)),
        (∀ i : Fin (1 + 2), i < s → y i = y' i) → Λtrue s y = Λtrue s y')
      (hpos : ∀ (s : Fin (1 + 2)) (y : Fin (1 + 2) → Option (Fin 2)) (u : Fin 2),
        0 < Λtrue s y u),
      (∀ u : Fin 2, 0 < μ u) ∧
      zStar ≠ 0 ∧
      (∀ (s : Fin (1 + 2)) (u : Fin 2),
        MeasureTheory.condExp (networkHistoryFiltration (1 + 2) 2 s)
          (networkBernoulliMeasure (by decide) (zero_le_one : (0 : ℝ) ≤ 1) Λtrue hadapt hpos)
          (fun ω ↦ nodeIndicator (ω s) u) =ᵐ[
            networkBernoulliMeasure (by decide) (zero_le_one : (0 : ℝ) ≤ 1) Λtrue hadapt hpos]
          fun ω ↦ networkGLMLink (fun v ↦ (1 : ℝ) * Λtrue s ω v) u) ∧
      (∫ y, networkVIField 1 μ y zStar
        ∂(networkBernoulliMeasure (by decide) (zero_le_one : (0 : ℝ) ≤ 1) Λtrue hadapt hpos) =
          0) ∧
      (∀ y : Fin (1 + 2) → Option (Fin 2),
        ∇ (fun z' ↦ -networkTrajectoryLogLikelihood 1 μ y z') zStar =
          networkGDField 1 μ y zStar) := by
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  let zStar : EuclideanSpace ℝ (Fin 2 × Fin 1 × Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hz_ne : zStar ≠ 0 := by
    intro h0
    have hval : zStar ((0 : Fin 2), (0 : Fin 1), (0 : Fin 2), (0 : Fin 2)) = 0 := by
      rw [h0]; rfl
    change (1 / 2 : ℝ) = 0 at hval
    norm_num at hval
  have hparam_pos :
      ∀ (y : Fin (1 + 2) → Option (Fin 2)) (t : Fin 2) (u : Fin 2),
        0 < networkParamIntensity μ y zStar t u := by
    intro y t u
    rw [networkParamIntensity_def, inner_networkEta_eq]
    have hsum_nonneg :
        0 ≤ ∑ l : Fin 1, ∑ u' : Fin 2,
          nodeIndicator (y ⟨(1 + t.1) - (l.1 + 1), by omega⟩) u' * zStar (t, l, u', u) := by
      refine Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun u' _ ↦ ?_
      have hni : 0 ≤ nodeIndicator (y ⟨(1 + t.1) - (l.1 + 1), by omega⟩) u' := by
        rcases y ⟨(1 + t.1) - (l.1 + 1), by omega⟩ with _ | v
        · simp [nodeIndicator_none]
        · simp only [nodeIndicator_some]; split_ifs <;> norm_num
      have hz_nonneg : 0 ≤ zStar (t, l, u', u) := by change (0 : ℝ) ≤ 1 / 2; norm_num
      exact mul_nonneg hni hz_nonneg
    have hμ : μ u = 1 := rfl
    linarith
  let Λtrue : (s : Fin (1 + 2)) → (Fin (1 + 2) → Option (Fin 2)) → Fin 2 → ℝ :=
    fun s y u ↦
      if hs : 1 ≤ s.1 then
        networkParamIntensity μ y zStar ⟨s.1 - 1, by omega⟩ u
      else
        μ u
  have hadapt :
      ∀ (s : Fin (1 + 2)) (y y' : Fin (1 + 2) → Option (Fin 2)),
        (∀ i : Fin (1 + 2), i < s → y i = y' i) → Λtrue s y = Λtrue s y' := by
    intro s y y' hagree
    ext u
    dsimp only [Λtrue]
    by_cases hs : 1 ≤ s.1
    · simp only [hs, ↓reduceDIte, networkParamIntensity_def, inner_networkEta_eq]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
      have hlt :
          (⟨(1 + (s.1 - 1)) - (l.1 + 1), by omega⟩ : Fin (1 + 2)) < s := by
        change (1 + (s.1 - 1)) - (l.1 + 1) < s.1
        omega
      rw [hagree _ hlt]
    · simp [hs]
  have hpos :
      ∀ (s : Fin (1 + 2)) (y : Fin (1 + 2) → Option (Fin 2)) (u : Fin 2), 0 < Λtrue s y u := by
    intro s y u
    dsimp only [Λtrue]
    by_cases hs : 1 ≤ s.1
    · simp only [hs, ↓reduceDIte]
      exact hparam_pos y ⟨s.1 - 1, by omega⟩ u
    · simp only [hs, ↓reduceDIte, μ]
      norm_num
  have htrue :
      ∀ (t : Fin 2) (y : Fin (1 + 2) → Option (Fin 2)) (u : Fin 2),
        Λtrue ⟨1 + t.1, by omega⟩ y u = networkParamIntensity μ y zStar t u := by
    intro t y u
    have hs : 1 ≤ 1 + t.1 := by omega
    dsimp only [Λtrue]
    simp only [hs, ↓reduceDIte]
    have ht : (⟨1 + t.1 - 1, by omega⟩ : Fin 2) = t := Fin.ext (by dsimp only; omega)
    rw [ht]
  refine ⟨μ, zStar, Λtrue, hadapt, hpos, fun _ ↦ zero_lt_one, hz_ne, ?_, ?_, ?_⟩
  · intro s u
    exact (condExp_networkBernoulli_eq_link (by decide) (zero_le_one : (0 : ℝ) ≤ 1)
      Λtrue hadapt hpos s u).2
  · exact integral_networkVIField_eq_zero (by decide) (zero_le_one : (0 : ℝ) ≤ 1)
      μ zStar Λtrue hadapt hpos htrue
  · intro y
    exact networkGDField_eq_neg_gradient zero_lt_one μ y zStar (hparam_pos y)

end NonVacuity

end Papers.arxiv_2411_02694
