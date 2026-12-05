module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.MixedCumulants
public import Papers.arxiv_2407_11667.TriangleCumulants
public import Papers.arxiv_2407_11667.WalkCumulants

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Section 6.1–6.3 Limit Theorems for Walks and Triangles

This module formalizes Sections 6.1–6.3 (`(6.1)–(6.14)`, Theorems 6.1–6.3) of `arXiv:2407.11667`
under standard Lean axioms (Section 6.4 and `(6.15)–(6.27)` are formalized in
`Papers/arxiv-2407.11667/FiniteDegree.lean`):
- **Section 6.1 (Theorem 6.1, `(6.4)–(6.8)`)**: Gaussian Central Limit Theorems for `q`-step
  walk counts `openWalkCount` across the dense, dilute, and sparse regimes.
- **Section 6.2 (Theorem 6.2, `(6.9)`)**: Gaussian Central Limit Theorems for `closedWalkCount 3`
  and `weightedTriangleCount` across the dense, dilute, and Gaussian-sparse regimes, together with
  a discrepancy witness for the literal printed `d_{N,c,R}^{(3)} = c^{3/2} R / N`.
- **Section 6.3 (Theorem 6.3, `(6.10)–(6.14)`)**: Poisson weak convergence at `α = 0`; canonical
  2D jump probability law `triangleJumpMeasure ψ`, unconditional cumulant and all-order polynomial
  moment convergence to `compoundPoissonMeasure` at `α = 1`, conditional compound Poisson weak
  convergence when an exponentially integrable jump law exists, and an explicit obstruction
  theorem on `benchmarkProfile` showing that no probability measure on `ℝ` with `0` in the interior
  of its exponential-integrability domain can match `triangleFourierIntegral 1 benchmarkProfile k`.

## Source correspondence

`LTWT-06-26.tex`, Sections 6.1–6.3 (`(6.1)–(6.14)`),
Theorems 6.1–6.3.

## Formalization notes

- `(6.6)` prints unbound `k` (`2^{k - 1} V_0`, `2^{k - 1} V_{k q}`, and `\Xi_2^{(q, 1)}`) instead
  of `k = 2` (`2 V_0` and `2 V_{2 q}`).
- `(6.9)` prints `d_{N,c,R}^{(3)} = c^{3/2} R / N` (already square-rooted) instead of
  `d_{N,c,R}^{(3)} = c^3 R^2 / N^2` (used explicitly on line 3114 under `\sqrt{c^3 R^2 / N^2}`).
- Theorem 6.3(b) (`(6.13)–(6.14)`) states compound Poisson rate `\Lambda / 6` with jump moments
  `\tilde H_k^{(1, 3)} = \int s^k dP_\zeta(s)` and exponential integrability of `P_\zeta`: first,
  a probability measure has `0`-th moment `1`, whereas `\tilde H_0^{(1, 3)} = \tilde H^{(0, 3)}`
  need not equal `1` (the canonical jump rate is `\Lambda \tilde H^{(0, 3)} / 6` with normalized
  jump moments `\tilde H_k^{(1, 3)} / \tilde H^{(0, 3)}`); second, on `benchmarkProfile`
  (`ψ(x) = √(x² + 1)`), `\tilde H_{2m}^{(1, 3)}` grows at least as `(2m)^{4m} e^{-(8m + 20)}`,
  violating Carleman/exponential-moment bounds `(2m)! / t^{2m}` for every probability measure
  `P_\zeta`.
- `(6.25)` prints `i₁ ≠ i₄, i₂ ≠ i₃` (adjacent vertices) instead of `i₁ ≠ i₃, i₂ ≠ i₄` (diagonal
  vertices), giving `3 / 2 ≠ 0` on `K₃`.
- `(6.27)` prints `3 α + 2 β ≥ 3 ∧ 4 α + 3 β < 1` for `α, β > 0` (empty), instead of
  `3 α + 2 β ≥ 2 ∧ 4 α + 3 β < 3` (e.g. `α = 1 / 2, β = 1 / 4`).
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open MeasureTheory ProbabilityTheory Filter Topology Set Function TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Walk Variances (`(6.4)–(6.6)`) and Theorem 6.1 (`(6.7)–(6.8)`) -/

/-- Evaluation of the dense homogeneous walk variance `\Phi_2^{(q, 1)} = 2 q^2 V_0^{2 q - 1}`
(`(6.4)`, `α = 0`, `1 ≤ q`). -/
theorem denseWalkCumulantLimitZero_two {q : ℕ} (hq : 1 ≤ q) (V₀ : ℝ) :
    denseWalkCumulantLimitZero V₀ 2 q = 2 * (q : ℝ) ^ 2 * V₀ ^ (2 * q - 1) := by
  rw [denseWalkCumulantLimitZero_def, maxTreeDiagramCount_two_left q,
    show 2 * (q - 1) + 1 = 2 * q - 1 by omega]

/-- In `IsLargeRadiusLimit`, the product `c i * R i` diverges to `+∞`. -/
theorem tendsto_c_mul_R_atTop {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (h : IsLargeRadiusLimit l n c R) :
    Tendsto (fun i ↦ c i * R i) l atTop :=
  h.2.1.atTop_mul_atTop₀ h.2.2.1

/-- **Theorem 6.1(i) (`(6.7)–(6.8)`, `i = 1`)**: in the dense walk regime (`c R / N → ∞`),
`(Y^{(α, q)} - E Y^{(α, q)}) / √((c R)^{2 q - 1} / N^{2 q - 2})` converges in distribution to
`gaussianReal 0 (Real.toNNReal (denseWalkCumulantLimitOne (profileMomentAlpha α ψ) 2 q))`. -/
theorem tendsto_map_openWalkCount_dense_gaussian {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseWalkRegime l n c R) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G ↦
          (openWalkCount (n i) q α (R i) ψ G -
            ∫ G', openWalkCount (n i) q α (R i) ψ G'
              ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) /
            Real.sqrt ((c i * R i) ^ (2 * q - 1) /
              (Fintype.card (Vertex (n i)) : ℝ) ^ (2 * q - 2)))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0
        (Real.toNNReal
          (denseWalkCumulantLimitOne (profileMomentAlpha α ψ) 2 q))).toProbabilityMeasure) := by
  let μ := fun i ↦ erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ
  let U := fun i (G : SimpleGraph (Vertex (n i))) ↦
    ((Fintype.card (Vertex (n i)) : ℝ) ^ (q - 1) / (c i * R i) ^ (q - 1)) *
      openWalkCount (n i) q α (R i) ψ G
  have hclt := tendsto_map_centered_div_sqrt_gaussianReal
    (μ := μ) (U := U) (b := fun i ↦ c i * R i)
    (φ := fun k ↦ denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (tendsto_c_mul_R_atTop hreg.1)
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    (fun k hk ↦ tendsto_cumulant_openWalkCount_dense (by omega) hq hα hψ hmom hreg)
  refine hclt.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  congr 1; congr 1; ext G
  dsimp only [U, μ]
  rw [integral_const_mul, ← mul_sub]
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
  have hcR : 0 < c i * R i := mul_pos hci0 hR0
  have hrad : (c i * R i) ^ (2 * q - 1) / (Fintype.card (Vertex (n i)) : ℝ) ^ (2 * q - 2) =
      (c i * R i) *
        (((c i * R i) ^ (q - 1) / (Fintype.card (Vertex (n i)) : ℝ) ^ (q - 1)) ^ 2) := by
    rw [div_pow, ← pow_mul, ← pow_mul,
      show (q - 1) * 2 = 2 * q - 2 by omega,
      show 2 * q - 1 = (2 * q - 2) + 1 by omega, pow_succ']
    field_simp [hN0.ne']
  rw [hrad, Real.sqrt_mul hcR.le, Real.sqrt_sq (by positivity)]
  have hsqrt_ne : Real.sqrt (c i * R i) ≠ 0 := (Real.sqrt_pos.mpr hcR).ne'
  field_simp [hcR.ne', hN0.ne', hsqrt_ne]

/-- **Theorem 6.1(ii) (`(6.7)–(6.8)`, `i = 2`)**: in the dilute walk regime (`c R / N → s`),
`(Y^{(α, q)} - E Y^{(α, q)}) / √(c R)` converges in distribution to
`gaussianReal 0 (Real.toNNReal (diluteWalkCumulantLimit (profileMomentAlpha α ψ) 2 q s))`. -/
theorem tendsto_map_openWalkCount_dilute_gaussian {q : ℕ} (hq : 1 ≤ q) {α s : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsDiluteWalkRegime l n c R s) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G ↦
          (openWalkCount (n i) q α (R i) ψ G -
            ∫ G', openWalkCount (n i) q α (R i) ψ G'
              ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) /
            Real.sqrt (c i * R i))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0
        (Real.toNNReal
          (diluteWalkCumulantLimit (profileMomentAlpha α ψ) 2 q s))).toProbabilityMeasure) :=
  tendsto_map_centered_div_sqrt_gaussianReal
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (tendsto_c_mul_R_atTop hreg.1)
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    (fun k hk ↦ tendsto_cumulant_openWalkCount_dilute_aux (by omega) hq hα hψ hmom
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
      (hreg.1.2.1 (eventually_gt_atTop 0)))

/-- **Theorem 6.1(iii) (`(6.6)–(6.8)`, `i = 3`, repaired with `k = 2`)**: in the sparse walk regime
(`c R / N → 0`), `(Y^{(α, q)} - E Y^{(α, q)}) / √(c R)` converges in distribution to
`gaussianReal 0 (Real.toNNReal (2 * profileMomentAlpha α ψ (2 * q)))` (`2 V_0` at `α = 0`,
`2 V_{2 q}` at `α = 1`). -/
theorem tendsto_map_openWalkCount_sparse_gaussian {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsSparseWalkRegime l n c R) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G ↦
          (openWalkCount (n i) q α (R i) ψ G -
            ∫ G', openWalkCount (n i) q α (R i) ψ G'
              ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) /
            Real.sqrt (c i * R i))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0
        (Real.toNNReal (2 * profileMomentAlpha α ψ (2 * q)))).toProbabilityMeasure) := by
  have hclt := tendsto_map_centered_div_sqrt_gaussianReal
    (μ := fun i ↦ erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)
    (U := fun i ↦ openWalkCount (n i) q α (R i) ψ)
    (b := fun i ↦ c i * R i)
    (φ := fun k ↦ diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q 0)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (tendsto_c_mul_R_atTop hreg.1)
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    (fun k hk ↦ tendsto_cumulant_openWalkCount_dilute_aux (by omega) hq hα hψ hmom
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
      (hreg.1.2.1 (eventually_gt_atTop 0)))
  rwa [diluteWalkCumulantLimit_zero_right (by omega : 1 ≤ 2) hq, show (2 - 1 : ℕ) = 1 from rfl,
    pow_one] at hclt

/-! ### 2. Triangle Central Limit Theorems (`(6.9)`, Theorem 6.2) -/

/-- **Theorem 6.2(i) (`(6.9)`, `i = 1`)**: in the dense triangle regime (`c^2 R / N^2 → ∞`),
`(X^{(α, 3)} - E X^{(α, 3)}) / √(c^5 R^3 / N^4)` converges in distribution to
`gaussianReal 0 (Real.toNNReal (denseTriCumulantLimit α ψ 2))`. -/
theorem tendsto_map_closedWalkCount_three_dense_gaussian {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsDenseTriangleRegime l n c R) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G ↦
          (closedWalkCount (n i) 3 α (R i) ψ G -
            ∫ G', closedWalkCount (n i) 3 α (R i) ψ G'
              ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) /
            Real.sqrt (c i ^ 5 * R i ^ 3 /
              (Fintype.card (Vertex (n i)) : ℝ) ^ 4))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0
        (Real.toNNReal (denseTriCumulantLimit α ψ 2))).toProbabilityMeasure) := by
  let μ := fun i ↦ erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ
  let U := fun i (G : SimpleGraph (Vertex (n i))) ↦
    ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 2 * R i)) *
      closedWalkCount (n i) 3 α (R i) ψ G
  have hclt := tendsto_map_centered_div_sqrt_gaussianReal
    (μ := μ) (U := U) (b := fun i ↦ c i * R i)
    (φ := fun k ↦ denseTriCumulantLimit α ψ k)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (tendsto_c_mul_R_atTop hreg.1)
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    (fun k hk ↦ tendsto_cumulant_closedWalkCount_three_dense (by omega) hα hψ hmom hreg)
  refine hclt.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  congr 1; congr 1; ext G
  dsimp only [U, μ]
  rw [integral_const_mul, ← mul_sub]
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
  have hcR : 0 < c i * R i := mul_pos hci0 hR0
  have hrad : c i ^ 5 * R i ^ 3 / (Fintype.card (Vertex (n i)) : ℝ) ^ 4 =
      (c i * R i) * ((c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ 2) := by
    field_simp [hN0.ne']
  rw [hrad, Real.sqrt_mul hcR.le, Real.sqrt_sq (by positivity)]
  have hsqrt_ne : Real.sqrt (c i * R i) ≠ 0 := (Real.sqrt_pos.mpr hcR).ne'
  field_simp [hci0.ne', hR0.ne', hN0.ne', hsqrt_ne]

/-- **Theorem 6.2(ii) (`(6.9)`, `i = 2`)**: in the dilute triangle regime (`c^2 R / N^2 → s`),
`(X^{(α, 3)} - E X^{(α, 3)}) / √(c R)` converges in distribution to
`gaussianReal 0 (Real.toNNReal (diluteTriCumulantLimit α ψ 2 s))`. -/
theorem tendsto_map_closedWalkCount_three_dilute_gaussian {α s : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsDiluteTriangleRegime l n c R s) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G ↦
          (closedWalkCount (n i) 3 α (R i) ψ G -
            ∫ G', closedWalkCount (n i) 3 α (R i) ψ G'
              ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) /
            Real.sqrt (c i * R i))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0
        (Real.toNNReal (diluteTriCumulantLimit α ψ 2 s))).toProbabilityMeasure) :=
  tendsto_map_centered_div_sqrt_gaussianReal
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (tendsto_c_mul_R_atTop hreg.1)
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    (fun k hk ↦ tendsto_cumulant_closedWalkCount_three_dilute (by omega) hα hψ hmom hreg)

/-- **Theorem 6.2(iii) (`(6.9)`, `i = 3`, repaired with `d^{(3)} = c^3 R^2 / N^2`)**: in the
Gaussian sparse triangle regime (`c^2 R / N^2 → 0` and `c^3 R^2 / N^2 → ∞`),
`(X^{(α, 3)} - E X^{(α, 3)}) / √(c^3 R^2 / N^2)` converges in distribution to
`gaussianReal 0 (Real.toNNReal (6 * triangleFourierIntegral α ψ 2))`. -/
theorem tendsto_map_closedWalkCount_three_sparse_gaussian {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsGaussianSparseTriangleRegime l n c R) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G ↦
          (closedWalkCount (n i) 3 α (R i) ψ G -
            ∫ G', closedWalkCount (n i) 3 α (R i) ψ G'
              ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) /
            Real.sqrt (c i ^ 3 * R i ^ 2 /
              (Fintype.card (Vertex (n i)) : ℝ) ^ 2))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0
        (Real.toNNReal (6 * triangleFourierIntegral α ψ 2))).toProbabilityMeasure) := by
  have hclt := tendsto_map_centered_div_sqrt_gaussianReal
    (μ := fun i ↦ erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)
    (U := fun i ↦ closedWalkCount (n i) 3 α (R i) ψ)
    (b := fun i ↦ c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)
    (φ := fun k ↦ sparseTriCumulantLimit α ψ k)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    hreg.2
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    (fun k hk ↦ (tendsto_cumulant_closedWalkCount_three_sparse (by omega) hα hψ hmom hreg.1).congr
      fun i ↦ by rw [inv_div])
  rwa [sparseTriCumulantLimit_def, show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hclt

/-- Sparse Gaussian CLT for `weightedTriangleCount` (`T^{(α)} = (1 / 6) X^{(α, 3)}`). -/
theorem tendsto_map_weightedTriangleCount_sparse_gaussian {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsGaussianSparseTriangleRegime l n c R) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G ↦
          (weightedTriangleCount (n i) α (R i) ψ G -
            ∫ G', weightedTriangleCount (n i) α (R i) ψ G'
              ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) /
            Real.sqrt (c i ^ 3 * R i ^ 2 /
              (Fintype.card (Vertex (n i)) : ℝ) ^ 2))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0
        (Real.toNNReal ((1 / 6 : ℝ) * triangleFourierIntegral α ψ 2))).toProbabilityMeasure) :=
  tendsto_map_centered_div_sqrt_gaussianReal
    (φ := fun k ↦ (1 / 6 : ℝ) * triangleFourierIntegral α ψ k)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    hreg.2
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    (fun k hk ↦ (tendsto_cumulant_weightedTriangleCount_sparse (by omega) hα hψ hmom hreg.1).congr
      fun i ↦ by rw [inv_div])

/-- **Discrepancy Witness for Literal `(6.9)` (`d_{N,c,R}^{(3)}`)**: along any
`IsGaussianSparseTriangleRegime`, the printed quantity `c^{3/2} R / N` eventually strictly differs
from the true variance scale `c^3 R^2 / N^2` (since `(c^{3/2} R / N)^2 = c^3 R^2 / N^2 → ∞`). -/
theorem eventually_printed_d3_ne_true_d3 {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsGaussianSparseTriangleRegime l n c R) :
    ∀ᶠ i in l,
      c i ^ ((3 : ℝ) / 2) * R i / (Fintype.card (Vertex (n i)) : ℝ) ≠
        c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2 := by
  filter_upwards [hreg.1.1.2.1 (eventually_gt_atTop 0), hreg.2 (eventually_gt_atTop 1)]
    with i hci hd3
  intro hEq
  have hci0 : 0 < c i := hci
  set P : ℝ := c i ^ ((3 : ℝ) / 2) * R i / (Fintype.card (Vertex (n i)) : ℝ)
  set D : ℝ := c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2
  have hsq : P ^ 2 = D := by
    dsimp [P, D]
    rw [div_pow, mul_pow, ← Real.rpow_natCast (c i ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul hci0.le]
    norm_num
  have hD2 : D ^ 2 = D := hEq ▸ hsq
  have hD_gt : 1 < D := hd3
  nlinarith

/-! ### 3. Poisson and Compound Poisson Triangle Limits (`(6.10)–(6.14)`, Theorem 6.3) -/

/-- **Theorem 6.3(a) (`(6.12)`)**: in `IsPoissonTriangleRegime l n c R Λ` (`0 ≤ Λ`), the unweighted
triangle count `weightedTriangleCount (n i) 0 (R i) ψ` converges in distribution to
`(poissonMeasure (Real.toNNReal (Λ * triangleFourierIntegral 0 ψ 1 / 6))).map Nat.cast`. -/
theorem tendsto_map_weightedTriangleCount_zero_poisson {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsPoissonTriangleRegime l n c R Λ) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (weightedTriangleCount (n i) 0 (R i) ψ)).toProbabilityMeasure)
      l (𝓝 ((poissonMeasure (Real.toNNReal (Λ * triangleFourierIntegral 0 ψ 1 / 6))).map
        (Nat.cast : ℕ → ℝ)).toProbabilityMeasure) := by
  set r : ℝ≥0 := Real.toNNReal (Λ * triangleFourierIntegral 0 ψ 1 / 6)
  have hr_nn : 0 ≤ Λ * triangleFourierIntegral 0 ψ 1 / 6 := by
    have hH : 0 ≤ triangleFourierIntegral 0 ψ 1 :=
      (triangleFourierIntegral_pos hψ (k := 1) le_rfl (Or.inl rfl)).le
    positivity
  have hr_coe : (r : ℝ) = Λ * triangleFourierIntegral 0 ψ 1 / 6 := Real.coe_toNNReal _ hr_nn
  refine tendsto_map_poissonMeasure_of_tendsto_cumulant
    (fun _ ↦ Measurable.of_discrete.aemeasurable) r
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    fun k hk ↦ ?_
  rw [hr_coe]
  have hsp := tendsto_cumulant_weightedTriangleCount_sparse hk (α := 0) le_rfl hψ (Or.inl rfl)
    hreg.1
  have hprod := hreg.2.mul hsp
  have hH_eq : triangleFourierIntegral 0 ψ k = triangleFourierIntegral 0 ψ 1 := by
    simp [triangleFourierIntegral_def]
  rw [hH_eq, show Λ * ((1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1) =
    Λ * triangleFourierIntegral 0 ψ 1 / 6 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hreg.1.1.2.1 (eventually_gt_atTop 0), hreg.1.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  field_simp [hci0.ne', hR0.ne', hN0]

/-- Canonical `SimpleGraph.triangleCount` specialization of Theorem 6.3(a) (`(6.12)`). -/
theorem tendsto_map_triangleCount_poisson {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsPoissonTriangleRegime l n c R Λ) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (fun G : SimpleGraph (Vertex (n i)) ↦ by
          classical exact (G.triangleCount : ℝ))).toProbabilityMeasure)
      l (𝓝 ((poissonMeasure (Real.toNNReal (Λ * triangleFourierIntegral 0 ψ 1 / 6))).map
        (Nat.cast : ℕ → ℝ)).toProbabilityMeasure) := by
  refine (tendsto_map_weightedTriangleCount_zero_poisson hΛ hψ hreg).congr fun i ↦ ?_
  congr 1; congr 1; ext G
  classical
  exact weightedTriangleCount_zero_eq_triangleCount (n i) (R i) ψ G

/-- Positive 2D jump weight `W(x₂, x₃) = (1 + ψ(-x₂)^2)(1 + ψ(x₂ - x₃)^2)(1 + ψ(x₃)^2)` for the
weighted triangle model (`α = 1`). -/
def triangleJumpWeight (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + (ψ (-p.1)) ^ 2) * (1 + (ψ (p.1 - p.2)) ^ 2) * (1 + (ψ p.2) ^ 2)

/-- Definitional unfolding of `triangleJumpWeight`. -/
theorem triangleJumpWeight_def (ψ : ℝ → ℝ) (p : ℝ × ℝ) :
    triangleJumpWeight ψ p =
      (1 + (ψ (-p.1)) ^ 2) * (1 + (ψ (p.1 - p.2)) ^ 2) * (1 + (ψ p.2) ^ 2) := rfl

/-- Normalized 2D triangle spatial density
`(H̃^{(0, 3)})⁻¹ e^{-(ψ(-x₂)^2 + ψ(x₂ - x₃)^2 + ψ(x₃)^2)}`. -/
noncomputable def triangleBaseDensity (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (triangleSpatialIntegral 0 ψ 0)⁻¹ *
    (edgeKernel 0 ψ 0 (-p.1) * edgeKernel 0 ψ 0 (p.1 - p.2) * edgeKernel 0 ψ 0 p.2)

/-- Canonical normalized 1D jump law on `ℝ` for the inhomogeneous (`α = 1`) sparse triangle model,
defined as the pushforward of the normalized 2D spatial density `triangleBaseDensity ψ` by
`triangleJumpWeight ψ`. -/
noncomputable def triangleJumpMeasure (ψ : ℝ → ℝ) : Measure ℝ :=
  ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (triangleBaseDensity ψ p))).map
    (triangleJumpWeight ψ)

/-- Definitional unfolding of `triangleJumpMeasure`. -/
theorem triangleJumpMeasure_def (ψ : ℝ → ℝ) :
    triangleJumpMeasure ψ =
      ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (triangleBaseDensity ψ p))).map
        (triangleJumpWeight ψ) := rfl

private lemma integrable_prod_triangleKernel {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (α : ℝ)
    (k : ℕ) (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    Integrable (fun p : ℝ × ℝ ↦
      edgeKernel α ψ k (-p.1) * edgeKernel α ψ k (p.1 - p.2) * edgeKernel α ψ k p.2)
      (volume.prod volume) := by
  obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le α ψ k
  have hint := integrable_edgeKernel_of_cases hψ hmom
  have hprod : Integrable (fun p : ℝ × ℝ ↦ |edgeKernel α ψ k (-p.1)| * |edgeKernel α ψ k p.2|)
      (volume.prod volume) := hint.comp_neg.norm.mul_prod hint.norm
  have hc := continuous_edgeKernel hψ.continuous α k
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      edgeKernel α ψ k (-p.1) * edgeKernel α ψ k (p.1 - p.2) * edgeKernel α ψ k p.2) :=
    ((hc.comp continuous_fst.neg).mul (hc.comp (continuous_fst.sub continuous_snd))).mul
      (hc.comp continuous_snd)
  refine (hprod.const_mul M).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |edgeKernel α ψ k (-p.1)| * |edgeKernel α ψ k (p.1 - p.2)| * |edgeKernel α ψ k p.2|
      ≤ |edgeKernel α ψ k (-p.1)| * M * |edgeKernel α ψ k p.2| := by gcongr; exact hM _
    _ = M * (|edgeKernel α ψ k (-p.1)| * |edgeKernel α ψ k p.2|) := by ring

private lemma continuous_triangleJumpWeight {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (triangleJumpWeight ψ) := by
  unfold triangleJumpWeight
  fun_prop

private lemma continuous_triangleBaseDensity {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (triangleBaseDensity ψ) := by
  unfold triangleBaseDensity
  have hc := continuous_edgeKernel hψ 0 0
  exact continuous_const.mul
    (((hc.comp continuous_fst.neg).mul (hc.comp (continuous_fst.sub continuous_snd))).mul
      (hc.comp continuous_snd))

/-- For every interaction profile `ψ`, `triangleJumpMeasure ψ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_triangleJumpMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    IsProbabilityMeasure (triangleJumpMeasure ψ) := by
  have hH_pos : 0 < triangleSpatialIntegral 0 ψ 0 :=
    triangleSpatialIntegral_pos hψ le_rfl (Or.inl rfl)
  have hbase_nn : ∀ p : ℝ × ℝ, 0 ≤ triangleBaseDensity ψ p := fun p ↦
    mul_nonneg (inv_nonneg.mpr hH_pos.le)
      (mul_nonneg (mul_nonneg (edgeKernel_nonneg le_rfl ψ 0 _) (edgeKernel_nonneg le_rfl ψ 0 _))
        (edgeKernel_nonneg le_rfl ψ 0 _))
  have hbase_int : Integrable (triangleBaseDensity ψ) (volume.prod volume) :=
    (integrable_prod_triangleKernel hψ 0 0 (Or.inl rfl)).const_mul _
  have hbase_prob : IsProbabilityMeasure
      ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (triangleBaseDensity ψ p))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hbase_int (ae_of_all _ hbase_nn)]
    unfold triangleBaseDensity
    rw [integral_const_mul, integral_prod _ (integrable_prod_triangleKernel hψ 0 0 (Or.inl rfl)),
      ← triangleSpatialIntegral_def, inv_mul_cancel₀ hH_pos.ne', ENNReal.ofReal_one]
  rw [triangleJumpMeasure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply_of_aemeasurable (continuous_triangleJumpWeight hψ.continuous).aemeasurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Polynomial moments of `triangleJumpMeasure ψ`: for `HasAllProfileMoments ψ`, every power `s^k`
is integrable under `triangleJumpMeasure ψ`, and for `1 ≤ k`,
`∫ s, s^k ∂(triangleJumpMeasure ψ) =
  triangleFourierIntegral 1 ψ k / triangleFourierIntegral 0 ψ 1`. -/
theorem integrable_and_integral_pow_triangleJumpMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) :
    (∀ k : ℕ, Integrable (fun s : ℝ ↦ s ^ k) (triangleJumpMeasure ψ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∫ s : ℝ, s ^ k ∂(triangleJumpMeasure ψ)) =
        triangleFourierIntegral 1 ψ k / triangleFourierIntegral 0 ψ 1) := by
  have hH_pos : 0 < triangleSpatialIntegral 0 ψ 0 :=
    triangleSpatialIntegral_pos hψ le_rfl (Or.inl rfl)
  have hbase_nn : ∀ p : ℝ × ℝ, 0 ≤ triangleBaseDensity ψ p := fun p ↦
    mul_nonneg (inv_nonneg.mpr hH_pos.le)
      (mul_nonneg (mul_nonneg (edgeKernel_nonneg le_rfl ψ 0 _) (edgeKernel_nonneg le_rfl ψ 0 _))
        (edgeKernel_nonneg le_rfl ψ 0 _))
  have hpt : ∀ (k : ℕ) (p : ℝ × ℝ),
      triangleBaseDensity ψ p * (triangleJumpWeight ψ p) ^ k =
        (triangleSpatialIntegral 0 ψ 0)⁻¹ *
          (edgeKernel 1 ψ k (-p.1) * edgeKernel 1 ψ k (p.1 - p.2) * edgeKernel 1 ψ k p.2) :=
    fun k p ↦ by
      unfold triangleBaseDensity triangleJumpWeight
      simp only [edgeKernel_def, zero_mul, add_zero, one_pow, one_mul]
      rw [mul_pow, mul_pow]
      ring
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (triangleBaseDensity ψ p)) :=
    ENNReal.measurable_ofReal.comp (continuous_triangleBaseDensity hψ.continuous).measurable
  have hint_all : ∀ k : ℕ, Integrable (fun s : ℝ ↦ s ^ k) (triangleJumpMeasure ψ) := fun k ↦ by
    rw [triangleJumpMeasure_def,
      integrable_map_measure (continuous_pow k).aestronglyMeasurable
        (continuous_triangleJumpWeight hψ.continuous).aemeasurable,
      integrable_withDensity_iff hf_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ((integrable_prod_triangleKernel hψ 1 k (Or.inr (Or.inr hmom))).const_mul
        (triangleSpatialIntegral 0 ψ 0)⁻¹).congr (ae_of_all _ fun p ↦ ?_)
    dsimp [Function.comp]
    rw [ENNReal.toReal_ofReal (hbase_nn p), mul_comm (triangleJumpWeight ψ p ^ k), hpt k p]
  refine ⟨hint_all, fun k hk ↦ ?_⟩
  rw [triangleJumpMeasure_def,
    integral_map (continuous_triangleJumpWeight hψ.continuous).aemeasurable
      (continuous_pow k).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (∫ p : ℝ × ℝ, (ENNReal.ofReal (triangleBaseDensity ψ p)).toReal •
      (triangleJumpWeight ψ p) ^ k ∂(volume.prod volume)) =
      (triangleSpatialIntegral 0 ψ 0)⁻¹ * triangleSpatialIntegral 1 ψ k := by
    have hcongr : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (triangleBaseDensity ψ p)).toReal •
        (triangleJumpWeight ψ p) ^ k) =
        fun p : ℝ × ℝ ↦ (triangleSpatialIntegral 0 ψ 0)⁻¹ *
          (edgeKernel 1 ψ k (-p.1) * edgeKernel 1 ψ k (p.1 - p.2) * edgeKernel 1 ψ k p.2) := by
      ext p; rw [ENNReal.toReal_ofReal (hbase_nn p), smul_eq_mul, hpt k p]
    rw [hcongr, integral_const_mul,
      integral_prod _ (integrable_prod_triangleKernel hψ 1 k (Or.inr (Or.inr hmom))),
      ← triangleSpatialIntegral_def]
  rw [heq, triangleFourierIntegral_eq_spatial hψ (Or.inr (Or.inr hmom)),
    triangleFourierIntegral_eq_spatial hψ (Or.inl rfl)]
  have h01 : triangleSpatialIntegral 0 ψ 1 = triangleSpatialIntegral 0 ψ 0 := by
    simp [triangleSpatialIntegral_def]
  rw [h01, div_eq_inv_mul]

/-- **Theorem 6.3(b) Unconditional Cumulant & All-Order Moment Convergence (`(6.13)–(6.14)`)**:
in `IsPoissonTriangleRegime l n c R Λ` (`0 ≤ Λ`), for *every* interaction profile `ψ` with
`HasAllProfileMoments ψ` (with no exponential-moment assumption), every cumulant (`k ≥ 1`) of
`weightedTriangleCount (n i) 1 (R i) ψ` converges to `(Λ / 6) * triangleFourierIntegral 1 ψ k`, and
every `d`-th polynomial moment (`d : ℕ`) converges to the `d`-th moment of
`compoundPoissonMeasure (Real.toNNReal (Λ * triangleFourierIntegral 0 ψ 1 / 6))
(triangleJumpMeasure ψ)`. -/
theorem tendsto_cumulant_and_moment_weightedTriangleCount_one_poisson {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsPoissonTriangleRegime l n c R Λ) :
    (∀ k : ℕ, 1 ≤ k →
      Tendsto (fun i ↦ cumulant (weightedTriangleCount (n i) 1 (R i) ψ) k
        (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
        l (𝓝 ((Λ / 6) * triangleFourierIntegral 1 ψ k))) ∧
    (∀ d : ℕ,
      Tendsto (fun i ↦ ∫ G, (weightedTriangleCount (n i) 1 (R i) ψ G) ^ d
        ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
        l (𝓝 (∫ s : ℝ, s ^ d ∂(compoundPoissonMeasure
          (Real.toNNReal (Λ * triangleFourierIntegral 0 ψ 1 / 6)) (triangleJumpMeasure ψ))))) := by
  have : IsProbabilityMeasure (triangleJumpMeasure ψ) :=
    isProbabilityMeasure_triangleJumpMeasure hψ
  obtain ⟨hint_jump, hmom_jump⟩ := integrable_and_integral_pow_triangleJumpMeasure hψ hmom
  have hH0_pos : 0 < triangleFourierIntegral 0 ψ 1 :=
    triangleFourierIntegral_pos hψ le_rfl (Or.inl rfl)
  set r : ℝ≥0 := Real.toNNReal (Λ * triangleFourierIntegral 0 ψ 1 / 6)
  have hr_coe : (r : ℝ) = Λ * triangleFourierIntegral 0 ψ 1 / 6 :=
    Real.coe_toNNReal _ (by positivity)
  have hcum : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun i ↦ cumulant (weightedTriangleCount (n i) 1 (R i) ψ) k
        (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
        l (𝓝 ((Λ / 6) * triangleFourierIntegral 1 ψ k)) := fun k hk ↦ by
    have hsp := tendsto_cumulant_weightedTriangleCount_sparse hk zero_le_one hψ (Or.inr hmom) hreg.1
    have hprod := hreg.2.mul hsp
    rw [show Λ * ((1 / 6 : ℝ) * triangleFourierIntegral 1 ψ k) =
      (Λ / 6) * triangleFourierIntegral 1 ψ k by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [hreg.1.1.2.1 (eventually_gt_atTop 0),
      hreg.1.1.2.2.1 (eventually_ge_atTop 1)] with i hci hRi
    have hci0 : 0 < c i := hci
    have hR0 : 0 < R i := zero_lt_one.trans_le hRi
    have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
    field_simp [hci0.ne', hR0.ne', hN0]
  refine ⟨hcum, fun d ↦ ?_⟩
  have hcp := (integral_pow_compoundPoissonMeasure_eq_bellMoment
    (fun k hk ↦ hint_jump k) r d).2
  rw [hcp]
  have hbell_eq :
      bellMoment (fun k ↦ if k = 0 then 0 else (r : ℝ) * ∫ x, x ^ k ∂triangleJumpMeasure ψ) d =
      bellMoment (fun k ↦ (Λ / 6) * triangleFourierIntegral 1 ψ k) d := by
    refine bellMoment_congr fun k hk1 _ ↦ ?_
    rw [ite_eq_right (by omega : ¬ k = 0), hr_coe, hmom_jump k hk1]
    field_simp [hH0_pos.ne']
  rw [hbell_eq]
  simpa [moment_def] using tendsto_moment_bellMoment_of_tendsto_cumulant
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _) hcum d

/-- **Theorem 6.3(b) Conditional Compound Poisson Weak Convergence (`(6.13)`)**: whenever a
probability measure `ν : Measure ℝ` with `(0 : ℝ) ∈ interior (integrableExpSet id ν)` and rate
`r : ℝ≥0` satisfies `r * ∫ x, x^k ∂ν = (Λ / 6) * triangleFourierIntegral α ψ k` for all `1 ≤ k`,
the law of `weightedTriangleCount (n i) α (R i) ψ` converges weakly in `IsPoissonTriangleRegime`
to `compoundPoissonMeasure r ν`. -/
theorem tendsto_map_weightedTriangleCount_compoundPoisson_of_jumpLaw {α Λ : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (r : ℝ≥0)
    (hmatch : ∀ k : ℕ, 1 ≤ k → (r : ℝ) * (∫ x : ℝ, x ^ k ∂ν) =
      (Λ / 6) * triangleFourierIntegral α ψ k)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsPoissonTriangleRegime l n c R Λ) :
    Tendsto (fun i ↦
      ((erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ).map
        (weightedTriangleCount (n i) α (R i) ψ)).toProbabilityMeasure)
      l (𝓝 (compoundPoissonMeasure r ν).toProbabilityMeasure) := by
  refine tendsto_map_compoundPoissonMeasure_of_tendsto_cumulant
    (fun _ ↦ Measurable.of_discrete.aemeasurable) hν r
    (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
    fun k hk ↦ ?_
  rw [hmatch k hk]
  have hsp := tendsto_cumulant_weightedTriangleCount_sparse hk hα hψ hmom hreg.1
  have hprod := hreg.2.mul hsp
  rw [show Λ * ((1 / 6 : ℝ) * triangleFourierIntegral α ψ k) =
    (Λ / 6) * triangleFourierIntegral α ψ k by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hreg.1.1.2.1 (eventually_gt_atTop 0),
    hreg.1.1.2.2.1 (eventually_ge_atTop 1)] with i hci hRi
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  field_simp [hci0.ne', hR0.ne', hN0]

/-- **Obstruction Theorem for Exponentially Integrable Jump Laws on `benchmarkProfile`**:
on `benchmarkProfile` (`ψ(x) = √(x² + 1)`), no probability measure `ν : Measure ℝ` with
`(0 : ℝ) ∈ interior (integrableExpSet id ν)` and positive scale `C > 0` (covering both literal
`C = 1` in `H̃_k^{(1, 3)} = ∫ s^k dP_ζ` and normalized `C = H̃^{(0, 3)}`) can satisfy
`triangleFourierIntegral 1 benchmarkProfile k = C * ∫ s, s^k ∂ν` for every `k ≥ 1`. -/
theorem not_exists_expIntegrable_jumpMeasure_benchmarkProfile :
    ¬ ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (C : ℝ),
      0 < C ∧ (0 : ℝ) ∈ interior (integrableExpSet id ν) ∧
      ∀ k : ℕ, 1 ≤ k → triangleFourierIntegral 1 benchmarkProfile k =
        C * ∫ s : ℝ, s ^ k ∂ν := by
  rintro ⟨ν, hν_prob, C, hC, hν_exp, hmatch⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hν_exp)
  set t : ℝ := ε / 2
  have ht_pos : 0 < t := half_pos hε
  have ht_mem : t ∈ integrableExpSet id ν :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith)
  have hnt_mem : -t ∈ integrableExpSet id ν :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
      dsimp [t]; linarith)
  have hg_int : Integrable (fun s : ℝ ↦ Real.exp (t * s) + Real.exp (-t * s)) ν :=
    ht_mem.add hnt_mem
  set M_t : ℝ := ∫ s : ℝ, (Real.exp (t * s) + Real.exp (-t * s)) ∂ν
  have hMt_pos : 0 < M_t := by
    have hge1 : (1 : ℝ) ≤ M_t := by
      have h1 : (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 := by simp [probReal_univ]
      rw [← h1]
      refine integral_mono (integrable_const 1) hg_int fun s ↦ ?_
      rcases le_total 0 s with hs | hs
      · have hts : 1 ≤ Real.exp (t * s) := Real.one_le_exp (mul_nonneg ht_pos.le hs)
        linarith [Real.exp_pos (-t * s)]
      · have hnts : 1 ≤ Real.exp (-t * s) :=
          Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht_pos.le) hs)
        linarith [Real.exp_pos (t * s)]
    linarith
  have hub : ∀ m : ℕ, 1 ≤ m →
      triangleFourierIntegral 1 benchmarkProfile (2 * m) ≤
        C * M_t * ((2 * m : ℝ) / t) ^ (2 * m) := fun m hm ↦ by
    have hm_int : Integrable (fun s : ℝ ↦ s ^ (2 * m)) ν := by
      simpa using integrable_pow_of_zero_mem_interior_integrableExpSet hν_exp (2 * m)
    have hmom_le : (t ^ (2 * m) / ((2 * m).factorial : ℝ)) * (∫ s : ℝ, s ^ (2 * m) ∂ν) ≤ M_t := by
      rw [← integral_const_mul]
      refine integral_mono (hm_int.const_mul _) hg_int fun s ↦ ?_
      have hpow_abs : (t ^ (2 * m) / ((2 * m).factorial : ℝ)) * s ^ (2 * m) =
          (t * |s|) ^ (2 * m) / ((2 * m).factorial : ℝ) := by
        rw [mul_pow, (even_two_mul m).pow_abs]; ring
      rw [hpow_abs]
      have hexp1 := Real.pow_div_factorial_le_exp (t * |s|)
        (mul_nonneg ht_pos.le (abs_nonneg s)) (2 * m)
      have hexp2 : Real.exp (t * |s|) ≤ Real.exp (t * s) + Real.exp (-t * s) := by
        rcases le_total 0 s with hs | hs
        · rw [abs_of_nonneg hs]; linarith [Real.exp_pos (-t * s)]
        · rw [abs_of_nonpos hs, show t * -s = -t * s by ring]; linarith [Real.exp_pos (t * s)]
      exact hexp1.trans hexp2
    have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have ht_pow_pos : 0 < t ^ (2 * m) := pow_pos ht_pos _
    have hint_le : (∫ s : ℝ, s ^ (2 * m) ∂ν) ≤
        M_t * ((2 * m).factorial : ℝ) / t ^ (2 * m) := by
      rw [le_div_iff₀ ht_pow_pos]
      have h1 := mul_le_mul_of_nonneg_right hmom_le hfac_pos.le
      have hcancel : (t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ s : ℝ, s ^ (2 * m) ∂ν) *
          ((2 * m).factorial : ℝ) =
          (∫ s : ℝ, s ^ (2 * m) ∂ν) * t ^ (2 * m) := by
        field_simp [hfac_pos.ne']
      linarith
    have hfac_le : ((2 * m).factorial : ℝ) ≤ (2 * m : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.factorial_le_pow (2 * m)
    rw [hmatch (2 * m) (by omega)]
    calc C * ∫ s : ℝ, s ^ (2 * m) ∂ν
        ≤ C * (M_t * ((2 * m).factorial : ℝ) / t ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hint_le hC.le
      _ ≤ C * (M_t * (2 * m : ℝ) ^ (2 * m) / t ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le hMt_pos.le)
              ht_pow_pos.le) hC.le
      _ = C * M_t * ((2 * m : ℝ) / t) ^ (2 * m) := by
          rw [div_pow (2 * (m : ℝ)) t, mul_div_assoc, mul_assoc]
  have hlb : ∀ m : ℕ, 1 ≤ m →
      (2 * m : ℝ) ^ (4 * m) * Real.exp (-(8 * (m : ℝ) + 20)) ≤
        triangleFourierIntegral 1 benchmarkProfile (2 * m) := fun m hm ↦ by
    rw [triangleFourierIntegral_eq_spatial isInteractionProfile_benchmarkProfile
      (Or.inr (Or.inr hasAllProfileMoments_benchmarkProfile))]
    have hprod_eq : triangleSpatialIntegral 1 benchmarkProfile (2 * m) =
        ∫ p : ℝ × ℝ,
          edgeKernel 1 benchmarkProfile (2 * m) (-p.1) *
            edgeKernel 1 benchmarkProfile (2 * m) (p.1 - p.2) *
            edgeKernel 1 benchmarkProfile (2 * m) p.2 ∂(volume.prod volume) := by
      rw [integral_prod _ (integrable_prod_triangleKernel isInteractionProfile_benchmarkProfile
        1 (2 * m) (Or.inr (Or.inr hasAllProfileMoments_benchmarkProfile))),
        triangleSpatialIntegral_def]
    rw [hprod_eq]
    set a : ℝ := Real.sqrt (2 * (m : ℝ))
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
    let B : Set (ℝ × ℝ) := Set.Icc (a + 1) (a + 2) ×ˢ Set.Icc (0 : ℝ) 1
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hB_vol : (volume.prod volume).real B = 1 := by
      rw [measureReal_def, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      simp [show a + 2 - (a + 1) = 1 by ring]
    have hpt_box : ∀ p ∈ B,
        (2 * m : ℝ) ^ (4 * m) * Real.exp (-(8 * (m : ℝ) + 20)) ≤
          edgeKernel 1 benchmarkProfile (2 * m) (-p.1) *
            edgeKernel 1 benchmarkProfile (2 * m) (p.1 - p.2) *
            edgeKernel 1 benchmarkProfile (2 * m) p.2 := fun p hp ↦ by
      rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      simp only [edgeKernel_def, sq_benchmarkProfile, one_mul]
      have h1 : 2 * (m : ℝ) ≤ 1 + ((-p.1) ^ 2 + 1) := by
        have : a ^ 2 ≤ (-p.1) ^ 2 := by nlinarith
        linarith
      have h2 : 2 * (m : ℝ) ≤ 1 + ((p.1 - p.2) ^ 2 + 1) := by
        have hdiff : a ≤ p.1 - p.2 := by linarith
        have : a ^ 2 ≤ (p.1 - p.2) ^ 2 := pow_le_pow_left₀ ha_nn hdiff 2
        linarith
      have h3 : (1 : ℝ) ≤ 1 + (p.2 ^ 2 + 1) := by linarith [sq_nonneg p.2]
      have hpoly : (2 * (m : ℝ)) ^ (4 * m) ≤
          (1 + ((-p.1) ^ 2 + 1)) ^ (2 * m) * (1 + ((p.1 - p.2) ^ 2 + 1)) ^ (2 * m) *
            (1 + (p.2 ^ 2 + 1)) ^ (2 * m) := by
        have hp1 : (2 * (m : ℝ)) ^ (2 * m) ≤ (1 + ((-p.1) ^ 2 + 1)) ^ (2 * m) :=
          pow_le_pow_left₀ (by positivity) h1 _
        have hp2 : (2 * (m : ℝ)) ^ (2 * m) ≤ (1 + ((p.1 - p.2) ^ 2 + 1)) ^ (2 * m) :=
          pow_le_pow_left₀ (by positivity) h2 _
        have hp3 : (1 : ℝ) ≤ (1 + (p.2 ^ 2 + 1)) ^ (2 * m) := one_le_pow₀ h3
        calc (2 * (m : ℝ)) ^ (4 * m)
            = (2 * (m : ℝ)) ^ (2 * m) * (2 * (m : ℝ)) ^ (2 * m) * 1 := by
              rw [← pow_add, show 2 * m + 2 * m = 4 * m by omega, mul_one]
          _ ≤ (1 + ((-p.1) ^ 2 + 1)) ^ (2 * m) * (1 + ((p.1 - p.2) ^ 2 + 1)) ^ (2 * m) *
                (1 + (p.2 ^ 2 + 1)) ^ (2 * m) :=
              mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity)) hp3
                zero_le_one (by positivity)
      have hquad : ((-p.1) ^ 2 + 1) + ((p.1 - p.2) ^ 2 + 1) + (p.2 ^ 2 + 1) ≤
          8 * (m : ℝ) + 20 := by
        have hp1_sq : (-p.1) ^ 2 ≤ (a + 2) ^ 2 := by nlinarith
        have hdiff_sq : (p.1 - p.2) ^ 2 ≤ (a + 2) ^ 2 := by nlinarith
        have hp2_sq : p.2 ^ 2 ≤ 1 := by nlinarith
        have ha2_le : (a + 2) ^ 2 ≤ 2 * a ^ 2 + 8 := by nlinarith [sq_nonneg (a - 2)]
        linarith
      have hexp_le : Real.exp (-(8 * (m : ℝ) + 20)) ≤
          Real.exp (-((-p.1) ^ 2 + 1)) * Real.exp (-((p.1 - p.2) ^ 2 + 1)) *
            Real.exp (-(p.2 ^ 2 + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (2 * (m : ℝ)) ^ (4 * m) * Real.exp (-(8 * (m : ℝ) + 20))
          ≤ ((1 + ((-p.1) ^ 2 + 1)) ^ (2 * m) * (1 + ((p.1 - p.2) ^ 2 + 1)) ^ (2 * m) *
              (1 + (p.2 ^ 2 + 1)) ^ (2 * m)) *
              (Real.exp (-((-p.1) ^ 2 + 1)) * Real.exp (-((p.1 - p.2) ^ 2 + 1)) *
                Real.exp (-(p.2 ^ 2 + 1))) :=
            mul_le_mul hpoly hexp_le (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hint_f := integrable_prod_triangleKernel isInteractionProfile_benchmarkProfile
      1 (2 * m) (Or.inr (Or.inr hasAllProfileMoments_benchmarkProfile))
    have hset_le : (∫ p in B,
        edgeKernel 1 benchmarkProfile (2 * m) (-p.1) *
          edgeKernel 1 benchmarkProfile (2 * m) (p.1 - p.2) *
          edgeKernel 1 benchmarkProfile (2 * m) p.2 ∂(volume.prod volume)) ≤
        ∫ p : ℝ × ℝ,
          edgeKernel 1 benchmarkProfile (2 * m) (-p.1) *
            edgeKernel 1 benchmarkProfile (2 * m) (p.1 - p.2) *
            edgeKernel 1 benchmarkProfile (2 * m) p.2 ∂(volume.prod volume) :=
      setIntegral_le_integral hint_f (ae_of_all _ fun p ↦
        mul_nonneg (mul_nonneg (edgeKernel_nonneg zero_le_one _ _ _)
          (edgeKernel_nonneg zero_le_one _ _ _)) (edgeKernel_nonneg zero_le_one _ _ _))
    refine le_trans ?_ hset_le
    have hconst_B : (∫ _ in B, (2 * (m : ℝ)) ^ (4 * m) * Real.exp (-(8 * (m : ℝ) + 20))
        ∂(volume.prod volume)) =
        (2 * (m : ℝ)) ^ (4 * m) * Real.exp (-(8 * (m : ℝ) + 20)) := by
      rw [setIntegral_const, hB_vol, one_smul]
    rw [← hconst_B]
    have hB_lt_top : (volume.prod volume) B < ⊤ := by
      dsimp [B]; rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; exact ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact setIntegral_mono_on (integrableOn_const hB_lt_top.ne) hint_f.integrableOn hB_meas hpt_box
  set K : ℝ := C * M_t * Real.exp 20
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set m₀ : ℕ := max 1 (max (⌈Real.exp 4 / t⌉₊ + 1) (⌈K⌉₊ + 1))
  have hm₀_1 : 1 ≤ m₀ := le_max_left _ _
  have hm₀_t : Real.exp 4 / t < (m₀ : ℝ) := by
    have h1 : ⌈Real.exp 4 / t⌉₊ + 1 ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : Real.exp 4 / t ≤ (⌈Real.exp 4 / t⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈Real.exp 4 / t⌉₊ : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h1
    linarith
  have hm₀_K : K < (m₀ : ℝ) := by
    have h1 : ⌈K⌉₊ + 1 ≤ m₀ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈K⌉₊ : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h1
    linarith
  have hcomb := (hlb m₀ hm₀_1).trans (hub m₀ hm₀_1)
  have hm₀_pos : 0 < (2 * (m₀ : ℝ)) ^ (2 * m₀) := by positivity
  have hbase_ge2 : 2 ≤ (2 * (m₀ : ℝ)) ^ 2 * t ^ 2 * Real.exp (-8) := by
    have hmt : Real.exp 4 < (m₀ : ℝ) * t := (div_lt_iff₀ ht_pos).mp hm₀_t
    have hsq_mt : Real.exp 8 ≤ (m₀ : ℝ) ^ 2 * t ^ 2 := by
      have := pow_le_pow_left₀ (Real.exp_pos 4).le hmt.le 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (4 : ℝ) = 8 by norm_num, mul_pow] at this
      exact this
    have h4 : 4 * Real.exp 8 * Real.exp (-8) ≤ (2 * (m₀ : ℝ)) ^ 2 * t ^ 2 * Real.exp (-8) := by
      have : 4 * Real.exp 8 ≤ (2 * (m₀ : ℝ)) ^ 2 * t ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h4
    linarith
  have hpow_lhs : (2 * (m₀ : ℝ)) ^ (2 * m₀) *
      (((2 * (m₀ : ℝ)) ^ 2 * t ^ 2 * Real.exp (-8)) ^ m₀) ≤
      (2 * (m₀ : ℝ)) ^ (2 * m₀) * K := by
    have hid1 : ((2 * (m₀ : ℝ)) ^ 2 * t ^ 2 * Real.exp (-8)) ^ m₀ =
        (2 * (m₀ : ℝ)) ^ (2 * m₀) * t ^ (2 * m₀) * Real.exp (-(8 * (m₀ : ℝ))) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hid1]
    have hexp_split : Real.exp (-(8 * (m₀ : ℝ) + 20)) =
        Real.exp (-(8 * (m₀ : ℝ))) * (Real.exp 20)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (mul_nonneg (pow_nonneg ht_pos.le (2 * m₀)) (Real.exp_pos 20).le)
    have hlhs_eq : ((2 * (m₀ : ℝ)) ^ (4 * m₀) * Real.exp (-(8 * (m₀ : ℝ) + 20))) *
        (t ^ (2 * m₀) * Real.exp 20) =
        (2 * (m₀ : ℝ)) ^ (2 * m₀) *
          ((2 * (m₀ : ℝ)) ^ (2 * m₀) * t ^ (2 * m₀) * Real.exp (-(8 * (m₀ : ℝ)))) := by
      rw [hexp_split, show 4 * m₀ = 2 * m₀ + 2 * m₀ by omega, pow_add]
      field_simp [(Real.exp_pos 20).ne']
    have hrhs_eq : (C * M_t * ((2 * (m₀ : ℝ)) / t) ^ (2 * m₀)) *
        (t ^ (2 * m₀) * Real.exp 20) =
        (2 * (m₀ : ℝ)) ^ (2 * m₀) * K := by
      dsimp [K]; rw [div_pow]; field_simp [ht_pos.ne']
    linarith
  have h2m_le : (2 : ℝ) ^ m₀ ≤ K := by
    have h1 : (2 : ℝ) ^ m₀ ≤ ((2 * (m₀ : ℝ)) ^ 2 * t ^ 2 * Real.exp (-8)) ^ m₀ :=
      pow_le_pow_left₀ zero_le_two hbase_ge2 m₀
    have h2 : ((2 * (m₀ : ℝ)) ^ 2 * t ^ 2 * Real.exp (-8)) ^ m₀ ≤ K :=
      le_of_mul_le_mul_left hpow_lhs hm₀_pos
    exact h1.trans h2
  have hm_lt_2m : (m₀ : ℝ) < (2 : ℝ) ^ m₀ := by
    exact_mod_cast Nat.lt_two_pow_self (n := m₀)
  linarith

end Papers.arxiv_2407_11667
