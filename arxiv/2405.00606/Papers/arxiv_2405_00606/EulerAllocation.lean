module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Euler's Homogeneous Function Theorem, RORAC Compatibility, and Marginal Bounds

This module formalizes the foundational calculus properties of Euler capital allocation:

1. **Ray homogeneity and Euler's theorem**: For a positively homogeneous risk functional `ρ`,
   the weighted portfolio risk `u ↦ portfolioRisk ρ X u` is positively homogeneous along rays,
   has directional derivative `portfolioRisk ρ X u` at `t = 1`, and satisfies Euler's identity
   `fderiv ℝ (portfolioRisk ρ X) u u = portfolioRisk ρ X u` when differentiable at `u`.
2. **Full allocation and additivity**: Evaluating at unit weights yields the full allocation
   property `∑ i, eulerAllocation ρ X i = ρ (portfolio X)` as well as additivity and scaling
   of directional Euler allocations.
3. **RORAC compatibility (Tasche's theorem)**: When `portfolioRisk ρ X` is differentiable at unit
   weights and asset cash flows are integrable, marginal additions `h • X i` have risk
   derivative `eulerAllocation ρ X i` at `h = 0`, implying
   `IsRoracCompatible P ρ (eulerAllocation ρ) X i`.
4. **Marginal vs. Euler allocation bound**: For a subadditive and positively homogeneous risk
   functional differentiable at unit weights, each asset's Euler allocation is bounded above by
   its standalone risk, and any newly added asset receives at least its marginal risk contribution
   `ρ (X + X_new) - ρ X ≤ eulerAllocation ρ ![X, X_new] 1`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2405_00606

section RayAndEuler

variable {Ω : Type*}

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) :
    u = ∑ i : ι, u i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

variable {ι : Type*} [Fintype ι]

private lemma weighted_sum_smul (X : ι → Ω → ℝ) (u : ι → ℝ) (t : ℝ) :
    (fun ω ↦ ∑ i, (t • u) i * X i ω) = t • (fun ω ↦ ∑ i, u i * X i ω) := by
  ext ω
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Positive homogeneity of `portfolioRisk ρ X` along positive rays `t • u` (`t > 0`). -/
theorem portfolioRisk_smul_of_pos {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hpos : IsPosHomogeneous V ρ) (X : ι → Ω → ℝ) (u : ι → ℝ)
    (hmem : (fun ω ↦ ∑ i, u i * X i ω) ∈ V) {t : ℝ} (ht : 0 < t) :
    portfolioRisk ρ X (t • u) = t * portfolioRisk ρ X u := by
  rw [portfolioRisk_apply, portfolioRisk_apply, weighted_sum_smul]
  exact (isPosHomogeneous_iff.mp hpos) _ hmem t ht

/-- Along any ray `t ↦ t • u`, `portfolioRisk ρ X` is differentiable at `t = 1` with derivative
`portfolioRisk ρ X u` whenever `ρ` is positively homogeneous on `V` containing the ray generator.
-/
theorem hasDerivAt_portfolioRisk_ray {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hpos : IsPosHomogeneous V ρ) (X : ι → Ω → ℝ) (u : ι → ℝ)
    (hmem : (fun ω ↦ ∑ i, u i * X i ω) ∈ V) :
    HasDerivAt (fun t : ℝ ↦ portfolioRisk ρ X (t • u)) (portfolioRisk ρ X u) 1 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t * portfolioRisk ρ X u) (portfolioRisk ρ X u) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (portfolioRisk ρ X u)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
  exact portfolioRisk_smul_of_pos hpos X u hmem ht

/-- Euler's homogeneous function theorem in directional form: if `ρ` is positively homogeneous on
`V` containing `∑ i, u i * X i` and `portfolioRisk ρ X` is Fréchet differentiable at `u`, then
`D(portfolioRisk ρ X)(u)[u] = portfolioRisk ρ X u`. -/
theorem euler_homogeneous_identity {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hpos : IsPosHomogeneous V ρ) {X : ι → Ω → ℝ} {u : ι → ℝ}
    (hmem : (fun ω ↦ ∑ i, u i * X i ω) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) u) :
    fderiv ℝ (portfolioRisk ρ X) u u = portfolioRisk ρ X u := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ portfolioRisk ρ X (t • u))
      (fderiv ℝ (portfolioRisk ρ X) u u) 1 := by
    have hf : HasFDerivAt (portfolioRisk ρ X) (fderiv ℝ (portfolioRisk ρ X) u) ((1 : ℝ) • u) := by
      simpa using hdiff.hasFDerivAt
    have hray : HasDerivAt (fun t : ℝ ↦ t • u) u 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
    exact hf.comp_hasDerivAt (1 : ℝ) hray
  exact hcomp.unique (hasDerivAt_portfolioRisk_ray hpos X u hmem)

/-- Euler's homogeneous function theorem in coordinate form:
`∑ i, u i * ∂(portfolioRisk ρ X)/∂uᵢ (u) = portfolioRisk ρ X u`. -/
theorem euler_homogeneous_sum [DecidableEq ι] {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hpos : IsPosHomogeneous V ρ) {X : ι → Ω → ℝ} {u : ι → ℝ}
    (hmem : (fun ω ↦ ∑ i, u i * X i ω) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) u) :
    ∑ i : ι, u i * fderiv ℝ (portfolioRisk ρ X) u (Pi.single i 1) = portfolioRisk ρ X u := by
  have hlin : fderiv ℝ (portfolioRisk ρ X) u u =
      ∑ i : ι, u i * fderiv ℝ (portfolioRisk ρ X) u (Pi.single i 1) := by
    conv_lhs => arg 2; rw [pi_eq_sum_single u]
    rw [map_sum]
    simp [smul_eq_mul]
  exact hlin.symm.trans (euler_homogeneous_identity hpos hmem hdiff)

/-- Full allocation property of Euler capital allocation: when `ρ` is positively homogeneous on
`V` containing `portfolio X` and `portfolioRisk ρ X` is differentiable at unit weights, the Euler
allocations sum to `ρ (portfolio X)`. -/
theorem euler_full_allocation [DecidableEq ι] {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hpos : IsPosHomogeneous V ρ) {X : ι → Ω → ℝ} (hmem : portfolio X ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) :
    ∑ i : ι, eulerAllocation ρ X i = ρ (portfolio X) := by
  have hmem' : (fun ω ↦ ∑ i : ι, (1 : ℝ) * X i ω) ∈ V := by
    simpa [portfolio_def] using hmem
  have hsum := euler_homogeneous_sum hpos hmem' hdiff
  rw [portfolioRisk_one] at hsum
  simpa [eulerAllocation_apply] using hsum

/-- Additivity of directional Euler capital allocation. -/
theorem eulerAllocationDir_add (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (u v : ι → ℝ) :
    eulerAllocationDir ρ X (u + v) = eulerAllocationDir ρ X u + eulerAllocationDir ρ X v := by
  simp [eulerAllocationDir_apply, map_add]

/-- Real scaling of directional Euler capital allocation. -/
theorem eulerAllocationDir_smul (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (c : ℝ) (u : ι → ℝ) :
    eulerAllocationDir ρ X (c • u) = c * eulerAllocationDir ρ X u := by
  simp [eulerAllocationDir_apply, smul_eq_mul]

/-- Additivity of Euler allocation over any subset of portfolio assets. -/
theorem eulerAllocationDir_sum_single [DecidableEq ι] (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ)
    (S : Finset ι) :
    eulerAllocationDir ρ X (∑ i ∈ S, Pi.single i 1) = ∑ i ∈ S, eulerAllocation ρ X i := by
  simp [eulerAllocationDir_apply, eulerAllocation_apply, map_sum]

/-- Pairwise additivity of Euler allocation: `ρ(Xᵢ + Xⱼ, X) = ρ(Xᵢ, X) + ρ(Xⱼ, X)`. -/
theorem euler_allocation_linear [DecidableEq ι] (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (i j : ι) :
    eulerAllocationDir ρ X (Pi.single i 1 + Pi.single j 1) =
      eulerAllocation ρ X i + eulerAllocation ρ X j := by
  rw [eulerAllocationDir_add]
  simp [eulerAllocationDir_apply, eulerAllocation_apply]

end RayAndEuler

section DirectionalRiskDerivative

variable {Ω : Type*} {ι : Type*} [Fintype ι]

private lemma weighted_sum_one_add_smul (X : ι → Ω → ℝ) (v : ι → ℝ) (h : ℝ) :
    (fun ω ↦ ∑ j : ι, (((fun _ : ι ↦ (1 : ℝ)) + h • v) j) * X j ω) =
      portfolio X + h • (fun ω ↦ ∑ j : ι, v j * X j ω) := by
  ext ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, portfolio_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma weighted_sum_single [DecidableEq ι] (X : ι → Ω → ℝ) (i : ι) :
    (fun ω ↦ ∑ j : ι, (Pi.single i (1 : ℝ) : ι → ℝ) j * X j ω) = X i := by
  ext ω
  simp [Pi.single_apply]

/-- Perturbing unit weights in direction `v` by `h` evaluates `portfolioRisk ρ X` at the
perturbed cash flow `portfolio X + h • (∑ j, v j * X j)`. -/
theorem portfolioRisk_one_add_smul (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (v : ι → ℝ) (h : ℝ) :
    portfolioRisk ρ X ((fun _ ↦ 1) + h • v) =
      ρ (portfolio X + h • (fun ω ↦ ∑ j : ι, v j * X j ω)) := by
  rw [portfolioRisk_apply, weighted_sum_one_add_smul]

/-- Perturbing unit weights in coordinate `i` by `h` evaluates `portfolioRisk ρ X` at
`portfolio X + h • X i`. -/
theorem portfolioRisk_one_add_smul_single [DecidableEq ι] (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ)
    (i : ι) (h : ℝ) :
    portfolioRisk ρ X ((fun _ ↦ 1) + h • Pi.single i 1) = ρ (portfolio X + h • X i) := by
  rw [portfolioRisk_one_add_smul, weighted_sum_single]

/-- Directional derivative of `h ↦ ρ (portfolio X + h • ∑ j, v j * X j)` at `h = 0` equals
`eulerAllocationDir ρ X v`. -/
theorem hasDerivAt_risk_add_smul_dir {ρ : (Ω → ℝ) → ℝ} {X : ι → Ω → ℝ}
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) (v : ι → ℝ) :
    HasDerivAt (fun h : ℝ ↦ ρ (portfolio X + h • (fun ω ↦ ∑ j : ι, v j * X j ω)))
      (eulerAllocationDir ρ X v) 0 := by
  have hcomp : HasDerivAt (fun h : ℝ ↦ portfolioRisk ρ X ((fun _ ↦ 1) + h • v))
      (fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) v) 0 := by
    have hf : HasFDerivAt (portfolioRisk ρ X) (fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
        ((fun _ : ι ↦ (1 : ℝ)) + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have hline : HasDerivAt (fun h : ℝ ↦ (fun _ : ι ↦ (1 : ℝ)) + h • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (fun _ : ι ↦ (1 : ℝ))
    exact hf.comp_hasDerivAt (0 : ℝ) hline
  have hcongr : (fun h : ℝ ↦ portfolioRisk ρ X ((fun _ ↦ 1) + h • v)) =
      (fun h : ℝ ↦ ρ (portfolio X + h • (fun ω ↦ ∑ j : ι, v j * X j ω))) := by
    ext h
    exact portfolioRisk_one_add_smul ρ X v h
  rw [hcongr, ← eulerAllocationDir_apply] at hcomp
  exact hcomp

/-- Marginal risk derivative along asset `i`: `d/dh|_{h=0} ρ (portfolio X + h • X i) =
eulerAllocation ρ X i`. -/
theorem hasDerivAt_risk_add_smul_asset [DecidableEq ι] {ρ : (Ω → ℝ) → ℝ} {X : ι → Ω → ℝ}
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) (i : ι) :
    HasDerivAt (fun h : ℝ ↦ ρ (portfolio X + h • X i)) (eulerAllocation ρ X i) 0 := by
  have hdir := hasDerivAt_risk_add_smul_dir hdiff (Pi.single i 1)
  rw [weighted_sum_single, eulerAllocationDir_apply, ← eulerAllocation_apply] at hdir
  exact hdir

end DirectionalRiskDerivative

section RoracCompatibility

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

private lemma integral_portfolio_add_smul {P : Measure Ω} {Y Z : Ω → ℝ}
    (hY : Integrable Y P) (hZ : Integrable Z P) (h : ℝ) :
    (∫ ω, (Y + h • Z) ω ∂P) = (∫ ω, Y ω ∂P) + h * (∫ ω, Z ω ∂P) := by
  rw [Pi.add_def, integral_add hY (hZ.smul h)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]

private lemma hasDerivAt_integral_add_smul {P : Measure Ω} {Y Z : Ω → ℝ}
    (hY : Integrable Y P) (hZ : Integrable Z P) :
    HasDerivAt (fun h : ℝ ↦ ∫ ω, (Y + h • Z) ω ∂P) (∫ ω, Z ω ∂P) 0 := by
  have hlin : HasDerivAt (fun h : ℝ ↦ (∫ ω, Y ω ∂P) + h * (∫ ω, Z ω ∂P)) (∫ ω, Z ω ∂P) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ ω, Z ω ∂P)).const_add (∫ ω, Y ω ∂P)
  have hcongr : (fun h : ℝ ↦ ∫ ω, (Y + h • Z) ω ∂P) =
      (fun h : ℝ ↦ (∫ ω, Y ω ∂P) + h * (∫ ω, Z ω ∂P)) := by
    ext h
    exact integral_portfolio_add_smul hY hZ h
  rwa [hcongr]

/-- Derivative of portfolio RORAC along marginal additions `h • X i` at `h = 0`. -/
theorem hasDerivAt_portfolioRorac_add_smul_asset [DecidableEq ι] {P : Measure Ω}
    {ρ : (Ω → ℝ) → ℝ} {X : ι → Ω → ℝ} {i : ι}
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    (hIntX : Integrable (portfolio X) P)
    (hIntXi : Integrable (X i) P)
    (hρ0 : ρ (portfolio X) ≠ 0) :
    HasDerivAt (fun h : ℝ ↦ portfolioRorac P ρ (portfolio X + h • X i))
      (((∫ ω, X i ω ∂P) * ρ (portfolio X) -
        (∫ ω, portfolio X ω ∂P) * eulerAllocation ρ X i) / ρ (portfolio X) ^ 2) 0 := by
  have hnum := hasDerivAt_integral_add_smul hIntX hIntXi
  have hden := hasDerivAt_risk_add_smul_asset hdiff i
  have hden0 : (fun h : ℝ ↦ ρ (portfolio X + h • X i)) 0 ≠ 0 := by
    simpa using hρ0
  have hdiv := hnum.div hden hden0
  simp only [zero_smul, add_zero] at hdiv
  simp_rw [portfolioRorac_apply]
  exact hdiv

private lemma exists_Ioo_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d 0) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε, g 0 < g h := by
  have hslope := hg.tendsto_slope_zero
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 {0}ᶜ, 0 < h⁻¹ • (g h - g 0) := by
    simpa using hslope.eventually (Ioi_mem_nhds hd)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun h hh ↦ ?_⟩
  have hmem : h ∈ Metric.ball (0 : ℝ) ε ∩ ({0}ᶜ : Set ℝ) := by
    refine ⟨?_, ne_of_gt hh.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hh.2
  have hpos : 0 < h⁻¹ * (g h - g 0) := by
    simpa [smul_eq_mul] using hball hmem
  have hdiff_pos : 0 < g h - g 0 := by
    have := mul_pos hh.1 hpos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hh.1), one_mul] at this
  linarith

/-- Tasche's RORAC compatibility theorem: Euler capital allocation is RORAC compatible whenever
`portfolioRisk ρ X` is differentiable at unit weights, both `eulerAllocation ρ X i` and
`ρ (portfolio X)` are strictly positive, and the portfolio and asset `i` cash flows are
`P`-integrable. -/
theorem euler_rorac_compatible [DecidableEq ι] {P : Measure Ω} {ρ : (Ω → ℝ) → ℝ}
    {X : ι → Ω → ℝ} {i : ι}
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    (hIntX : Integrable (portfolio X) P)
    (hIntXi : Integrable (X i) P)
    (halloc_pos : 0 < eulerAllocation ρ X i)
    (hρ_pos : 0 < ρ (portfolio X)) :
    IsRoracCompatible P ρ (eulerAllocation ρ) X i := by
  rw [isRoracCompatible_iff]
  intro hrorac_lt
  rw [portfolioRorac_apply, allocatedRorac_apply] at hrorac_lt
  have hcross :
      (∫ ω, portfolio X ω ∂P) * eulerAllocation ρ X i < (∫ ω, X i ω ∂P) * ρ (portfolio X) :=
    (div_lt_div_iff₀ hρ_pos halloc_pos).mp hrorac_lt
  have hd_pos : 0 < ((∫ ω, X i ω ∂P) * ρ (portfolio X) -
      (∫ ω, portfolio X ω ∂P) * eulerAllocation ρ X i) / ρ (portfolio X) ^ 2 :=
    div_pos (sub_pos.mpr hcross) (sq_pos_of_pos hρ_pos)
  have hg := hasDerivAt_portfolioRorac_add_smul_asset hdiff hIntX hIntXi (ne_of_gt hρ_pos)
  rcases exists_Ioo_lt_of_hasDerivAt_pos hg hd_pos with ⟨ε, hε, hlt⟩
  refine ⟨ε, hε, fun h hh ↦ ?_⟩
  simpa using hlt h hh

/-- Adding any nonnegative constant `δ ≥ 0` to every asset's Euler allocation preserves
one-directional `IsRoracCompatible` whenever `0 < ∫ ω, X i ω ∂P`, `0 < eulerAllocation ρ X i`,
and `0 < ρ (portfolio X)`. Thus one-directional RORAC compatibility alone cannot enforce
uniqueness of Euler allocation. -/
theorem euler_add_const_rorac_compatible_of_pos [DecidableEq ι] {P : Measure Ω}
    {ρ : (Ω → ℝ) → ℝ} {X : ι → Ω → ℝ} {i : ι}
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    (hIntX : Integrable (portfolio X) P)
    (hIntXi : Integrable (X i) P)
    (halloc_pos : 0 < eulerAllocation ρ X i)
    (hρ_pos : 0 < ρ (portfolio X))
    (hmean_pos : 0 < ∫ ω, X i ω ∂P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRoracCompatible P ρ (fun Y k ↦ eulerAllocation ρ Y k + δ) X i := by
  rw [isRoracCompatible_iff]
  intro hlt
  have he_lt :
      allocatedRorac P (fun Y k ↦ eulerAllocation ρ Y k + δ) X i ≤
        allocatedRorac P (eulerAllocation ρ) X i := by
    simp only [allocatedRorac_apply]
    exact div_le_div_of_nonneg_left hmean_pos.le halloc_pos (by linarith)
  exact (isRoracCompatible_iff.mp
    (euler_rorac_compatible hdiff hIntX hIntXi halloc_pos hρ_pos)) (lt_of_lt_of_le hlt he_lt)

private lemma exists_Ioo_gt_of_hasDerivAt_neg {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d 0) (hd : d < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε, g h < g 0 := by
  have hslope := hg.neg.tendsto_slope_zero
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 {0}ᶜ, 0 < h⁻¹ • ((-g) h - (-g) 0) := by
    simpa using hslope.eventually (Ioi_mem_nhds (neg_pos.mpr hd))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun h hh ↦ ?_⟩
  have hmem : h ∈ Metric.ball (0 : ℝ) ε ∩ ({0}ᶜ : Set ℝ) := by
    refine ⟨?_, ne_of_gt hh.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hh.2
  have hpos : 0 < h⁻¹ * (-g h - -g 0) := by
    simpa [smul_eq_mul] using hball hmem
  have hdiff_pos : 0 < -g h - -g 0 := by
    have := mul_pos hh.1 hpos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hh.1), one_mul] at this
  linarith

/-- Bidirectional RORAC compatibility (strengthening Section 2's one-directional
`IsRoracCompatible` to Tasche's two-sided condition): asset `i` strictly increases portfolio
RORAC for small positive increments when `RORAC(X_i, X) > RORAC(X)` and strictly decreases
portfolio RORAC when `RORAC(X_i, X) < RORAC(X)`. -/
def IsBidirectionalRoracCompatible (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ)
    (alloc : (ι → Ω → ℝ) → ι → ℝ) (X : ι → Ω → ℝ) (i : ι) : Prop :=
  IsRoracCompatible P ρ alloc X i ∧
    (allocatedRorac P alloc X i < portfolioRorac P ρ (portfolio X) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε,
        portfolioRorac P ρ (portfolio X + h • X i) < portfolioRorac P ρ (portfolio X))

/-- Definitional equality for `IsBidirectionalRoracCompatible`. -/
lemma isBidirectionalRoracCompatible_def (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ)
    (alloc : (ι → Ω → ℝ) → ι → ℝ) (X : ι → Ω → ℝ) (i : ι) :
    IsBidirectionalRoracCompatible P ρ alloc X i =
      (IsRoracCompatible P ρ alloc X i ∧
        (allocatedRorac P alloc X i < portfolioRorac P ρ (portfolio X) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε,
            portfolioRorac P ρ (portfolio X + h • X i) < portfolioRorac P ρ (portfolio X))) := by
  unfold IsBidirectionalRoracCompatible; rfl

/-- Pointwise characterization of `IsBidirectionalRoracCompatible`. -/
@[simp] lemma isBidirectionalRoracCompatible_iff {P : Measure Ω} {ρ : (Ω → ℝ) → ℝ}
    {alloc : (ι → Ω → ℝ) → ι → ℝ} {X : ι → Ω → ℝ} {i : ι} :
    IsBidirectionalRoracCompatible P ρ alloc X i ↔
      (IsRoracCompatible P ρ alloc X i ∧
        (allocatedRorac P alloc X i < portfolioRorac P ρ (portfolio X) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε,
            portfolioRorac P ρ (portfolio X + h • X i) <
              portfolioRorac P ρ (portfolio X))) := by
  unfold IsBidirectionalRoracCompatible; exact Iff.rfl

/-- Euler capital allocation is bidirectionally RORAC compatible whenever `portfolioRisk ρ X` is
differentiable at unit weights, `eulerAllocation ρ X i > 0`, `ρ (portfolio X) > 0`, and the
portfolio and asset `i` cash flows are `P`-integrable. -/
theorem euler_rorac_compatible_bidirectional [DecidableEq ι] {P : Measure Ω} {ρ : (Ω → ℝ) → ℝ}
    {X : ι → Ω → ℝ} {i : ι}
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    (hIntX : Integrable (portfolio X) P)
    (hIntXi : Integrable (X i) P)
    (halloc_pos : 0 < eulerAllocation ρ X i)
    (hρ_pos : 0 < ρ (portfolio X)) :
    IsBidirectionalRoracCompatible P ρ (eulerAllocation ρ) X i := by
  refine ⟨euler_rorac_compatible hdiff hIntX hIntXi halloc_pos hρ_pos, fun hrorac_gt ↦ ?_⟩
  rw [portfolioRorac_apply, allocatedRorac_apply] at hrorac_gt
  have hcross :
      (∫ ω, X i ω ∂P) * ρ (portfolio X) < (∫ ω, portfolio X ω ∂P) * eulerAllocation ρ X i :=
    (div_lt_div_iff₀ halloc_pos hρ_pos).mp hrorac_gt
  have hd_neg : ((∫ ω, X i ω ∂P) * ρ (portfolio X) -
      (∫ ω, portfolio X ω ∂P) * eulerAllocation ρ X i) / ρ (portfolio X) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hcross) (sq_pos_of_pos hρ_pos)
  have hg := hasDerivAt_portfolioRorac_add_smul_asset hdiff hIntX hIntXi (ne_of_gt hρ_pos)
  rcases exists_Ioo_gt_of_hasDerivAt_neg hg hd_neg with ⟨ε, hε, hlt⟩
  refine ⟨ε, hε, fun h hh ↦ ?_⟩
  simpa using hlt h hh

end RoracCompatibility

section DeterministicShifts

variable {Ω : Type*} {ι : Type*} [Fintype ι]

private lemma portfolio_update_add_const [DecidableEq ι] (X : ι → Ω → ℝ) (j : ι) (c : ℝ) :
    portfolio (Function.update X j (fun ω ↦ X j ω + c)) = fun ω ↦ portfolio X ω + c := by
  ext ω
  simp only [portfolio_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  have hrest : ∑ k ∈ Finset.univ.erase j, Function.update X j (fun ω ↦ X j ω + c) k ω =
      ∑ k ∈ Finset.univ.erase j, X k ω := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  ring

private lemma portfolioRisk_update_add_const [DecidableEq ι] {V : Set (Ω → ℝ)}
    {ρ : (Ω → ℝ) → ℝ} (htrans : IsCashFlowTranslationInvariant V ρ)
    {X : ι → Ω → ℝ} (hspan : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X k ω) ∈ V)
    (j : ι) (c : ℝ) (u : ι → ℝ) :
    portfolioRisk ρ (Function.update X j (fun ω ↦ X j ω + c)) u =
      portfolioRisk ρ X u - u j * c := by
  have hsum : (fun ω ↦ ∑ k : ι, u k * Function.update X j (fun ω ↦ X j ω + c) k ω) =
      fun ω ↦ (∑ k : ι, u k * X k ω) + u j * c := by
    ext ω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hrest : ∑ k ∈ Finset.univ.erase j,
        u k * Function.update X j (fun ω ↦ X j ω + c) k ω =
        ∑ k ∈ Finset.univ.erase j, u k * X k ω := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring
  rw [portfolioRisk_apply, portfolioRisk_apply, hsum]
  exact (isCashFlowTranslationInvariant_iff.mp htrans) _ (hspan u) (u j * c)

private lemma hasFDerivAt_portfolioRisk_update_add_const [DecidableEq ι] {V : Set (Ω → ℝ)}
    {ρ : (Ω → ℝ) → ℝ} (htrans : IsCashFlowTranslationInvariant V ρ)
    {X : ι → Ω → ℝ} (hspan : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X k ω) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) (j : ι) (c : ℝ) :
    HasFDerivAt (portfolioRisk ρ (Function.update X j (fun ω ↦ X j ω + c)))
      (fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) - c • ContinuousLinearMap.proj j)
      (fun _ ↦ 1) := by
  have hlin : HasFDerivAt (fun u : ι → ℝ ↦ portfolioRisk ρ X u - u j * c)
      (fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) - c • ContinuousLinearMap.proj j)
      (fun _ ↦ 1) := by
    have hproj : HasFDerivAt (fun u : ι → ℝ ↦ u j * c)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) (fun _ ↦ 1) := by
      have h := (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt
        (x := fun _ : ι ↦ (1 : ℝ))
      convert h using 1
      ext u
      simp [smul_eq_mul, mul_comm]
    exact hdiff.hasFDerivAt.sub hproj
  refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  exact portfolioRisk_update_add_const htrans hspan j c u

/-- Differentiability at unit weights is preserved under deterministic cash shifts
`Function.update X j (fun ω ↦ X j ω + c)` of any portfolio asset when `ρ` is cash-flow
translation invariant on `V`. -/
theorem differentiableAt_portfolioRisk_update_add_const [DecidableEq ι] {V : Set (Ω → ℝ)}
    {ρ : (Ω → ℝ) → ℝ} (htrans : IsCashFlowTranslationInvariant V ρ)
    {X : ι → Ω → ℝ} (hspan : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X k ω) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) (j : ι) (c : ℝ) :
    DifferentiableAt ℝ (portfolioRisk ρ (Function.update X j (fun ω ↦ X j ω + c)))
      (fun _ ↦ 1) :=
  (hasFDerivAt_portfolioRisk_update_add_const htrans hspan hdiff j c).differentiableAt

/-- Shifting a distinct asset `j ≠ i` by a deterministic cash constant `c` leaves asset `i`'s
Euler allocation invariant under cash-flow translation invariance. -/
theorem eulerAllocation_update_add_const_ne [DecidableEq ι] {V : Set (Ω → ℝ)}
    {ρ : (Ω → ℝ) → ℝ} (htrans : IsCashFlowTranslationInvariant V ρ)
    {X : ι → Ω → ℝ} (hspan : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X k ω) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) {i j : ι} (hij : j ≠ i)
    (c : ℝ) :
    eulerAllocation ρ (Function.update X j (fun ω ↦ X j ω + c)) i =
      eulerAllocation ρ X i := by
  rw [eulerAllocation_apply,
    (hasFDerivAt_portfolioRisk_update_add_const htrans hspan hdiff j c).fderiv]
  simp [eulerAllocation_apply, Pi.single_eq_of_ne hij]

/-- Shifting asset `i` itself by a deterministic cash constant `c` translates asset `i`'s Euler
allocation by `-c` under cash-flow translation invariance. -/
theorem eulerAllocation_update_add_const_self [DecidableEq ι] {V : Set (Ω → ℝ)}
    {ρ : (Ω → ℝ) → ℝ} (htrans : IsCashFlowTranslationInvariant V ρ)
    {X : ι → Ω → ℝ} (hspan : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X k ω) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) (i : ι) (c : ℝ) :
    eulerAllocation ρ (Function.update X i (fun ω ↦ X i ω + c)) i =
      eulerAllocation ρ X i - c := by
  rw [eulerAllocation_apply,
    (hasFDerivAt_portfolioRisk_update_add_const htrans hspan hdiff i c).fderiv]
  simp [eulerAllocation_apply, smul_eq_mul]

end DeterministicShifts

section RoracUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

private lemma integrable_sum_univ {P : Measure Ω} {X : ι → Ω → ℝ}
    (hInt : ∀ k, Integrable (X k) P) :
    Integrable (portfolio X) P := by
  rw [portfolio_def]
  have hsum : ∀ s : Finset ι, Integrable (fun ω ↦ ∑ k ∈ s, X k ω) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      convert (hInt a).add ih using 1
  exact hsum Finset.univ

/-- Repaired Tasche RORAC-compatibility uniqueness theorem (nonzero asset mean): strengthens
Section 2's one-directional `IsRoracCompatible` (where uniqueness fails via
`euler_add_const_rorac_compatible_of_pos`) to two-sided `IsBidirectionalRoracCompatible`. If `ρ`
is cash-flow translation invariant on `V` containing linear combinations of `X`,
`portfolioRisk ρ X` is differentiable at unit weights, and an allocation rule `alloc` is invariant
and bidirectionally RORAC-compatible under deterministic cash shifts
`Function.update X j (fun ω ↦ X j ω + c)` (`j ≠ i`) keeping total risk positive (with positivity
guards on mean-plus-allocation and mean-plus-risk), then `alloc X i = eulerAllocation ρ X i`. -/
theorem euler_unique_of_rorac_compatible_of_mean_ne_zero [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (htrans : IsCashFlowTranslationInvariant V ρ)
    {X : ι → Ω → ℝ} (hspan : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X k ω) ∈ V)
    (hInt : ∀ k, Integrable (X k) P)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    {i j : ι} (hij : j ≠ i)
    (he_pos : 0 < eulerAllocation ρ X i)
    (hμi_ne : ∫ ω, X i ω ∂P ≠ 0)
    (hμe_pos : 0 < (∫ ω, X i ω ∂P) + eulerAllocation ρ X i)
    (hμρ_pos : 0 < (∫ ω, portfolio X ω ∂P) + ρ (portfolio X))
    {alloc : (ι → Ω → ℝ) → ι → ℝ}
    (ha_pos : 0 < alloc X i)
    (hμa_pos : 0 < (∫ ω, X i ω ∂P) + alloc X i)
    (hshift : ∀ c : ℝ, c < ρ (portfolio X) →
      alloc (Function.update X j (fun ω ↦ X j ω + c)) i = alloc X i)
    (hcompat : ∀ c : ℝ, c < ρ (portfolio X) →
      IsBidirectionalRoracCompatible P ρ alloc
        (Function.update X j (fun ω ↦ X j ω + c)) i) :
    alloc X i = eulerAllocation ρ X i := by
  by_contra hne
  set μi : ℝ := ∫ ω, X i ω ∂P
  set μ : ℝ := ∫ ω, portfolio X ω ∂P
  set e : ℝ := eulerAllocation ρ X i
  set a : ℝ := alloc X i
  set r : ℝ := ρ (portfolio X)
  have hIntPort : Integrable (portfolio X) P := integrable_sum_univ hInt
  have hratio_ne : μi / a ≠ μi / e := by
    intro heq
    have hmul : μi * e = μi * a := (div_eq_div_iff ha_pos.ne' he_pos.ne').mp heq
    exact hne (mul_left_cancel₀ hμi_ne hmul).symm
  set q : ℝ := (μi / a + μi / e) / 2
  have hqa_gt : -1 < μi / a := by
    rw [lt_div_iff₀ ha_pos]
    linarith
  have hqe_gt : -1 < μi / e := by
    rw [lt_div_iff₀ he_pos]
    linarith
  have hq_gt : -1 < q := by dsimp [q]; linarith
  have h1q_pos : 0 < 1 + q := by linarith
  set c : ℝ := (q * r - μ) / (1 + q)
  have hrc_pos : 0 < r - c := by
    have hrc : r - c = (μ + r) / (1 + q) := by
      dsimp [c]
      field_simp [h1q_pos.ne']
      ring
    rw [hrc]
    exact div_pos hμρ_pos h1q_pos
  have hc_lt : c < r := sub_pos.mp hrc_pos
  let X' : ι → Ω → ℝ := Function.update X j (fun ω ↦ X j ω + c)
  have hX'i : X' i = X i := Function.update_of_ne hij.symm _ _
  have hportX' : portfolio X' = fun ω ↦ portfolio X ω + c :=
    portfolio_update_add_const X j c
  have hIntX' : Integrable (portfolio X') P := by
    rw [hportX']
    exact hIntPort.add (integrable_const c)
  have hIntX'i : Integrable (X' i) P := by
    rw [hX'i]
    exact hInt i
  have hport_mem : portfolio X ∈ V := by
    simpa [portfolio_def] using hspan (fun _ ↦ 1)
  have hρX' : ρ (portfolio X') = r - c := by
    rw [hportX']
    exact (isCashFlowTranslationInvariant_iff.mp htrans) (portfolio X) hport_mem c
  have hdiff' : DifferentiableAt ℝ (portfolioRisk ρ X') (fun _ ↦ 1) :=
    differentiableAt_portfolioRisk_update_add_const htrans hspan hdiff j c
  have he' : eulerAllocation ρ X' i = e :=
    eulerAllocation_update_add_const_ne htrans hspan hdiff hij c
  have ha' : alloc X' i = a := hshift c hc_lt
  have hμX' : (∫ ω, portfolio X' ω ∂P) = μ + c := by
    rw [hportX', integral_add hIntPort (integrable_const c), integral_const, probReal_univ,
      one_smul]
  have hroracX' : portfolioRorac P ρ (portfolio X') = q := by
    rw [portfolioRorac_apply, hμX', hρX']
    have hnum : μ + c = q * (μ + r) / (1 + q) := by
      dsimp [c]
      field_simp [h1q_pos.ne']
      ring
    have hden : r - c = (μ + r) / (1 + q) := by
      dsimp [c]
      field_simp [h1q_pos.ne']
      ring
    rw [hnum, hden]
    field_simp [h1q_pos.ne', hμρ_pos.ne']
  have hallocRorac : allocatedRorac P alloc X' i = μi / a := by
    rw [allocatedRorac_apply, hX'i, ha']
  have heulerRorac : allocatedRorac P (eulerAllocation ρ) X' i = μi / e := by
    rw [allocatedRorac_apply, hX'i, he']
  have he_bi := euler_rorac_compatible_bidirectional hdiff' hIntX' hIntX'i
    (by rw [he']; exact he_pos) (by rw [hρX']; exact hrc_pos)
  have ha_bi := hcompat c hc_lt
  rcases hratio_ne.lt_or_gt with hlt | hgt
  · have h1 : allocatedRorac P alloc X' i < portfolioRorac P ρ (portfolio X') := by
      rw [hallocRorac, hroracX']; dsimp [q]; linarith
    have h2 : portfolioRorac P ρ (portfolio X') <
        allocatedRorac P (eulerAllocation ρ) X' i := by
      rw [hroracX', heulerRorac]; dsimp [q]; linarith
    rcases ha_bi.2 h1 with ⟨ε₁, hε₁, hdec⟩
    rcases (isRoracCompatible_iff.mp he_bi.1) h2 with ⟨ε₂, hε₂, hinc⟩
    set h : ℝ := min (ε₁ / 2) (ε₂ / 2)
    have hh_pos : 0 < h := lt_min (half_pos hε₁) (half_pos hε₂)
    exact lt_asymm
      (hinc h ⟨hh_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩)
      (hdec h ⟨hh_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)⟩)
  · have h1 : portfolioRorac P ρ (portfolio X') < allocatedRorac P alloc X' i := by
      rw [hroracX', hallocRorac]; dsimp [q]; linarith
    have h2 : allocatedRorac P (eulerAllocation ρ) X' i <
        portfolioRorac P ρ (portfolio X') := by
      rw [heulerRorac, hroracX']; dsimp [q]; linarith
    rcases (isRoracCompatible_iff.mp ha_bi.1) h1 with ⟨ε₁, hε₁, hinc⟩
    rcases he_bi.2 h2 with ⟨ε₂, hε₂, hdec⟩
    set h : ℝ := min (ε₁ / 2) (ε₂ / 2)
    have hh_pos : 0 < h := lt_min (half_pos hε₁) (half_pos hε₂)
    exact lt_asymm
      (hinc h ⟨hh_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)⟩)
      (hdec h ⟨hh_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩)

/-- Repaired general Tasche RORAC-compatibility uniqueness theorem: extends
`euler_unique_of_rorac_compatible_of_mean_ne_zero` to zero-mean assets by allowing an auxiliary
deterministic cash shift `c₁` on asset `i` whenever `∫ ω, X i ω ∂P = 0`. -/
theorem euler_unique_of_rorac_compatible [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (htrans : IsCashFlowTranslationInvariant V ρ)
    (hV_const : ∀ Z ∈ V, ∀ c : ℝ, (fun ω ↦ Z ω + c) ∈ V)
    {X : ι → Ω → ℝ} (hspan : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X k ω) ∈ V)
    (hInt : ∀ k, Integrable (X k) P)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    {i j : ι} (hij : j ≠ i)
    (he_pos : 0 < eulerAllocation ρ X i) (hρ_pos : 0 < ρ (portfolio X))
    (hμe_pos : 0 < (∫ ω, X i ω ∂P) + eulerAllocation ρ X i)
    (hμρ_pos : 0 < (∫ ω, portfolio X ω ∂P) + ρ (portfolio X))
    {alloc : (ι → Ω → ℝ) → ι → ℝ}
    (ha_pos : 0 < alloc X i)
    (hμa_pos : 0 < (∫ ω, X i ω ∂P) + alloc X i)
    (hshift_self : ∀ c₁ : ℝ, 0 ≤ c₁ →
      c₁ < min (eulerAllocation ρ X i) (min (alloc X i) (ρ (portfolio X))) →
      alloc (Function.update X i (fun ω ↦ X i ω + c₁)) i = alloc X i - c₁)
    (hshift_other : ∀ c₁ : ℝ, 0 ≤ c₁ →
      c₁ < min (eulerAllocation ρ X i) (min (alloc X i) (ρ (portfolio X))) →
      let X₁ := Function.update X i (fun ω ↦ X i ω + c₁)
      ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
        alloc (Function.update X₁ j (fun ω ↦ X₁ j ω + c₂)) i = alloc X₁ i)
    (hcompat : ∀ c₁ : ℝ, 0 ≤ c₁ →
      c₁ < min (eulerAllocation ρ X i) (min (alloc X i) (ρ (portfolio X))) →
      let X₁ := Function.update X i (fun ω ↦ X i ω + c₁)
      ∀ c₂ : ℝ, c₂ < ρ (portfolio X₁) →
        IsBidirectionalRoracCompatible P ρ alloc
          (Function.update X₁ j (fun ω ↦ X₁ j ω + c₂)) i) :
    alloc X i = eulerAllocation ρ X i := by
  by_cases hμi0 : ∫ ω, X i ω ∂P = 0
  · set c₁ : ℝ := min (eulerAllocation ρ X i) (min (alloc X i) (ρ (portfolio X))) / 2
    have hm_pos : 0 < min (eulerAllocation ρ X i) (min (alloc X i) (ρ (portfolio X))) :=
      lt_min he_pos (lt_min ha_pos hρ_pos)
    have hc₁_nn : 0 ≤ c₁ := by positivity
    have hc₁_pos : 0 < c₁ := half_pos hm_pos
    have hc₁_lt : c₁ < min (eulerAllocation ρ X i) (min (alloc X i) (ρ (portfolio X))) :=
      half_lt_self hm_pos
    let X₁ : ι → Ω → ℝ := Function.update X i (fun ω ↦ X i ω + c₁)
    have hspan₁ : ∀ u : ι → ℝ, (fun ω ↦ ∑ k : ι, u k * X₁ k ω) ∈ V := by
      intro u
      have hsub : (fun ω ↦ ∑ k : ι, u k * X₁ k ω) =
          fun ω ↦ (∑ k : ι, u k * X k ω) + u i * c₁ := by
        ext ω
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [X₁, Function.update_self]
        have hrest : ∑ k ∈ Finset.univ.erase i, u k * X₁ k ω =
            ∑ k ∈ Finset.univ.erase i, u k * X k ω := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp only [X₁]
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        ring
      rw [hsub]
      exact hV_const _ (hspan u) (u i * c₁)
    have hInt₁ : ∀ k, Integrable (X₁ k) P := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa [X₁] using (hInt k).add (integrable_const c₁)
      · simpa [X₁, Function.update_of_ne hk] using hInt k
    have hdiff₁ : DifferentiableAt ℝ (portfolioRisk ρ X₁) (fun _ ↦ 1) :=
      differentiableAt_portfolioRisk_update_add_const htrans hspan hdiff i c₁
    have he₁_eq : eulerAllocation ρ X₁ i = eulerAllocation ρ X i - c₁ :=
      eulerAllocation_update_add_const_self htrans hspan hdiff i c₁
    have ha₁_eq : alloc X₁ i = alloc X i - c₁ := hshift_self c₁ hc₁_nn hc₁_lt
    have he₁_pos : 0 < eulerAllocation ρ X₁ i := by
      rw [he₁_eq]
      have : c₁ < eulerAllocation ρ X i :=
        lt_of_lt_of_le hc₁_lt (min_le_left _ _)
      linarith
    have ha₁_pos : 0 < alloc X₁ i := by
      rw [ha₁_eq]
      have : c₁ < alloc X i :=
        lt_of_lt_of_le hc₁_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hport₁ : portfolio X₁ = fun ω ↦ portfolio X ω + c₁ :=
      portfolio_update_add_const X i c₁
    have hport_mem : portfolio X ∈ V := by
      simpa [portfolio_def] using hspan (fun _ ↦ 1)
    have hρ₁_eq : ρ (portfolio X₁) = ρ (portfolio X) - c₁ := by
      rw [hport₁]
      exact (isCashFlowTranslationInvariant_iff.mp htrans) (portfolio X) hport_mem c₁
    have hρ₁_pos : 0 < ρ (portfolio X₁) := by
      rw [hρ₁_eq]
      have : c₁ < ρ (portfolio X) :=
        lt_of_lt_of_le hc₁_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    have hμ₁_eq : (∫ ω, X₁ i ω ∂P) = c₁ := by
      have hXi : X₁ i = fun ω ↦ X i ω + c₁ := Function.update_self i _ X
      rw [hXi, integral_add (hInt i) (integrable_const c₁), hμi0, zero_add,
        integral_const, probReal_univ, one_smul]
    have hμ₁_ne : ∫ ω, X₁ i ω ∂P ≠ 0 := by rw [hμ₁_eq]; exact hc₁_pos.ne'
    have hμe₁_pos : 0 < (∫ ω, X₁ i ω ∂P) + eulerAllocation ρ X₁ i := by
      rw [hμ₁_eq, he₁_eq]; linarith
    have hμa₁_pos : 0 < (∫ ω, X₁ i ω ∂P) + alloc X₁ i := by
      rw [hμ₁_eq, ha₁_eq]; linarith
    have hIntPort : Integrable (portfolio X) P := integrable_sum_univ hInt
    have hμρ₁_pos : 0 < (∫ ω, portfolio X₁ ω ∂P) + ρ (portfolio X₁) := by
      rw [hρ₁_eq, hport₁, integral_add hIntPort (integrable_const c₁), integral_const,
        probReal_univ, one_smul]
      linarith
    have heq₁ := euler_unique_of_rorac_compatible_of_mean_ne_zero htrans hspan₁ hInt₁ hdiff₁ hij
      he₁_pos hμ₁_ne hμe₁_pos hμρ₁_pos ha₁_pos hμa₁_pos
      (hshift_other c₁ hc₁_nn hc₁_lt) (hcompat c₁ hc₁_nn hc₁_lt)
    rw [ha₁_eq, he₁_eq] at heq₁
    linarith
  · have h0_lt : (0 : ℝ) < min (eulerAllocation ρ X i) (min (alloc X i) (ρ (portfolio X))) :=
      lt_min he_pos (lt_min ha_pos hρ_pos)
    have hupd0 : Function.update X i (fun ω ↦ X i ω + 0) = X := by
      ext k ω
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    refine euler_unique_of_rorac_compatible_of_mean_ne_zero htrans hspan hInt hdiff hij
      he_pos hμi0 hμe_pos hμρ_pos ha_pos hμa_pos ?_ ?_
    · intro c hc
      have h := hshift_other 0 le_rfl h0_lt c
      rw [hupd0] at h
      exact h hc
    · intro c hc
      have h := hcompat 0 le_rfl h0_lt c
      rw [hupd0] at h
      exact h hc

end RoracUniqueness

section MarginalBound

variable {Ω : Type*}

private lemma eulerAllocationDir_le_of_subadditive_posHom {ι : Type*} [Fintype ι]
    {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hsub : IsSubadditive V ρ) (hpos : IsPosHomogeneous V ρ)
    {X : ι → Ω → ℝ} (hport : portfolio X ∈ V)
    (v : ι → ℝ) (hZ : (fun ω ↦ ∑ j : ι, v j * X j ω) ∈ V)
    (hsmul : ∀ {h : ℝ}, 0 < h → h • (fun ω ↦ ∑ j : ι, v j * X j ω) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) :
    eulerAllocationDir ρ X v ≤ ρ (fun ω ↦ ∑ j : ι, v j * X j ω) := by
  set Z : Ω → ℝ := fun ω ↦ ∑ j : ι, v j * X j ω
  set φ : ℝ → ℝ := fun h ↦ ρ (portfolio X + h • Z)
  have hderiv : HasDerivAt φ (eulerAllocationDir ρ X v) 0 :=
    hasDerivAt_risk_add_smul_dir hdiff v
  have hslopes : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (eulerAllocationDir ρ X v)) := by
    have h1 : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
        (nhdsWithin 0 {0}ᶜ) (nhds (eulerAllocationDir ρ X v)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero
    exact h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), (φ h - φ 0) / h ≤ ρ Z := by
    refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
    have hmem : 0 < h := hh
    have hle : φ h ≤ φ 0 + h * ρ Z := by
      have h1 : ρ (portfolio X + h • Z) ≤ ρ (portfolio X) + ρ (h • Z) :=
        (isSubadditive_iff.mp hsub) (portfolio X) hport (h • Z) (hsmul hmem)
      have h2 : ρ (h • Z) = h * ρ Z := (isPosHomogeneous_iff.mp hpos) Z hZ h hmem
      have h0 : φ 0 = ρ (portfolio X) := by simp [φ]
      linarith
    exact (div_le_iff₀ hmem).mpr (by linarith)
  exact le_of_tendsto hslopes hev

/-- Diversification upper bound for a general finite portfolio: any asset's Euler allocation is
at most its standalone risk when `ρ` is subadditive and positively homogeneous on `V`. -/
theorem eulerAllocation_le_standalone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hsub : IsSubadditive V ρ) (hpos : IsPosHomogeneous V ρ)
    {X : ι → Ω → ℝ} (hport : portfolio X ∈ V) (i : ι)
    (hXi : X i ∈ V) (hsmul : ∀ {h : ℝ}, 0 < h → h • X i ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) :
    eulerAllocation ρ X i ≤ ρ (X i) := by
  have hZ : (fun ω ↦ ∑ j : ι, (Pi.single i (1 : ℝ) : ι → ℝ) j * X j ω) ∈ V := by
    rwa [weighted_sum_single]
  have hsmul' : ∀ {h : ℝ}, 0 < h →
      h • (fun ω ↦ ∑ j : ι, (Pi.single i (1 : ℝ) : ι → ℝ) j * X j ω) ∈ V := by
    intro h hh
    rw [weighted_sum_single]
    exact hsmul hh
  have hdir := eulerAllocationDir_le_of_subadditive_posHom hsub hpos hport
    (Pi.single i 1) hZ hsmul' hdiff
  rw [eulerAllocationDir_apply, ← eulerAllocation_apply, weighted_sum_single] at hdir
  exact hdir

private lemma portfolio_pair_eq (X X_new : Ω → ℝ) :
    portfolio ![X, X_new] = X + X_new := by
  ext ω
  simp [portfolio_apply, Fin.sum_univ_two]

/-- For a two-asset portfolio `![X, X_new]`, the first asset's Euler allocation is bounded above
by its standalone risk `ρ X` when `ρ` is subadditive and positively homogeneous on `V`. -/
theorem eulerAllocation_zero_le_risk {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hsub : IsSubadditive V ρ) (hpos : IsPosHomogeneous V ρ) {X X_new : Ω → ℝ}
    (hport : X + X_new ∈ V) (hX : X ∈ V) (hsmul : ∀ {h : ℝ}, 0 < h → h • X ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ ![X, X_new]) (fun _ ↦ 1)) :
    eulerAllocation ρ ![X, X_new] 0 ≤ ρ X := by
  have hport' : portfolio ![X, X_new] ∈ V := by
    rwa [portfolio_pair_eq]
  simpa using eulerAllocation_le_standalone hsub hpos hport' (0 : Fin 2) hX hsmul hdiff

/-- Marginal vs. Euler allocation bound (Section 6): adding a new investment `X_new` to an
existing portfolio `X` allocates at least the marginal risk increase `ρ (X + X_new) - ρ X` to
`X_new` under subadditivity, positive homogeneity, and differentiability at unit weights. -/
theorem marginal_le_eulerAllocation {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hsub : IsSubadditive V ρ) (hpos : IsPosHomogeneous V ρ) {X X_new : Ω → ℝ}
    (hport : X + X_new ∈ V) (hX : X ∈ V) (hsmul : ∀ {h : ℝ}, 0 < h → h • X ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ ![X, X_new]) (fun _ ↦ 1)) :
    ρ (X + X_new) - ρ X ≤ eulerAllocation ρ ![X, X_new] 1 := by
  have hport' : portfolio ![X, X_new] ∈ V := by
    rwa [portfolio_pair_eq]
  have hfull : eulerAllocation ρ ![X, X_new] 0 + eulerAllocation ρ ![X, X_new] 1 =
      ρ (X + X_new) := by
    have h := euler_full_allocation hpos hport' hdiff
    rwa [Fin.sum_univ_two, portfolio_pair_eq] at h
  have h0 : eulerAllocation ρ ![X, X_new] 0 ≤ ρ X :=
    eulerAllocation_zero_le_risk hsub hpos hport hX hsmul hdiff
  linarith

/-- Worst-loss bound for Euler allocation (Section 3): for any monotone, translation-invariant
risk functional `ρ` on `V` differentiable at unit weights, if `m ≤ X i` almost everywhere, then
asset `i`'s Euler allocation cannot exceed its worst possible loss `-m`. -/
theorem eulerAllocation_le_neg_of_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} (hmono : IsCashFlowMonotone P V ρ)
    (htrans : IsCashFlowTranslationInvariant V ρ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    (hport : portfolio X ∈ V) (i : ι)
    (hpert : ∀ {h : ℝ}, 0 < h → portfolio X + h • X i ∈ V)
    (hconst : ∀ {c : ℝ}, (fun ω ↦ portfolio X ω + c) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    {m : ℝ} (hm : (fun _ ↦ m) ≤ᵐ[P] X i) :
    eulerAllocation ρ X i ≤ -m := by
  set φ : ℝ → ℝ := fun h ↦ ρ (portfolio X + h • X i)
  have hderiv : HasDerivAt φ (eulerAllocation ρ X i) 0 :=
    hasDerivAt_risk_add_smul_asset hdiff i
  have hslopes : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (eulerAllocation ρ X i)) := by
    have h1 : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
        (nhdsWithin 0 {0}ᶜ) (nhds (eulerAllocation ρ X i)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero
    exact h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), (φ h - φ 0) / h ≤ -m := by
    refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
    have hmem : 0 < h := hh
    have hle_ae : (fun ω ↦ portfolio X ω + h * m) ≤ᵐ[P] (portfolio X + h • X i) := by
      filter_upwards [hm] with ω hω
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        add_le_add_left (mul_le_mul_of_nonneg_left hω hmem.le) (portfolio X ω)
    have h1 : φ h ≤ ρ (fun ω ↦ portfolio X ω + h * m) :=
      (isCashFlowMonotone_iff.mp hmono) _ hconst _ (hpert hmem) hle_ae
    have h2 : ρ (fun ω ↦ portfolio X ω + h * m) = φ 0 - h * m := by
      simpa [φ] using (isCashFlowTranslationInvariant_iff.mp htrans) (portfolio X) hport (h * m)
    exact (div_le_iff₀ hmem).mpr (by linarith)
  exact le_of_tendsto hslopes hev

/-- Uniqueness of Euler capital allocation (Kalkbrener / Denault, Section 2): any linear capital
allocation functional `alloc : (Ω → ℝ) →ₗ[ℝ] ℝ` satisfying full allocation on `portfolio X` and
the diversification upper bound `alloc Z ≤ ρ Z` on a neighborhood of `portfolio X` inside `V`
must assign `alloc (X i) = eulerAllocation ρ X i` whenever `portfolioRisk ρ X` is differentiable
at unit weights. -/
theorem euler_unique_of_diversifying {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    {X : ι → Ω → ℝ} (alloc : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hfull : alloc (portfolio X) = ρ (portfolio X))
    (hdiv : ∀ Z ∈ V, alloc Z ≤ ρ Z)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1))
    (i : ι) (hpert : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), portfolio X + h • X i ∈ V) :
    alloc (X i) = eulerAllocation ρ X i := by
  set φ : ℝ → ℝ := fun h ↦ ρ (portfolio X + h • X i)
  have hderiv : HasDerivAt φ (eulerAllocation ρ X i) 0 :=
    hasDerivAt_risk_add_smul_asset hdiff i
  have hbound : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), φ 0 + h * alloc (X i) ≤ φ h := by
    filter_upwards [hpert] with h hh
    have hlin : alloc (portfolio X + h • X i) = φ 0 + h * alloc (X i) := by
      rw [map_add, map_smul, smul_eq_mul, hfull]
      simp [φ]
    rw [← hlin]
    exact hdiv _ hh
  have hslopes : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 {0}ᶜ) (nhds (eulerAllocation ρ X i)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have hpos_lim : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (eulerAllocation ρ X i)) :=
    hslopes.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hneg_lim : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Iio 0)) (nhds (eulerAllocation ρ X i)) :=
    hslopes.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
  have hev_pos : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), alloc (X i) ≤ (φ h - φ 0) / h := by
    filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with h hbh hh
    exact (le_div_iff₀ hh).mpr (by linarith)
  have hev_neg : ∀ᶠ h : ℝ in nhdsWithin 0 (Iio 0), (φ h - φ 0) / h ≤ alloc (X i) := by
    filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with h hbh hh
    exact (div_le_iff_of_neg hh).mpr (by linarith)
  exact le_antisymm (ge_of_tendsto hpos_lim hev_pos) (le_of_tendsto hneg_lim hev_neg)

end MarginalBound

end Papers.arxiv_2405_00606
