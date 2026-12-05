module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Gattiglio, Lyudmila Grigoryeva,
   Massimiliano Tamborrino, "Nearest Neighbors GParareal: Improving Scalability of Gaussian
   Processes for Parallel-in-Time Solvers", arXiv:2405.12182, https://arxiv.org/abs/2405.12182,
   DOI: https://doi.org/10.1137/24m1663648. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12182.Defs

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Predictor-Corrector Formulation, GP/nnGP Positivity, and Subset Selection

This module formalizes Sections 1--3, Subsections 4.1--4.3, and Appendices B, C, and I of
Gattiglio, Grigoryeva, and Tamborrino (`arXiv:2405.12182`) under standard Lean axioms:
state-space norm equivalence and $[-1, 1]^d$ coordinate normalization, sub-interval IVP gluing,
predictor-corrector Parareal sweeps, prefix freezing and finite-step termination, GP/nnGP
covariance positivity, posterior variance bounds, duplicate-node singularity and jitter
conditioning, $m$-NN Parareal properties, and compositional space-time kernels.

## Main declarations

* `Papers.arxiv_2405_12182.infNorm_le_norm`, `Papers.arxiv_2405_12182.coordScaleEquiv`,
  `Papers.arxiv_2405_12182.norm_le_sqrt_dim_mul_infNorm`,
  `Papers.arxiv_2405_12182.rescaledVectorField`,
  `Papers.arxiv_2405_12182.isIVPSolutionOn_coordRescale_iff`
* `Papers.arxiv_2405_12182.gluedIVPSolution`,
  `Papers.arxiv_2405_12182.isIVPSolutionOn_gluedIVPSolution`,
  `Papers.arxiv_2405_12182.predictorCorrectorStep_solverDiscrepancy`,
  `Papers.arxiv_2405_12182.pararealTraj_succ_eq_predictorCorrectorSweep`,
  `Papers.arxiv_2405_12182.pararealTraj_eq_exactTraj_of_le`,
  `Papers.arxiv_2405_12182.hasConvergedUpTo_pararealTraj_horizon`,
  `Papers.arxiv_2405_12182.frozenPredictorCorrectorSweep`,
  `Papers.arxiv_2405_12182.frozenPredictorCorrectorSweep_eq_predictorCorrectorSweep`
* `Papers.arxiv_2405_12182.isStrictlyPosDef_gpKernel`,
  `Papers.arxiv_2405_12182.posSemidef_gpCovMatrix`,
  `Papers.arxiv_2405_12182.posDef_gpRegMatrix_of_pos_reg`,
  `Papers.arxiv_2405_12182.gpPosteriorVar_nonneg`,
  `Papers.arxiv_2405_12182.gpPosteriorVar_le_σOutSq`,
  `Papers.arxiv_2405_12182.det_gpCovMatrix_datasetInput_eq_zero`,
  `Papers.arxiv_2405_12182.gpRegMatrix_rayleigh_ratio_le`,
  `Papers.arxiv_2405_12182.gpRegMatrix_rayleigh_ratio_lt_iff`
* `Papers.arxiv_2405_12182.canonicalNngpSelector`,
  `Papers.arxiv_2405_12182.mnnPararealTraj_one_eq_exactTraj_of_le`,
  `Papers.arxiv_2405_12182.mnnPararealTraj_one_eq_pararealTraj_slice_one`,
  `Papers.arxiv_2405_12182.norm_mnnCorrection_sub_le_orderStatistic_of_lipschitz`,
  `Papers.arxiv_2405_12182.uniformMnnCorrection_two_worse_than_one_witness`,
  `Papers.arxiv_2405_12182.isStrictlyPosDef_spaceTimeKernel`,
  `Papers.arxiv_2405_12182.tendsto_spaceTimeKernel_atTop`,
  `Papers.arxiv_2405_12182.isNearestNeighborEmbedding_iff_spaceTimeKernel_same_slice`

## Source correspondence

`nngpara.tex` & `8_Appendix.tex`:
* `nngpara.tex:9-37, 221-223, 244`:
  `infNorm_le_norm`, `norm_le_sqrt_dim_mul_infNorm`, `coordScaleEquiv`, `rescaledVectorField`,
  `isIVPSolutionOn_coordRescale_iff`.
* `nngpara.tex:42-82, 134-180`: `gluedIVPSolution`, `isIVPSolutionOn_gluedIVPSolution`,
  `frozenPredictorCorrectorSweep`, `predictorCorrectorStep_solverDiscrepancy`,
  `pararealTraj_succ_eq_predictorCorrectorSweep`, `pararealTraj_eq_exactTraj_of_le`,
  `hasConvergedUpTo_pararealTraj_horizon`.
* `nngpara.tex:89-129`, `8_Appendix.tex:606-613`:
  `isStrictlyPosDef_gpKernel`, `posSemidef_gpCovMatrix`, `posDef_gpRegMatrix_of_pos_reg`,
  `gpPosteriorVar_nonneg`, `gpPosteriorVar_le_σOutSq`, `det_gpCovMatrix_datasetInput_eq_zero`,
  `gpRegMatrix_rayleigh_ratio_le`, `gpRegMatrix_rayleigh_ratio_lt_iff`.
* `nngpara.tex:181-212`, `8_Appendix.tex:231-326`: `canonicalNngpSelector`,
  `isStrictlyPosDef_spaceTimeKernel`,
  `mnnPararealTraj_one_eq_pararealTraj_slice_one`, `tendsto_spaceTimeKernel_atTop`,
  `norm_mnnCorrection_sub_le_orderStatistic_of_lipschitz`,
  `uniformMnnCorrection_two_worse_than_one_witness`,
  `isNearestNeighborEmbedding_iff_spaceTimeKernel_same_slice`.

## Formalization Notes

In `nngpara.tex:121`, $-\log \det(\mathcal{K}(U, U))$ omits the nugget
$\sigma_{\mathrm{reg}}^2 \mathbb{I}_{Nk}$ inside $\det$; by `det_gpCovMatrix_datasetInput_eq_zero`
for $k \ge 2$ the dataset $U$ repeats $u_0$, so $\det \mathcal{K}(U, U) = 0$ while
$\det(\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 \mathbb{I}_{Nk}) > 0$ for
$\sigma_{\mathrm{reg}}^2 > 0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_12182

open Matrix Finset Filter
open scoped Topology

/-! ### 1. State-Space Norm Equivalence and Coordinate Normalization -/

section StateNormalization
variable {d : ℕ}

/-- The $\ell_\infty$ norm on `StateSpace d` is bounded above by the Euclidean $\ell_2$ norm. -/
theorem infNorm_le_norm (v : StateSpace d) : infNorm v ≤ ‖v‖ :=
  (infNorm_le_iff (norm_nonneg v)).mpr fun s ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v s

/-- The Euclidean $\ell_2$ norm on `StateSpace d` is bounded by $\sqrt{d}$ times `infNorm`. -/
theorem norm_le_sqrt_dim_mul_infNorm (v : StateSpace d) : ‖v‖ ≤ Real.sqrt d * infNorm v := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ s : Fin d, ‖v s‖ ^ 2 ≤ (d : ℝ) * infNorm v ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ infNorm v ^ 2) fun s _ ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_infNorm v s) 2
  calc Real.sqrt (∑ s : Fin d, ‖v s‖ ^ 2)
    _ ≤ Real.sqrt ((d : ℝ) * infNorm v ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * infNorm v := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (infNorm_nonneg v)]

@[simp]
theorem coordUnscale_coordRescale (center halfWidth : Fin d → ℝ)
    (hpos : ∀ s : Fin d, 0 < halfWidth s) (u : StateSpace d) :
    coordUnscale center halfWidth (coordRescale center halfWidth u) = u := by
  ext s
  rw [coordUnscale_apply, coordRescale_apply, mul_div_cancel₀ _ (hpos s).ne', add_sub_cancel]

@[simp]
theorem coordRescale_coordUnscale (center halfWidth : Fin d → ℝ)
    (hpos : ∀ s : Fin d, 0 < halfWidth s) (v : StateSpace d) :
    coordRescale center halfWidth (coordUnscale center halfWidth v) = v := by
  ext s; rw [coordRescale_apply, coordUnscale_apply, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (hpos s).ne']

/-- Equivalence between physical state space and $[-1, 1]^d$-normalized coordinates for positive
coordinate half-widths. -/
noncomputable def coordScaleEquiv (center halfWidth : Fin d → ℝ)
    (hpos : ∀ s : Fin d, 0 < halfWidth s) : StateSpace d ≃ StateSpace d :=
  ⟨coordRescale center halfWidth, coordUnscale center halfWidth,
    coordUnscale_coordRescale center halfWidth hpos,
    coordRescale_coordUnscale center halfWidth hpos⟩
theorem coordScaleEquiv_def (center halfWidth : Fin d → ℝ) (hpos : ∀ s : Fin d, 0 < halfWidth s) :
    (coordScaleEquiv center halfWidth hpos : StateSpace d → StateSpace d) =
      coordRescale center halfWidth := by rfl
@[simp, grind =]
theorem coordScaleEquiv_apply (center halfWidth : Fin d → ℝ) (hpos : ∀ s : Fin d, 0 < halfWidth s)
    (u : StateSpace d) :
    coordScaleEquiv center halfWidth hpos u = coordRescale center halfWidth u := by rfl
@[simp, grind =]
theorem coordScaleEquiv_symm_apply (center halfWidth : Fin d → ℝ)
    (hpos : ∀ s : Fin d, 0 < halfWidth s) (v : StateSpace d) :
    (coordScaleEquiv center halfWidth hpos).symm v = coordUnscale center halfWidth v := by rfl

/-- Under positive half-widths, `coordRescale` maps $\prod_s [c_s - r_s, c_s + r_s]$ onto
`unitHypercube d`. -/
theorem coordRescale_mem_unitHypercube_iff {center halfWidth : Fin d → ℝ}
    (hpos : ∀ s : Fin d, 0 < halfWidth s) {u : StateSpace d} :
    coordRescale center halfWidth u ∈ unitHypercube d ↔
      ∀ s : Fin d, u s ∈ Set.Icc (center s - halfWidth s) (center s + halfWidth s) := by
  rw [mem_unitHypercube_iff]; refine forall_congr' fun s ↦ ?_
  rw [coordRescale_apply, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ (hpos s), div_le_iff₀ (hpos s)]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Vector field conjugated by coordinate normalization $(u_s - c_s) / r_s$. -/
noncomputable def rescaledVectorField (center halfWidth : Fin d → ℝ)
    (h : StateSpace d → ℝ → StateSpace d) (v : StateSpace d) (t : ℝ) : StateSpace d :=
  WithLp.toLp 2 fun s ↦ h (coordUnscale center halfWidth v) t s / halfWidth s
theorem rescaledVectorField_def (center halfWidth : Fin d → ℝ)
    (h : StateSpace d → ℝ → StateSpace d) (v : StateSpace d) (t : ℝ) :
    rescaledVectorField center halfWidth h v t =
      WithLp.toLp 2 fun s ↦ h (coordUnscale center halfWidth v) t s / halfWidth s := by rfl
@[simp, grind =]
theorem rescaledVectorField_apply (center halfWidth : Fin d → ℝ)
    (h : StateSpace d → ℝ → StateSpace d) (v : StateSpace d) (t : ℝ) (s : Fin d) :
    rescaledVectorField center halfWidth h v t s =
      h (coordUnscale center halfWidth v) t s / halfWidth s := by rfl

private theorem hasDerivAt_stateSpace_iff {u : ℝ → StateSpace d} {u' : StateSpace d} {t : ℝ} :
    HasDerivAt u u' t ↔ ∀ s : Fin d, HasDerivAt (fun τ ↦ u τ s) (u' s) t := by
  let e : StateSpace d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  refine ⟨fun hu s ↦ ((ContinuousLinearMap.proj s).comp
    e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hu, fun hs ↦ ?_⟩
  convert e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hs) <;>
    rfl

/-- Affine coordinate rescaling conjugates classical IVP solutions of $u' = h(u, t)$ onto
classical IVP solutions of $v' = \tilde{h}(v, t)$. -/
theorem isIVPSolutionOn_coordRescale_iff {center halfWidth : Fin d → ℝ}
    (hpos : ∀ s : Fin d, 0 < halfWidth s) (h : StateSpace d → ℝ → StateSpace d)
    (t₀ tN : ℝ) (u₀ : StateSpace d) (u : ℝ → StateSpace d) :
    IsIVPSolutionOn h t₀ tN u₀ u ↔
      IsIVPSolutionOn (rescaledVectorField center halfWidth h) t₀ tN
        (coordRescale center halfWidth u₀) (fun t ↦ coordRescale center halfWidth (u t)) := by
  simp only [isIVPSolutionOn_iff]; constructor
  · rintro ⟨hu₀, hderiv⟩; refine ⟨hu₀ ▸ rfl, fun t ht ↦ hasDerivAt_stateSpace_iff.mpr fun s ↦ ?_⟩
    have hs := ((hasDerivAt_stateSpace_iff.mp (hderiv t ht)) s).sub_const (center s)
    simpa [coordRescale_apply, rescaledVectorField_apply,
      coordUnscale_coordRescale center halfWidth hpos] using hs.div_const (halfWidth s)
  · rintro ⟨hv₀, hderiv⟩
    have hu₀ : u t₀ = u₀ := by
      simpa [coordUnscale_coordRescale center halfWidth hpos] using
        congrArg (coordUnscale center halfWidth) hv₀
    refine ⟨hu₀, fun t ht ↦ hasDerivAt_stateSpace_iff.mpr fun s ↦ ?_⟩
    have hs := (hasDerivAt_stateSpace_iff.mp (hderiv t ht)) s
    rw [rescaledVectorField_apply, coordUnscale_coordRescale center halfWidth hpos] at hs
    have hmul := (hs.const_mul (halfWidth s)).const_add (center s)
    have hfun : (fun τ ↦ center s + halfWidth s * coordRescale center halfWidth (u τ) s) =
        fun τ ↦ u τ s := funext fun τ ↦ by
      simpa [coordUnscale_apply] using congrArg (fun w : StateSpace d ↦ w s)
        (coordUnscale_coordRescale center halfWidth hpos (u τ))
    rwa [hfun, mul_div_cancel₀ _ (hpos s).ne'] at hmul
end StateNormalization

/-! ### 2. Sub-Interval Gluing, Parareal, Prefix Freezing, and Finite-Step Termination -/

private theorem grid_le_of_le {t : ℕ → ℝ} {N : ℕ} (ht : ∀ i < N, t i ≤ t (i + 1))
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) : t a ≤ t b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with hle | rfl
    · exact (ih hle (Nat.le_of_succ_le hbN)).trans (ht b (Nat.lt_of_succ_le hbN))
    · exact le_rfl

private theorem grid_lt_of_lt {t : ℕ → ℝ} {N : ℕ} (ht : ∀ i < N, t i < t (i + 1))
    {a b : ℕ} (hab : a < b) (hbN : b ≤ N) : t a < t b := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  exact lt_of_le_of_lt (grid_le_of_le (fun i hi ↦ (ht i hi).le) (Nat.le_of_lt_succ hab)
    (Nat.le_of_succ_le hbN)) (ht b' hbN)

/-- Restricting a global IVP solution on $[t_0, t_N]$ to $[t_i, t_{i+1}]$ yields a local IVP
solution satisfying $U_i = u(t_i)$. -/
theorem IsIVPSolutionOn.subinterval {d : ℕ} {h : StateSpace d → ℝ → StateSpace d}
    {t : ℕ → ℝ} {N : ℕ} (ht : ∀ i < N, t i ≤ t (i + 1)) {u₀ : StateSpace d}
    {u : ℝ → StateSpace d} (hu : IsIVPSolutionOn h (t 0) (t N) u₀ u) {i : ℕ} (hi : i < N) :
    IsIVPSolutionOn h (t i) (t (i + 1)) (u (t i)) u := by
  rw [isIVPSolutionOn_iff] at hu ⊢
  exact ⟨rfl, fun τ hτ ↦ hu.2 τ ⟨(grid_le_of_le ht (Nat.zero_le i) hi.le).trans hτ.1,
    hτ.2.trans (grid_le_of_le ht (Nat.succ_le_of_lt hi) le_rfl)⟩⟩

private theorem isIVPSolutionOn_if_le {d : ℕ} {h : StateSpace d → ℝ → StateSpace d}
    {a b c : ℝ} {U₀ U₁ : StateSpace d} {u₁ u₂ : ℝ → StateSpace d} (hab : a < b) (hbc : b < c)
    (hu₁ : IsIVPSolutionOn h a b U₀ u₁) (hu₂ : IsIVPSolutionOn h b c U₁ u₂) (hcont : U₁ = u₁ b) :
    IsIVPSolutionOn h a c U₀ (fun τ ↦ if τ ≤ b then u₁ τ else u₂ τ) ∧
      (∀ τ ∈ Set.Icc a b, (if τ ≤ b then u₁ τ else u₂ τ) = u₁ τ) ∧
      (∀ τ ∈ Set.Icc b c, (if τ ≤ b then u₁ τ else u₂ τ) = u₂ τ) := by
  rw [isIVPSolutionOn_iff] at hu₁ hu₂ ⊢
  have hub : u₂ b = u₁ b := hu₂.1.trans hcont
  let g : ℝ → StateSpace d := fun τ ↦ if τ ≤ b then u₁ τ else u₂ τ
  have hgL : ∀ τ ∈ Set.Icc a b, g τ = u₁ τ :=
    fun τ hτ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hτ.2 hn
  have hgR : ∀ τ ∈ Set.Icc b c, g τ = u₂ τ := fun τ hτ ↦ by
    dsimp [g]; split_ifs with hle; · rw [le_antisymm hle hτ.1, hub]
    · rfl
  refine ⟨⟨(hgL a ⟨le_rfl, hab.le⟩).trans hu₁.1, fun τ hτ ↦ ?_⟩, hgL, hgR⟩
  change HasDerivAt g (h (g τ) τ) τ; rcases lt_trichotomy τ b with hlt | rfl | hgt
  · rw [hgL τ ⟨hτ.1, hlt.le⟩]; exact (hu₁.2 τ ⟨hτ.1, hlt.le⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s (hs : s < b) ↦
        ite_eq_left_iff.mpr fun hn ↦ absurd hs.le hn)
  · have hgb : g τ = u₁ τ := hgL τ ⟨hab.le, le_rfl⟩
    have hgb2 : g τ = u₂ τ := hgb.trans hub.symm
    have hLeft : HasDerivWithinAt g (h (g τ) τ) (Set.Iic τ) τ := by
      rw [hgb]; exact (hu₁.2 τ ⟨hab.le, le_rfl⟩).hasDerivWithinAt.congr
        (fun s (hs : s ≤ τ) ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hs hn) hgb
    have hRight : HasDerivWithinAt g (h (g τ) τ) (Set.Ici τ) τ := by
      rw [hgb2]; refine (hu₂.2 τ ⟨le_rfl, hbc.le⟩).hasDerivWithinAt.congr (fun s hs ↦ ?_) hgb2
      dsimp [g]; split_ifs with hsb; · rw [le_antisymm hsb hs, hub]
      · rfl
    exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hLeft.union hRight)
  · rw [hgR τ ⟨hgt.le, hτ.2⟩]; exact (hu₂.2 τ ⟨hgt.le, hτ.2⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s (hs : b < s) ↦
        ite_eq_right_iff.mpr (not_le_of_gt hs).elim)

/-- Piecewise trajectory gluing sub-interval solutions $u_i$ across grid points $t_1, \dots,
t_{N-1}$. -/
noncomputable def gluedIVPSolution {d : ℕ} (t : ℕ → ℝ)
    (u : ℕ → ℝ → StateSpace d) : ℕ → ℝ → StateSpace d
  | 0 => u 0
  | 1 => u 0
  | m + 2 => fun τ ↦ if τ ≤ t (m + 1) then gluedIVPSolution t u (m + 1) τ else u (m + 1) τ
@[simp, grind =] theorem gluedIVPSolution_zero {d : ℕ} (t : ℕ → ℝ) (u : ℕ → ℝ → StateSpace d) :
    gluedIVPSolution t u 0 = u 0 := by rfl
@[simp, grind =] theorem gluedIVPSolution_one {d : ℕ} (t : ℕ → ℝ) (u : ℕ → ℝ → StateSpace d) :
    gluedIVPSolution t u 1 = u 0 := by rfl
@[simp, grind =] theorem gluedIVPSolution_add_two {d : ℕ} (t : ℕ → ℝ) (u : ℕ → ℝ → StateSpace d)
    (m : ℕ) (τ : ℝ) : gluedIVPSolution t u (m + 2) τ =
      if τ ≤ t (m + 1) then gluedIVPSolution t u (m + 1) τ else u (m + 1) τ := by rfl

/-- Sub-interval IVP solutions satisfying $U_{i+1} = u_i(t_{i+1})$ glue to a global classical IVP
solution on $[t_0, t_N]$ agreeing with each $u_i$ on $[t_i, t_{i+1}]$. -/
theorem isIVPSolutionOn_gluedIVPSolution {d : ℕ} {h : StateSpace d → ℝ → StateSpace d}
    {t : ℕ → ℝ} {U : ℕ → StateSpace d} {u : ℕ → ℝ → StateSpace d} {N : ℕ} (hN : 1 ≤ N)
    (ht : ∀ i < N, t i < t (i + 1))
    (hu : ∀ i < N, IsIVPSolutionOn h (t i) (t (i + 1)) (U i) (u i))
    (hcont : ∀ i, i + 1 < N → U (i + 1) = u i (t (i + 1))) :
    IsIVPSolutionOn h (t 0) (t N) (U 0) (gluedIVPSolution t u N) ∧
      ∀ i < N, ∀ τ ∈ Set.Icc (t i) (t (i + 1)), gluedIVPSolution t u N τ = u i τ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero =>
    refine ⟨hu 0 Nat.one_pos, fun i hi _ _ ↦ ?_⟩; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl
  | succ m ih =>
    have ht' : ∀ i < m + 1, t i < t (i + 1) := fun i hi ↦ ht i (Nat.lt_succ_of_lt hi)
    obtain ⟨hsol_prev, heq_prev⟩ := ih (by omega) ht'
      (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hcont i (Nat.lt_succ_of_lt hi))
    have hm_match : U (m + 1) = gluedIVPSolution t u (m + 1) (t (m + 1)) :=
      (hcont m (by omega)).trans
        (heq_prev m (by omega) (t (m + 1)) ⟨(ht' m (by omega)).le, le_rfl⟩).symm
    obtain ⟨hsol, hgL, hgR⟩ := isIVPSolutionOn_if_le (grid_lt_of_lt ht' (Nat.succ_pos m) le_rfl)
      (ht (m + 1) (by omega)) hsol_prev (hu (m + 1) (by omega)) hm_match
    refine ⟨hsol, fun i hi τ hτ ↦ ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hi_lt | rfl
    · exact (hgL τ ⟨(grid_le_of_le (fun j hj ↦ (ht' j hj).le) (Nat.zero_le i) (by omega)).trans
        hτ.1, hτ.2.trans (grid_le_of_le (fun j hj ↦ (ht' j hj).le) (Nat.succ_le_of_lt hi_lt)
          le_rfl)⟩).trans (heq_prev i hi_lt τ hτ)
    · exact hgR τ hτ

theorem predictorCorrectorStep_solverDiscrepancy {E : Type*} [AddCommGroup E] (F G : E → E)
    (u : E) : predictorCorrectorStep G (solverDiscrepancy F G) u = F u := by
  rw [predictorCorrectorStep_apply, solverDiscrepancy_apply, add_sub_cancel]
@[simp]
theorem predictorCorrectorSweep_solverDiscrepancy {E : Type*} [AddCommGroup E] (F G : E → E)
    (u₀ : E) : predictorCorrectorSweep G (fun _ ↦ solverDiscrepancy F G) u₀ = exactTraj F u₀ := by
  funext i; rw [predictorCorrectorSweep_def, exactTraj_def]; congr 1; ext j u
  exact predictorCorrectorStep_solverDiscrepancy F G u

/-- Iteration $k + 1$ of Parareal as an instance of `predictorCorrectorSweep`. -/
theorem pararealTraj_succ_eq_predictorCorrectorSweep {E : Type*} [AddCommGroup E]
    (F G : E → E) (u₀ : E) (k : ℕ) :
    pararealTraj F G u₀ (k + 1) = predictorCorrectorSweep G
      (fun i _ ↦ solverDiscrepancy F G (pararealTraj F G u₀ k i)) u₀ := by
  funext i; induction i with | zero => simp | succ i ih => simp [ih]

/-- Exact finite-step convergence of Parareal: for $i \le k$, `pararealTraj F G u₀ k i` equals
`exactTraj F u₀ i`. -/
theorem pararealTraj_eq_exactTraj_of_le {E : Type*} [AddCommGroup E] (F G : E → E) (u₀ : E)
    {k i : ℕ} (hik : i ≤ k) : pararealTraj F G u₀ k i = exactTraj F u₀ i := by
  rw [pararealTraj_def, coarseInitTraj_def, exactTraj_def]
  exact pararealIter_seqTraj_eq_seqTraj_of_le (fun _ ↦ G) (fun _ ↦ F) u₀ hik

/-- At horizon iteration $k = N \ge 1$, Parareal unconditionally satisfies `hasConvergedUpTo` up
to $N - 1$ for every $\epsilon > 0$ and equals `exactTraj F u₀` across all $i \le N$. -/
theorem hasConvergedUpTo_pararealTraj_horizon {d N : ℕ} (F G : StateSpace d → StateSpace d)
    (u₀ : StateSpace d) {ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    hasConvergedUpTo ε (N - 1) (pararealTraj F G u₀ N) (pararealTraj F G u₀ (N - 1)) ∧
      ∀ i ≤ N, pararealTraj F G u₀ N i = exactTraj F u₀ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine ⟨?_, fun i hi ↦ pararealTraj_eq_exactTraj_of_le F G u₀ hi⟩
  rw [hasConvergedUpTo_iff]; intro i hi
  have hik : i ≤ k := by omega
  rw [Nat.add_sub_cancel, pararealTraj_eq_exactTraj_of_le F G u₀ (by omega : i ≤ k + 1),
    pararealTraj_eq_exactTraj_of_le F G u₀ hik, sub_self, infNorm_zero]
  exact hε

/-- Prefix-frozen predictor-corrector rollout freezing slices $i \le L$ at `uPrev i` and rolling
out $\mathscr{G} + \widehat{f}_i$ sequentially from `uPrev L` for $i > L$. -/
def frozenPredictorCorrectorSweep {E : Type*} [Add E] (G : E → E) (fHat : ℕ → E → E)
    (L : ℕ) (uPrev : ℕ → E) (i : ℕ) : E :=
  if i ≤ L then uPrev i
  else seqTraj (fun j u ↦ predictorCorrectorStep G (fHat (L + j)) u) (uPrev L) (i - L)
theorem frozenPredictorCorrectorSweep_def {E : Type*} [Add E] (G : E → E) (fHat : ℕ → E → E)
    (L : ℕ) (uPrev : ℕ → E) (i : ℕ) :
    frozenPredictorCorrectorSweep G fHat L uPrev i = if i ≤ L then uPrev i
      else seqTraj (fun j u ↦ predictorCorrectorStep G (fHat (L + j)) u) (uPrev L) (i - L) := by
  rfl
@[simp, grind =]
theorem frozenPredictorCorrectorSweep_of_le {E : Type*} [Add E] (G : E → E) (fHat : ℕ → E → E)
    {L i : ℕ} (uPrev : ℕ → E) (hi : i ≤ L) :
    frozenPredictorCorrectorSweep G fHat L uPrev i = uPrev i :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h
@[simp, grind =]
theorem frozenPredictorCorrectorSweep_succ_of_le {E : Type*} [Add E] (G : E → E)
    (fHat : ℕ → E → E) {L i : ℕ} (uPrev : ℕ → E) (hi : L ≤ i) :
    frozenPredictorCorrectorSweep G fHat L uPrev (i + 1) =
      G (frozenPredictorCorrectorSweep G fHat L uPrev i) +
        fHat i (frozenPredictorCorrectorSweep G fHat L uPrev i) := by
  have hnot : ¬ i + 1 ≤ L := by omega
  have hsub : i + 1 - L = i - L + 1 := by omega
  rw [frozenPredictorCorrectorSweep_def, ite_eq_right_iff.mpr hnot.elim, hsub, seqTraj_succ,
    Nat.add_sub_of_le hi, predictorCorrectorStep_apply]
  rcases hi.eq_or_lt with rfl | hlt
  · simp
  · rw [frozenPredictorCorrectorSweep_def, ite_eq_right_iff.mpr (by omega : ¬ i ≤ L).elim]

/-- Whenever `uPrev` already matches `predictorCorrectorSweep G fHat u₀` on $i \le L$, freezing
the prefix $i \le L$ yields the identical trajectory across all slices $i \in \mathbb{N}$. -/
theorem frozenPredictorCorrectorSweep_eq_predictorCorrectorSweep {E : Type*} [Add E]
    (G : E → E) (fHat : ℕ → E → E) (u₀ : E) (L : ℕ) (uPrev : ℕ → E)
    (hpre : ∀ i ≤ L, uPrev i = predictorCorrectorSweep G fHat u₀ i) :
    frozenPredictorCorrectorSweep G fHat L uPrev = predictorCorrectorSweep G fHat u₀ := by
  funext i; by_cases hi : i ≤ L
  · rw [frozenPredictorCorrectorSweep_of_le G fHat uPrev hi, hpre i hi]
  · have hi_eq : L + (i - L) = i := Nat.add_sub_of_le (Nat.lt_of_not_ge hi).le
    rw [frozenPredictorCorrectorSweep_def, ite_eq_right_iff.mpr hi.elim, hpre L le_rfl,
      predictorCorrectorSweep_def]
    conv_rhs => rw [← hi_eq, seqTraj_add]

theorem frozenPredictorCorrectorSweep_eq_of_eq_exactTraj {E : Type*} [AddCommGroup E]
    (F G : E → E) (fHat : ℕ → E → E) (u₀ : E) (L : ℕ) (uPrev : ℕ → E)
    (hPrev : ∀ i ≤ L, uPrev i = exactTraj F u₀ i)
    (hfHat : ∀ j < L, fHat j (exactTraj F u₀ j) = solverDiscrepancy F G (exactTraj F u₀ j)) :
    frozenPredictorCorrectorSweep G fHat L uPrev = predictorCorrectorSweep G fHat u₀ := by
  refine frozenPredictorCorrectorSweep_eq_predictorCorrectorSweep G fHat u₀ L uPrev fun i hi ↦ ?_
  rw [hPrev i hi]; induction i with
  | zero => simp
  | succ j ih =>
    have hjL : j < L := Nat.lt_of_succ_le hi
    rw [predictorCorrectorSweep_succ, ← ih hjL.le, hfHat j hjL, solverDiscrepancy_apply,
      add_sub_cancel, exactTraj_succ]

/-! ### 3. GP & nnGP Kernel Positivity, Posterior Variance, and Jitter Conditioning -/

section GPPositivity
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict positive definiteness of `gpKernel` for $\sigma_{\mathrm{o}}^2 > 0$ and
$\sigma_{\mathrm{i}}^2 > 0$. -/
theorem isStrictlyPosDef_gpKernel {θ : GPHyperparams} (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) :
    Matrix.IsStrictlyPosDef (gpKernel (E := E) θ) := by
  have heq : gpKernel (E := E) θ = RadialBasis.sqExpKernel θ.σOutSq θ.σInSq :=
    funext fun u ↦ funext fun v ↦ gpKernel_def θ u v
  rw [heq]; exact RadialBasis.isStrictlyPosDef_sqExpKernel hOut hIn

/-- Positive semidefiniteness of `gpCovMatrix θ x` for $\sigma_{\mathrm{o}}^2 \ge 0$ and
$\sigma_{\mathrm{i}}^2 > 0$, without requiring distinct inputs. -/
theorem posSemidef_gpCovMatrix {θ : GPHyperparams} (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq)
    (x : J → E) : (gpCovMatrix θ x).PosSemidef := by
  convert (RadialBasis.posSemidef_sqExpKernel (V := E) hOut hIn).submatrix x using 1
  ext i j; rw [gpCovMatrix_apply]; exact gpKernel_def θ (x i) (x j)

/-- Positive definiteness of `gpRegMatrix θ x` for $\sigma_{\mathrm{reg}}^2 > 0$ without
requiring distinct sample inputs. -/
theorem posDef_gpRegMatrix_of_pos_reg [DecidableEq J] {θ : GPHyperparams} (hOut : 0 ≤ θ.σOutSq)
    (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) (x : J → E) : (gpRegMatrix θ x).PosDef := by
  rw [gpRegMatrix_def]
  exact Matrix.posDef_add_smul_one_of_posSemidef (posSemidef_gpCovMatrix hOut hIn x) hReg
theorem isUnit_gpRegMatrix_of_pos_reg [Fintype J] [DecidableEq J] {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) (x : J → E) :
    IsUnit (gpRegMatrix θ x) := (posDef_gpRegMatrix_of_pos_reg hOut hIn hReg x).isUnit
theorem det_gpRegMatrix_pos_of_pos_reg [Fintype J] [DecidableEq J] {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) (x : J → E) :
    0 < (gpRegMatrix θ x).det := (posDef_gpRegMatrix_of_pos_reg hOut hIn hReg x).det_pos
theorem posDef_gpRegMatrix_zero_reg [Finite J] [DecidableEq J] {θ : GPHyperparams}
    (hReg : θ.σRegSq = 0) (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) {x : J → E}
    (hx : Function.Injective x) : (gpRegMatrix θ x).PosDef := by
  rw [gpRegMatrix_def, hReg, zero_smul, add_zero, gpCovMatrix_def]
  exact (isStrictlyPosDef_gpKernel hOut hIn).posDef_submatrix hx

/-- Nonnegativity of the regularized GP posterior variance $\mathcal{K}_{\mathcal{D}}(u', u')$. -/
theorem gpPosteriorVar_nonneg [Fintype J] [DecidableEq J] {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) (x : J → E) (u' : E) :
    0 ≤ gpPosteriorVar θ x u' := by
  let K : Matrix J J ℝ := gpCovMatrix θ x; let A : Matrix J J ℝ := gpRegMatrix θ x
  let k : J → ℝ := gpCrossCovVec θ x u'; let w : J → ℝ := A⁻¹ *ᵥ k
  have hA : A.PosDef := posDef_gpRegMatrix_of_pos_reg hOut hIn hReg x
  have hAw : A *ᵥ w = k := by
    dsimp [w]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
  let xAug : Option J → E := fun o ↦ o.elim u' x
  let c : Option J → ℝ := fun o ↦ o.elim 1 fun j ↦ -w j
  have hAug : 0 ≤ star c ⬝ᵥ (gpCovMatrix θ xAug *ᵥ c) :=
    (posSemidef_gpCovMatrix hOut hIn xAug).dotProduct_mulVec_nonneg c
  have hexpand : star c ⬝ᵥ (gpCovMatrix θ xAug *ᵥ c) =
      gpKernel θ u' u' - 2 * (k ⬝ᵥ w) + w ⬝ᵥ (K *ᵥ w) := by
    have h1 : ∑ j : J, gpKernel θ u' (x j) * -w j = -(k ⬝ᵥ w) := by
      simp only [dotProduct, k, gpCrossCovVec_apply, mul_neg, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by rw [gpKernel_symm])
    have h2 : ∑ i : J, -w i * gpKernel θ (x i) u' = -(k ⬝ᵥ w) := by
      simp only [dotProduct, k, gpCrossCovVec_apply, neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    have h3 : ∑ i : J, -w i * ∑ j : J, gpKernel θ (x i) (x j) * -w j = w ⬝ᵥ (K *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, K, gpCovMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    trans (gpKernel θ u' u' + ∑ j : J, gpKernel θ u' (x j) * -w j) +
        ((∑ i : J, -w i * gpKernel θ (x i) u') +
          ∑ i : J, -w i * ∑ j : J, gpKernel θ (x i) (x j) * -w j)
    · simp [dotProduct, Matrix.mulVec, Fintype.sum_option, xAug, c, mul_add,
        Finset.sum_add_distrib]; ring
    · rw [h1, h2, h3, gpKernel_self]; ring
  have hreg_nn : 0 ≤ θ.σRegSq * (w ⬝ᵥ w) :=
    mul_nonneg hReg.le (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w j))
  have hAw_dot : w ⬝ᵥ (K *ᵥ w) + θ.σRegSq * (w ⬝ᵥ w) = k ⬝ᵥ w := by
    have hI : θ.σRegSq * (w ⬝ᵥ w) = w ⬝ᵥ ((θ.σRegSq • (1 : Matrix J J ℝ)) *ᵥ w) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hI, ← dotProduct_add, ← Matrix.add_mulVec, show K + θ.σRegSq • 1 = A from
      (gpRegMatrix_def θ x).symm, hAw, dotProduct_comm]
  rw [gpPosteriorVar_def]; change 0 ≤ gpKernel θ u' u' - k ⬝ᵥ w; linarith

/-- Prior-variance upper bound $\mathcal{K}_{\mathcal{D}}(u', u') \le \sigma_{\mathrm{o}}^2$ on
the regularized GP posterior variance. -/
theorem gpPosteriorVar_le_σOutSq [Fintype J] [DecidableEq J] {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) (x : J → E) (u' : E) :
    gpPosteriorVar θ x u' ≤ θ.σOutSq := by
  rw [gpPosteriorVar_def, gpKernel_self]
  have hAinv : (gpRegMatrix θ x)⁻¹.PosDef := (posDef_gpRegMatrix_of_pos_reg hOut hIn hReg x).inv
  have hquad : 0 ≤ gpCrossCovVec θ x u' ⬝ᵥ ((gpRegMatrix θ x)⁻¹ *ᵥ gpCrossCovVec θ x u') := by
    simpa using hAinv.posSemidef.dotProduct_mulVec_nonneg (gpCrossCovVec θ x u')
  linarith
end GPPositivity

theorem det_gpCovMatrix_eq_zero_of_not_injective {E J : Type*} [SeminormedAddCommGroup E]
    [Fintype J] [DecidableEq J] (θ : GPHyperparams) {x : J → E} (hx : ¬ Function.Injective x) :
    (gpCovMatrix θ x).det = 0 := by
  rw [Function.Injective] at hx; push Not at hx; obtain ⟨p, q, hpq, hne⟩ := hx
  exact Matrix.det_zero_of_row_eq hne (by ext r; simp [hpq])
theorem not_injective_datasetInput_of_zero_slice {E : Type*} {uIter : ℕ → ℕ → E} {u₀ : E}
    {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (h0 : uIter 0 0 = u₀) (h1 : uIter 1 0 = u₀) :
    ¬ Function.Injective (datasetInput uIter (N := N) (k := k)) := by
  intro hinj
  let p : DatasetIdx N k := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let q : DatasetIdx N k := (⟨1, by omega⟩, ⟨0, by omega⟩)
  exact (by simp [p, q] : p ≠ q) (hinj (by simp [p, q, h0, h1]))

/-- Duplicate-node singularity vs. nugget invertibility on accumulated trajectory datasets: for
$N \ge 1$ and $k \ge 2$, $\det \mathcal{K}(U, U) = 0$ while
$\det(\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 \mathbb{I}) > 0$ when
$\sigma_{\mathrm{reg}}^2 > 0$. -/
theorem det_gpCovMatrix_datasetInput_eq_zero {d N k : ℕ}
    {uIter : ℕ → ℕ → StateSpace d} {u₀ : StateSpace d} {θ : GPHyperparams}
    (hN : 1 ≤ N) (hk : 2 ≤ k) (h0 : uIter 0 0 = u₀) (h1 : uIter 1 0 = u₀)
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) :
    (gpCovMatrix θ (datasetInput uIter (N := N) (k := k))).det = 0 ∧
      0 < (gpRegMatrix θ (datasetInput uIter (N := N) (k := k))).det :=
  ⟨det_gpCovMatrix_eq_zero_of_not_injective θ
      (not_injective_datasetInput_of_zero_slice hN hk h0 h1),
    det_gpRegMatrix_pos_of_pos_reg hOut hIn hReg _⟩
theorem det_gpCovMatrix_gpararealTraj_eq_zero {d N k : ℕ}
    (F G : StateSpace d → StateSpace d) (θSeq : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d)
    {θ : GPHyperparams} (hN : 1 ≤ N) (hk : 2 ≤ k)
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) :
    (gpCovMatrix θ (datasetInput (gpararealTraj F G N θSeq u₀) (N := N) (k := k))).det = 0 ∧
      0 < (gpRegMatrix θ (datasetInput (gpararealTraj F G N θSeq u₀) (N := N) (k := k))).det :=
  det_gpCovMatrix_datasetInput_eq_zero hN hk
    (gpararealTraj_zero_slice F G N θSeq u₀ 0) (gpararealTraj_zero_slice F G N θSeq u₀ 1)
    hOut hIn hReg

private theorem jitter_ratio_le {a b σ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hσ : 0 < σ) :
    (b + σ) / (a + σ) ≤ b / a := by
  rw [div_le_div_iff₀ (by linarith) ha]; nlinarith

private theorem jitter_ratio_lt_iff {a b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (b + σ) / (a + σ) < b / a ↔ a < b := by
  rw [div_lt_div_iff₀ (by linarith) ha]; constructor <;> intro h <;> nlinarith

/-- On any $\ell_2$-unit vector $u$ ($u \cdot u = 1$), the quadratic form of `gpRegMatrix θ x`
shifts that of `gpCovMatrix θ x` upward by $\sigma_{\mathrm{reg}}^2$. -/
theorem gpRegMatrix_rayleigh_eq {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] (θ : GPHyperparams) (x : J → E) {u : J → ℝ} (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ (gpRegMatrix θ x *ᵥ u) = u ⬝ᵥ (gpCovMatrix θ x *ᵥ u) + θ.σRegSq := by
  rw [gpRegMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hu, mul_one]

/-- Positive jitter $\sigma_{\mathrm{reg}}^2 > 0$ does not increase any Rayleigh-quotient ratio of
`gpRegMatrix θ x` relative to `gpCovMatrix θ x` on $\ell_2$-unit vectors $u, v$. -/
theorem gpRegMatrix_rayleigh_ratio_le {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] {θ : GPHyperparams} (hReg : 0 < θ.σRegSq) (x : J → E) {u v : J → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hMin : 0 < u ⬝ᵥ (gpCovMatrix θ x *ᵥ u))
    (hLe : u ⬝ᵥ (gpCovMatrix θ x *ᵥ u) ≤ v ⬝ᵥ (gpCovMatrix θ x *ᵥ v)) :
    (v ⬝ᵥ (gpRegMatrix θ x *ᵥ v)) / (u ⬝ᵥ (gpRegMatrix θ x *ᵥ u)) ≤
      (v ⬝ᵥ (gpCovMatrix θ x *ᵥ v)) / (u ⬝ᵥ (gpCovMatrix θ x *ᵥ u)) := by
  rw [gpRegMatrix_rayleigh_eq θ x hv, gpRegMatrix_rayleigh_eq θ x hu]
  exact jitter_ratio_le hMin hLe hReg

/-- Positive jitter $\sigma_{\mathrm{reg}}^2 > 0$ strictly decreases the Rayleigh-quotient ratio of
`gpRegMatrix θ x` relative to `gpCovMatrix θ x` on $\ell_2$-unit vectors $u, v$ if and only if
`gpCovMatrix θ x` has strictly smaller Rayleigh quotient along $u$ than along $v$. -/
theorem gpRegMatrix_rayleigh_ratio_lt_iff {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] {θ : GPHyperparams} (hReg : 0 < θ.σRegSq) (x : J → E) {u v : J → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hMin : 0 < u ⬝ᵥ (gpCovMatrix θ x *ᵥ u)) :
    (v ⬝ᵥ (gpRegMatrix θ x *ᵥ v)) / (u ⬝ᵥ (gpRegMatrix θ x *ᵥ u)) <
        (v ⬝ᵥ (gpCovMatrix θ x *ᵥ v)) / (u ⬝ᵥ (gpCovMatrix θ x *ᵥ u)) ↔
      u ⬝ᵥ (gpCovMatrix θ x *ᵥ u) < v ⬝ᵥ (gpCovMatrix θ x *ᵥ v) := by
  rw [gpRegMatrix_rayleigh_eq θ x hv, gpRegMatrix_rayleigh_eq θ x hu]
  exact jitter_ratio_lt_iff hMin hReg

/-! ### 4. $m$-NN Parareal and Compositional Space-Time Kernel -/

theorem card_datasetIdx (N k : ℕ) : Fintype.card (DatasetIdx N k) = k * N := by simp

/-- Canonical index-level $m$-nearest-neighbor embedding into $\mathcal{D}_{k+1}$ when
$m \le N (k + 1)$ (used directly in the positive-nugget regime $\sigma_{\mathrm{reg}}^2 > 0$; for
noiseless interpolation $\sigma_{\mathrm{reg}}^2 = 0$ over distinct states, see
`dedupNngpSelector`). -/
noncomputable def canonicalNngpSelector {d N k m : ℕ} (hm : m ≤ N * (k + 1))
    (x : DatasetIdx N (k + 1) → StateSpace d) (u' : StateSpace d) :
    Fin m ↪ DatasetIdx N (k + 1) :=
  ProbabilityTheory.nearestNeighborEmbedding (by simpa [Nat.mul_comm] using hm) x u'
theorem canonicalNngpSelector_def {d N k m : ℕ} (hm : m ≤ N * (k + 1))
    (x : DatasetIdx N (k + 1) → StateSpace d) (u' : StateSpace d) :
    canonicalNngpSelector hm x u' =
      ProbabilityTheory.nearestNeighborEmbedding (by simpa [Nat.mul_comm] using hm) x u' := by rfl
theorem isNearestNeighborEmbedding_canonicalNngpSelector {d N k m : ℕ} (hm : m ≤ N * (k + 1))
    (x : DatasetIdx N (k + 1) → StateSpace d) (u' : StateSpace d) :
    ProbabilityTheory.IsNearestNeighborEmbedding x u' (canonicalNngpSelector hm x u') :=
  ProbabilityTheory.isNearestNeighborEmbedding_nearestNeighborEmbedding _ x u'

theorem uniformMnnCorrection_fin_one_and_dist_le {d : ℕ} {ι : Type*} {x : ι → StateSpace d}
    {u' : StateSpace d} {σ : Fin 1 ↪ ι} (hσ : ProbabilityTheory.IsNearestNeighborEmbedding x u' σ)
    (y : ι → StateSpace d) :
    uniformMnnCorrection y σ = y (σ 0) ∧ ∀ p : ι, dist (x (σ 0)) u' ≤ dist (x p) u' := by
  rw [uniformMnnCorrection_def]
  exact ProbabilityTheory.uniformKnnSmoother_fin_one_and_dist_le hσ y
theorem apply_zero_eq_of_isNearestNeighborEmbedding_fin_one {d : ℕ} {ι : Type*}
    {x : ι → StateSpace d} {u' : StateSpace d} {σ : Fin 1 ↪ ι}
    (hσ : ProbabilityTheory.IsNearestNeighborEmbedding x u' σ) {p₀ : ι} (hp₀ : x p₀ = u') :
    x (σ 0) = u' := by
  have hle : dist (x (σ 0)) u' ≤ dist (x p₀) u' := hσ.dist_zero_le p₀
  rw [hp₀, dist_self] at hle; exact dist_le_zero.mp hle

/-- Exact prefix agreement for $1$-NN Parareal: for any $1$-NN selector `sel`, $1$-NN Parareal
with unit weight matches `exactTraj F u₀ i` for all $i \le \min(k, N)$. -/
theorem mnnPararealTraj_one_eq_exactTraj_of_le {d N : ℕ} (F G : StateSpace d → StateSpace d)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin 1 ↪ DatasetIdx N (k + 1))
    (hsel : ∀ k (i : Fin N) x u',
      ProbabilityTheory.IsNearestNeighborEmbedding x u' (sel k i x u')) (u₀ : StateSpace d) :
    ∀ {k i : ℕ}, i ≤ k → i ≤ N →
      mnnPararealTraj F G N (fun _ : Fin 1 ↦ 1) sel u₀ k i = exactTraj F u₀ i := by
  intro k; induction k with
  | zero => intro i hik _; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hik; simp
  | succ k ih =>
    intro i hik hiN; induction i with
    | zero => simp
    | succ i ihi =>
      have hiN_lt : i < N := Nat.lt_of_succ_le hiN
      have hcurr := ihi (Nat.le_of_succ_le hik) hiN_lt.le
      have hprev := ih (Nat.le_of_succ_le_succ hik) hiN_lt.le
      rw [mnnPararealTraj_succ_succ F G (fun _ : Fin 1 ↦ 1) sel u₀ k hiN_lt, hcurr]
      let x :=
        datasetInput (mnnPararealTraj F G N (fun _ : Fin 1 ↦ 1) sel u₀) (N := N) (k := k + 1)
      let σ := sel k ⟨i, hiN_lt⟩ x (exactTraj F u₀ i)
      have hx0 : x (σ 0) = exactTraj F u₀ i :=
        apply_zero_eq_of_isNearestNeighborEmbedding_fin_one
          (hsel k ⟨i, hiN_lt⟩ x (exactTraj F u₀ i))
          (p₀ := (⟨k, Nat.lt_succ_self k⟩, ⟨i, hiN_lt⟩)) (by simpa [x] using hprev)
      rw [mnnCorrection_def, ProbabilityTheory.knnSmoother_fin_one, one_smul, datasetOutput_def]
      change G (exactTraj F u₀ i) + solverDiscrepancy F G (x (σ 0)) = exactTraj F u₀ (i + 1)
      rw [hx0, solverDiscrepancy_apply, add_sub_cancel, exactTraj_succ]

/-- On slice $1$, $1$-NN Parareal agrees identically with classical Parareal for all iterations
$k \ge 1$ whenever $N \ge 1$. -/
theorem mnnPararealTraj_one_eq_pararealTraj_slice_one {d N : ℕ} (hN : 1 ≤ N)
    (F G : StateSpace d → StateSpace d)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin 1 ↪ DatasetIdx N (k + 1))
    (hsel : ∀ k (i : Fin N) x u',
      ProbabilityTheory.IsNearestNeighborEmbedding x u' (sel k i x u'))
    (u₀ : StateSpace d) (k : ℕ) :
    mnnPararealTraj F G N (fun _ : Fin 1 ↦ 1) sel u₀ (k + 1) 1 =
      pararealTraj F G u₀ (k + 1) 1 := by
  have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  rw [mnnPararealTraj_one_eq_exactTraj_of_le F G sel hsel u₀ h1 hN,
    pararealTraj_eq_exactTraj_of_le F G u₀ h1]

/-- Deterministic Lipschitz order-statistic error bound for weighted `mnnCorrection`. -/
theorem norm_mnnCorrection_sub_le_orderStatistic_of_lipschitz {d m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 0 < m) {x : ι → StateSpace d} {u' : StateSpace d} {σ : Fin m ↪ ι}
    (hσ : ProbabilityTheory.IsNearestNeighborEmbedding x u' σ) {w : Fin m → ℝ}
    (hw_nonneg : ∀ l : Fin m, 0 ≤ w l) (hw_sum : ∑ l : Fin m, w l = 1)
    {F G : StateSpace d → StateSpace d} {L : ℝ}
    (hLip : ∀ u : StateSpace d,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ L * dist u u') :
    ‖mnnCorrection w (fun p ↦ solverDiscrepancy F G (x p)) σ - solverDiscrepancy F G u'‖ ≤
      L * Fintype.orderStatistic ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm Nat.one_pos) hσ.le_card⟩
        (fun p ↦ dist (x p) u') := by
  rw [mnnCorrection_def]
  exact ProbabilityTheory.norm_knnSmoother_sub_le_orderStatistic_of_lipschitz hm hσ hw_nonneg
    hw_sum hLip (fun _ ↦ rfl)
theorem norm_uniformMnnCorrection_sub_le_orderStatistic_of_lipschitz {d m : ℕ} {ι : Type*}
    [Fintype ι] (hm : 0 < m) {x : ι → StateSpace d} {u' : StateSpace d} {σ : Fin m ↪ ι}
    (hσ : ProbabilityTheory.IsNearestNeighborEmbedding x u' σ)
    {F G : StateSpace d → StateSpace d} {L : ℝ}
    (hLip : ∀ u : StateSpace d,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ L * dist u u') :
    ‖uniformMnnCorrection (fun p ↦ solverDiscrepancy F G (x p)) σ - solverDiscrepancy F G u'‖ ≤
      L * Fintype.orderStatistic ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm Nat.one_pos) hσ.le_card⟩
        (fun p ↦ dist (x p) u') := by
  rw [uniformMnnCorrection_def]
  exact ProbabilityTheory.norm_uniformKnnSmoother_sub_le_orderStatistic_of_lipschitz hm hσ hLip
    (fun _ ↦ rfl)

/-- Concrete witness on `StateSpace 1` where increasing $m$ from $1$ to $2$ strictly increases the
uniform $m$-NN discrepancy prediction error. -/
theorem uniformMnnCorrection_two_worse_than_one_witness :
    ∃ (F G : StateSpace 1 → StateSpace 1) (x : Fin 2 → StateSpace 1) (u' : StateSpace 1)
      (σ₁ : Fin 1 ↪ Fin 2) (σ₂ : Fin 2 ↪ Fin 2),
      ProbabilityTheory.IsNearestNeighborEmbedding x u' σ₁ ∧
      ProbabilityTheory.IsNearestNeighborEmbedding x u' σ₂ ∧
      ‖solverDiscrepancy F G u' -
          uniformMnnCorrection (fun p ↦ solverDiscrepancy F G (x p)) σ₁‖ <
        ‖solverDiscrepancy F G u' -
          uniformMnnCorrection (fun p ↦ solverDiscrepancy F G (x p)) σ₂‖ := by
  let e₁ : StateSpace 1 := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  let F : StateSpace 1 → StateSpace 1 := fun u ↦ (2 : ℝ) • u
  let x : Fin 2 → StateSpace 1 := ![0, e₁]
  let σ₁ : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide : 1 ≤ 2)
  let σ₂ : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
  have he₁_norm : ‖e₁‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
  refine ⟨F, id, x, 0, σ₁, σ₂, ?_, ?_, ?_⟩
  · rw [ProbabilityTheory.isNearestNeighborEmbedding_iff]
    refine ⟨fun a b _ ↦ by rw [Subsingleton.elim a b], fun l j _ ↦ ?_⟩
    fin_cases l; have h0 : x (σ₁ 0) = 0 := rfl
    change dist (x (σ₁ 0)) 0 ≤ dist (x j) 0; rw [h0, dist_self]; exact dist_nonneg
  · rw [ProbabilityTheory.isNearestNeighborEmbedding_iff]
    refine ⟨fun a b hab ↦ ?_, fun _ j hj ↦ absurd (Set.mem_univ j) (by simp [σ₂] at hj)⟩
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · simp [σ₂, x, dist_eq_norm, he₁_norm]
    · exact absurd hab (by decide)
    · exact le_rfl
  · have hdisc : solverDiscrepancy F id = id := by
      ext u s; simp [solverDiscrepancy_apply, F, two_smul]
    rw [hdisc]
    have herr₁ : ‖id (0 : StateSpace 1) - uniformMnnCorrection (fun p ↦ id (x p)) σ₁‖ = 0 := by
      rw [uniformMnnCorrection_def, ProbabilityTheory.uniformKnnSmoother_fin_one]
      have h0 : x (σ₁ 0) = 0 := rfl; simp [h0]
    have herr₂ : ‖id (0 : StateSpace 1) - uniformMnnCorrection (fun p ↦ id (x p)) σ₂‖ = 1 := by
      rw [uniformMnnCorrection_def, ProbabilityTheory.uniformKnnSmoother_apply, Fin.sum_univ_two]
      have h0 : x (σ₂ 0) = 0 := rfl; have h1 : x (σ₂ 1) = e₁ := rfl
      simp only [id_eq, h0, h1, zero_add, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
        he₁_norm]; norm_num
    rw [herr₁, herr₂]; exact zero_lt_one

theorem spaceTimeKernel_symm {E : Type*} [SeminormedAddCommGroup E] (θ : SpaceTimeHyperparams)
    (p q : E × ℝ × ℝ) : spaceTimeKernel θ p q = spaceTimeKernel θ q p := by
  rw [spaceTimeKernel_def, spaceTimeKernel_def, norm_sub_rev]
  rw [show (p.2.1 - q.2.1) ^ 2 = (q.2.1 - p.2.1) ^ 2 by ring,
    show (p.2.2 - q.2.2) ^ 2 = (q.2.2 - p.2.2) ^ 2 by ring]

/-- Factorization of `spaceTimeKernel` into spatial, interval, and iteration squared-exponential
factors. -/
theorem spaceTimeKernel_eq_mul_sqExpKernel {E : Type*} [SeminormedAddCommGroup E]
    (θ : SpaceTimeHyperparams) (p q : E × ℝ × ℝ) :
    spaceTimeKernel θ p q = RadialBasis.sqExpKernel θ.σOutSq θ.σSpaceSq p.1 q.1 *
      RadialBasis.sqExpKernel 1 θ.σIntervalSq p.2.1 q.2.1 *
      RadialBasis.sqExpKernel 1 θ.σIterSq p.2.2 q.2.2 := by
  simp [spaceTimeKernel_def, RadialBasis.sqExpKernel_def, Real.norm_eq_abs, sq_abs]

/-- Strict positive definiteness of `spaceTimeKernel` when the output variance and all three
squared length scales are strictly positive. -/
theorem isStrictlyPosDef_spaceTimeKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {θ : SpaceTimeHyperparams} (hOut : 0 < θ.σOutSq)
    (hSpace : 0 < θ.σSpaceSq) (hInt : 0 < θ.σIntervalSq) (hIter : 0 < θ.σIterSq) :
    Matrix.IsStrictlyPosDef (spaceTimeKernel (E := E) θ) := by
  let φ : E × ℝ × ℝ → WithLp 2 (E × WithLp 2 (ℝ × ℝ)) := fun p ↦ WithLp.toLp 2
    ((Real.sqrt θ.σSpaceSq)⁻¹ • p.1,
      WithLp.toLp 2 (p.2.1 / Real.sqrt θ.σIntervalSq, p.2.2 / Real.sqrt θ.σIterSq))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨u₁, i₁, k₁⟩ ⟨u₂, i₂, k₂⟩ h
    have hp := WithLp.toLp_injective 2 h
    have ht := WithLp.toLp_injective 2 (congrArg Prod.snd hp)
    obtain rfl := smul_right_injective E (inv_ne_zero (Real.sqrt_pos.mpr hSpace).ne')
      (congrArg Prod.fst hp)
    obtain rfl := (div_left_inj₀ (Real.sqrt_pos.mpr hInt).ne').mp (congrArg Prod.fst ht)
    obtain rfl := (div_left_inj₀ (Real.sqrt_pos.mpr hIter).ne').mp (congrArg Prod.snd ht); rfl
  have hspd := (RadialBasis.isStrictlyPosDef_sqExpKernel
    (V := WithLp 2 (E × WithLp 2 (ℝ × ℝ))) hOut zero_lt_one).comp_injective hφ_inj
  have heq : (fun p q : E × ℝ × ℝ ↦ RadialBasis.sqExpKernel θ.σOutSq 1 (φ p) (φ q)) =
      spaceTimeKernel (E := E) θ := by
    ext p q; have hnorm : ‖φ p - φ q‖ ^ 2 = ‖p.1 - q.1‖ ^ 2 / θ.σSpaceSq +
        (p.2.1 - q.2.1) ^ 2 / θ.σIntervalSq + (p.2.2 - q.2.2) ^ 2 / θ.σIterSq := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hfst : (φ p - φ q).fst = (Real.sqrt θ.σSpaceSq)⁻¹ • (p.1 - q.1) := by
        simp [φ, smul_sub]
      have hsnd : ‖(φ p - φ q).snd‖ ^ 2 = ((p.2.1 - q.2.1) / Real.sqrt θ.σIntervalSq) ^ 2 +
          ((p.2.2 - q.2.2) / Real.sqrt θ.σIterSq) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [φ, sub_div, Real.norm_eq_abs, sq_abs]
      rw [hfst, hsnd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_pow, div_pow,
        Real.sq_sqrt hSpace.le, Real.sq_sqrt hInt.le, Real.sq_sqrt hIter.le]; ring
    rw [RadialBasis.sqExpKernel_def, spaceTimeKernel_def, hnorm, div_one,
      neg_add_rev, neg_add_rev, Real.exp_add, Real.exp_add]; ring
  exact heq ▸ hspd

@[simp, grind =] theorem spaceTimeKernel_same_slice {E : Type*} [SeminormedAddCommGroup E]
    (θ : SpaceTimeHyperparams) (u v : E) (i k : ℝ) :
    spaceTimeKernel θ (u, i, k) (v, i, k) = gpKernel ⟨θ.σSpaceSq, θ.σOutSq, θ.σRegSq⟩ u v := by
  simp [spaceTimeKernel_def, gpKernel_def, RadialBasis.sqExpKernel_def]

/-- As $\sigma_i^2, \sigma_k^2 \to \infty$, `spaceTimeKernel` converges pointwise to
`gpKernel`. -/
theorem tendsto_spaceTimeKernel_atTop {E α : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    (σOutSq σSpaceSq σRegSq : ℝ) {σi σk : α → ℝ}
    (hσi : Tendsto σi l atTop) (hσk : Tendsto σk l atTop) (p q : E × ℝ × ℝ) :
    Tendsto (fun a ↦ spaceTimeKernel ⟨σOutSq, σSpaceSq, σi a, σk a, σRegSq⟩ p q) l
      (𝓝 (gpKernel ⟨σSpaceSq, σOutSq, σRegSq⟩ p.1 q.1)) := by
  have hexp (c : ℝ) {σ : α → ℝ} (hσ : Tendsto σ l atTop) :
      Tendsto (fun a ↦ Real.exp (-(c / σ a))) l (𝓝 1) := by
    simpa [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.div_atTop hσ).neg)
  have hbase : gpKernel ⟨σSpaceSq, σOutSq, σRegSq⟩ p.1 q.1 =
      (σOutSq * Real.exp (-(‖p.1 - q.1‖ ^ 2 / σSpaceSq))) * 1 * 1 := by
    simp [gpKernel_def, RadialBasis.sqExpKernel_def]
  simp_rw [spaceTimeKernel_def, hbase]
  exact (tendsto_const_nhds.mul (hexp _ hσi)).mul (hexp _ hσk)

theorem isNearestNeighborEmbedding_iff_gpKernel {E ι : Type*} [SeminormedAddCommGroup E]
    {m : ℕ} {θ : GPHyperparams} (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq)
    (x : ι → E) (z : E) (σ : Fin m ↪ ι) :
    ProbabilityTheory.IsNearestNeighborEmbedding x z σ ↔
      Antitone (fun l : Fin m ↦ gpKernel θ (x (σ l)) z) ∧
        ∀ (l : Fin m) (j : ι), j ∉ Set.range σ → gpKernel θ (x j) z ≤ gpKernel θ (x (σ l)) z := by
  simpa only [gpKernel_def, RadialBasis.sqExpKernel_def, dist_eq_norm] using
    ProbabilityTheory.isNearestNeighborEmbedding_iff_squaredExp hOut hIn x z σ

/-- On any fixed $(i, k)$ space-time slice, ranking enriched observations by decreasing
`spaceTimeKernel` score reduces identically to Euclidean $m$-NN selection. -/
theorem isNearestNeighborEmbedding_iff_spaceTimeKernel_same_slice {E ι : Type*}
    [SeminormedAddCommGroup E] {m : ℕ} {θ : SpaceTimeHyperparams} (hOut : 0 < θ.σOutSq)
    (hSpace : 0 < θ.σSpaceSq) (x : ι → E) (z : E) (i k : ℝ) (σ : Fin m ↪ ι) :
    ProbabilityTheory.IsNearestNeighborEmbedding x z σ ↔
      Antitone (fun l : Fin m ↦ spaceTimeKernel θ (x (σ l), i, k) (z, i, k)) ∧
        ∀ (l : Fin m) (j : ι), j ∉ Set.range σ →
          spaceTimeKernel θ (x j, i, k) (z, i, k) ≤
            spaceTimeKernel θ (x (σ l), i, k) (z, i, k) := by
  simpa only [spaceTimeKernel_same_slice] using
    isNearestNeighborEmbedding_iff_gpKernel (θ := ⟨θ.σSpaceSq, θ.σOutSq, θ.σRegSq⟩)
      hOut hSpace x z σ

end Papers.arxiv_2405_12182
