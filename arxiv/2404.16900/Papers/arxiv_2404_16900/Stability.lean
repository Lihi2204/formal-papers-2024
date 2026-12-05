module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Space-Variant Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2404.16900 (v1),
   https://arxiv.org/abs/2404.16900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16900.Model
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Convergence and Stability Analysis of the $\Psi$-W$\ell_1$ Model

Formalization of the reconstructor accuracy and stability constants, objective perturbation
bounds, and convergence theorems from `arXiv:2404.16900` (`arXiv:2404.16900v1`,
Sections 2c and 6), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Vector $\ell_p$-norm and convergence equivalence:
  `Papers.arxiv_2404_16900.vecLpNorm`, `Papers.arxiv_2404_16900.vecLpNorm_one`,
  `Papers.arxiv_2404_16900.vecLpNorm_two`,
  `Papers.arxiv_2404_16900.tendsto_iff_vecL1Norm_sub_tendsto_zero`.
- Minimizer convergence under compact uniform convergence
  (`prop:uniformconvergence_implies_convergenceminimizers`, both with compact containment and
  lower semicontinuity for general functions, and without a priori boundedness via convex sphere
  barriers for convex objectives):
  `Papers.arxiv_2404_16900.tendsto_minimizers_of_tendstoUniformlyOn_compact`,
  `Papers.arxiv_2404_16900.tendsto_l1_minimizers_of_tendstoUniformlyOn_compact`,
  `Papers.arxiv_2404_16900.tendsto_l1_minimizers_of_tendstoUniformlyOn_compact_of_bounded`,
  `Papers.arxiv_2404_16900.tendsto_minimizers_of_convexOn_tendstoUniformlyOn_compact`,
  `Papers.arxiv_2404_16900.tendsto_l1_minimizers_of_convexOn_tendstoUniformlyOn_compact`.
- Reconstructor accuracy and stability constants (`def:accuracy`, `def:stability_constant`,
  `eq:consequence_stab_constant`, formulated in `EReal` with $\mathbf{e} \ne 0$ both over any
  domain subset $S \subseteq \mathbb{R}^n$ and specialized to `nonnegOrthant n`):
  `Papers.arxiv_2404_16900.accuracyErrOn`, `Papers.arxiv_2404_16900.IsFinAccurateOn`,
  `Papers.arxiv_2404_16900.stabilityConstOn`, `Papers.arxiv_2404_16900.IsFinStableOn`,
  `Papers.arxiv_2404_16900.vecLpNorm_reconstructor_sub_le_on`,
  `Papers.arxiv_2404_16900.accuracyErr`, `Papers.arxiv_2404_16900.IsFinAccurate`,
  `Papers.arxiv_2404_16900.stabilityConst`, `Papers.arxiv_2404_16900.IsFinStable`,
  `Papers.arxiv_2404_16900.vecLpNorm_reconstructor_sub_le`.
- Objective perturbation bounds (`prop:distance_of_J`):
  `Papers.arxiv_2404_16900.abs_weightedObjective_sub_le`,
  `Papers.arxiv_2404_16900.abs_weightedObjective_weights_sub_le`,
  `Papers.arxiv_2404_16900.abs_weightedObjective_GT_sub_Psi_le_on_of_lipschitz`,
  `Papers.arxiv_2404_16900.abs_weightedObjective_GT_sub_Psi_le_on`,
  `Papers.arxiv_2404_16900.exists_lip_abs_weightedObjective_GT_sub_Psi_le_on`,
  `Papers.arxiv_2404_16900.abs_weightedObjective_GT_sub_Psi_le_of_lipschitz`,
  `Papers.arxiv_2404_16900.abs_weightedObjective_GT_sub_Psi_le`,
  `Papers.arxiv_2404_16900.exists_lip_abs_weightedObjective_GT_sub_Psi_le`.
- Variational stability and convergence theorems (`prop:stability_delta0`,
  `prop:convergence_GT`, `prop:convergence_Psi`, `teo:conv`, `cor:conv`):
  `Papers.arxiv_2404_16900.tendsto_minimizer_noiseless_of_accuracyOn_tendsto_zero`,
  `Papers.arxiv_2404_16900.tendsto_minimizer_noiseless_of_accuracy_tendsto_zero`,
  `Papers.arxiv_2404_16900.tendsto_minimizerGT_of_noise_tendsto_zero`,
  `Papers.arxiv_2404_16900.tendsto_minimizerPsi_of_noise_tendsto_zero_of_continuousAt`,
  `Papers.arxiv_2404_16900.tendsto_minimizerPsi_of_noise_tendsto_zero`,
  `Papers.arxiv_2404_16900.tendsto_minimizerPsi_of_gradMag_tendsto`,
  `Papers.arxiv_2404_16900.tendsto_minimizerPsi_of_reconstructor_tendsto`.

## Source correspondence

- `6_Appendix.tex`: `\label{prop:uniformconvergence_implies_convergenceminimizers}`,
  `\label{prop:convergence_Psi}`
- `2c_convergence.tex`: `\label{teo:conv}`, `\label{cor:conv}`

## Formalization Notes

See `README.md#formalization-notes` for compiled statement and proof discrepancies regarding
compact containment and lower semicontinuity in
`prop:uniformconvergence_implies_convergenceminimizers`, subset-relative reconstructor accuracy on
under-determined operators ($m < n$) in `def:accuracy`, `prop:distance_of_J`, and
`prop:stability_delta0`, local uniform quadratic bounds in `prop:convergence_GT`, and coercivity of
weighted TV alone in `prop:stability_delta0` and `prop:convergence_Psi` (resolved without a priori
boundedness for the convex variational objectives via a compact sphere-barrier argument).
-/

public section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2404_16900

/-! ### 1. Vector $\ell_p$-Norm and $\ell_1$/$\ell_2$ Equivalence -/

/-- The $\ell_p$ vector norm $\|\mathbf{v}\|_p = \left(\sum_{i=1}^k |v_i|^p\right)^{1/p}$ on
$\mathbb{R}^k$. -/
noncomputable def vecLpNorm {k : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∑ i : Fin k, |v.ofLp i| ^ p) ^ p⁻¹

/-- Definitional unfolding of `vecLpNorm`. -/
theorem vecLpNorm_def {k : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    vecLpNorm p v = (∑ i : Fin k, |v.ofLp i| ^ p) ^ p⁻¹ := (rfl)

/-- Nonnegativity of `vecLpNorm`. -/
theorem vecLpNorm_nonneg {k : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    0 ≤ vecLpNorm p v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

/-- Zero evaluation of `vecLpNorm` for `0 < p`. -/
@[simp, grind =]
theorem vecLpNorm_zero {k : ℕ} {p : ℝ} (hp : 0 < p) :
    vecLpNorm p (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  rw [vecLpNorm_def]
  have hsum : (∑ i : Fin k, |(0 : EuclideanSpace ℝ (Fin k)).ofLp i| ^ p) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Real.zero_rpow hp.ne']
  rw [hsum, Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Zero characterization of `vecLpNorm` for `0 < p`. -/
@[simp, grind =]
theorem vecLpNorm_eq_zero_iff {k : ℕ} {p : ℝ} (hp : 0 < p)
    (v : EuclideanSpace ℝ (Fin k)) :
    vecLpNorm p v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    rw [vecLpNorm_def] at hv
    have hsum_nn : 0 ≤ ∑ i : Fin k, |v.ofLp i| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hsum0 : ∑ i : Fin k, |v.ofLp i| ^ p = 0 :=
      (Real.rpow_eq_zero hsum_nn (inv_ne_zero hp.ne')).mp hv
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)] at hsum0
    apply WithLp.ofLp_injective
    funext i
    have hi := (Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp (hsum0 i (Finset.mem_univ i))
    exact abs_eq_zero.mp hi
  · rintro rfl
    exact vecLpNorm_zero hp

/-- At `p = 1`, `vecLpNorm` coincides with `vecL1Norm`. -/
theorem vecLpNorm_one {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    vecLpNorm 1 v = vecL1Norm v := by
  simp [vecLpNorm_def, vecL1Norm_def]

/-- At `p = 2`, `vecLpNorm` coincides with the Euclidean $\ell_2$ norm `‖v‖`. -/
theorem vecLpNorm_two {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    vecLpNorm 2 v = ‖v‖ := by
  rw [vecLpNorm_def, EuclideanSpace.norm_eq]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, one_div]

/-- Convergence in `ImageVec n` is equivalent to $\ell_1$-norm convergence. -/
theorem tendsto_iff_vecL1Norm_sub_tendsto_zero {n : ℕ} {x : ℕ → ImageVec n} {xStar : ImageVec n} :
    Tendsto x atTop (𝓝 xStar) ↔
      Tendsto (fun k ↦ vecL1Norm (x k - xStar)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ vecL1Norm_nonneg (x k - xStar)) (fun k ↦ vecL1Norm_le_sqrt_mul_norm (x k - xStar))
    simpa only [mul_zero] using tendsto_const_nhds.mul h
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun k ↦ norm_nonneg (x k - xStar)) (fun k ↦ norm_le_vecL1Norm (x k - xStar))

/-! ### 2. Minimizer Convergence Under Compact Uniform Convergence -/

private lemma cluster_eq_of_tendstoUniformlyOn_compact {n : ℕ}
    {f : ℕ → ImageVec n → ℝ} {fStar : ImageVec n → ℝ} {x : ℕ → ImageVec n}
    {C : Set (ImageVec n)} {xStar x' : ImageVec n} {φ : ℕ → ℕ}
    (hx_min : ∀ k, x k ∈ minSet (f k))
    (hC_sub : C ⊆ nonnegOrthant n) (hC_comp : IsCompact C) (hxC : ∀ k, x k ∈ C)
    (hf_unif : ∀ K ⊆ nonnegOrthant n, IsCompact K → TendstoUniformlyOn f fStar atTop K)
    (hf_lsc : LowerSemicontinuousOn fStar (nonnegOrthant n))
    (huniq : minSet fStar = {xStar})
    (hx'C : x' ∈ C) (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 x')) :
    x' = xStar := by
  have hx' : x' ∈ nonnegOrthant n := hC_sub hx'C
  have hmin_x' : IsMinOn fStar (nonnegOrthant n) x' := by
    intro y hy
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlim_within : Tendsto (x ∘ φ) atTop (𝓝[nonnegOrthant n] x') :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun j ↦ (hx_min (φ j)).1)
    have h1 : ∀ᶠ j in atTop, fStar x' - ε / 3 < fStar (x (φ j)) :=
      (hf_lsc x' hx' (fStar x' - ε / 3) (by linarith)).filter_mono hlim_within
    have hunif_C := (Metric.tendstoUniformlyOn_iff.mp
      (hf_unif C hC_sub hC_comp)) (ε / 3) (by positivity)
    have h2 : ∀ᶠ j in atTop, dist (fStar (x (φ j))) (f (φ j) (x (φ j))) < ε / 3 := by
      refine (hφ.tendsto_atTop.eventually hunif_C).mono fun j hj ↦ ?_
      exact hj (x (φ j)) (hxC (φ j))
    have hpt_y : Tendsto (fun k ↦ f k y) atTop (𝓝 (fStar y)) :=
      (hf_unif {y} (Set.singleton_subset_iff.mpr hy) isCompact_singleton).tendsto_at
        (Set.mem_singleton y)
    have h3 : ∀ᶠ j in atTop, dist (f (φ j) y) (fStar y) < ε / 3 :=
      hφ.tendsto_atTop.eventually (Metric.tendsto_nhds.mp hpt_y (ε / 3) (by positivity))
    obtain ⟨j, hj1, hj2, hj3⟩ := (h1.and (h2.and h3)).exists
    rw [Real.dist_eq, abs_lt] at hj2 hj3
    have hmin_j : f (φ j) (x (φ j)) ≤ f (φ j) y := (hx_min (φ j)).2 hy
    linarith
  have hmem : x' ∈ minSet fStar := ⟨hx', hmin_x'⟩
  rw [huniq, Set.mem_singleton_iff] at hmem
  exact hmem

/-- If $f_k \to f^*$ uniformly on every compact subset of $\mathcal{X}$, the minimizers
$\mathbf{x}_k$ remain in a compact subset $C \subseteq \mathcal{X}$, $f^*$ is lower
semicontinuous on $\mathcal{X}$, and $f^*$ has a unique minimizer $\mathbf{x}^* \in \mathcal{X}$,
then $\mathbf{x}_k \to \mathbf{x}^*$. -/
theorem tendsto_minimizers_of_tendstoUniformlyOn_compact {n : ℕ}
    (f : ℕ → ImageVec n → ℝ) (fStar : ImageVec n → ℝ) (x : ℕ → ImageVec n) (xStar : ImageVec n)
    (hx_min : ∀ k, x k ∈ minSet (f k))
    (hx_bdd : ∃ C ⊆ nonnegOrthant n, IsCompact C ∧ ∀ k, x k ∈ C)
    (hf_unif : ∀ K ⊆ nonnegOrthant n, IsCompact K → TendstoUniformlyOn f fStar atTop K)
    (hf_lsc : LowerSemicontinuousOn fStar (nonnegOrthant n))
    (huniq : minSet fStar = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C, hC_sub, hC_comp, hxC⟩ := hx_bdd
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨x', hx'C, ψ, hψ_mono, hlim⟩ := hC_comp.tendsto_subseq (fun j ↦ hxC (φ j))
  have hx'_eq : x' = xStar := cluster_eq_of_tendstoUniformlyOn_compact hx_min hC_sub hC_comp hxC
    hf_unif hf_lsc huniq hx'C (hφ_mono.comp hψ_mono) hlim
  rw [hx'_eq] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually hU).exists
  exact hφ_not (ψ j) hj

/-- Under the hypotheses of `tendsto_minimizers_of_tendstoUniformlyOn_compact`,
$\lim_{k \to \infty} \|\mathbf{x}_k - \mathbf{x}^*\|_1 = 0$. -/
theorem tendsto_l1_minimizers_of_tendstoUniformlyOn_compact {n : ℕ}
    (f : ℕ → ImageVec n → ℝ) (fStar : ImageVec n → ℝ) (x : ℕ → ImageVec n) (xStar : ImageVec n)
    (hx_min : ∀ k, x k ∈ minSet (f k))
    (hx_bdd : ∃ C ⊆ nonnegOrthant n, IsCompact C ∧ ∀ k, x k ∈ C)
    (hf_unif : ∀ K ⊆ nonnegOrthant n, IsCompact K → TendstoUniformlyOn f fStar atTop K)
    (hf_lsc : LowerSemicontinuousOn fStar (nonnegOrthant n))
    (huniq : minSet fStar = {xStar}) :
    Tendsto (fun k ↦ vecL1Norm (x k - xStar)) atTop (𝓝 0) :=
  tendsto_iff_vecL1Norm_sub_tendsto_zero.mp
    (tendsto_minimizers_of_tendstoUniformlyOn_compact f fStar x xStar hx_min hx_bdd hf_unif
      hf_lsc huniq)

/-- Version of `tendsto_l1_minimizers_of_tendstoUniformlyOn_compact` taking an explicit uniform
norm bound `∃ R, ∀ k, ‖x k‖ ≤ R`. -/
theorem tendsto_l1_minimizers_of_tendstoUniformlyOn_compact_of_bounded {n : ℕ}
    (f : ℕ → ImageVec n → ℝ) (fStar : ImageVec n → ℝ) (x : ℕ → ImageVec n) (xStar : ImageVec n)
    (hx_min : ∀ k, x k ∈ minSet (f k))
    (hx_bdd : ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R)
    (hf_unif : ∀ K ⊆ nonnegOrthant n, IsCompact K → TendstoUniformlyOn f fStar atTop K)
    (hf_lsc : LowerSemicontinuousOn fStar (nonnegOrthant n))
    (huniq : minSet fStar = {xStar}) :
    Tendsto (fun k ↦ vecL1Norm (x k - xStar)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hx_bdd
  refine tendsto_l1_minimizers_of_tendstoUniformlyOn_compact f fStar x xStar hx_min
    ⟨nonnegOrthant n ∩ Metric.closedBall 0 R, Set.inter_subset_left,
      (isCompact_closedBall (0 : ImageVec n) R).inter_left (isClosed_nonnegOrthant n),
      fun k ↦ ⟨(hx_min k).1, by rw [Metric.mem_closedBall, dist_zero_right]; exact hR k⟩⟩
    hf_unif hf_lsc huniq

/-- Convex sphere-barrier convergence: if each $f_k$ is convex on $\mathcal{X}$, $f^*$ is
continuous on $\mathcal{X}$ with unique minimizer $\mathbf{x}^* \in \mathcal{X}$, and
$f_k \to f^*$ uniformly on every compact subset of $\mathcal{X}$, then any sequence of minimizers
$\mathbf{x}_k \in \arg\min_{\mathcal{X}} f_k$ converges to $\mathbf{x}^*$ without assuming a
priori boundedness or coercivity. -/
theorem tendsto_minimizers_of_convexOn_tendstoUniformlyOn_compact {n : ℕ}
    (f : ℕ → ImageVec n → ℝ) (fStar : ImageVec n → ℝ) (x : ℕ → ImageVec n) (xStar : ImageVec n)
    (hf_conv : ∀ k, ConvexOn ℝ (nonnegOrthant n) (f k))
    (hx_min : ∀ k, x k ∈ minSet (f k))
    (hf_unif : ∀ K ⊆ nonnegOrthant n, IsCompact K → TendstoUniformlyOn f fStar atTop K)
    (hf_cont : ContinuousOn fStar (nonnegOrthant n))
    (huniq : minSet fStar = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  have hxStar_mem : xStar ∈ minSet fStar := by rw [huniq]; exact Set.mem_singleton xStar
  have hxStar_orth : xStar ∈ nonnegOrthant n := hxStar_mem.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let S : Set (ImageVec n) := nonnegOrthant n ∩ Metric.sphere xStar r
  have hS_comp : IsCompact S :=
    (isCompact_sphere xStar r).inter_left (isClosed_nonnegOrthant n)
  by_cases hS : S.Nonempty
  · obtain ⟨z₀, hz₀S, hz₀_min⟩ :=
      hS_comp.exists_isMinOn hS (hf_cont.mono Set.inter_subset_left)
    have hz₀_ne : z₀ ≠ xStar := by
      intro h_eq
      have hd : dist z₀ xStar = r := Metric.mem_sphere.mp hz₀S.2
      rw [h_eq, dist_self] at hd
      exact hr.ne' hd.symm
    have hgap_pos : 0 < fStar z₀ - fStar xStar := by
      have hle : fStar xStar ≤ fStar z₀ := hxStar_mem.2 hz₀S.1
      refine sub_pos.mpr (lt_of_le_of_ne hle fun heq ↦ hz₀_ne ?_)
      have hz₀_minAll : z₀ ∈ minSet fStar :=
        ⟨hz₀S.1, fun w hw ↦ heq ▸ hxStar_mem.2 hw⟩
      rw [huniq, Set.mem_singleton_iff] at hz₀_minAll
      exact hz₀_minAll
    let B : Set (ImageVec n) := nonnegOrthant n ∩ Metric.closedBall xStar r
    have hB_comp : IsCompact B :=
      (isCompact_closedBall xStar r).inter_left (isClosed_nonnegOrthant n)
    have hunif := (Metric.tendstoUniformlyOn_iff.mp
      (hf_unif B Set.inter_subset_left hB_comp)) ((fStar z₀ - fStar xStar) / 2)
      (half_pos hgap_pos)
    filter_upwards [hunif] with k hk
    by_contra hdist_ge
    have hr_lt : r < dist (x k) xStar := by
      have hε_le : ε ≤ dist (x k) xStar := le_of_not_gt hdist_ge
      dsimp [r]; linarith
    have hd_pos : 0 < dist (x k) xStar := hr.trans hr_lt
    let t : ℝ := r / dist (x k) xStar
    have ht0 : 0 ≤ t := div_nonneg hr.le hd_pos.le
    have ht1 : t < 1 := (div_lt_one hd_pos).mpr hr_lt
    let z : ImageVec n := (1 - t) • xStar + t • x k
    have hz_orth : z ∈ nonnegOrthant n :=
      (convex_nonnegOrthant n) hxStar_orth (hx_min k).1 (by linarith) ht0 (by linarith)
    have hz_dist : dist z xStar = r := by
      have hsub : z - xStar = t • (x k - xStar) := by
        dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
      dsimp [t]
      exact div_mul_cancel₀ r hd_pos.ne'
    have hzS : z ∈ S := ⟨hz_orth, Metric.mem_sphere.mpr hz_dist⟩
    have hzB : z ∈ B := ⟨hz_orth, Metric.mem_closedBall.mpr hz_dist.le⟩
    have hxStarB : xStar ∈ B := ⟨hxStar_orth, Metric.mem_closedBall_self hr.le⟩
    have hconv_ineq : f k z ≤ (1 - t) * f k xStar + t * f k (x k) :=
      (hf_conv k).2 hxStar_orth (hx_min k).1 (by linarith) ht0 (by linarith)
    have hfk_min : f k (x k) ≤ f k xStar := (hx_min k).2 hxStar_orth
    have hfk_z_le : f k z ≤ f k xStar := by
      calc f k z ≤ (1 - t) * f k xStar + t * f k (x k) := hconv_ineq
        _ ≤ (1 - t) * f k xStar + t * f k xStar := by
          gcongr
        _ = f k xStar := by ring
    have hkz := hk z hzB
    have hkx := hk xStar hxStarB
    rw [Real.dist_eq, abs_lt] at hkz hkx
    have hz_ge : fStar z₀ ≤ fStar z := hz₀_min hzS
    linarith
  · refine Eventually.of_forall fun k ↦ ?_
    by_contra hdist_ge
    have hr_lt : r < dist (x k) xStar := by
      have hε_le : ε ≤ dist (x k) xStar := le_of_not_gt hdist_ge
      dsimp [r]; linarith
    have hd_pos : 0 < dist (x k) xStar := hr.trans hr_lt
    let t : ℝ := r / dist (x k) xStar
    have ht0 : 0 ≤ t := div_nonneg hr.le hd_pos.le
    have ht1 : t < 1 := (div_lt_one hd_pos).mpr hr_lt
    let z : ImageVec n := (1 - t) • xStar + t • x k
    have hz_orth : z ∈ nonnegOrthant n :=
      (convex_nonnegOrthant n) hxStar_orth (hx_min k).1 (by linarith) ht0 (by linarith)
    have hz_dist : dist z xStar = r := by
      have hsub : z - xStar = t • (x k - xStar) := by
        dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
      dsimp [t]
      exact div_mul_cancel₀ r hd_pos.ne'
    exact hS ⟨z, hz_orth, Metric.mem_sphere.mpr hz_dist⟩

/-- $\ell_1$-norm form of `tendsto_minimizers_of_convexOn_tendstoUniformlyOn_compact`. -/
theorem tendsto_l1_minimizers_of_convexOn_tendstoUniformlyOn_compact {n : ℕ}
    (f : ℕ → ImageVec n → ℝ) (fStar : ImageVec n → ℝ) (x : ℕ → ImageVec n) (xStar : ImageVec n)
    (hf_conv : ∀ k, ConvexOn ℝ (nonnegOrthant n) (f k))
    (hx_min : ∀ k, x k ∈ minSet (f k))
    (hf_unif : ∀ K ⊆ nonnegOrthant n, IsCompact K → TendstoUniformlyOn f fStar atTop K)
    (hf_cont : ContinuousOn fStar (nonnegOrthant n))
    (huniq : minSet fStar = {xStar}) :
    Tendsto (fun k ↦ vecL1Norm (x k - xStar)) atTop (𝓝 0) :=
  tendsto_iff_vecL1Norm_sub_tendsto_zero.mp
    (tendsto_minimizers_of_convexOn_tendstoUniformlyOn_compact f fStar x xStar
      hf_conv hx_min hf_unif hf_cont huniq)

/-! ### 3. Reconstructor Accuracy and Stability Constant -/

/-- Subset-relative worst-case noiseless $p$-norm reconstruction error
$\eta_{p, S} := \sup_{\mathbf{x} \in S} \|\Psi(\mathbf{K}\mathbf{x}) - \mathbf{x}\|_p \in
\overline{\mathbb{R}}$ over a plausible-image domain $S \subseteq \mathbb{R}^n$. -/
noncomputable def accuracyErrOn {m n : ℕ} (S : Set (ImageVec n))
    (K : ImageVec n →L[ℝ] SinoVec m) (Psi : SinoVec m → ImageVec n) (p : ℝ) : EReal :=
  ⨆ x ∈ S, ((vecLpNorm p (Psi (K x) - x) : ℝ) : EReal)

/-- Definitional unfolding of `accuracyErrOn`. -/
theorem accuracyErrOn_def {m n : ℕ} (S : Set (ImageVec n)) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    accuracyErrOn S K Psi p =
      ⨆ x ∈ S, ((vecLpNorm p (Psi (K x) - x) : ℝ) : EReal) := (rfl)

/-- Any $\mathbf{x} \in S$ has noiseless error bounded by `accuracyErrOn S K Psi p`. -/
theorem le_accuracyErrOn {m n : ℕ} {S : Set (ImageVec n)} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) {x : ImageVec n} (hx : x ∈ S) :
    ((vecLpNorm p (Psi (K x) - x) : ℝ) : EReal) ≤ accuracyErrOn S K Psi p :=
  le_iSup₂ (f := fun z (_ : z ∈ S) ↦
    ((vecLpNorm p (Psi (K z) - z) : ℝ) : EReal)) x hx

/-- Nonnegativity of `accuracyErrOn S K Psi p` when `S` is nonempty. -/
theorem accuracyErrOn_nonneg_of_nonempty {m n : ℕ} {S : Set (ImageVec n)} (hS : S.Nonempty)
    (K : ImageVec n →L[ℝ] SinoVec m) (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    0 ≤ accuracyErrOn S K Psi p := by
  obtain ⟨x₀, hx₀⟩ := hS
  have h0 : (0 : EReal) ≤ ((vecLpNorm p (Psi (K x₀) - x₀) : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (vecLpNorm_nonneg p _)
  exact h0.trans (le_accuracyErrOn K Psi p hx₀)

/-- `accuracyErrOn S K Psi p` is never `⊥` when `S` is nonempty. -/
theorem accuracyErrOn_ne_bot_of_nonempty {m n : ℕ} {S : Set (ImageVec n)} (hS : S.Nonempty)
    (K : ImageVec n →L[ℝ] SinoVec m) (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    accuracyErrOn S K Psi p ≠ ⊥ := by
  intro hbot
  have h0 := accuracyErrOn_nonneg_of_nonempty hS K Psi p
  rw [hbot] at h0
  exact absurd h0 (by decide)

/-- Real upper bound characterization of `accuracyErrOn`. -/
theorem accuracyErrOn_le_iff {m n : ℕ} (S : Set (ImageVec n)) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p r : ℝ) :
    accuracyErrOn S K Psi p ≤ (r : EReal) ↔
      ∀ x ∈ S, vecLpNorm p (Psi (K x) - x) ≤ r := by
  rw [accuracyErrOn_def, iSup₂_le_iff]
  simp only [EReal.coe_le_coe_iff]

/-- Subset-relative finite $p$-norm accuracy predicate ($\eta_{p, S} < \infty$). -/
def IsFinAccurateOn {m n : ℕ} (S : Set (ImageVec n)) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) : Prop :=
  accuracyErrOn S K Psi p < ⊤

/-- Definitional unfolding of `IsFinAccurateOn`. -/
theorem isFinAccurateOn_def {m n : ℕ} (S : Set (ImageVec n)) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    IsFinAccurateOn S K Psi p = (accuracyErrOn S K Psi p < ⊤) := (rfl)

/-- Membership characterization for `IsFinAccurateOn`. -/
@[simp, grind =]
theorem isFinAccurateOn_iff {m n : ℕ} {S : Set (ImageVec n)} {K : ImageVec n →L[ℝ] SinoVec m}
    {Psi : SinoVec m → ImageVec n} {p : ℝ} :
    IsFinAccurateOn S K Psi p ↔ accuracyErrOn S K Psi p < ⊤ := Iff.rfl

/-- Nonnegativity of `(accuracyErrOn S K Psi p).toReal`. -/
theorem accuracyErrOn_toReal_nonneg {m n : ℕ} (S : Set (ImageVec n))
    (K : ImageVec n →L[ℝ] SinoVec m) (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    0 ≤ (accuracyErrOn S K Psi p).toReal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [accuracyErrOn_def]
  · exact EReal.toReal_nonneg (accuracyErrOn_nonneg_of_nonempty hS K Psi p)

/-- Pointwise noiseless error bound on `S` under `IsFinAccurateOn S K Psi p`. -/
theorem vecLpNorm_reconstructor_noiseless_le_on {m n : ℕ} {S : Set (ImageVec n)}
    {K : ImageVec n →L[ℝ] SinoVec m} {Psi : SinoVec m → ImageVec n} {p : ℝ}
    (hacc : IsFinAccurateOn S K Psi p) {x : ImageVec n} (hx : x ∈ S) :
    vecLpNorm p (Psi (K x) - x) ≤ (accuracyErrOn S K Psi p).toReal := by
  have hle := (le_accuracyErrOn K Psi p hx).trans_eq
    (EReal.coe_toReal hacc.ne (accuracyErrOn_ne_bot_of_nonempty ⟨x, hx⟩ K Psi p)).symm
  exact EReal.coe_le_coe_iff.mp hle

/-- Subset-relative $p$-norm $\epsilon$-stability constant
$C^\epsilon_{\Psi, p, S} := \sup_{\mathbf{x} \in S,\, \mathbf{e} \ne 0,\,
\|\mathbf{e}\|_p \le \epsilon} \frac{\|\Psi(\mathbf{K}\mathbf{x} + \mathbf{e}) -
\mathbf{x}\|_p - \eta_{p, S}}{\|\mathbf{e}\|_p} \in \overline{\mathbb{R}}$, excluding
$\mathbf{e} = 0$ to avoid indeterminate $0 / 0$. -/
noncomputable def stabilityConstOn {m n : ℕ} (S : Set (ImageVec n))
    (K : ImageVec n →L[ℝ] SinoVec m) (Psi : SinoVec m → ImageVec n) (p eps : ℝ) : EReal :=
  ⨆ x ∈ S, ⨆ e ∈ {e : SinoVec m | e ≠ 0 ∧ vecLpNorm p e ≤ eps},
    (((vecLpNorm p (Psi (K x + e) - x) - (accuracyErrOn S K Psi p).toReal) /
      vecLpNorm p e : ℝ) : EReal)

/-- Definitional unfolding of `stabilityConstOn`. -/
theorem stabilityConstOn_def {m n : ℕ} (S : Set (ImageVec n)) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p eps : ℝ) :
    stabilityConstOn S K Psi p eps =
      ⨆ x ∈ S, ⨆ e ∈ {e : SinoVec m | e ≠ 0 ∧ vecLpNorm p e ≤ eps},
        (((vecLpNorm p (Psi (K x + e) - x) - (accuracyErrOn S K Psi p).toReal) /
          vecLpNorm p e : ℝ) : EReal) := (rfl)

/-- Subset-relative finite stability constant predicate $C^\epsilon_{\Psi, p, S} < \infty$. -/
def IsFinStableOn {m n : ℕ} (S : Set (ImageVec n)) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p eps : ℝ) : Prop :=
  stabilityConstOn S K Psi p eps < ⊤

/-- Definitional unfolding of `IsFinStableOn`. -/
theorem isFinStableOn_def {m n : ℕ} (S : Set (ImageVec n)) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p eps : ℝ) :
    IsFinStableOn S K Psi p eps = (stabilityConstOn S K Psi p eps < ⊤) := (rfl)

/-- Simp characterization for `IsFinStableOn`. -/
@[simp, grind =]
theorem isFinStableOn_iff {m n : ℕ} {S : Set (ImageVec n)} {K : ImageVec n →L[ℝ] SinoVec m}
    {Psi : SinoVec m → ImageVec n} {p eps : ℝ} :
    IsFinStableOn S K Psi p eps ↔ stabilityConstOn S K Psi p eps < ⊤ := Iff.rfl

/-- Subset-relative reconstructor error bound: for all $\mathbf{x} \in S$ and all perturbations
$\mathbf{e} \in \mathbb{R}^m$ with $\|\mathbf{e}\|_p \le \epsilon$,
$$\|\Psi(\mathbf{K}\mathbf{x} + \mathbf{e}) - \mathbf{x}\|_p \le
\eta_{p, S} + C^\epsilon_{\Psi, p, S} \|\mathbf{e}\|_p.$$ -/
theorem vecLpNorm_reconstructor_sub_le_on {m n : ℕ} {S : Set (ImageVec n)}
    {K : ImageVec n →L[ℝ] SinoVec m} {Psi : SinoVec m → ImageVec n} {p eps : ℝ}
    (hp : 0 < p) (hacc : IsFinAccurateOn S K Psi p) (hstab : IsFinStableOn S K Psi p eps)
    {x : ImageVec n} (hx : x ∈ S) {e : SinoVec m} (he : vecLpNorm p e ≤ eps) :
    vecLpNorm p (Psi (K x + e) - x) ≤
      (accuracyErrOn S K Psi p).toReal +
        (stabilityConstOn S K Psi p eps).toReal * vecLpNorm p e := by
  by_cases he0 : e = 0
  · subst he0
    simpa [vecLpNorm_zero hp] using vecLpNorm_reconstructor_noiseless_le_on hacc hx
  · have hne_pos : 0 < vecLpNorm p e :=
      lt_of_le_of_ne (vecLpNorm_nonneg p e) (fun h0 ↦ he0 ((vecLpNorm_eq_zero_iff hp e).mp h0.symm))
    have hsup1 : (((vecLpNorm p (Psi (K x + e) - x) - (accuracyErrOn S K Psi p).toReal) /
        vecLpNorm p e : ℝ) : EReal) ≤ stabilityConstOn S K Psi p eps := by
      rw [stabilityConstOn_def]
      refine le_trans ?_ (le_iSup₂ (f := fun z (_ : z ∈ S) ↦
        ⨆ v ∈ {v : SinoVec m | v ≠ 0 ∧ vecLpNorm p v ≤ eps},
          (((vecLpNorm p (Psi (K z + v) - z) - (accuracyErrOn S K Psi p).toReal) /
            vecLpNorm p v : ℝ) : EReal)) x hx)
      exact le_iSup₂ (f := fun v (_ : v ∈ {v : SinoVec m | v ≠ 0 ∧ vecLpNorm p v ≤ eps}) ↦
        (((vecLpNorm p (Psi (K x + v) - x) - (accuracyErrOn S K Psi p).toReal) /
          vecLpNorm p v : ℝ) : EReal)) e ⟨he0, he⟩
    have hsup2 : (((vecLpNorm p (Psi (K x + e) - x) - (accuracyErrOn S K Psi p).toReal) /
        vecLpNorm p e : ℝ) : EReal) ≤ ((stabilityConstOn S K Psi p eps).toReal : EReal) :=
      hsup1.trans (EReal.le_coe_toReal hstab.ne)
    have hdiv : (vecLpNorm p (Psi (K x + e) - x) - (accuracyErrOn S K Psi p).toReal) /
        vecLpNorm p e ≤ (stabilityConstOn S K Psi p eps).toReal :=
      EReal.coe_le_coe_iff.mp hsup2
    linarith [(div_le_iff₀ hne_pos).mp hdiv]

/-- Worst-case noiseless $p$-norm reconstruction error
$\eta_p := \sup_{\mathbf{x} \in \mathcal{X}} \|\Psi(\mathbf{K}\mathbf{x}) - \mathbf{x}\|_p \in
\overline{\mathbb{R}}$ over the full nonnegative orthant $\mathcal{X}$. -/
noncomputable def accuracyErr {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) : EReal :=
  accuracyErrOn (nonnegOrthant n) K Psi p

/-- Definitional unfolding of `accuracyErr`. -/
theorem accuracyErr_def {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    accuracyErr K Psi p =
      ⨆ x ∈ nonnegOrthant n, ((vecLpNorm p (Psi (K x) - x) : ℝ) : EReal) := (rfl)

/-- Any feasible $\mathbf{x} \in \mathcal{X}$ has noiseless error bounded by `accuracyErr`. -/
theorem le_accuracyErr {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) {x : ImageVec n} (hx : x ∈ nonnegOrthant n) :
    ((vecLpNorm p (Psi (K x) - x) : ℝ) : EReal) ≤ accuracyErr K Psi p :=
  le_accuracyErrOn K Psi p hx

/-- Nonnegativity of `accuracyErr`. -/
theorem accuracyErr_nonneg {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    0 ≤ accuracyErr K Psi p :=
  accuracyErrOn_nonneg_of_nonempty (nonempty_nonnegOrthant n) K Psi p

/-- `accuracyErr` is never `⊥`. -/
theorem accuracyErr_ne_bot {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    accuracyErr K Psi p ≠ ⊥ :=
  accuracyErrOn_ne_bot_of_nonempty (nonempty_nonnegOrthant n) K Psi p

/-- Real upper bound characterization of `accuracyErr`. -/
theorem accuracyErr_le_iff {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p r : ℝ) :
    accuracyErr K Psi p ≤ (r : EReal) ↔
      ∀ x ∈ nonnegOrthant n, vecLpNorm p (Psi (K x) - x) ≤ r :=
  accuracyErrOn_le_iff (nonnegOrthant n) K Psi p r

/-- Finite $p$-norm accuracy predicate ($\eta_p < \infty$, i.e. $\Psi$ is $\eta_p^{-1}$-accurate
in $p$-norm on $\mathcal{X}$). -/
def IsFinAccurate {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) : Prop :=
  IsFinAccurateOn (nonnegOrthant n) K Psi p

/-- Definitional unfolding of `IsFinAccurate`. -/
theorem isFinAccurate_def {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    IsFinAccurate K Psi p = (accuracyErr K Psi p < ⊤) := (rfl)

/-- Membership characterization for `IsFinAccurate`. -/
@[simp, grind =]
theorem isFinAccurate_iff {m n : ℕ} {K : ImageVec n →L[ℝ] SinoVec m}
    {Psi : SinoVec m → ImageVec n} {p : ℝ} :
    IsFinAccurate K Psi p ↔ accuracyErr K Psi p < ⊤ := Iff.rfl

/-- Nonnegativity of `(accuracyErr K Psi p).toReal`. -/
theorem accuracyErr_toReal_nonneg {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p : ℝ) :
    0 ≤ (accuracyErr K Psi p).toReal :=
  accuracyErrOn_toReal_nonneg (nonnegOrthant n) K Psi p

/-- Pointwise noiseless error bound under finite $p$-norm accuracy. -/
theorem vecLpNorm_reconstructor_noiseless_le {m n : ℕ}
    {K : ImageVec n →L[ℝ] SinoVec m} {Psi : SinoVec m → ImageVec n} {p : ℝ}
    (hacc : IsFinAccurate K Psi p) {x : ImageVec n} (hx : x ∈ nonnegOrthant n) :
    vecLpNorm p (Psi (K x) - x) ≤ (accuracyErr K Psi p).toReal :=
  vecLpNorm_reconstructor_noiseless_le_on hacc hx

/-- The $p$-norm $\epsilon$-stability constant
$C^\epsilon_{\Psi, p} := \sup_{\mathbf{x} \in \mathcal{X},\, \mathbf{e} \ne 0,\,
\|\mathbf{e}\|_p \le \epsilon} \frac{\|\Psi(\mathbf{K}\mathbf{x} + \mathbf{e}) -
\mathbf{x}\|_p - \eta_p}{\|\mathbf{e}\|_p} \in \overline{\mathbb{R}}$, excluding
$\mathbf{e} = 0$ to avoid indeterminate $0 / 0$. -/
noncomputable def stabilityConst {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p eps : ℝ) : EReal :=
  stabilityConstOn (nonnegOrthant n) K Psi p eps

/-- Definitional unfolding of `stabilityConst`. -/
theorem stabilityConst_def {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p eps : ℝ) :
    stabilityConst K Psi p eps =
      ⨆ x ∈ nonnegOrthant n, ⨆ e ∈ {e : SinoVec m | e ≠ 0 ∧ vecLpNorm p e ≤ eps},
        (((vecLpNorm p (Psi (K x + e) - x) - (accuracyErr K Psi p).toReal) /
          vecLpNorm p e : ℝ) : EReal) := (rfl)

/-- Finite stability constant predicate $C^\epsilon_{\Psi, p} < \infty$. -/
def IsFinStable {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p eps : ℝ) : Prop :=
  IsFinStableOn (nonnegOrthant n) K Psi p eps

/-- Definitional unfolding of `IsFinStable`. -/
theorem isFinStable_def {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) (p eps : ℝ) :
    IsFinStable K Psi p eps = (stabilityConst K Psi p eps < ⊤) := (rfl)

/-- Simp characterization for `IsFinStable`. -/
@[simp, grind =]
theorem isFinStable_iff {m n : ℕ} {K : ImageVec n →L[ℝ] SinoVec m}
    {Psi : SinoVec m → ImageVec n} {p eps : ℝ} :
    IsFinStable K Psi p eps ↔ stabilityConst K Psi p eps < ⊤ := Iff.rfl

/-- For all $\mathbf{x} \in \mathcal{X}$ and all perturbations $\mathbf{e} \in \mathbb{R}^m$ with
$\|\mathbf{e}\|_p \le \epsilon$,
$$\|\Psi(\mathbf{K}\mathbf{x} + \mathbf{e}) - \mathbf{x}\|_p \le
\eta_p + C^\epsilon_{\Psi, p} \|\mathbf{e}\|_p.$$ -/
theorem vecLpNorm_reconstructor_sub_le {m n : ℕ}
    {K : ImageVec n →L[ℝ] SinoVec m} {Psi : SinoVec m → ImageVec n} {p eps : ℝ}
    (hp : 0 < p) (hacc : IsFinAccurate K Psi p) (hstab : IsFinStable K Psi p eps)
    {x : ImageVec n} (hx : x ∈ nonnegOrthant n) {e : SinoVec m} (he : vecLpNorm p e ≤ eps) :
    vecLpNorm p (Psi (K x + e) - x) ≤
      (accuracyErr K Psi p).toReal + (stabilityConst K Psi p eps).toReal * vecLpNorm p e :=
  vecLpNorm_reconstructor_sub_le_on hp hacc hstab hx he

/-! ### 4. Objective Perturbation Bounds -/

/-- General weight-perturbation bound for `weightedObjective`: for nonnegative $\lambda$,
$|\mathcal{J}(\mathbf{x}, \mathbf{y}; \mathbf{w}_1) - \mathcal{J}(\mathbf{x}, \mathbf{y};
\mathbf{w}_2)| \le \lambda \|\mathbf{w}_1 - \mathbf{w}_2\|_1 \|\mathbf{D}\mathbf{x}\|_{2,1}$.
-/
theorem abs_weightedObjective_sub_le {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 ≤ lam) (w₁ w₂ : ImageVec n) (y : SinoVec m) (x : ImageVec n) :
    |weightedObjective K Dh Dv lam w₁ y x - weightedObjective K Dh Dv lam w₂ y x| ≤
      lam * vecL1Norm (w₁ - w₂) * totalVariation Dh Dv x := by
  rw [weightedObjective_def, weightedObjective_def]
  have hsub : weightedTV Dh Dv w₁ x - weightedTV Dh Dv w₂ x =
      ∑ i : Fin n, (w₁.ofLp i - w₂.ofLp i) * (gradMag Dh Dv x).ofLp i := by
    rw [weightedTV_def, weightedTV_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff : fidelity K y x + lam * weightedTV Dh Dv w₁ x -
      (fidelity K y x + lam * weightedTV Dh Dv w₂ x) =
      lam * ∑ i : Fin n, (w₁.ofLp i - w₂.ofLp i) * (gradMag Dh Dv x).ofLp i := by
    calc fidelity K y x + lam * weightedTV Dh Dv w₁ x -
          (fidelity K y x + lam * weightedTV Dh Dv w₂ x)
        = lam * (weightedTV Dh Dv w₁ x - weightedTV Dh Dv w₂ x) := by ring
      _ = lam * ∑ i : Fin n, (w₁.ofLp i - w₂.ofLp i) * (gradMag Dh Dv x).ofLp i := by
        rw [hsub]
  rw [hdiff, abs_mul, abs_of_nonneg hlam, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlam
  calc
    |∑ i : Fin n, (w₁.ofLp i - w₂.ofLp i) * (gradMag Dh Dv x).ofLp i|
        ≤ ∑ i : Fin n, |(w₁.ofLp i - w₂.ofLp i) * (gradMag Dh Dv x).ofLp i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |w₁.ofLp i - w₂.ofLp i| * (gradMag Dh Dv x).ofLp i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (gradMag_nonneg Dh Dv x i)]
    _ ≤ ∑ i : Fin n, vecL1Norm (w₁ - w₂) * (gradMag Dh Dv x).ofLp i := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
        (gradMag_nonneg Dh Dv x i)
      rw [vecL1Norm_def]
      exact Finset.single_le_sum (f := fun j ↦ |(w₁ - w₂).ofLp j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    _ = vecL1Norm (w₁ - w₂) * totalVariation Dh Dv x := by
      rw [← Finset.mul_sum, totalVariation_eq_sum]

/-- Gradient-magnitude $\ell_1$ Lipschitz bound:
$\||\mathbf{D}\mathbf{u}| - |\mathbf{D}\mathbf{v}|\|_1 \le
\|\mathbf{D}\|_{2,1} \|\mathbf{u} - \mathbf{v}\|_1$. -/
theorem vecL1Norm_gradMag_sub_le_grad2DOpNormL1 {n : ℕ}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (u v : ImageVec n) :
    vecL1Norm (gradMag Dh Dv u - gradMag Dh Dv v) ≤
      grad2DOpNormL1 Dh Dv * vecL1Norm (u - v) := by
  calc
    vecL1Norm (gradMag Dh Dv u - gradMag Dh Dv v)
        = ∑ i : Fin n, |(gradMag Dh Dv u).ofLp i - (gradMag Dh Dv v).ofLp i| := by
      rw [vecL1Norm_def]; rfl
    _ ≤ ∑ i : Fin n, (gradMag Dh Dv (u - v)).ofLp i :=
      Finset.sum_le_sum fun i _ ↦ abs_gradMag_sub_le Dh Dv u v i
    _ = totalVariation Dh Dv (u - v) := (totalVariation_eq_sum Dh Dv (u - v)).symm
    _ ≤ grad2DOpNormL1 Dh Dv * vecL1Norm (u - v) :=
      totalVariation_le_grad2DOpNormL1_mul_vecL1Norm Dh Dv (u - v)

/-- Space-variant objective difference bound in terms of
$\||\mathbf{D}\mathbf{x}^{GT}| - |\mathbf{D}\tilde{\mathbf{x}}|\|_1$. -/
theorem abs_weightedObjective_weights_sub_le {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam p eta : ℝ} (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    (xGT xTilde : ImageVec n) (y : SinoVec m) (x : ImageVec n) :
    |weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xGT) y x -
        weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xTilde) y x| ≤
      lam * ((1 - p) / eta) * vecL1Norm (gradMag Dh Dv xGT - gradMag Dh Dv xTilde) *
        totalVariation Dh Dv x := by
  have h1 := abs_weightedObjective_sub_le K Dh Dv hlam
    (spaceVariantWeights Dh Dv p eta xGT) (spaceVariantWeights Dh Dv p eta xTilde) y x
  have h2 := vecL1Norm_spaceVariantWeights_sub_le Dh Dv hp1 heta xGT xTilde
  have htv : 0 ≤ totalVariation Dh Dv x := totalVariation_nonneg Dh Dv x
  have hmul : lam * vecL1Norm (spaceVariantWeights Dh Dv p eta xGT -
      spaceVariantWeights Dh Dv p eta xTilde) * totalVariation Dh Dv x ≤
      lam * (((1 - p) / eta) * vecL1Norm (gradMag Dh Dv xGT - gradMag Dh Dv xTilde)) *
        totalVariation Dh Dv x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hlam) htv
  exact h1.trans (hmul.trans_eq (by ring))

/-- Subset-relative space-variant objective perturbation bound for any $\ell_1$-Lipschitz constant
$L \ge 0$ of $\mathbf{w}_\eta$ with respect to $|\mathbf{D}(\cdot)|$: for $\mathbf{x}^{GT} \in S$,
$\mathbf{y}^\delta = \mathbf{K}\mathbf{x}^{GT} + \mathbf{e}$ with $\|\mathbf{e}\|_1 \le \epsilon$,
and $\lambda \ge 0$,
$$|\mathcal{J}_{GT}(\mathbf{x}, \mathbf{y}^\delta) - \mathcal{J}(\mathbf{x}, \mathbf{y}^\delta)|
\le \lambda L \|\mathbf{D}\|_{2,1} (\eta_{1, S} + C^\epsilon_{\Psi, 1, S}
\|\mathbf{e}\|_1) \|\mathbf{D}\mathbf{x}\|_{2,1}.$$ -/
theorem abs_weightedObjective_GT_sub_Psi_le_on_of_lipschitz {m n : ℕ}
    {S : Set (ImageVec n)}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (Psi : SinoVec m → ImageVec n) {lam p eta eps L : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hLip : ∀ x₁ x₂ : ImageVec n,
      vecL1Norm (spaceVariantWeights Dh Dv p eta x₁ - spaceVariantWeights Dh Dv p eta x₂) ≤
        L * vecL1Norm (gradMag Dh Dv x₁ - gradMag Dh Dv x₂))
    {xGT : ImageVec n} (hxGT : xGT ∈ S)
    {e : SinoVec m} (he : vecL1Norm e ≤ eps)
    (hacc : IsFinAccurateOn S K Psi 1) (hstab : IsFinStableOn S K Psi 1 eps) (x : ImageVec n) :
    |weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e) x -
        weightedObjective K Dh Dv lam
          (spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) (K xGT + e) x| ≤
      lam * L * grad2DOpNormL1 Dh Dv *
        ((accuracyErrOn S K Psi 1).toReal +
          (stabilityConstOn S K Psi 1 eps).toReal * vecL1Norm e) *
        totalVariation Dh Dv x := by
  have h1 := abs_weightedObjective_sub_le K Dh Dv hlam
    (spaceVariantWeights Dh Dv p eta xGT)
    (spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) (K xGT + e) x
  have h2 := hLip xGT (Psi (K xGT + e))
  have hgrad := vecL1Norm_gradMag_sub_le_grad2DOpNormL1 Dh Dv xGT (Psi (K xGT + e))
  rw [vecL1Norm_sub_comm xGT (Psi (K xGT + e))] at hgrad
  have hstab_bd := vecLpNorm_reconstructor_sub_le_on (p := 1) one_pos hacc hstab hxGT
    (by simpa only [vecLpNorm_one] using he)
  simp only [vecLpNorm_one] at hstab_bd
  have hgrad2 : vecL1Norm (gradMag Dh Dv xGT - gradMag Dh Dv (Psi (K xGT + e))) ≤
      grad2DOpNormL1 Dh Dv *
        ((accuracyErrOn S K Psi 1).toReal +
          (stabilityConstOn S K Psi 1 eps).toReal * vecL1Norm e) :=
    hgrad.trans (mul_le_mul_of_nonneg_left hstab_bd (grad2DOpNormL1_nonneg Dh Dv))
  have htv : 0 ≤ totalVariation Dh Dv x := totalVariation_nonneg Dh Dv x
  have hw_bd : vecL1Norm (spaceVariantWeights Dh Dv p eta xGT -
      spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) ≤
      L * (grad2DOpNormL1 Dh Dv *
        ((accuracyErrOn S K Psi 1).toReal +
          (stabilityConstOn S K Psi 1 eps).toReal * vecL1Norm e)) :=
    h2.trans (mul_le_mul_of_nonneg_left hgrad2 hL)
  have hfin : lam * vecL1Norm (spaceVariantWeights Dh Dv p eta xGT -
      spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) * totalVariation Dh Dv x ≤
      lam * (L * (grad2DOpNormL1 Dh Dv *
        ((accuracyErrOn S K Psi 1).toReal +
          (stabilityConstOn S K Psi 1 eps).toReal * vecL1Norm e))) *
        totalVariation Dh Dv x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_bd hlam) htv
  exact h1.trans (hfin.trans_eq (by ring))

/-- Explicit subset-relative space-variant objective perturbation bound over $S \subseteq
\mathbb{R}^n$: for $\mathbf{x}^{GT} \in S$, $\mathbf{y}^\delta = \mathbf{K}\mathbf{x}^{GT} +
\mathbf{e}$ with $\|\mathbf{e}\|_1 \le \epsilon$, and $\lambda \ge 0$,
$$|\mathcal{J}_{GT}(\mathbf{x}, \mathbf{y}^\delta) - \mathcal{J}(\mathbf{x}, \mathbf{y}^\delta)|
\le \lambda \frac{1 - p}{\eta} \|\mathbf{D}\|_{2,1} (\eta_{1, S} + C^\epsilon_{\Psi, 1, S}
\|\mathbf{e}\|_1) \|\mathbf{D}\mathbf{x}\|_{2,1}.$$ -/
theorem abs_weightedObjective_GT_sub_Psi_le_on {m n : ℕ}
    {S : Set (ImageVec n)}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (Psi : SinoVec m → ImageVec n) {lam p eta eps : ℝ}
    (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    {xGT : ImageVec n} (hxGT : xGT ∈ S)
    {e : SinoVec m} (he : vecL1Norm e ≤ eps)
    (hacc : IsFinAccurateOn S K Psi 1) (hstab : IsFinStableOn S K Psi 1 eps) (x : ImageVec n) :
    |weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e) x -
        weightedObjective K Dh Dv lam
          (spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) (K xGT + e) x| ≤
      lam * ((1 - p) / eta) * grad2DOpNormL1 Dh Dv *
        ((accuracyErrOn S K Psi 1).toReal +
          (stabilityConstOn S K Psi 1 eps).toReal * vecL1Norm e) *
        totalVariation Dh Dv x :=
  abs_weightedObjective_GT_sub_Psi_le_on_of_lipschitz K Dh Dv Psi hlam
    (div_nonneg (sub_nonneg.mpr hp1.le) heta.le)
    (vecL1Norm_spaceVariantWeights_sub_le Dh Dv hp1 heta) hxGT he hacc hstab x

/-- Existential Lipschitz-constant form of the subset-relative space-variant objective perturbation
bound over $S \subseteq \mathbb{R}^n$. -/
theorem exists_lip_abs_weightedObjective_GT_sub_Psi_le_on {m n : ℕ}
    {S : Set (ImageVec n)}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (Psi : SinoVec m → ImageVec n) {lam p eta eps : ℝ}
    (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    {xGT : ImageVec n} (hxGT : xGT ∈ S)
    {e : SinoVec m} (he : vecL1Norm e ≤ eps)
    (hacc : IsFinAccurateOn S K Psi 1) (hstab : IsFinStableOn S K Psi 1 eps) :
    ∃ L ≥ 0, ∀ x : ImageVec n,
      |weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e) x -
          weightedObjective K Dh Dv lam
            (spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) (K xGT + e) x| ≤
        lam * L * grad2DOpNormL1 Dh Dv *
          ((accuracyErrOn S K Psi 1).toReal +
            (stabilityConstOn S K Psi 1 eps).toReal * vecL1Norm e) *
          totalVariation Dh Dv x :=
  ⟨(1 - p) / eta, div_nonneg (sub_nonneg.mpr hp1.le) heta.le,
    abs_weightedObjective_GT_sub_Psi_le_on K Dh Dv Psi hlam hp1 heta hxGT he hacc hstab⟩

/-- Space-variant objective perturbation bound for any $\ell_1$-Lipschitz constant $L \ge 0$ of
$\mathbf{w}_\eta$ with respect to $|\mathbf{D}(\cdot)|$: for
$\mathbf{y}^\delta = \mathbf{K}\mathbf{x}^{GT} + \mathbf{e}$ with $\|\mathbf{e}\|_1 \le \epsilon$
and $\lambda \ge 0$,
$$|\mathcal{J}_{GT}(\mathbf{x}, \mathbf{y}^\delta) - \mathcal{J}(\mathbf{x}, \mathbf{y}^\delta)|
\le \lambda L \|\mathbf{D}\|_{2,1} (\eta_1 + C^\epsilon_{\Psi, 1}
\|\mathbf{e}\|_1) \|\mathbf{D}\mathbf{x}\|_{2,1}.$$ -/
theorem abs_weightedObjective_GT_sub_Psi_le_of_lipschitz {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (Psi : SinoVec m → ImageVec n) {lam p eta eps L : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hLip : ∀ x₁ x₂ : ImageVec n,
      vecL1Norm (spaceVariantWeights Dh Dv p eta x₁ - spaceVariantWeights Dh Dv p eta x₂) ≤
        L * vecL1Norm (gradMag Dh Dv x₁ - gradMag Dh Dv x₂))
    {xGT : ImageVec n} (hxGT : xGT ∈ nonnegOrthant n)
    {e : SinoVec m} (he : vecL1Norm e ≤ eps)
    (hacc : IsFinAccurate K Psi 1) (hstab : IsFinStable K Psi 1 eps) (x : ImageVec n) :
    |weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e) x -
        weightedObjective K Dh Dv lam
          (spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) (K xGT + e) x| ≤
      lam * L * grad2DOpNormL1 Dh Dv *
        ((accuracyErr K Psi 1).toReal + (stabilityConst K Psi 1 eps).toReal * vecL1Norm e) *
        totalVariation Dh Dv x :=
  abs_weightedObjective_GT_sub_Psi_le_on_of_lipschitz K Dh Dv Psi hlam hL hLip hxGT he
    hacc hstab x

/-- Explicit space-variant objective perturbation bound: for
$\mathbf{y}^\delta = \mathbf{K}\mathbf{x}^{GT} + \mathbf{e}$ with $\|\mathbf{e}\|_1 \le \epsilon$
and $\lambda \ge 0$,
$$|\mathcal{J}_{GT}(\mathbf{x}, \mathbf{y}^\delta) - \mathcal{J}(\mathbf{x}, \mathbf{y}^\delta)|
\le \lambda \frac{1 - p}{\eta} \|\mathbf{D}\|_{2,1} (\eta_1 + C^\epsilon_{\Psi, 1}
\|\mathbf{e}\|_1) \|\mathbf{D}\mathbf{x}\|_{2,1}.$$ -/
theorem abs_weightedObjective_GT_sub_Psi_le {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (Psi : SinoVec m → ImageVec n) {lam p eta eps : ℝ}
    (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    {xGT : ImageVec n} (hxGT : xGT ∈ nonnegOrthant n)
    {e : SinoVec m} (he : vecL1Norm e ≤ eps)
    (hacc : IsFinAccurate K Psi 1) (hstab : IsFinStable K Psi 1 eps) (x : ImageVec n) :
    |weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e) x -
        weightedObjective K Dh Dv lam
          (spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) (K xGT + e) x| ≤
      lam * ((1 - p) / eta) * grad2DOpNormL1 Dh Dv *
        ((accuracyErr K Psi 1).toReal + (stabilityConst K Psi 1 eps).toReal * vecL1Norm e) *
        totalVariation Dh Dv x :=
  abs_weightedObjective_GT_sub_Psi_le_on K Dh Dv Psi hlam hp1 heta hxGT he hacc hstab x

/-- Existential Lipschitz-constant form of the space-variant objective perturbation bound. -/
theorem exists_lip_abs_weightedObjective_GT_sub_Psi_le {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (Psi : SinoVec m → ImageVec n) {lam p eta eps : ℝ}
    (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    {xGT : ImageVec n} (hxGT : xGT ∈ nonnegOrthant n)
    {e : SinoVec m} (he : vecL1Norm e ≤ eps)
    (hacc : IsFinAccurate K Psi 1) (hstab : IsFinStable K Psi 1 eps) :
    ∃ L ≥ 0, ∀ x : ImageVec n,
      |weightedObjective K Dh Dv lam (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e) x -
          weightedObjective K Dh Dv lam
            (spaceVariantWeights Dh Dv p eta (Psi (K xGT + e))) (K xGT + e) x| ≤
        lam * L * grad2DOpNormL1 Dh Dv *
          ((accuracyErr K Psi 1).toReal + (stabilityConst K Psi 1 eps).toReal * vecL1Norm e) *
          totalVariation Dh Dv x :=
  exists_lip_abs_weightedObjective_GT_sub_Psi_le_on K Dh Dv Psi hlam hp1 heta hxGT he hacc hstab

/-! ### 5. Local Uniform Convergence and Main Stability Theorems -/

/-- Upper bound `totalVariation Dh Dv x ≤ √n * ‖grad2D Dh Dv‖ * ‖x‖`. -/
theorem totalVariation_le_sqrt_mul_opNorm_mul_norm {n : ℕ}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    totalVariation Dh Dv x ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * ‖x‖ := by
  calc
    totalVariation Dh Dv x = groupL21Norm (grad2D Dh Dv x) := totalVariation_def Dh Dv x
    _ ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv x‖ := groupL21Norm_le_sqrt_mul_norm _
    _ ≤ Real.sqrt (n : ℝ) * (‖grad2D Dh Dv‖ * ‖x‖) := by
      gcongr; exact (grad2D Dh Dv).le_opNorm x
    _ = Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * ‖x‖ := by ring

/-- Local uniform convergence of the least-squares fidelity `fidelity K (y k)` to
`fidelity K y0` on any compact subset `C` whenever `y k → y0`. -/
theorem tendstoUniformlyOn_fidelity_of_tendsto {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (y : ℕ → SinoVec m) (y0 : SinoVec m)
    (hy : Tendsto y atTop (𝓝 y0)) {C : Set (ImageVec n)} (hC : IsCompact C) :
    TendstoUniformlyOn (fun k x ↦ fidelity K (y k) x) (fidelity K y0) atTop C := by
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : ImageVec n)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hnorm_le : ∀ x ∈ C, ‖x‖ ≤ R := fun x hx ↦ by
    have hx' : ‖x‖ ≤ R₀ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    exact hx'.trans (le_max_left R₀ 0)
  let M : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) * ‖y k - y0‖ * (2 * ‖K‖ * R + ‖y k - y0‖ + 2 * ‖y0‖)
  have hynorm : Tendsto (fun k ↦ ‖y k - y0‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hy
  have hM_lim : Tendsto M atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ 2 * ‖K‖ * R + ‖y k - y0‖ + 2 * ‖y0‖) atTop
        (𝓝 (2 * ‖K‖ * R + 0 + 2 * ‖y0‖)) :=
      (tendsto_const_nhds.add hynorm).add tendsto_const_nhds
    simpa [M] using (tendsto_const_nhds.mul hynorm).mul hsum
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hM_lim ε hε] with k hk x hx
  have hdist : dist (fidelity K y0 x) (fidelity K (y k) x) ≤ M k := by
    rw [Real.dist_eq, fidelity_def, fidelity_def, ← mul_sub]
    have hsq : |‖K x - y0‖ ^ 2 - ‖K x - y k‖ ^ 2| =
        |‖K x - y0‖ - ‖K x - y k‖| * (‖K x - y0‖ + ‖K x - y k‖) := by
      have hfac : ‖K x - y0‖ ^ 2 - ‖K x - y k‖ ^ 2 =
          (‖K x - y0‖ - ‖K x - y k‖) * (‖K x - y0‖ + ‖K x - y k‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hdiff : |‖K x - y0‖ - ‖K x - y k‖| ≤ ‖y k - y0‖ := by
      have hsub : (K x - y0) - (K x - y k) = y k - y0 := by abel
      simpa only [hsub] using abs_norm_sub_norm_le (K x - y0) (K x - y k)
    have hsum_bd : ‖K x - y0‖ + ‖K x - y k‖ ≤ 2 * ‖K‖ * R + ‖y k - y0‖ + 2 * ‖y0‖ := by
      have hKx : ‖K x‖ ≤ ‖K‖ * R :=
        (K.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hnorm_le x hx) (norm_nonneg K))
      have h1 : ‖K x - y0‖ ≤ ‖K‖ * R + ‖y0‖ := (norm_sub_le _ _).trans (by linarith)
      have hyk : ‖y k‖ ≤ ‖y k - y0‖ + ‖y0‖ := by
        simpa [sub_add_cancel] using norm_add_le (y k - y0) y0
      have h2 : ‖K x - y k‖ ≤ ‖K‖ * R + ‖y k - y0‖ + ‖y0‖ :=
        (norm_sub_le _ _).trans (by linarith)
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), hsq]
    dsimp [M]
    rw [mul_assoc (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hdiff hsum_bd (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hdist.trans_lt ?_
  have hk' : |M k - 0| < ε := hk
  rw [sub_zero, abs_of_nonneg] at hk'
  · exact hk'
  · exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hR_nn)
        (norm_nonneg _)) (mul_nonneg (by positivity) (norm_nonneg _)))

/-- Local uniform convergence of `weightedObjective` on any compact subset `C` when
`vecL1Norm (w k - w0) → 0` and `y k → y0`. -/
theorem tendstoUniformlyOn_weightedObjective_of_tendsto {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 ≤ lam) (w : ℕ → ImageVec n) (w0 : ImageVec n)
    (y : ℕ → SinoVec m) (y0 : SinoVec m)
    (hw : Tendsto (fun k ↦ vecL1Norm (w k - w0)) atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 y0)) {C : Set (ImageVec n)} (hC : IsCompact C) :
    TendstoUniformlyOn (fun k x ↦ weightedObjective K Dh Dv lam (w k) (y k) x)
      (weightedObjective K Dh Dv lam w0 y0) atTop C := by
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : ImageVec n)
  let R : ℝ := max R₀ 0
  have hnorm_le : ∀ x ∈ C, ‖x‖ ≤ R := fun x hx ↦ by
    have hx' : ‖x‖ ≤ R₀ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    exact hx'.trans (le_max_left R₀ 0)
  let B : ℝ := lam * (Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * R)
  have hB_nn : 0 ≤ B := mul_nonneg hlam
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (le_max_right R₀ 0))
  have hfid := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_fidelity_of_tendsto K y y0 hy hC)
  have hwB : Tendsto (fun k ↦ vecL1Norm (w k - w0) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hw.mul tendsto_const_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hfid (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp hwB (ε / 2) (by positivity)] with k hk_fid hk_w x hx
  have htri : dist (weightedObjective K Dh Dv lam w0 y0 x)
      (weightedObjective K Dh Dv lam (w k) (y k) x) ≤
      dist (fidelity K y0 x) (fidelity K (y k) x) +
        |weightedObjective K Dh Dv lam w0 y0 x - weightedObjective K Dh Dv lam (w k) y0 x| := by
    rw [Real.dist_eq, Real.dist_eq, weightedObjective_def, weightedObjective_def,
      weightedObjective_def]
    have hsplit : fidelity K y0 x + lam * weightedTV Dh Dv w0 x -
        (fidelity K (y k) x + lam * weightedTV Dh Dv (w k) x) =
        (fidelity K y0 x - fidelity K (y k) x) +
          (fidelity K y0 x + lam * weightedTV Dh Dv w0 x -
            (fidelity K y0 x + lam * weightedTV Dh Dv (w k) x)) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  have hw_bd : |weightedObjective K Dh Dv lam w0 y0 x -
      weightedObjective K Dh Dv lam (w k) y0 x| ≤ vecL1Norm (w k - w0) * B := by
    have h1 := abs_weightedObjective_sub_le K Dh Dv hlam w0 (w k) y0 x
    rw [vecL1Norm_sub_comm w0 (w k)] at h1
    have htv_bd : totalVariation Dh Dv x ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * R :=
      (totalVariation_le_sqrt_mul_opNorm_mul_norm Dh Dv x).trans
        (mul_le_mul_of_nonneg_left (hnorm_le x hx) (by positivity))
    have h2 : lam * vecL1Norm (w k - w0) * totalVariation Dh Dv x ≤
        lam * vecL1Norm (w k - w0) * (Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * R) :=
      mul_le_mul_of_nonneg_left htv_bd (mul_nonneg hlam (vecL1Norm_nonneg _))
    exact h1.trans (h2.trans_eq (by dsimp [B]; ring))
  have hk_w' : vecL1Norm (w k - w0) * B < ε / 2 := by
    have := hk_w
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (vecL1Norm_nonneg _) hB_nn)] at this
    exact this
  linarith [hk_fid x hx, htri, hw_bd, hk_w']

private theorem tendsto_l1_minimizers_weightedObjective_of_tendsto {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (w : ℕ → ImageVec n) (wStar : ImageVec n) (y : ℕ → SinoVec m) (yStar : SinoVec m)
    (hw_nn : ∀ k i, 0 ≤ (w k).ofLp i)
    (hw_lim : Tendsto (fun k ↦ vecL1Norm (w k - wStar)) atTop (𝓝 0))
    (hy_lim : Tendsto y atTop (𝓝 yStar))
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam (w k) (y k)))
    (xStar : ImageVec n)
    (hxStar : minSet (weightedObjective K Dh Dv lam wStar yStar) = {xStar}) :
    Tendsto (fun k ↦ vecL1Norm (xk k - xStar)) atTop (𝓝 0) :=
  tendsto_l1_minimizers_of_convexOn_tendstoUniformlyOn_compact
    (fun k ↦ weightedObjective K Dh Dv lam (w k) (y k))
    (weightedObjective K Dh Dv lam wStar yStar) xk xStar
    (fun k ↦ (convexOn_weightedObjective K Dh Dv hlam (hw_nn k) (y k)).subset
      (Set.subset_univ _) (convex_nonnegOrthant n))
    hxk
    (fun _ _ hC ↦ tendstoUniformlyOn_weightedObjective_of_tendsto K Dh Dv hlam
      w wStar y yStar hw_lim hy_lim hC)
    (continuous_weightedObjective K Dh Dv lam wStar yStar).continuousOn
    hxStar

/-- Subset-relative noiseless convergence (`prop:stability_delta0` over $S \subseteq
\mathbb{R}^n$): for $\mathbf{x}^{GT} \in S$ and $\mathbf{y}^0 = \mathbf{K}\mathbf{x}^{GT}$, if each
reconstructor $\Psi_k$ has finite $1$-norm accuracy $\eta_{1, S, k} < \infty$ on $S$ with
$\eta_{1, S, k} \to 0$ and the ground-truth-weighted objective $\mathcal{J}_{GT}(\cdot,
\mathbf{y}^0)$ has a unique minimizer $\mathbf{x}^*_{GT,0}$, then any sequence of minimizers
$\mathbf{x}^*_{k,0}$ of $\mathcal{J}_k(\cdot, \mathbf{y}^0)$ satisfies
$\lim_{k \to \infty} \|\mathbf{x}^*_{GT, 0} - \mathbf{x}^*_{k, 0}\|_1 = 0$. -/
theorem tendsto_minimizer_noiseless_of_accuracyOn_tendsto_zero {m n : ℕ}
    {S : Set (ImageVec n)}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam p eta : ℝ} (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    {xGT : ImageVec n} (hxGT : xGT ∈ S)
    (Psi : ℕ → SinoVec m → ImageVec n)
    (hacc : ∀ k, IsFinAccurateOn S K (Psi k) 1)
    (heta_lim : Tendsto (fun k ↦ (accuracyErrOn S K (Psi k) 1).toReal) atTop (𝓝 0))
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi k (K xGT))) (K xGT)))
    (xGT_star : ImageVec n)
    (hxGT_uniq : minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta xGT) (K xGT)) = {xGT_star}) :
    Tendsto (fun k ↦ vecL1Norm (xGT_star - xk k)) atTop (𝓝 0) := by
  have hw_upp : Tendsto (fun k ↦
      ((1 - p) / eta * grad2DOpNormL1 Dh Dv) * (accuracyErrOn S K (Psi k) 1).toReal)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul heta_lim
  have hw_lim : Tendsto (fun k ↦ vecL1Norm (spaceVariantWeights Dh Dv p eta (Psi k (K xGT)) -
      spaceVariantWeights Dh Dv p eta xGT)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_upp
      (fun k ↦ vecL1Norm_nonneg _) (fun k ↦ ?_)
    calc
      vecL1Norm (spaceVariantWeights Dh Dv p eta (Psi k (K xGT)) -
          spaceVariantWeights Dh Dv p eta xGT)
          ≤ ((1 - p) / eta) *
              vecL1Norm (gradMag Dh Dv (Psi k (K xGT)) - gradMag Dh Dv xGT) :=
        vecL1Norm_spaceVariantWeights_sub_le Dh Dv hp1 heta _ _
      _ ≤ ((1 - p) / eta) *
            (grad2DOpNormL1 Dh Dv * vecL1Norm (Psi k (K xGT) - xGT)) := by
        gcongr
        exact vecL1Norm_gradMag_sub_le_grad2DOpNormL1 Dh Dv _ _
      _ ≤ ((1 - p) / eta) *
            (grad2DOpNormL1 Dh Dv * (accuracyErrOn S K (Psi k) 1).toReal) := by
        gcongr
        · exact grad2DOpNormL1_nonneg Dh Dv
        · simpa only [vecLpNorm_one] using
            vecLpNorm_reconstructor_noiseless_le_on (hacc k) hxGT
      _ = ((1 - p) / eta * grad2DOpNormL1 Dh Dv) * (accuracyErrOn S K (Psi k) 1).toReal := by
        ring
  have hmain := tendsto_l1_minimizers_weightedObjective_of_tendsto K Dh Dv hlam
    (fun k ↦ spaceVariantWeights Dh Dv p eta (Psi k (K xGT)))
    (spaceVariantWeights Dh Dv p eta xGT) (fun _ ↦ K xGT) (K xGT)
    (fun k i ↦ (spaceVariantWeights_pos Dh Dv p heta _ i).le)
    hw_lim tendsto_const_nhds xk hxk xGT_star hxGT_uniq
  simpa only [vecL1Norm_sub_comm] using hmain

/-- In the noiseless regime $\mathbf{y}^0 = \mathbf{K}\mathbf{x}^{GT}$, if each reconstructor
$\Psi_k$ has finite $1$-norm accuracy $\eta_{1,k} < \infty$ with $\eta_{1,k} \to 0$ and the
ground-truth-weighted objective $\mathcal{J}_{GT}(\cdot, \mathbf{y}^0)$ has a unique minimizer
$\mathbf{x}^*_{GT,0}$, then any sequence of minimizers $\mathbf{x}^*_{k,0}$ of
$\mathcal{J}_k(\cdot, \mathbf{y}^0)$ satisfies
$\lim_{k \to \infty} \|\mathbf{x}^*_{GT, 0} - \mathbf{x}^*_{k, 0}\|_1 = 0$. -/
theorem tendsto_minimizer_noiseless_of_accuracy_tendsto_zero {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam p eta : ℝ} (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    {xGT : ImageVec n} (hxGT : xGT ∈ nonnegOrthant n)
    (Psi : ℕ → SinoVec m → ImageVec n)
    (hacc : ∀ k, IsFinAccurate K (Psi k) 1)
    (heta_lim : Tendsto (fun k ↦ (accuracyErr K (Psi k) 1).toReal) atTop (𝓝 0))
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi k (K xGT))) (K xGT)))
    (xGT_star : ImageVec n)
    (hxGT_uniq : minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta xGT) (K xGT)) = {xGT_star}) :
    Tendsto (fun k ↦ vecL1Norm (xGT_star - xk k)) atTop (𝓝 0) :=
  tendsto_minimizer_noiseless_of_accuracyOn_tendsto_zero K Dh Dv hlam hp1 heta hxGT Psi
    hacc heta_lim xk hxk xGT_star hxGT_uniq

/-- Ground-truth-weighted zero-noise limit: if $\|\mathbf{y}_k - \mathbf{y}^0\|_2 \le \delta_k$
with $\delta_k \to 0$ and $\mathcal{J}_{GT}(\cdot, \mathbf{y}^0)$ has a unique minimizer
$\mathbf{x}^*_{GT, 0}$, then any sequence of minimizers $\mathbf{x}^*_{GT, \delta_k}$ of
$\mathcal{J}_{GT}(\cdot, \mathbf{y}_k)$ satisfies
$\lim_{k \to \infty} \|\mathbf{x}^*_{GT, \delta_k} - \mathbf{x}^*_{GT, 0}\|_1 = 0$. -/
theorem tendsto_minimizerGT_of_noise_tendsto_zero {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 ≤ lam) (p : ℝ) {eta : ℝ} (heta : 0 < eta)
    (xGT : ImageVec n) (ySeq : ℕ → SinoVec m) (y0 : SinoVec m) (delta : ℕ → ℝ)
    (hy : ∀ k, ‖ySeq k - y0‖ ≤ delta k) (hdelta : Tendsto delta atTop (𝓝 0))
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta xGT) (ySeq k)))
    (xGT_zero : ImageVec n)
    (hxGT_uniq : minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta xGT) y0) = {xGT_zero}) :
    Tendsto (fun k ↦ vecL1Norm (xk k - xGT_zero)) atTop (𝓝 0) := by
  have hy_lim : Tendsto ySeq atTop (𝓝 y0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdelta
      (fun k ↦ norm_nonneg _) hy
  exact tendsto_l1_minimizers_weightedObjective_of_tendsto K Dh Dv hlam
    (fun _ ↦ spaceVariantWeights Dh Dv p eta xGT) (spaceVariantWeights Dh Dv p eta xGT)
    ySeq y0 (fun _ i ↦ (spaceVariantWeights_pos Dh Dv p heta _ i).le)
    (by simp [vecL1Norm_def]) hy_lim xk hxk xGT_zero hxGT_uniq

/-- Zero-noise limit for a reconstructor $\Psi$ continuous at $\mathbf{y}^0$: if
$\|\mathbf{y}_k - \mathbf{y}^0\|_2 \le \delta_k$ with $\delta_k \to 0$ and
$\mathcal{J}(\cdot, \mathbf{y}^0)$ has a unique minimizer $\mathbf{x}^*_{\Psi, 0}$, then any
sequence of minimizers $\mathbf{x}^*_{\Psi, \delta_k}$ of $\mathcal{J}(\cdot, \mathbf{y}_k)$
satisfies $\lim_{k \to \infty} \|\mathbf{x}^*_{\Psi, \delta_k} - \mathbf{x}^*_{\Psi, 0}\|_1 = 0$.
-/
theorem tendsto_minimizerPsi_of_noise_tendsto_zero_of_continuousAt {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam p eta : ℝ} (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    (Psi : SinoVec m → ImageVec n) (ySeq : ℕ → SinoVec m) (y0 : SinoVec m)
    (hPsi : ContinuousAt Psi y0)
    (delta : ℕ → ℝ) (hy : ∀ k, ‖ySeq k - y0‖ ≤ delta k) (hdelta : Tendsto delta atTop (𝓝 0))
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi (ySeq k))) (ySeq k)))
    (xPsi_zero : ImageVec n)
    (hxPsi_uniq : minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi y0)) y0) = {xPsi_zero}) :
    Tendsto (fun k ↦ vecL1Norm (xk k - xPsi_zero)) atTop (𝓝 0) := by
  have hy_lim : Tendsto ySeq atTop (𝓝 y0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdelta
      (fun k ↦ norm_nonneg _) hy
  have hPsi_lim : Tendsto (fun k ↦ vecL1Norm (Psi (ySeq k) - Psi y0)) atTop (𝓝 0) :=
    tendsto_iff_vecL1Norm_sub_tendsto_zero.mp (hPsi.tendsto.comp hy_lim)
  have hw_upp : Tendsto (fun k ↦
      ((1 - p) / eta * grad2DOpNormL1 Dh Dv) * vecL1Norm (Psi (ySeq k) - Psi y0))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hPsi_lim
  have hw_lim : Tendsto (fun k ↦ vecL1Norm (spaceVariantWeights Dh Dv p eta (Psi (ySeq k)) -
      spaceVariantWeights Dh Dv p eta (Psi y0))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_upp
      (fun k ↦ vecL1Norm_nonneg _) (fun k ↦ ?_)
    calc
      vecL1Norm (spaceVariantWeights Dh Dv p eta (Psi (ySeq k)) -
          spaceVariantWeights Dh Dv p eta (Psi y0))
          ≤ ((1 - p) / eta) *
              vecL1Norm (gradMag Dh Dv (Psi (ySeq k)) - gradMag Dh Dv (Psi y0)) :=
        vecL1Norm_spaceVariantWeights_sub_le Dh Dv hp1 heta _ _
      _ ≤ ((1 - p) / eta) *
            (grad2DOpNormL1 Dh Dv * vecL1Norm (Psi (ySeq k) - Psi y0)) := by
        gcongr
        exact vecL1Norm_gradMag_sub_le_grad2DOpNormL1 Dh Dv _ _
      _ = ((1 - p) / eta * grad2DOpNormL1 Dh Dv) *
            vecL1Norm (Psi (ySeq k) - Psi y0) := by ring
  exact tendsto_l1_minimizers_weightedObjective_of_tendsto K Dh Dv hlam
    (fun k ↦ spaceVariantWeights Dh Dv p eta (Psi (ySeq k)))
    (spaceVariantWeights Dh Dv p eta (Psi y0)) ySeq y0
    (fun k i ↦ (spaceVariantWeights_pos Dh Dv p heta _ i).le)
    hw_lim hy_lim xk hxk xPsi_zero hxPsi_uniq

/-- Zero-noise limit for any Lipschitz-continuous reconstructor $\Psi : \mathbb{R}^m \to
\mathbb{R}^n$: if $\|\mathbf{y}_k - \mathbf{y}^0\|_2 \le \delta_k$ with $\delta_k \to 0$ and
$\mathcal{J}(\cdot, \mathbf{y}^0)$ has a unique minimizer $\mathbf{x}^*_{\Psi, 0}$, then any
sequence of minimizers $\mathbf{x}^*_{\Psi, \delta_k}$ of $\mathcal{J}(\cdot, \mathbf{y}_k)$
satisfies $\lim_{k \to \infty} \|\mathbf{x}^*_{\Psi, \delta_k} - \mathbf{x}^*_{\Psi, 0}\|_1 = 0$.
-/
theorem tendsto_minimizerPsi_of_noise_tendsto_zero {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam p eta : ℝ} (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    (Psi : SinoVec m → ImageVec n) (hPsi : ∃ L : NNReal, LipschitzWith L Psi)
    (ySeq : ℕ → SinoVec m) (y0 : SinoVec m)
    (delta : ℕ → ℝ) (hy : ∀ k, ‖ySeq k - y0‖ ≤ delta k) (hdelta : Tendsto delta atTop (𝓝 0))
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi (ySeq k))) (ySeq k)))
    (xPsi_zero : ImageVec n)
    (hxPsi_uniq : minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi y0)) y0) = {xPsi_zero}) :
    Tendsto (fun k ↦ vecL1Norm (xk k - xPsi_zero)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hPsi
  exact tendsto_minimizerPsi_of_noise_tendsto_zero_of_continuousAt K Dh Dv hlam hp1 heta
    Psi ySeq y0 hL.continuous.continuousAt delta hy hdelta xk hxk xPsi_zero hxPsi_uniq

/-- Given $\delta \ge 0$, if $\{\Psi_k\}_{k \in \mathbb{N}}$ satisfies
$\lim_{k \to \infty} \||\mathbf{D}\Psi_k(\mathbf{y}^\delta)| - |\mathbf{D}\mathbf{x}^{GT}|\|_1
= 0$ for every $\mathbf{y}^\delta = \mathbf{K}\mathbf{x}^{GT} + \mathbf{e}$ with
$\|\mathbf{e}\|_2 \le \delta$, then for every such noisy datum where $\mathcal{J}_{GT}(\cdot,
\mathbf{y}^\delta)$ has a unique minimizer $\mathbf{x}^*_{GT, \delta}$, any sequence of
minimizers $\mathbf{x}^*_{\Psi_k, \delta}$ satisfies
$\lim_{k \to \infty} \|\mathbf{x}^*_{\Psi_k, \delta} - \mathbf{x}^*_{GT, \delta}\|_1 = 0$. -/
theorem tendsto_minimizerPsi_of_gradMag_tendsto {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam p eta : ℝ} (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    (xGT : ImageVec n) (delta : ℝ) (Psi : ℕ → SinoVec m → ImageVec n)
    (hgrad : ∀ e' : SinoVec m, ‖e'‖ ≤ delta →
      Tendsto (fun k ↦ vecL1Norm (gradMag Dh Dv (Psi k (K xGT + e')) - gradMag Dh Dv xGT))
        atTop (𝓝 0))
    {e : SinoVec m} (he : ‖e‖ ≤ delta)
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi k (K xGT + e))) (K xGT + e)))
    (xGT_star : ImageVec n)
    (hxGT_uniq : minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e)) = {xGT_star}) :
    Tendsto (fun k ↦ vecL1Norm (xk k - xGT_star)) atTop (𝓝 0) := by
  have hw_upp : Tendsto (fun k ↦ ((1 - p) / eta) *
      vecL1Norm (gradMag Dh Dv (Psi k (K xGT + e)) - gradMag Dh Dv xGT)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (hgrad e he)
  have hw_lim : Tendsto (fun k ↦ vecL1Norm (spaceVariantWeights Dh Dv p eta (Psi k (K xGT + e)) -
      spaceVariantWeights Dh Dv p eta xGT)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_upp
      (fun k ↦ vecL1Norm_nonneg _) (fun k ↦
        vecL1Norm_spaceVariantWeights_sub_le Dh Dv hp1 heta (Psi k (K xGT + e)) xGT)
  exact tendsto_l1_minimizers_weightedObjective_of_tendsto K Dh Dv hlam
    (fun k ↦ spaceVariantWeights Dh Dv p eta (Psi k (K xGT + e)))
    (spaceVariantWeights Dh Dv p eta xGT) (fun _ ↦ K xGT + e) (K xGT + e)
    (fun k i ↦ (spaceVariantWeights_pos Dh Dv p heta _ i).le)
    hw_lim tendsto_const_nhds xk hxk xGT_star hxGT_uniq

/-- If $\{\Psi_k\}_{k \in \mathbb{N}}$ satisfies
$\lim_{k \to \infty} \|\Psi_k(\mathbf{y}^\delta) - \mathbf{x}^{GT}\|_1 = 0$ for all
$\mathbf{y}^\delta = \mathbf{K}\mathbf{x}^{GT} + \mathbf{e}$ with $\|\mathbf{e}\|_2 \le \delta$,
then for every such noisy datum where $\mathcal{J}_{GT}(\cdot, \mathbf{y}^\delta)$ has a unique
minimizer $\mathbf{x}^*_{GT, \delta}$, any sequence of minimizers $\mathbf{x}^*_{\Psi_k, \delta}$
satisfies $\lim_{k \to \infty} \|\mathbf{x}^*_{\Psi_k, \delta} - \mathbf{x}^*_{GT, \delta}\|_1
= 0$. -/
theorem tendsto_minimizerPsi_of_reconstructor_tendsto {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam p eta : ℝ} (hlam : 0 ≤ lam) (hp1 : p < 1) (heta : 0 < eta)
    (xGT : ImageVec n) (delta : ℝ) (Psi : ℕ → SinoVec m → ImageVec n)
    (hpsi : ∀ e' : SinoVec m, ‖e'‖ ≤ delta →
      Tendsto (fun k ↦ vecL1Norm (Psi k (K xGT + e') - xGT)) atTop (𝓝 0))
    {e : SinoVec m} (he : ‖e‖ ≤ delta)
    (xk : ℕ → ImageVec n)
    (hxk : ∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta (Psi k (K xGT + e))) (K xGT + e)))
    (xGT_star : ImageVec n)
    (hxGT_uniq : minSet (weightedObjective K Dh Dv lam
      (spaceVariantWeights Dh Dv p eta xGT) (K xGT + e)) = {xGT_star}) :
    Tendsto (fun k ↦ vecL1Norm (xk k - xGT_star)) atTop (𝓝 0) := by
  have hgrad : ∀ e' : SinoVec m, ‖e'‖ ≤ delta →
      Tendsto (fun k ↦ vecL1Norm (gradMag Dh Dv (Psi k (K xGT + e')) - gradMag Dh Dv xGT))
        atTop (𝓝 0) := by
    intro e' he'
    have hupp : Tendsto (fun k ↦ grad2DOpNormL1 Dh Dv * vecL1Norm (Psi k (K xGT + e') - xGT))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (hpsi e' he')
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun k ↦ vecL1Norm_nonneg _)
      (fun k ↦ vecL1Norm_gradMag_sub_le_grad2DOpNormL1 Dh Dv (Psi k (K xGT + e')) xGT)
  exact tendsto_minimizerPsi_of_gradMag_tendsto K Dh Dv hlam hp1 heta xGT delta Psi
    hgrad he xk hxk xGT_star hxGT_uniq

end Papers.arxiv_2404_16900
