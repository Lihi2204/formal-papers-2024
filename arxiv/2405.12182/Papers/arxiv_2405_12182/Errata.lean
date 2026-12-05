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

public import Papers.arxiv_2405_12182.ErrorAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Genuine-Carrier Counterexamples for Source Statement Discrepancies

This module establishes compiling genuine-carrier counterexamples for the three statement
discrepancies documented in `README.md#formalization-notes` for `arXiv:2405.12182`:

1. **Positive nugget bias in local Gaussian process consistency** (`nngpara.tex:386-394`): when
$\sigma_{\mathrm{reg}}^2 > 0$, `gpPosteriorMean` performs
   Tikhonov-regularized kernel ridge regression rather than exact Gaussian RBF interpolation, so
   no purely fill-distance-multiplicative bound $C \, d_\delta(\boldsymbol{U}')
   \|f\|_{H_{\mathcal{K}}(\mathcal{U})}$ can hold when $d_\delta(\boldsymbol{U}') = 0$ on a
   two-state subset $\mathcal{U} = \{0, e_0\} \subseteq [-1, 1]$ with $0 < \delta < 1$, nor with a
   $\delta$-independent constant $C > 0$ on `unitHypercube 1`.
2. **Positive nugget floor in multi-iteration `nnGParareal` error** (`nngpara.tex:408-417`): under
   all standing non-stationary autonomous IVP, smooth order-$p$ truncation, coarse Lipschitz,
   nearest-neighbor previous-iterate inclusion, and Gaussian RKHS hypotheses, setting
   $\sigma_{\mathrm{reg}}^2 > 0$ produces an $O(\Delta t^{p+1})$ regularization floor at
   $k = 1, i = 2$ ($k + 1 \le i \le N$) that strictly exceeds the $O(\Delta t^{2p+2})$ homogeneous
   binomial bound (for both the explicit Gaussian RKHS constant
   $C = \sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2}$ at $\Delta t = 1/10$ and any
   $\Delta t$-independent constant $C > 0$).
3. **Unregularized log-determinant degeneracy in accumulated GParareal datasets**
   (`nngpara.tex:120-123`): because every GParareal iteration starts from
   the exact initial condition $U_0^j = u_0$, for all $N \ge 1$ and $k \ge 2$ the accumulated
   dataset $\mathcal{D}_k$ repeats $u_0$ in rows $(0, 0)$ and $(1, 0)$, forcing
   $\det(\mathcal{K}(U, U)) = 0$, while $\det(\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 I) > 0$
   for $\sigma_{\mathrm{reg}}^2 > 0$.

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_12182.errata_thm4_2_false_of_pos_reg`,
  `Papers.arxiv_2405_12182.errata_thm4_2_no_delta_uniform_const_on_unitHypercube`: failure of
  the homogeneous local GP consistency bound when $\sigma_{\mathrm{reg}}^2 > 0$.
* `Papers.arxiv_2405_12182.errata_thm4_3_false_of_pos_reg`,
  `Papers.arxiv_2405_12182.errata_thm4_3_false_for_any_const_of_pos_reg`: genuine non-stationary
  autonomous IVP counterexamples on `StateSpace 1` violating the homogeneous `nnGParareal` error
  bound when $\sigma_{\mathrm{reg}}^2 > 0$.
* `Papers.arxiv_2405_12182.errata_eq3_8_det_gpCovMatrix_zero`: identical vanishing of the
  unregularized GParareal covariance determinant for $N \ge 1, k \ge 2$ versus positivity of
  the regularized determinant.

## Source correspondence

`nngpara.tex` (`arXiv:2405.12182`):
* Equation `(3.8)` (`\label{eq:gp_llik}`, `nngpara.tex:120-123`):
  `errata_eq3_8_det_gpCovMatrix_zero`.
* Theorem 4.2 (`\label{th:gp_constistency}`, `nngpara.tex:386-394`):
  `errata_thm4_2_false_of_pos_reg`, `errata_thm4_2_no_delta_uniform_const_on_unitHypercube`.
* Theorem 4.3 (`nngpara.tex:408-417`): `errata_thm4_3_false_of_pos_reg`,
  `errata_thm4_3_false_for_any_const_of_pos_reg`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and cross-references to the
sharp repaired theorems in `Papers.arxiv_2405_12182.LocalConsistency`,
`Papers.arxiv_2405_12182.ErrorAnalysis`, and `gpLogLikObjective` in
`Papers.arxiv_2405_12182.Defs`.
-/

public section

namespace Papers.arxiv_2405_12182

open Matrix Finset
open scoped InnerProductSpace ContDiff

/-! ### 1. Exact One-Node Regularized GP Posterior Mean Formula -/

private theorem gpPosteriorMean_fin1 {d : ℕ} {θ : GPHyperparams}
    (hden : 0 < θ.σOutSq + θ.σRegSq) (x : Fin 1 → StateSpace d) (y : Fin 1 → ℝ)
    (u' : StateSpace d) :
    gpPosteriorMean θ x y u' = gpKernel θ (x 0) u' * y 0 / (θ.σOutSq + θ.σRegSq) := by
  have hcov : gpCovMatrix θ x = θ.σOutSq • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [gpCovMatrix_apply]
  have hreg : gpRegMatrix θ x = (θ.σOutSq + θ.σRegSq) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [gpRegMatrix_def, hcov, add_smul]
  have hinv : (gpRegMatrix θ x)⁻¹ = (θ.σOutSq + θ.σRegSq)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hreg]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hden.ne', one_smul]
  rw [gpPosteriorMean_def, hinv]
  simp [gpCrossCovVec_apply, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, div_eq_mul_inv,
    mul_assoc, mul_comm (y 0)]

private theorem norm_fin1_eq_abs (v : StateSpace 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private theorem kerFun_fin1_props {𝒰 : Set (StateSpace 1)} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {θ : GPHyperparams} (hOut1 : θ.σOutSq = 1)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    (z₀ : 𝒰) {c : ℝ} (hc : 0 ≤ c) :
    ‖RKHS.kerFun H z₀ 1‖ = 1 ∧
      vecRKHSNorm (fun _ : Fin 1 ↦ c • RKHS.kerFun H z₀ 1) = c ∧
      ∀ u : 𝒰, (c • RKHS.kerFun H z₀ 1) u = c * gpKernel θ u.1 z₀.1 := by
  have hker0_norm : ‖RKHS.kerFun H z₀ 1‖ = 1 := by
    have hsq : ‖RKHS.kerFun H z₀ 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← RKHS.kernel_one_eq_inner, hK z₀ z₀, gpKernel_self,
        hOut1]
    nlinarith [norm_nonneg (RKHS.kerFun H z₀ 1)]
  refine ⟨hker0_norm, ?_, fun u ↦ ?_⟩
  · rw [vecRKHSNorm_def, Fin.sum_univ_one, norm_smul, hker0_norm, mul_one,
      Real.norm_of_nonneg hc, Real.sqrt_sq hc]
  · have hmap := ContinuousLinearMap.map_smul (RKHS.eval H u) c (RKHS.kerFun H z₀ 1)
    simpa only [RKHS.eval_apply, smul_eq_mul, RKHS.kerFun_apply, hK u z₀] using hmap

private theorem oneNodeOrigin_posReg_err {σRegSq Δt : ℝ} (hReg : 0 < σRegSq) (hΔt : 0 < Δt) :
    let θ : GPHyperparams := ⟨2, 1, σRegSq⟩
    let G : StateSpace 1 → StateSpace 1 :=
      fun u ↦ u - (Δt ^ 2 * gpKernel θ u 0) • EuclideanSpace.single 0 1
    ‖solverDiscrepancy id G 0 -
        nngpVecPredict (fun _ ↦ θ) (fun _ : Fin 1 ↦ 0)
          (fun _ : Fin 1 ↦ solverDiscrepancy id G 0) (Function.Embedding.refl (Fin 1)) 0‖ =
      Δt ^ 2 * σRegSq / (1 + σRegSq) := by
  intro θ G
  let x : Fin 1 → StateSpace 1 := fun _ ↦ 0
  let σ : Fin 1 ↪ Fin 1 := Function.Embedding.refl (Fin 1)
  rw [norm_fin1_eq_abs]
  change |solverDiscrepancy id G 0 0 -
    nngpVecPredict (fun _ ↦ θ) x (fun _ ↦ solverDiscrepancy id G 0) σ 0 0| = _
  rw [nngpVecPredict_apply]
  have hy0 : solverDiscrepancy id G 0 0 = Δt ^ 2 := by
    simp [solverDiscrepancy_apply, G, θ, EuclideanSpace.single]
  have hmean := gpPosteriorMean_fin1 (θ := θ) (by dsimp [θ]; linarith) (x ∘ σ)
    (fun _ ↦ solverDiscrepancy id G 0 0) 0
  rw [hmean, hy0]
  have hgp0 : gpKernel θ ((x ∘ σ) 0) 0 = 1 := by simp [x, σ, θ]
  rw [hgp0, one_mul]
  have hpos : 0 < 1 + σRegSq := by linarith
  have hsub : Δt ^ 2 - Δt ^ 2 / (1 + σRegSq) = Δt ^ 2 * σRegSq / (1 + σRegSq) := by
    field_simp [hpos.ne']
    ring
  dsimp [θ]
  rw [hsub, abs_of_nonneg (div_nonneg (by positivity) hpos.le)]

/-! ### 2. Counterexamples to Homogeneous Local GP Consistency Under Positive Nugget -/

/-- When $\sigma_{\mathrm{reg}}^2 > 0$, the homogeneous local consistency bound
$\|f(u') - \widehat{f}_{\mathrm{nnGPara}}(u')\| \le C \, d_\delta(u') \,
\|f\|_{H_{\mathcal{K}}(\mathcal{U})}$ fails on the non-singleton state domain
$\mathcal{U} = \{0, e_0\} \subseteq [-1, 1]$ even when $f = \mathscr{F} - \mathscr{G}$ lies in the
canonical Gaussian RKHS $H_{\mathcal{K}}(\mathcal{U})$ and the neighbor embedding is injective:
for every localization radius $\delta \in (0, 1)$, $d_\delta(0) = 0$ whereas the regularized
prediction error at $0$ equals $\Delta t^2 \sigma_{\mathrm{reg}}^2 / (1 + \sigma_{\mathrm{reg}}^2)
> 0$. -/
theorem errata_thm4_2_false_of_pos_reg {σRegSq Δt : ℝ} (hReg : 0 < σRegSq) (hΔt : 0 < Δt) :
    let θ : GPHyperparams := ⟨2, 1, σRegSq⟩
    let e₀ : StateSpace 1 := EuclideanSpace.single 0 1
    let 𝒰 : Set (StateSpace 1) := {0, e₀}
    let hk := posSemidef_gpKernelOn (d := 1) (θ := θ) zero_le_one (by norm_num) 𝒰
    let _ : RKHS ℝ hk.KolmogorovSpace 𝒰 ℝ := hk.rkhs
    let F : StateSpace 1 → StateSpace 1 := id
    let G : StateSpace 1 → StateSpace 1 := fun u ↦ u - (Δt ^ 2 * gpKernel θ u 0) • e₀
    let x : Fin 1 → StateSpace 1 := fun _ ↦ 0
    let y : Fin 1 → StateSpace 1 := fun p ↦ solverDiscrepancy F G (x p)
    let σ : Fin 1 ↪ Fin 1 := Function.Embedding.refl (Fin 1)
    ∃ fRKHS : Fin 1 → hk.KolmogorovSpace,
      𝒰 ⊆ unitHypercube 1 ∧
      (0 : StateSpace 1) ≠ e₀ ∧
      (∀ p : Fin 1, x p ∈ 𝒰) ∧
      Function.Injective (x ∘ σ) ∧
      0 < vecRKHSNorm fRKHS ∧
      (∀ (u : 𝒰) (s : Fin 1), solverDiscrepancy F G u.1 s = fRKHS s u) ∧
      ‖solverDiscrepancy F G 0 - nngpVecPredict (fun _ ↦ θ) x y σ 0‖ =
        Δt ^ 2 * σRegSq / (1 + σRegSq) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        localObsDensity (Set.range (x ∘ σ)) 𝒰 δ 0 = 0 ∧
        ¬ ∃ C > 0, ∀ u' : 𝒰,
          ‖solverDiscrepancy F G u'.1 - nngpVecPredict (fun _ ↦ θ) x y σ u'.1‖ ≤
            C * localObsDensity (Set.range (x ∘ σ)) 𝒰 δ u'.1 * vecRKHSNorm fRKHS := by
  intro θ e₀ 𝒰 hk _ F G x y σ
  let H := hk.KolmogorovSpace
  have hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1 :=
    fun a b ↦ (hk.rkhs_kernel_one a b).trans (gpKernelOn_apply θ 𝒰 a b)
  let z₀ : 𝒰 := ⟨0, Set.mem_insert 0 {e₀}⟩
  let fRKHS : Fin 1 → H := fun _ ↦ (Δt ^ 2) • RKHS.kerFun H z₀ 1
  obtain ⟨_, hf_norm, hmap⟩ := kerFun_fin1_props (H := H) rfl hK z₀ (pow_nonneg hΔt.le 2)
  have hf_eval : ∀ (u : 𝒰) (s : Fin 1), solverDiscrepancy F G u.1 s = fRKHS s u := by
    intro u s
    fin_cases s
    dsimp [fRKHS]
    rw [hmap u]
    simp [solverDiscrepancy_apply, F, G, z₀, e₀, EuclideanSpace.single]
  have hsub_cube : 𝒰 ⊆ unitHypercube 1 := by
    rintro u (rfl | rfl)
    · rw [mem_unitHypercube_iff]; intro _; simp
    · rw [mem_unitHypercube_iff]; intro s; fin_cases s; simp [e₀, EuclideanSpace.single]
  have h0_ne_e0 : (0 : StateSpace 1) ≠ e₀ := by
    intro h
    have h0 := congrArg (fun v : StateSpace 1 ↦ v 0) h
    simp [e₀, EuclideanSpace.single] at h0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℝ)).1 0
  have hrange : Set.range (x ∘ σ) = {(0 : StateSpace 1)} := by
    ext u
    simp [x, σ, eq_comm]
  have herr : ‖solverDiscrepancy F G 0 - nngpVecPredict (fun _ ↦ θ) x y σ 0‖ =
      Δt ^ 2 * σRegSq / (1 + σRegSq) :=
    oneNodeOrigin_posReg_err hReg hΔt
  refine ⟨fRKHS, hsub_cube, h0_ne_e0, fun _ ↦ Set.mem_insert 0 {e₀},
    fun a b _ ↦ Subsingleton.elim a b, by rw [hf_norm]; positivity, hf_eval, herr, ?_⟩
  rintro δ ⟨hδ_pos, hδ_lt⟩
  have hdens0 : localObsDensity (Set.range (x ∘ σ)) 𝒰 δ 0 = 0 := by
    rw [localObsDensity_def, hrange]
    refine le_antisymm ?_ (Metric.localFillDistance_nonneg {0} 𝒰 δ 0)
    have hne : (𝒰 ∩ Metric.closedBall (0 : StateSpace 1) δ).Nonempty :=
      ⟨0, Set.mem_insert 0 {e₀}, Metric.mem_closedBall_self hδ_pos.le⟩
    have hb : Bornology.IsBounded (𝒰 ∩ Metric.closedBall (0 : StateSpace 1) δ) :=
      (Metric.isBounded_closedBall (x := (0 : StateSpace 1)) (r := δ)).subset
        Set.inter_subset_right
    rw [Metric.localFillDistance_def, Metric.fillDistance_le_iff hne hb]
    rintro w ⟨hw, hw_ball⟩
    rcases hw with rfl | rfl
    · simp
    · rw [Metric.mem_closedBall, dist_zero_right, he₀_norm] at hw_ball
      linarith
  refine ⟨hdens0, ?_⟩
  rintro ⟨C, _, hC⟩
  have h0 := hC z₀
  rw [hdens0, mul_zero, zero_mul] at h0
  change ‖solverDiscrepancy F G 0 - nngpVecPredict (fun _ ↦ θ) x y σ 0‖ ≤ 0 at h0
  rw [herr] at h0
  have hpos : 0 < Δt ^ 2 * σRegSq / (1 + σRegSq) :=
    div_pos (mul_pos (pow_pos hΔt 2) hReg) (by linarith)
  linarith

/-- On the continuum hypercube `unitHypercube 1` $= [-1, 1]$, when $\sigma_{\mathrm{reg}}^2 > 0$,
no $\delta$-independent constant $C > 0$ can satisfy
$\|f(u') - \widehat{f}_{\mathrm{nnGPara}}(u')\| \le C \, d_\delta(u') \,
\|f\|_{H_{\mathcal{K}}([-1, 1])}$ for all $\delta > 0$ and $u' \in [-1, 1]$. -/
theorem errata_thm4_2_no_delta_uniform_const_on_unitHypercube {σRegSq Δt : ℝ}
    (hReg : 0 < σRegSq) (hΔt : 0 < Δt) :
    let θ : GPHyperparams := ⟨2, 1, σRegSq⟩
    let 𝒰 : Set (StateSpace 1) := unitHypercube 1
    let hk := posSemidef_gpKernelOn (d := 1) (θ := θ) zero_le_one (by norm_num) 𝒰
    let _ : RKHS ℝ hk.KolmogorovSpace 𝒰 ℝ := hk.rkhs
    let e₀ : StateSpace 1 := EuclideanSpace.single 0 1
    let F : StateSpace 1 → StateSpace 1 := id
    let G : StateSpace 1 → StateSpace 1 := fun u ↦ u - (Δt ^ 2 * gpKernel θ u 0) • e₀
    let x : Fin 1 → StateSpace 1 := fun _ ↦ 0
    let y : Fin 1 → StateSpace 1 := fun p ↦ solverDiscrepancy F G (x p)
    let σ : Fin 1 ↪ Fin 1 := Function.Embedding.refl (Fin 1)
    ∃ fRKHS : Fin 1 → hk.KolmogorovSpace,
      (∀ p : Fin 1, x p ∈ 𝒰) ∧
      Function.Injective (x ∘ σ) ∧
      0 < vecRKHSNorm fRKHS ∧
      (∀ (u : 𝒰) (s : Fin 1), solverDiscrepancy F G u.1 s = fRKHS s u) ∧
      ¬ ∃ C > 0, ∀ δ > 0, ∀ u' : 𝒰,
        ‖solverDiscrepancy F G u'.1 - nngpVecPredict (fun _ ↦ θ) x y σ u'.1‖ ≤
          C * localObsDensity (Set.range (x ∘ σ)) 𝒰 δ u'.1 * vecRKHSNorm fRKHS := by
  intro θ 𝒰 hk _ e₀ F G x y σ
  let H := hk.KolmogorovSpace
  have hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1 :=
    fun a b ↦ (hk.rkhs_kernel_one a b).trans (gpKernelOn_apply θ 𝒰 a b)
  have h0_mem : (0 : StateSpace 1) ∈ 𝒰 := by
    rw [mem_unitHypercube_iff]
    intro _
    simp
  let z₀ : 𝒰 := ⟨0, h0_mem⟩
  let fRKHS : Fin 1 → H := fun _ ↦ (Δt ^ 2) • RKHS.kerFun H z₀ 1
  obtain ⟨_, hf_norm, hmap⟩ := kerFun_fin1_props (H := H) rfl hK z₀ (pow_nonneg hΔt.le 2)
  have hf_eval : ∀ (u : 𝒰) (s : Fin 1), solverDiscrepancy F G u.1 s = fRKHS s u := by
    intro u s
    fin_cases s
    dsimp [fRKHS]
    rw [hmap u]
    simp [solverDiscrepancy_apply, F, G, z₀, e₀, EuclideanSpace.single]
  have herr : ‖solverDiscrepancy F G 0 - nngpVecPredict (fun _ ↦ θ) x y σ 0‖ =
      Δt ^ 2 * σRegSq / (1 + σRegSq) :=
    oneNodeOrigin_posReg_err hReg hΔt
  refine ⟨fRKHS, fun _ ↦ h0_mem, fun a b _ ↦ Subsingleton.elim a b,
    by rw [hf_norm]; positivity, hf_eval, ?_⟩
  rintro ⟨C, hC_pos, hC⟩
  let δ : ℝ := σRegSq / (2 * C * (1 + σRegSq))
  have hδ_pos : 0 < δ := div_pos hReg (by positivity)
  have hbound := hC δ hδ_pos z₀
  have hx0_mem : (0 : StateSpace 1) ∈ Set.range (x ∘ σ) := ⟨0, rfl⟩
  have hdens_le : localObsDensity (Set.range (x ∘ σ)) 𝒰 δ 0 ≤ δ := by
    simpa using localObsDensity_le_add_norm_sub 𝒰 0 hx0_mem hδ_pos.le
  have hprod_le :
      C * localObsDensity (Set.range (x ∘ σ)) 𝒰 δ 0 * vecRKHSNorm fRKHS ≤ C * δ * Δt ^ 2 := by
    rw [hf_norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdens_le hC_pos.le) (by positivity)
  have hCδ : C * δ * Δt ^ 2 = (1 / 2 : ℝ) * (Δt ^ 2 * σRegSq / (1 + σRegSq)) := by
    dsimp [δ]
    have h1 : 1 + σRegSq ≠ 0 := by linarith
    field_simp [hC_pos.ne', h1]
  have hpos_err : 0 < Δt ^ 2 * σRegSq / (1 + σRegSq) :=
    div_pos (mul_pos (pow_pos hΔt 2) hReg) (by linarith)
  change ‖solverDiscrepancy F G 0 - nngpVecPredict (fun _ ↦ θ) x y σ 0‖ ≤ _ at hbound
  rw [herr] at hbound
  linarith

/-! ### 3. Counterexamples to Homogeneous `nnGParareal` Error Bound Under Positive Nugget -/

private noncomputable def prevIterFin1Selector :
    ∀ k : ℕ, Fin 2 → (DatasetIdx 2 (k + 1) → StateSpace 1) →
      StateSpace 1 → Fin 1 ↪ DatasetIdx 2 (k + 1) :=
  fun k i _ _ ↦ ⟨fun _ ↦ (Fin.last k, i), fun a b _ ↦ Subsingleton.elim a b⟩

private theorem oneDimPosRegFamily_props {Δt : ℝ} (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ 1 / 10) :
    let θ : GPHyperparams := ⟨2, 1, 1⟩
    let hk := posSemidef_gpKernelOn (d := 1) (θ := θ) zero_le_one (by norm_num) Set.univ
    let _ : RKHS ℝ hk.KolmogorovSpace (Set.univ : Set (StateSpace 1)) ℝ := hk.rkhs
    let e₀ : StateSpace 1 := EuclideanSpace.single 0 1
    let h : StateSpace 1 → StateSpace 1 := fun _ ↦ e₀
    let F : StateSpace 1 → StateSpace 1 := fun u ↦ u + Δt • e₀
    let cLead : StateSpace 1 → StateSpace 1 := fun u ↦ gpKernel θ u 0 • e₀
    let G : StateSpace 1 → StateSpace 1 := fun u ↦ F u - Δt ^ (1 + 1) • cLead u
    let uIter := nngpTraj F G 2 (fun _ _ _ ↦ θ) prevIterFin1Selector 0
    ∃ fRKHS : Fin 1 → hk.KolmogorovSpace,
      vecRKHSNorm fRKHS = Δt ^ 2 ∧
      h 0 ≠ 0 ∧
      F ≠ G ∧
      IsExactAutonomousPropagator h Δt F ∧
      ContDiff ℝ (⊤ : ℕ∞) cLead ∧
      (∀ u : StateSpace 1, solverDiscrepancy F G u = Δt ^ (1 + 1) • cLead u) ∧
      (∀ u u' : StateSpace 1,
        ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ 1 * Δt ^ (1 + 1) * ‖u - u'‖) ∧
      (∀ i < 2, ‖solverDiscrepancy F G (exactTraj F 0 i)‖ ≤ 1 * Δt ^ (1 + 1)) ∧
      (∀ u u' : StateSpace 1, ‖G u - G u'‖ ≤ (1 + 1 * Δt) * ‖u - u'‖) ∧
      (∀ (u : (Set.univ : Set (StateSpace 1))) (s : Fin 1),
        solverDiscrepancy F G u.1 s = fRKHS s u) ∧
      (∀ (k : ℕ) (i : Fin 2), uIter k i.1 ∈ Set.range
        (datasetInput uIter (N := 2) (k := k + 1) ∘
          prevIterFin1Selector k i (datasetInput uIter (N := 2) (k := k + 1))
            (uIter (k + 1) i.1))) ∧
      (∀ i : Fin 2,
        ProbabilityTheory.IsNearestNeighborEmbedding
          (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1)
          (prevIterFin1Selector 0 i (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1))) ∧
      sliceError (exactTraj F 0) uIter 1 1 = Δt ^ 2 / 2 ∧
      (1 / 2 : ℝ) * Δt ^ 2 ≤ sliceError (exactTraj F 0) uIter 1 2 := by
  intro θ hk _ e₀ h F cLead G uIter
  let H := hk.KolmogorovSpace
  have hK : ∀ a b : (Set.univ : Set (StateSpace 1)),
      RKHS.kernel H a b 1 = gpKernel θ a.1 b.1 :=
    fun a b ↦ (hk.rkhs_kernel_one a b).trans (gpKernelOn_apply θ Set.univ a b)
  have hK_rbf : ∀ a b : (Set.univ : Set (StateSpace 1)),
      RKHS.kernel H a b 1 = RadialBasis.sqExpKernel 1 2 a.1 b.1 := fun a b ↦ by
    rw [hK a b, gpKernel_def]
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℝ)).1 0
  have hh0_ne : h 0 ≠ 0 := by
    intro hc
    have hc0 := congrArg (fun v : StateSpace 1 ↦ v 0) hc
    simp [h, e₀, EuclideanSpace.single] at hc0
  let z₀ : (Set.univ : Set (StateSpace 1)) := ⟨0, Set.mem_univ 0⟩
  let fRKHS : Fin 1 → H := fun _ ↦ (Δt ^ 2) • RKHS.kerFun H z₀ 1
  have hdisc : ∀ u : StateSpace 1, solverDiscrepancy F G u = Δt ^ (1 + 1) • cLead u := fun u ↦ by
    simp [solverDiscrepancy_apply, G]
  have hFG_ne : F ≠ G := by
    intro hFG
    have h0 : solverDiscrepancy F G 0 0 = 0 := by simp [solverDiscrepancy_apply, hFG]
    rw [hdisc 0] at h0
    have hpos : 0 < Δt ^ (1 + 1) := pow_pos hΔt_pos 2
    simp [cLead, θ, e₀, EuclideanSpace.single, hpos.ne'] at h0
  obtain ⟨hker0_norm, hf_norm, hmap⟩ :=
    kerFun_fin1_props (H := H) rfl hK z₀ (pow_nonneg hΔt_pos.le 2)
  have hF_prop : IsExactAutonomousPropagator h Δt F :=
    isExactAutonomousPropagator_const e₀ hΔt_pos
  have hker_lip : ∀ u u' : StateSpace 1, |gpKernel θ u 0 - gpKernel θ u' 0| ≤ ‖u - u'‖ := by
    intro u u'
    let zu : (Set.univ : Set (StateSpace 1)) := ⟨u, Set.mem_univ u⟩
    let zu' : (Set.univ : Set (StateSpace 1)) := ⟨u', Set.mem_univ u'⟩
    have hinner : gpKernel θ u 0 - gpKernel θ u' 0 =
        ⟪RKHS.kerFun H z₀ 1, RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1⟫_ℝ := by
      rw [inner_sub_right, ← RKHS.kernel_one_eq_inner, ← RKHS.kernel_one_eq_inner,
        hK z₀ zu, hK z₀ zu', gpKernel_symm θ 0 u, gpKernel_symm θ 0 u']
    rw [hinner]
    calc
      |⟪RKHS.kerFun H z₀ 1, RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1⟫_ℝ|
        ≤ ‖RKHS.kerFun H z₀ 1‖ * ‖RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1‖ := by rw [hker0_norm, one_mul]
      _ ≤ Real.sqrt (2 * (1 : ℝ) / 2) * ‖u - u'‖ :=
          RKHS.norm_kerFun_sub_le_of_sqExpKernel (ι := Subtype.val) zero_le_one (by norm_num)
            hK_rbf zu zu'
      _ = ‖u - u'‖ := by norm_num
  have hcLead_lip : ∀ u u' : StateSpace 1, ‖cLead u - cLead u'‖ ≤ 1 * ‖u - u'‖ := by
    intro u u'
    dsimp [cLead]
    rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, one_mul]
    exact hker_lip u u'
  have hcLead_smooth : ContDiff ℝ (⊤ : ℕ∞) cLead := by
    let π0 : StateSpace 1 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 ↦ ℝ) 0
    have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun u : StateSpace 1 ↦ u 0) := π0.contDiff
    have hscalar : ContDiff ℝ (⊤ : ℕ∞) (fun u : StateSpace 1 ↦ gpKernel θ u 0) := by
      have heq : (fun u : StateSpace 1 ↦ gpKernel θ u 0) =
          fun u : StateSpace 1 ↦ Real.exp (-(u 0 ^ 2 / 2)) := by
        funext u
        rw [gpKernel_def, RadialBasis.sqExpKernel_def, sub_zero, PiLp.norm_sq_eq_of_L2,
          Fin.sum_univ_one]
        simp [θ, Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ((hp0.pow 2).div_const 2).neg.exp
    exact hscalar.smul_const e₀
  have hFG_lip : ∀ u u' : StateSpace 1,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ 1 * Δt ^ (1 + 1) * ‖u - u'‖ :=
    lipschitz_solverDiscrepancy_of_leading_term hΔt_pos.le hdisc hcLead_lip
  have hFG_trunc : ∀ i < 2,
      ‖solverDiscrepancy F G (exactTraj F 0 i)‖ ≤ 1 * Δt ^ (1 + 1) := by
    intro i _
    rw [hdisc, norm_smul, Real.norm_of_nonneg (pow_nonneg hΔt_pos.le 2)]
    dsimp [cLead]
    rw [norm_smul, he₀_norm, mul_one, gpKernel_def,
      Real.norm_of_nonneg (RadialBasis.sqExpKernel_nonneg zero_le_one 2 _ _)]
    have hle : RadialBasis.sqExpKernel 1 2 (exactTraj F 0 i) 0 ≤ 1 :=
      RadialBasis.sqExpKernel_le_self zero_le_one (by norm_num) _ _
    calc
      Δt ^ (1 + 1) * RadialBasis.sqExpKernel 1 2 (exactTraj F 0 i) 0
        ≤ Δt ^ (1 + 1) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 * Δt ^ (1 + 1) := by ring
  have hG_lip : ∀ u u' : StateSpace 1, ‖G u - G u'‖ ≤ (1 + 1 * Δt) * ‖u - u'‖ := by
    intro u u'
    have hsplit : G u - G u' =
        (u - u') - (solverDiscrepancy F G u - solverDiscrepancy F G u') := by
      rw [solverDiscrepancy_apply, solverDiscrepancy_apply]
      dsimp [G, F]
      abel
    rw [hsplit]
    have htri := norm_sub_le (u - u') (solverDiscrepancy F G u - solverDiscrepancy F G u')
    have hd := hFG_lip u u'
    have h1 : Δt ≤ 1 := by linarith
    have hsq_le : Δt ^ (1 + 1) ≤ Δt := by
      change Δt ^ 2 ≤ Δt
      nlinarith
    have hmul_le : 1 * Δt ^ (1 + 1) * ‖u - u'‖ ≤ 1 * Δt * ‖u - u'‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hf_eval : ∀ (u : (Set.univ : Set (StateSpace 1))) (s : Fin 1),
      solverDiscrepancy F G u.1 s = fRKHS s u := by
    intro u s
    fin_cases s
    dsimp [fRKHS]
    rw [hmap u, hdisc]
    simp [cLead, z₀, e₀, EuclideanSpace.single]
  have hexact : ∀ i : ℕ, exactTraj F 0 i = ((i : ℝ) * Δt) • e₀ := by
    intro i
    induction i with
    | zero => simp [exactTraj_zero]
    | succ i ih =>
      rw [exactTraj_succ, ih]
      dsimp [F]
      rw [← add_smul]
      congr 1
      push_cast
      ring
  have hu00 : uIter 0 0 = 0 := nngpTraj_zero_slice F G 2 (fun _ _ _ ↦ θ) prevIterFin1Selector 0 0
  have hu01 : uIter 0 1 = (Δt - Δt ^ 2) • e₀ := by
    have hstep : uIter 0 1 = G 0 := by
      dsimp [uIter]
      rw [nngpTraj_zero_iter, coarseInitTraj_succ, coarseInitTraj_zero]
    rw [hstep]
    ext s
    fin_cases s
    simp [G, F, cLead, θ, e₀, EuclideanSpace.single]
  have hu10 : uIter 1 0 = 0 := nngpTraj_zero_slice F G 2 (fun _ _ _ ↦ θ) prevIterFin1Selector 0 1
  have hu11 : uIter 1 1 = (Δt - Δt ^ 2 / 2) • e₀ := by
    have hstep : uIter 1 1 = G (uIter 1 0) +
        nngpVecPredict (fun _ ↦ θ)
          (datasetInput uIter (N := 2) (k := 1))
          (datasetOutput F G uIter (N := 2) (k := 1))
          (prevIterFin1Selector 0 ⟨0, by decide⟩
            (datasetInput uIter (N := 2) (k := 1)) (uIter 1 0))
          (uIter 1 0) :=
      nngpTraj_succ_succ F G (fun _ _ _ ↦ θ) prevIterFin1Selector 0 0 (i := 0) (by decide)
    rw [hstep, hu10]
    ext s
    fin_cases s
    dsimp
    rw [nngpVecPredict_apply]
    have hmean := gpPosteriorMean_fin1 (θ := θ) (by dsimp [θ]; norm_num)
      (datasetInput uIter (N := 2) (k := 1) ∘
        prevIterFin1Selector 0 0 (datasetInput uIter (N := 2) (k := 1)) 0)
      (fun l ↦ datasetOutput F G uIter (N := 2) (k := 1)
        (prevIterFin1Selector 0 0 (datasetInput uIter (N := 2) (k := 1)) 0 l) 0) 0
    rw [hmean]
    have hx0 : (datasetInput uIter (N := 2) (k := 1) ∘
        prevIterFin1Selector 0 0
          (datasetInput uIter (N := 2) (k := 1)) 0) 0 = 0 := by
      simp [prevIterFin1Selector, datasetInput_mk, hu00]
    have hy0 : datasetOutput F G uIter (N := 2) (k := 1)
        (prevIterFin1Selector 0 0 (datasetInput uIter (N := 2) (k := 1)) 0 0) 0 =
        Δt ^ 2 := by
      simp [prevIterFin1Selector, datasetOutput_mk, hu00, F, G, cLead, θ, e₀,
        EuclideanSpace.single]
    rw [hx0, hy0]
    simp [G, F, cLead, θ, e₀, EuclideanSpace.single]
    ring
  have hE11 : sliceError (exactTraj F 0) uIter 1 1 = Δt ^ 2 / 2 := by
    rw [sliceError_apply, hexact 1, hu11, Nat.cast_one, one_mul, ← sub_smul, norm_smul, he₀_norm,
      mul_one, Real.norm_eq_abs]
    have hdiff : Δt - (Δt - Δt ^ 2 / 2) = Δt ^ 2 / 2 := by ring
    rw [hdiff, abs_of_nonneg (by positivity)]
  have hnn : ∀ i : Fin 2,
      ProbabilityTheory.IsNearestNeighborEmbedding
        (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1)
        (prevIterFin1Selector 0 i (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1)) := by
    intro i
    rw [ProbabilityTheory.isNearestNeighborEmbedding_iff]
    refine ⟨Subsingleton.monotone _, fun l p _ ↦ ?_⟩
    fin_cases l
    rcases p with ⟨j, r⟩
    fin_cases j
    fin_cases i <;> fin_cases r
    · simp [prevIterFin1Selector, datasetInput_mk, hu00, hu10]
    · simp [prevIterFin1Selector, datasetInput_mk, hu00, hu10]
    · dsimp [prevIterFin1Selector]
      rw [datasetInput_mk, datasetInput_mk]
      change dist (uIter 0 1) (uIter 1 1) ≤ dist (uIter 0 0) (uIter 1 1)
      rw [hu00, hu01, hu11, dist_eq_norm, dist_eq_norm, norm_fin1_eq_abs, norm_fin1_eq_abs]
      have hpos1 : 0 ≤ Δt - Δt ^ 2 / 2 := by nlinarith
      have hscalar : |(Δt - Δt ^ 2) - (Δt - Δt ^ 2 / 2)| ≤ |-(Δt - Δt ^ 2 / 2)| := by
        have heq1 : (Δt - Δt ^ 2) - (Δt - Δt ^ 2 / 2) = -(Δt ^ 2 / 2) := by ring
        rw [heq1, abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hpos1]
        nlinarith
      simpa [e₀, EuclideanSpace.single] using hscalar
    · simp [prevIterFin1Selector]
  have hE12 : (1 / 2 : ℝ) * Δt ^ 2 ≤ sliceError (exactTraj F 0) uIter 1 2 := by
    have hstep : uIter 1 2 = G (uIter 1 1) +
        nngpVecPredict (fun _ ↦ θ)
          (datasetInput uIter (N := 2) (k := 1))
          (datasetOutput F G uIter (N := 2) (k := 1))
          (prevIterFin1Selector 0 ⟨1, by decide⟩
            (datasetInput uIter (N := 2) (k := 1)) (uIter 1 1))
          (uIter 1 1) :=
      nngpTraj_succ_succ F G (fun _ _ _ ↦ θ) prevIterFin1Selector 0 0 (i := 1) (by decide)
    rw [sliceError_apply, norm_fin1_eq_abs, hexact 2, hstep, PiLp.sub_apply, PiLp.add_apply,
      nngpVecPredict_apply]
    have hexact2_0' : ((((2 : ℕ) : ℝ) * Δt) • e₀) 0 = 2 * Δt := by
      simp [e₀, EuclideanSpace.single]
    rw [hexact2_0']
    have hmean := gpPosteriorMean_fin1 (θ := θ) (by dsimp [θ]; norm_num)
      (datasetInput uIter (N := 2) (k := 1) ∘
        prevIterFin1Selector 0 ⟨1, by decide⟩ (datasetInput uIter (N := 2) (k := 1)) (uIter 1 1))
      (fun l ↦ datasetOutput F G uIter (N := 2) (k := 1)
        (prevIterFin1Selector 0 ⟨1, by decide⟩
          (datasetInput uIter (N := 2) (k := 1)) (uIter 1 1) l) 0)
      (uIter 1 1)
    rw [hmean]
    set kCross : ℝ := gpKernel θ (uIter 0 1) (uIter 1 1)
    set kOut : ℝ := gpKernel θ (uIter 0 1) 0
    have hkCross_nonneg : 0 ≤ kCross := by
      dsimp [kCross]
      rw [gpKernel_def]
      exact RadialBasis.sqExpKernel_nonneg zero_le_one 2 _ _
    have hkCross_le : kCross ≤ 1 := by
      dsimp [kCross]
      rw [gpKernel_def]
      exact RadialBasis.sqExpKernel_le_self zero_le_one (by norm_num) _ _
    have hkOut_nonneg : 0 ≤ kOut := by
      dsimp [kOut]
      rw [gpKernel_def]
      exact RadialBasis.sqExpKernel_nonneg zero_le_one 2 _ _
    have hkOut_le : kOut ≤ 1 := by
      dsimp [kOut]
      rw [gpKernel_def]
      exact RadialBasis.sqExpKernel_le_self zero_le_one (by norm_num) _ _
    have hx1 : (datasetInput uIter (N := 2) (k := 1) ∘
        prevIterFin1Selector 0 ⟨1, by decide⟩
          (datasetInput uIter (N := 2) (k := 1)) (uIter 1 1)) 0 = uIter 0 1 := by
      simp [prevIterFin1Selector, datasetInput_mk]
    have hy1 : datasetOutput F G uIter (N := 2) (k := 1)
        (prevIterFin1Selector 0 ⟨1, by decide⟩
          (datasetInput uIter (N := 2) (k := 1)) (uIter 1 1) 0) 0 = Δt ^ 2 * kOut := by
      have hp : prevIterFin1Selector 0 ⟨1, by decide⟩
          (datasetInput uIter (N := 2) (k := 1)) (uIter 1 1) 0 = (0, ⟨1, by decide⟩) := rfl
      rw [hp, datasetOutput_mk]
      dsimp [F, G, cLead, kOut]
      simp [e₀, EuclideanSpace.single]
    rw [hx1, hy1]
    have hfhat_le : kCross * (Δt ^ 2 * kOut) / (θ.σOutSq + θ.σRegSq) ≤ Δt ^ 2 / 2 := by
      dsimp [θ]
      have hprod : kCross * kOut ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hΔt_pos.le 2]
    have hGu11 : G (uIter 1 1) 0 ≤ 2 * Δt - Δt ^ 2 := by
      have hu11_nonneg : 0 ≤ Δt - Δt ^ 2 / 2 := by nlinarith
      have hu11_le : Δt - Δt ^ 2 / 2 ≤ 1 / 10 := by nlinarith
      have hnorm11 : ‖uIter 1 1 - 0‖ ^ 2 ≤ 1 := by
        rw [sub_zero, hu11, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg hu11_nonneg]
        nlinarith
      have hexp_ge : (1 / 2 : ℝ) ≤ gpKernel θ (uIter 1 1) 0 := by
        rw [gpKernel_def, RadialBasis.sqExpKernel_def]
        dsimp [θ]
        have hlin := Real.add_one_le_exp (-(‖uIter 1 1 - 0‖ ^ 2 / 2))
        linarith
      have hG_eval : G (uIter 1 1) 0 =
          2 * Δt - Δt ^ 2 / 2 - Δt ^ 2 * gpKernel θ (uIter 1 1) 0 := by
        dsimp [G, F, cLead]
        rw [hu11]
        simp [e₀, EuclideanSpace.single]
        ring
      rw [hG_eval]
      nlinarith [pow_nonneg hΔt_pos.le 2]
    exact (by linarith :
      (1 / 2 : ℝ) * Δt ^ 2 ≤
        2 * Δt - (G (uIter 1 1) 0 + kCross * (Δt ^ 2 * kOut) / (θ.σOutSq + θ.σRegSq))).trans
      (le_abs_self _)
  have hAss4 : ∀ (k : ℕ) (i : Fin 2),
      uIter k i.1 ∈
        Set.range
          (datasetInput uIter (N := 2) (k := k + 1) ∘
            prevIterFin1Selector k i (datasetInput uIter (N := 2) (k := k + 1))
              (uIter (k + 1) i.1)) := fun k i ↦ by
    refine ⟨0, ?_⟩
    change datasetInput uIter (N := 2) (k := k + 1) (Fin.last k, i) = uIter k i.1
    simp [datasetInput_mk]
  exact ⟨fRKHS, hf_norm, hh0_ne, hFG_ne, hF_prop, hcLead_smooth, hdisc, hFG_lip, hFG_trunc,
    hG_lip, hf_eval, hAss4, hnn, hE11, hE12⟩

/-- When $\sigma_{\mathrm{reg}}^2 = 1 > 0$, the smooth non-stationary autonomous 1D IVP
$u'(t) = e_0 \ne 0$ on `StateSpace 1` with $N = 2$, $m = 1$, $p = 1$, $\Delta t = 1/10$,
$C_1 = C_2 = C_3 = 1$, and $\boldsymbol{\theta} = (2, 1, 1)$ satisfies every standing assumption of
the error analysis (including Euclidean nearest-neighbor selection at $k = 0$ and RKHS membership
of $\mathscr{F} - \mathscr{G}$), yet violates both finite-step exactness at $(k, i) = (1, 1)$ and
the homogeneous binomial bound at $(k, i) = (1, 2)$ ($k + 1 \le i \le N$) with the Gaussian RKHS
constant $C = \sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} = 1$. -/
theorem errata_thm4_3_false_of_pos_reg :
    let θ : GPHyperparams := ⟨2, 1, 1⟩
    let hk := posSemidef_gpKernelOn (d := 1) (θ := θ) zero_le_one (by norm_num) Set.univ
    let _ : RKHS ℝ hk.KolmogorovSpace (Set.univ : Set (StateSpace 1)) ℝ := hk.rkhs
    ∃ (h F G cLead : StateSpace 1 → StateSpace 1)
      (fRKHS : Fin 1 → hk.KolmogorovSpace)
      (sel : ∀ k : ℕ, Fin 2 → (DatasetIdx 2 (k + 1) → StateSpace 1) →
        StateSpace 1 → Fin 1 ↪ DatasetIdx 2 (k + 1)),
      let uIter := nngpTraj F G 2 (fun _ _ _ ↦ θ) sel 0
      let C := Real.sqrt (2 * θ.σOutSq / θ.σInSq)
      let α := 1 * (1 / 10 : ℝ) ^ (1 + 1)
      let β := 1 + 1 * (1 / 10 : ℝ)
      let γ := 1 * (1 / 10 : ℝ) ^ (1 + 1)
      let η := 2 * C * vecRKHSNorm fRKHS
      h 0 ≠ 0 ∧
      F ≠ G ∧
      IsExactAutonomousPropagator h (1 / 10 : ℝ) F ∧
      ContDiff ℝ (⊤ : ℕ∞) cLead ∧
      (∀ u : StateSpace 1, solverDiscrepancy F G u = (1 / 10 : ℝ) ^ (1 + 1) • cLead u) ∧
      (∀ u u' : StateSpace 1,
        ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤
          1 * (1 / 10 : ℝ) ^ (1 + 1) * ‖u - u'‖) ∧
      (∀ i < 2, ‖solverDiscrepancy F G (exactTraj F 0 i)‖ ≤ 1 * (1 / 10 : ℝ) ^ (1 + 1)) ∧
      (∀ u u' : StateSpace 1, ‖G u - G u'‖ ≤ (1 + 1 * (1 / 10 : ℝ)) * ‖u - u'‖) ∧
      (∀ (u : (Set.univ : Set (StateSpace 1))) (s : Fin 1),
        solverDiscrepancy F G u.1 s = fRKHS s u) ∧
      (∀ (k : ℕ) (i : Fin 2),
        uIter k i.1 ∈
          Set.range
            (datasetInput uIter (N := 2) (k := k + 1) ∘
              sel k i (datasetInput uIter (N := 2) (k := k + 1)) (uIter (k + 1) i.1))) ∧
      (∀ i : Fin 2,
        ProbabilityTheory.IsNearestNeighborEmbedding
          (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1)
          (sel 0 i (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1))) ∧
      0 < sliceError (exactTraj F 0) uIter 1 1 ∧
      γ * η ^ 1 * ∑ l ∈ Finset.Icc 0 (2 - 1 - 1), ((l + 1).choose l : ℝ) * (α + β + η) ^ l <
        sliceError (exactTraj F 0) uIter 1 2 := by
  intro θ hk _
  obtain ⟨fRKHS, hf_norm, hh0_ne, hFG_ne, hF, hcLead_smooth, hdisc, hFG_lip, hFG_trunc, hG_lip,
    hf_eval, hAss4, hnn, hE11, hE12⟩ :=
      oneDimPosRegFamily_props (Δt := (1 / 10 : ℝ)) (by norm_num) le_rfl
  let e₀ : StateSpace 1 := EuclideanSpace.single 0 1
  let h : StateSpace 1 → StateSpace 1 := fun _ ↦ e₀
  let F : StateSpace 1 → StateSpace 1 := fun u ↦ u + (1 / 10 : ℝ) • e₀
  let cLead : StateSpace 1 → StateSpace 1 := fun u ↦ gpKernel θ u 0 • e₀
  let G : StateSpace 1 → StateSpace 1 := fun u ↦ F u - (1 / 10 : ℝ) ^ (1 + 1) • cLead u
  refine ⟨h, F, G, cLead, fRKHS, prevIterFin1Selector, hh0_ne, hFG_ne, hF, hcLead_smooth, hdisc,
    hFG_lip, hFG_trunc, hG_lip, hf_eval, hAss4, hnn, ?_, ?_⟩
  · rw [hE11]
    norm_num
  · have hC1 : Real.sqrt (2 * θ.σOutSq / θ.σInSq) = 1 := by
      dsimp [θ]
      norm_num
    have hrhs :
        (1 * (1 / 10 : ℝ) ^ (1 + 1)) *
            (2 * Real.sqrt (2 * θ.σOutSq / θ.σInSq) * vecRKHSNorm fRKHS) ^ 1 *
            ∑ l ∈ Finset.Icc 0 (2 - 1 - 1),
              ((l + 1).choose l : ℝ) *
                (1 * (1 / 10 : ℝ) ^ (1 + 1) + (1 + 1 * (1 / 10 : ℝ)) +
                  2 * Real.sqrt (2 * θ.σOutSq / θ.σInSq) * vecRKHSNorm fRKHS) ^ l =
          1 / 5000 := by
      rw [hC1, hf_norm]
      simp
      norm_num
    rw [hrhs]
    exact (by norm_num : (1 / 5000 : ℝ) < (1 / 2 : ℝ) * (1 / 10) ^ 2).trans_le hE12

/-- Order-of-accuracy separation for arbitrary $C > 0$: when $\sigma_{\mathrm{reg}}^2 = 1 > 0$,
for every candidate constant $C > 0$ independent of $\Delta t$, there exists
$\Delta t \in (0, 1/10]$ such that the $O(\Delta t^4)$ homogeneous binomial bound at
$(k, i) = (1, 2)$ is strictly smaller than the actual $O(\Delta t^2)$ `nnGParareal` error under
all standing assumptions (including non-stationary vector field $h \ne 0$ and Euclidean
nearest-neighbor selection at $k = 0$). -/
theorem errata_thm4_3_false_for_any_const_of_pos_reg (C : ℝ) (hC : 0 < C) :
    let θ : GPHyperparams := ⟨2, 1, 1⟩
    let hk := posSemidef_gpKernelOn (d := 1) (θ := θ) zero_le_one (by norm_num) Set.univ
    let _ : RKHS ℝ hk.KolmogorovSpace (Set.univ : Set (StateSpace 1)) ℝ := hk.rkhs
    ∃ Δt ∈ Set.Ioc (0 : ℝ) (1 / 10),
      ∃ (h F G cLead : StateSpace 1 → StateSpace 1)
        (fRKHS : Fin 1 → hk.KolmogorovSpace)
        (sel : ∀ k : ℕ, Fin 2 → (DatasetIdx 2 (k + 1) → StateSpace 1) →
          StateSpace 1 → Fin 1 ↪ DatasetIdx 2 (k + 1)),
        let uIter := nngpTraj F G 2 (fun _ _ _ ↦ θ) sel 0
        let α := 1 * Δt ^ (1 + 1)
        let β := 1 + 1 * Δt
        let γ := 1 * Δt ^ (1 + 1)
        let η := 2 * C * vecRKHSNorm fRKHS
        h 0 ≠ 0 ∧
        F ≠ G ∧
        IsExactAutonomousPropagator h Δt F ∧
        ContDiff ℝ (⊤ : ℕ∞) cLead ∧
        (∀ u : StateSpace 1, solverDiscrepancy F G u = Δt ^ (1 + 1) • cLead u) ∧
        (∀ u u' : StateSpace 1,
          ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ 1 * Δt ^ (1 + 1) * ‖u - u'‖) ∧
        (∀ i < 2, ‖solverDiscrepancy F G (exactTraj F 0 i)‖ ≤ 1 * Δt ^ (1 + 1)) ∧
        (∀ u u' : StateSpace 1, ‖G u - G u'‖ ≤ (1 + 1 * Δt) * ‖u - u'‖) ∧
        (∀ (u : (Set.univ : Set (StateSpace 1))) (s : Fin 1),
          solverDiscrepancy F G u.1 s = fRKHS s u) ∧
        (∀ (k : ℕ) (i : Fin 2),
          uIter k i.1 ∈
            Set.range
              (datasetInput uIter (N := 2) (k := k + 1) ∘
                sel k i (datasetInput uIter (N := 2) (k := k + 1)) (uIter (k + 1) i.1))) ∧
        (∀ i : Fin 2,
          ProbabilityTheory.IsNearestNeighborEmbedding
            (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1)
            (sel 0 i (datasetInput uIter (N := 2) (k := 1)) (uIter 1 i.1))) ∧
        γ * η ^ 1 * ∑ l ∈ Finset.Icc 0 (2 - 1 - 1), ((l + 1).choose l : ℝ) * (α + β + η) ^ l <
          sliceError (exactTraj F 0) uIter 1 2 := by
  intro θ hk _
  let Δt : ℝ := min (1 / 10) (1 / (4 * C + 1))
  have hΔt_pos : 0 < Δt := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  have hΔt_le : Δt ≤ 1 / 10 := min_le_left _ _
  have hΔt_le_C : Δt ≤ 1 / (4 * C + 1) := min_le_right _ _
  obtain ⟨fRKHS, hf_norm, hh0_ne, hFG_ne, hF, hcLead_smooth, hdisc, hFG_lip, hFG_trunc, hG_lip,
    hf_eval, hAss4, hnn, _, hE12⟩ := oneDimPosRegFamily_props hΔt_pos hΔt_le
  let e₀ : StateSpace 1 := EuclideanSpace.single 0 1
  let h : StateSpace 1 → StateSpace 1 := fun _ ↦ e₀
  let F : StateSpace 1 → StateSpace 1 := fun u ↦ u + Δt • e₀
  let cLead : StateSpace 1 → StateSpace 1 := fun u ↦ gpKernel θ u 0 • e₀
  let G : StateSpace 1 → StateSpace 1 := fun u ↦ F u - Δt ^ (1 + 1) • cLead u
  refine ⟨Δt, ⟨hΔt_pos, hΔt_le⟩, h, F, G, cLead, fRKHS, prevIterFin1Selector, hh0_ne, hFG_ne, hF,
    hcLead_smooth, hdisc, hFG_lip, hFG_trunc, hG_lip, hf_eval, hAss4, hnn, ?_⟩
  have hsum :
      (1 * Δt ^ (1 + 1)) * (2 * C * vecRKHSNorm fRKHS) ^ 1 *
          ∑ l ∈ Finset.Icc 0 (2 - 1 - 1),
            ((l + 1).choose l : ℝ) *
              (1 * Δt ^ (1 + 1) + (1 + 1 * Δt) + 2 * C * vecRKHSNorm fRKHS) ^ l =
        2 * C * Δt ^ 4 := by
    rw [hf_norm]
    simp
    ring
  rw [hsum]
  have h4C_pos : 0 < 4 * C + 1 := by positivity
  have hmul_le : Δt * (4 * C + 1) ≤ 1 := (le_div_iff₀ h4C_pos).mp hΔt_le_C
  have hCΔt_lt : 2 * C * Δt ^ 2 < 1 / 2 := by
    have hΔt_lt_one : Δt ≤ 1 := by linarith
    have hsq_le : Δt ^ 2 ≤ Δt := by nlinarith
    have h1 : 4 * C * Δt ^ 2 ≤ 4 * C * Δt := mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith
  have hlt : 2 * C * Δt ^ 4 < (1 / 2 : ℝ) * Δt ^ 2 := by
    have hpos2 : 0 < Δt ^ 2 := pow_pos hΔt_pos 2
    have heq : 2 * C * Δt ^ 4 = (2 * C * Δt ^ 2) * Δt ^ 2 := by ring
    rw [heq]
    exact mul_lt_mul_of_pos_right hCΔt_lt hpos2
  exact hlt.trans_le hE12

/-! ### 4. Unregularized vs. Regularized Covariance Determinant in GParareal Log-Likelihood -/

private theorem det_gpCovMatrix_datasetInput_eq_zero_of_eq {E : Type*} [SeminormedAddCommGroup E]
    (θ : GPHyperparams) {uIter : ℕ → ℕ → E} (h0 : uIter 0 0 = uIter 1 0)
    {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) :
    (gpCovMatrix θ (datasetInput uIter (N := N) (k := k))).det = 0 := by
  let p₀ : DatasetIdx N k := (⟨0, by omega⟩, ⟨0, hN⟩)
  let p₁ : DatasetIdx N k := (⟨1, hk⟩, ⟨0, hN⟩)
  have hp_ne : p₀ ≠ p₁ := fun h ↦ by
    have h1 := congrArg (fun p : DatasetIdx N k ↦ p.1.1) h
    norm_num [p₀, p₁] at h1
  refine Matrix.det_zero_of_row_eq hp_ne ?_
  ext q
  simp [gpCovMatrix_apply, p₀, p₁, datasetInput_mk, h0]

/-- For every GParareal trajectory `gpararealTraj F G N θIter u₀` with $N \ge 1$ and $k \ge 2$,
the unregularized covariance matrix `gpCovMatrix θ x` has determinant $0$ (making
$\log \det(\mathcal{K}(U, U))$ degenerate at $0$), whereas the regularized covariance matrix
`gpRegMatrix θ x` in `gpLogLikObjective` has strictly positive determinant whenever
$\sigma_{\mathrm{o}}^2 \ge 0$, $\sigma_{\mathrm{i}}^2 > 0$, and $\sigma_{\mathrm{reg}}^2 > 0$. -/
theorem errata_eq3_8_det_gpCovMatrix_zero {d N k : ℕ} (F G : StateSpace d → StateSpace d)
    (θIter : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) {θ : GPHyperparams}
    (hN : 1 ≤ N) (hk : 2 ≤ k) (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) :
    let x := datasetInput (gpararealTraj F G N θIter u₀) (N := N) (k := k)
    (gpCovMatrix θ x).det = 0 ∧ 0 < (gpRegMatrix θ x).det := by
  intro x
  refine ⟨det_gpCovMatrix_datasetInput_eq_zero_of_eq θ ?_ hN hk, ?_⟩
  · rw [gpararealTraj_zero_slice, gpararealTraj_zero_slice]
  · exact (posDef_gpRegMatrix_of_pos_reg hOut hIn hReg x).det_pos

end Papers.arxiv_2405_12182
