module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Etelvina
   Javierre, Fred J. Vermolen, "Convergence of the Immersed Interface Method in Linear
   Elasticity", arXiv:2410.10436, https://arxiv.org/abs/2410.10436, DOI:
   https://doi.org/10.1007/s44007-026-00211-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10436.FreeSpacePotentials
public import Papers.arxiv_2410_10436.ForceQuadrature

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Off-Interface Potential Convergence Away from the Interface

Uniform pointwise and $C^1$ convergence of `uStarH` to `uStar` on compact sets separated from
$\Gamma$, off-interface $L^\infty(\Omega_\delta)$ and $L^2(\Omega_\delta)$ bounds
(Proposition 1, `\label{corr1}`), off-interface $L^2(S)$ and $L^2(\tilde{\Gamma})$ bounds
(Proposition 2, `\label{corr2}`), and second-order ($r = 2$) specializations to 2D polygonal
midpoint and 3D triangulated centroid quadrature (`sn-article.tex`).

## Main declarations

* Separated-compact uniform pointwise & $C^1$ convergence:
  `exists_const_norm_uStarH_sub_uStar_le_kelvinGreenTensor`,
  `exists_const_norm_uStarH_sub_uStar_le_paperGreenTensor`,
  `exists_const_norm_fderiv_uStarH_sub_uStar_le_kelvinGreenTensor`,
  `exists_const_norm_fderiv_uStarH_sub_uStar_le_paperGreenTensor`.
* Proposition 1 (`\label{corr1}`) & Proposition 2 (`\label{corr2}`):
  `proposition1_uStar_pointwise_and_L2_kelvinGreenTensor`,
  `proposition1_uStar_pointwise_and_L2_paperGreenTensor`,
  `proposition2_uStar_L2_surface_and_curve_kelvinGreenTensor`,
  `proposition2_uStar_L2_surface_and_curve_paperGreenTensor`.
* Second-order ($r = 2$) 2D polygonal midpoint and 3D triangulated centroid corollaries:
  `proposition1_uStar_polygonMidpoint_kelvinGreenTensor`,
  `proposition1_uStar_polygonMidpoint_paperGreenTensor`,
  `proposition1_uStar_triangleCentroid_kelvinGreenTensor`,
  `proposition1_uStar_triangleCentroid_paperGreenTensor`,
  `proposition2_uStar_polygonMidpoint_kelvinGreenTensor`,
  `proposition2_uStar_polygonMidpoint_paperGreenTensor`,
  `proposition2_uStar_triangleCentroid_kelvinGreenTensor`,
  `proposition2_uStar_triangleCentroid_paperGreenTensor`.

## Formalization notes

None (see `Papers/arxiv_2410_10436/Defs.lean` and `README.md#formalization-notes` for the 3D
Kelvin prefactor discrepancy in `\label{10}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Smooth Cutoff Extension and Separated-Compact Pointwise & $C^1$ Convergence -/

section SeparatedCompactConvergence

private lemma isForceQuadratureOrder_of_isCompact_compl {d : ℕ} {ι : Type*}
    {Γ U : Set (Euc d)} {Q : Euc d → ℝ} {n : Euc d → Euc d} {k : ℕ} {r C h : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d}
    (hq : IsForceQuadratureOrder Γ Γ U Q n k r C h s w node)
    (hΓ_cpt : IsCompact Γ) {x : Euc d} (hx : x ∉ Γ) :
    IsForceQuadratureOrder Γ Γ {y | y ≠ x} Q n k r C h s w node := by
  obtain ⟨hh, hnode, hquad_err⟩ := (isForceQuadratureOrder_def Γ Γ U Q n k r C h s w node).mp hq
  obtain ⟨R, hR, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hΓ_cpt.isClosed.isOpen_compl.mem_nhds hx)
  let b : ContDiffBump x :=
    { rIn := R / 2, rOut := R, rIn_pos := half_pos hR, rIn_lt_rOut := half_lt_self hR }
  let χ : Euc d → ℝ := fun y ↦ 1 - b y
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub b.contDiff
  have hχ_zero : ∀ y ∈ ball x (R / 2), χ y = 0 := fun y hy ↦ by
    simp [χ, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hΓ_compl : Γ ⊆ (closedBall x R)ᶜ := subset_compl_comm.mp hR_sub
  have hχ_one : ∀ y ∈ (closedBall x R)ᶜ, χ y = 1 := fun y hy ↦ by
    have hb0 : b y = 0 := Function.notMem_support.mp fun hmem ↦ by
      rw [b.support_eq] at hmem; exact hy (ball_subset_closedBall hmem)
    simp [χ, hb0]
  rw [isForceQuadratureOrder_def]
  refine ⟨hh, hnode, fun g M hg hM0 hgM ↦ ?_⟩
  let g_ext : Euc d → ℝ := fun y ↦ if y = x then 0 else χ y * g y
  have hg_ext_eq_compl : ∀ y ∈ (closedBall x R)ᶜ, g_ext y = g y := fun y hy ↦ by
    have hyx : y ≠ x := fun heq ↦ hy (heq ▸ mem_closedBall_self hR.le)
    simp [g_ext, hyx, hχ_one y hy]
  have hg_ext_cd : ContDiffOn ℝ k g_ext U := by
    refine (contDiff_iff_contDiffAt.mpr fun z ↦ ?_).contDiffOn
    by_cases hzx : z = x
    · subst hzx
      have hev : g_ext =ᶠ[𝓝 z] (0 : Euc d → ℝ) := by
        filter_upwards [ball_mem_nhds z (half_pos hR)] with y hy
        by_cases hyz : y = z <;> simp [g_ext, hyz, hχ_zero y hy]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · have hne_nhds : {y : Euc d | y ≠ x} ∈ 𝓝 z := isOpen_ne.mem_nhds hzx
      have hev : g_ext =ᶠ[𝓝 z] fun y ↦ χ y * g y := by
        filter_upwards [hne_nhds] with y hy; simp [g_ext, hy]
      exact ((hχ_cd.contDiffAt.of_le (by simp)).mul (hg.contDiffAt hne_nhds)).congr_of_eventuallyEq
        hev
  have hg_ext_M : ∀ m ≤ k, ∀ y ∈ Γ, ‖iteratedFDeriv ℝ m g_ext y‖ ≤ M := fun m hm y hy ↦ by
    have hev : g_ext =ᶠ[𝓝 y] g := Filter.eventuallyEq_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds (hΓ_compl hy)) hg_ext_eq_compl
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]; exact hgM m hm y hy
  have hint_eq : (∫ y in Γ, (g y * Q y) • n y ∂μHE[d - 1]) =
      ∫ y in Γ, (g_ext y * Q y) • n y ∂μHE[d - 1] :=
    setIntegral_congr_fun hΓ_cpt.measurableSet fun y hy ↦ by rw [hg_ext_eq_compl y (hΓ_compl hy)]
  have hsum_eq : (∑ j ∈ s, (w j * g (node j) * Q (node j)) • n (node j)) =
      ∑ j ∈ s, (w j * g_ext (node j) * Q (node j)) • n (node j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hg_ext_eq_compl (node j) (hΓ_compl (hnode j hj))]
  rw [hint_eq, hsum_eq]; exact hquad_err g_ext M hg_ext_cd hM0 hg_ext_M

private lemma contDiffOn_fderiv_left_offDiag {d : ℕ}
    {G : Euc d → Euc d → (Euc d →L[ℝ] Euc d)}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2}) (x : Euc d) :
    ContDiffOn ℝ ⊤ (fun y ↦ fderiv ℝ (fun z ↦ G z y) x) {y | y ≠ x} := by
  intro y₀ hy₀
  let r : ℝ := dist x y₀ / 2
  have hr : 0 < r := half_pos (dist_pos.mpr (Ne.symm hy₀))
  have hsub : ball x r ×ˢ ball y₀ r ⊆ {p : Euc d × Euc d | p.1 ≠ p.2} := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ hzw; dsimp only at hz hw hzw
    have h1 : dist z x < r := mem_ball.mp hz
    have h2 : dist w y₀ < r := mem_ball.mp hw
    have htri : dist x y₀ ≤ dist x z + dist z w + dist w y₀ := dist_triangle4 x z w y₀
    rw [hzw] at h1; rw [hzw, dist_self, add_zero, dist_comm x w] at htri
    linarith [show r + r = dist x y₀ from add_halves (dist x y₀)]
  have hD₁ : ContDiffOn ℝ ⊤
      (fun p : Euc d × Euc d ↦ fderiv ℝ (fun z ↦ G z p.2) p.1) (ball x r ×ˢ ball y₀ r) :=
    (hG.mono hsub).fderiv_left isOpen_ball (n := ⊤)
  have hcomp : ContDiffOn ℝ ⊤ (fun y : Euc d ↦ fderiv ℝ (fun z ↦ G z y) x) (ball y₀ r) :=
    hD₁.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨mem_ball_self hr, hy⟩
  exact (hcomp.contDiffAt (ball_mem_nhds y₀ hr)).contDiffWithinAt

private lemma exists_const_norm_uStarH_sub_uStar_le_kernel {d : ℕ}
    {G : Euc d → Euc d → (Euc d →L[ℝ] Euc d)} {Γ U K₁ : Set (Euc d)}
    {Q : Euc d → ℝ} {n : Euc d → Euc d} {k : ℕ} {r C : ℝ}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2})
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hdisj : Disjoint K₁ Γ)
    (hbound : ∃ U₂ : Set (Euc d), IsOpen U₂ ∧ Γ ⊆ U₂ ∧ (∀ x ∈ K₁, ∀ y ∈ U₂, x ≠ y) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K₁, ContDiffOn ℝ ⊤ (fun y ↦ G x y) U₂ ∧
        ContDiffOn ℝ ⊤ (fun y ↦ fderiv ℝ (fun z ↦ G z y) x) U₂ ∧
        ∀ m ≤ k, ∀ y ∈ Γ, ‖iteratedFDeriv ℝ m (fun z ↦ G x z) y‖ ≤ M ∧
          ‖iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ (fun w ↦ G w z) x) y‖ ≤ M) :
    ∃ C₂ > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ x ∈ K₁, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ C₂ * h ^ r := by
  obtain ⟨_, _, _, _, M, hM0, hM⟩ := hbound
  refine ⟨(d : ℝ) * (d : ℝ) * |C| * M + 1, by positivity,
    fun {ι} {h} {s} {w} {node} hq x hx ↦ ?_⟩
  have hxΓ : x ∉ Γ := Set.disjoint_left.mp hdisj hx
  have hGx_cd : ContDiffOn ℝ k (fun y : Euc d ↦ G x y) {y | y ≠ x} :=
    (hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ Ne.symm hy).of_le le_top
  have herr := norm_integral_sub_sum_clm_le_of_isForceQuadratureOrder
    (isForceQuadratureOrder_of_isCompact_compl hq hΓ_cpt hxΓ) isOpen_ne
    hΓ_cpt.measurableSet Subset.rfl (fun y hy heq ↦ hxΓ (heq ▸ hy)) hQn hGx_cd hM0
    fun m hm y hy ↦ ((hM x hx).2.2 m hm y hy).1
  rw [norm_sub_rev, ← uStar_apply, ← uStarH_apply] at herr
  have hC_le : (d : ℝ) * (d : ℝ) * C * M ≤ (d : ℝ) * (d : ℝ) * |C| * M + 1 := by
    have := le_abs_self C; nlinarith [show 0 ≤ (d : ℝ) * (d : ℝ) * M by positivity]
  exact herr.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hq.nonneg_h r))

private lemma exists_const_norm_fderiv_uStarH_sub_uStar_le_kernel.{u} {d : ℕ}
    {G : Euc d → Euc d → (Euc d →L[ℝ] Euc d)} {Γ U K₁ : Set (Euc d)}
    {Q : Euc d → ℝ} {n : Euc d → Euc d} {k : ℕ} {r C : ℝ}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2})
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hdisj : Disjoint K₁ Γ)
    (hbound : ∃ U₂ : Set (Euc d), IsOpen U₂ ∧ Γ ⊆ U₂ ∧ (∀ x ∈ K₁, ∀ y ∈ U₂, x ≠ y) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K₁, ContDiffOn ℝ ⊤ (fun y ↦ G x y) U₂ ∧
        ContDiffOn ℝ ⊤ (fun y ↦ fderiv ℝ (fun z ↦ G z y) x) U₂ ∧
        ∀ m ≤ k, ∀ y ∈ Γ, ‖iteratedFDeriv ℝ m (fun z ↦ G x z) y‖ ≤ M ∧
          ‖iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ (fun w ↦ G w z) x) y‖ ≤ M)
    (hcdH : ∀ {ι : Type u} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      (∀ j ∈ s, node j ∈ Γ) → ContDiffOn ℝ ⊤ (uStarH G s w node Q n) Γᶜ)
    (hfderivH : ∀ {ι : Type u} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      (∀ j ∈ s, node j ∈ Γ) → ∀ x ∈ Γᶜ, fderiv ℝ (uStarH G s w node Q n) x =
        ∑ j ∈ s, w j • fderiv ℝ (fun z ↦ G z (node j) (Q (node j) • n (node j))) x)
    (hcdU : ContDiffOn ℝ 1 (uStar G Γ Q n) Γᶜ)
    (hfderivU : ∀ x ∈ Γᶜ, fderiv ℝ (uStar G Γ Q n) x =
      ∫ y in Γ, fderiv ℝ (fun z ↦ G z y (Q y • n y)) x ∂μHE[d - 1]) :
    ∃ C₂' > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ x ∈ K₁, ‖fderiv ℝ (fun z ↦ uStarH G s w node Q n z - uStar G Γ Q n z) x‖ ≤ C₂' * h ^ r := by
  have h_open_ne : IsOpen {p : Euc d × Euc d | p.1 ≠ p.2} :=
    isOpen_ne_fun continuous_fst continuous_snd
  obtain ⟨_, _, _, _, M, hM0, hM⟩ := hbound
  refine ⟨(d : ℝ) * (d : ℝ) * (d : ℝ) * |C| * M + 1, by positivity,
    fun {ι} {h} {s} {w} {node} hq x hx ↦ ?_⟩
  have hxΓ : x ∉ Γ := Set.disjoint_left.mp hdisj hx
  have hΓc_open : IsOpen Γᶜ := hΓ_cpt.isClosed.isOpen_compl
  have hdiffH : DifferentiableAt ℝ (uStarH G s w node Q n) x :=
    ((hcdH (fun j hj ↦ hq.node_mem hj)).differentiableOn (by simp) x hxΓ).differentiableAt
      (hΓc_open.mem_nhds hxΓ)
  have hdiffU : DifferentiableAt ℝ (uStar G Γ Q n) x :=
    (hcdU.differentiableOn one_ne_zero x hxΓ).differentiableAt (hΓc_open.mem_nhds hxΓ)
  rw [fderiv_fun_sub hdiffH hdiffU, norm_sub_rev, hfderivU x hxΓ,
    hfderivH (fun j hj ↦ hq.node_mem hj) x hxΓ]
  let T : Euc d → (Euc d →L[ℝ] (Euc d →L[ℝ] Euc d)) := fun y ↦ fderiv ℝ (fun z ↦ G z y) x
  have hflip : ∀ y : Euc d, y ≠ x →
      fderiv ℝ (fun z ↦ G z y (Q y • n y)) x = (T y).flip (Q y • n y) := fun y hy ↦ by
    have hG_at : ContDiffAt ℝ ⊤ G.uncurry (x, y) :=
      (hG (x, y) hy.symm).contDiffAt (h_open_ne.mem_nhds hy.symm)
    have hG_diff : DifferentiableAt ℝ (fun z ↦ G z y) x :=
      (ContDiffAt.comp (g := G.uncurry) x hG_at
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hcomp := ((ContinuousLinearMap.apply ℝ (Euc d) (Q y • n y)).hasFDerivAt.comp x
      hG_diff.hasFDerivAt).fderiv
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ (Euc d) (Q y • n y)) ∘ fun z ↦ G z y) x = _
    rw [hcomp]; ext v; rfl
  rw [setIntegral_congr_fun hΓ_cpt.measurableSet fun y hy ↦ hflip y fun heq ↦ hxΓ (heq ▸ hy),
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hflip (node j) fun heq ↦ hxΓ (heq ▸ hq.node_mem hj)]]
  have herr := norm_integral_sub_sum_flip_clm_le_of_isForceQuadratureOrder
    (isForceQuadratureOrder_of_isCompact_compl hq hΓ_cpt hxΓ) isOpen_ne
    hΓ_cpt.measurableSet Subset.rfl (fun y hy heq ↦ hxΓ (heq ▸ hy)) hQn
    ((contDiffOn_fderiv_left_offDiag hG x).of_le le_top) hM0
    fun m hm y hy ↦ ((hM x hx).2.2 m hm y hy).2
  have hC_le :
      (d : ℝ) * (d : ℝ) * (d : ℝ) * C * M ≤ (d : ℝ) * (d : ℝ) * (d : ℝ) * |C| * M + 1 := by
    have := le_abs_self C; nlinarith [show 0 ≤ (d : ℝ) * (d : ℝ) * (d : ℝ) * M by positivity]
  exact herr.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hq.nonneg_h r))

/-- Uniform pointwise convergence of `uStarH (kelvinGreenTensor d E ν)` to
`uStar (kelvinGreenTensor d E ν)` on any compact set $K_1$ disjoint from $\Gamma$. -/
theorem exists_const_norm_uStarH_sub_uStar_le_kelvinGreenTensor
    {d : ℕ} (E ν : ℝ) {Γ U K₁ : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C : ℝ} (hΓ_cpt : IsCompact Γ)
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hK₁ : IsCompact K₁) (hdisj : Disjoint K₁ Γ) :
    ∃ C₂ > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node → ∀ x ∈ K₁,
        ‖uStarH (kelvinGreenTensor d E ν) s w node Q n x -
          uStar (kelvinGreenTensor d E ν) Γ Q n x‖ ≤ C₂ * h ^ r :=
  exists_const_norm_uStarH_sub_uStar_le_kernel (contDiffOn_kelvinGreenTensor_offDiag d E ν)
    hΓ_cpt hQn hdisj (exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν k hK₁ hΓ_cpt hdisj)

/-- Uniform pointwise convergence of `uStarH (paperGreenTensor d E ν)` to
`uStar (paperGreenTensor d E ν)` on any compact set $K_1$ disjoint from $\Gamma$. -/
theorem exists_const_norm_uStarH_sub_uStar_le_paperGreenTensor
    {d : ℕ} (E ν : ℝ) {Γ U K₁ : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C : ℝ} (hΓ_cpt : IsCompact Γ)
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hK₁ : IsCompact K₁) (hdisj : Disjoint K₁ Γ) :
    ∃ C₂ > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node → ∀ x ∈ K₁,
        ‖uStarH (paperGreenTensor d E ν) s w node Q n x -
          uStar (paperGreenTensor d E ν) Γ Q n x‖ ≤ C₂ * h ^ r :=
  exists_const_norm_uStarH_sub_uStar_le_kernel (contDiffOn_paperGreenTensor_offDiag d E ν)
    hΓ_cpt hQn hdisj (exists_uniform_iteratedFDeriv_paperGreenTensor_le E ν k hK₁ hΓ_cpt hdisj)

/-- Uniform $C^1$ convergence (Fréchet derivative bound) of `uStarH (kelvinGreenTensor d E ν)` to
`uStar (kelvinGreenTensor d E ν)` on any compact set $K_1$ disjoint from $\Gamma$. -/
theorem exists_const_norm_fderiv_uStarH_sub_uStar_le_kelvinGreenTensor
    {d : ℕ} (E ν : ℝ) {Γ U K₁ : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C : ℝ} (hΓ_cpt : IsCompact Γ)
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hK₁ : IsCompact K₁) (hdisj : Disjoint K₁ Γ) :
    ∃ C₂' > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node → ∀ x ∈ K₁,
        ‖fderiv ℝ (fun z ↦ uStarH (kelvinGreenTensor d E ν) s w node Q n z -
          uStar (kelvinGreenTensor d E ν) Γ Q n z) x‖ ≤ C₂' * h ^ r :=
  exists_const_norm_fderiv_uStarH_sub_uStar_le_kernel (contDiffOn_kelvinGreenTensor_offDiag d E ν)
    hΓ_cpt hQn hdisj (exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν k hK₁ hΓ_cpt hdisj)
    (fun hnode ↦ contDiffOn_uStarH_kelvinGreenTensor E ν _ _ _ hnode disjoint_compl_left)
    (fun hnode _ hx ↦ fderiv_uStarH_kelvinGreenTensor E ν _ _ _ hnode disjoint_compl_left hx)
    (contDiffOn_uStar_kelvinGreenTensor E ν hΓ_cpt hQn disjoint_compl_left)
    (fun _ hx ↦ fderiv_uStar_kelvinGreenTensor E ν hΓ_cpt hQn disjoint_compl_left hx)

/-- Uniform $C^1$ convergence (Fréchet derivative bound) of `uStarH (paperGreenTensor d E ν)` to
`uStar (paperGreenTensor d E ν)` on any compact set $K_1$ disjoint from $\Gamma$. -/
theorem exists_const_norm_fderiv_uStarH_sub_uStar_le_paperGreenTensor
    {d : ℕ} (E ν : ℝ) {Γ U K₁ : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C : ℝ} (hΓ_cpt : IsCompact Γ)
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hK₁ : IsCompact K₁) (hdisj : Disjoint K₁ Γ) :
    ∃ C₂' > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node → ∀ x ∈ K₁,
        ‖fderiv ℝ (fun z ↦ uStarH (paperGreenTensor d E ν) s w node Q n z -
          uStar (paperGreenTensor d E ν) Γ Q n z) x‖ ≤ C₂' * h ^ r :=
  exists_const_norm_fderiv_uStarH_sub_uStar_le_kernel (contDiffOn_paperGreenTensor_offDiag d E ν)
    hΓ_cpt hQn hdisj (exists_uniform_iteratedFDeriv_paperGreenTensor_le E ν k hK₁ hΓ_cpt hdisj)
    (fun hnode ↦ contDiffOn_uStarH_paperGreenTensor E ν _ _ _ hnode disjoint_compl_left)
    (fun hnode _ hx ↦ fderiv_uStarH_paperGreenTensor E ν _ _ _ hnode disjoint_compl_left hx)
    (contDiffOn_uStar_paperGreenTensor E ν hΓ_cpt hQn disjoint_compl_left)
    (fun _ hx ↦ fderiv_uStar_paperGreenTensor E ν hΓ_cpt hQn disjoint_compl_left hx)

end SeparatedCompactConvergence

/-! ### 2. Propositions 1 and 2: Off-Interface $L^\infty$ and $L^2$ Convergence -/

section Propositions1And2

private lemma isCompact_closure_omegaDelta {d : ℕ}
    {Ω : Set (Euc d)} (hΩ_bdd : Bornology.IsBounded Ω) (Γ : Set (Euc d)) (δ : ℝ) :
    IsCompact (closure (omegaDelta Ω Γ δ)) :=
  (hΩ_bdd.subset (omegaDelta_subset Ω Γ δ)).isCompact_closure

private lemma disjoint_closure_omegaDelta {d : ℕ} (Ω Γ : Set (Euc d)) {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (closure (omegaDelta Ω Γ δ)) Γ := by
  rw [Set.disjoint_left]; intro x hx hxΓ
  have hclosed : IsClosed {y : Euc d | δ ≤ Metric.infDist y Γ} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt Γ)
  have hle : δ ≤ Metric.infDist x Γ :=
    closure_minimal (fun _ hy ↦ (mem_omegaDelta_iff.mp hy).2.le) hclosed hx
  rw [Metric.infDist_zero_of_mem hxΓ] at hle; linarith

private lemma sqrt_setIntegral_norm_sq_le_of_pointwise {d : ℕ} {ι : Type*}
    {G : Euc d → Euc d → (Euc d →L[ℝ] Euc d)} {Γ S : Set (Euc d)}
    {Q : Euc d → ℝ} {n : Euc d → Euc d} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d}
    {B : ℝ} (μ : Measure (Euc d)) (hS_meas : MeasurableSet S) (hS_fin : μ S < ⊤) (hB : 0 ≤ B)
    (hcont : ContinuousOn (fun x ↦ uStarH G s w node Q n x - uStar G Γ Q n x) S)
    (hpt : ∀ x ∈ S, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ B) :
    Real.sqrt (∫ x in S, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ∂μ) ≤
      (Real.sqrt (μ.real S) + 1) * B := by
  have hsq_le : ∀ x ∈ S, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ≤ B ^ 2 :=
    fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2
  have hint_const : IntegrableOn (fun _ : Euc d ↦ B ^ 2) S μ := integrableOn_const (hs := hS_fin.ne)
  have hint_sq : IntegrableOn (fun x ↦ ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2) S μ := by
    refine hint_const.mono' ((hcont.norm.pow 2).aestronglyMeasurable hS_meas) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le x hx
  have hint_le : (∫ x in S, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ∂μ) ≤
      μ.real S * B ^ 2 :=
    (MeasureTheory.setIntegral_mono_on hint_sq hint_const hS_meas hsq_le).trans_eq
      (by rw [MeasureTheory.setIntegral_const, smul_eq_mul])
  calc Real.sqrt (∫ x in S, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ∂μ)
      ≤ Real.sqrt (μ.real S * B ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = Real.sqrt (μ.real S) * B := by
        rw [MeasureTheory.Measure.real_def, Real.sqrt_mul ENNReal.toReal_nonneg _, Real.sqrt_sq hB]
    _ ≤ (Real.sqrt (μ.real S) + 1) * B := by nlinarith

private lemma proposition1_uStar_pointwise_and_L2_kernel.{u} {d : ℕ}
    {G : Euc d → Euc d → (Euc d →L[ℝ] Euc d)} {Ω Γ U : Set (Euc d)}
    {Q : Euc d → ℝ} {n : Euc d → Euc d} {k : ℕ} {r C δ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hpt_all : ∃ C₂ > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ x ∈ closure (omegaDelta Ω Γ δ), ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ C₂ * h ^ r)
    (hcdH : ∀ {ι : Type u} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      (∀ j ∈ s, node j ∈ Γ) → ContDiffOn ℝ ⊤ (uStarH G s w node Q n) (omegaDelta Ω Γ δ))
    (hcdU : ContDiffOn ℝ 1 (uStar G Γ Q n) (omegaDelta Ω Γ δ)) :
    ∃ C₂ > 0, ∃ Cbar > 0,
      ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
        IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
        (∀ x ∈ omegaDelta Ω Γ δ, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ C₂ * h ^ r) ∧
        Real.sqrt (∫ x in omegaDelta Ω Γ δ,
          ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2) ≤ Cbar * h ^ r ∧
        (∫ x in omegaDelta Ω Γ δ,
          ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2) ≤ (Cbar * h ^ r) ^ 2 := by
  obtain ⟨C₂, hC₂, hpt⟩ := hpt_all
  let Cbar : ℝ := (Real.sqrt (volume.real (omegaDelta Ω Γ δ)) + 1) * C₂
  refine ⟨C₂, hC₂, Cbar, by positivity, fun {ι} {h} {s} {w} {node} hq ↦ ?_⟩
  have hcont : ContinuousOn (fun x ↦ uStarH G s w node Q n x - uStar G Γ Q n x)
      (omegaDelta Ω Γ δ) :=
    ((hcdH (fun j hj ↦ hq.node_mem hj)).continuousOn).sub hcdU.continuousOn
  have hsqrt : Real.sqrt (∫ x in omegaDelta Ω Γ δ,
      ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2) ≤ Cbar * h ^ r := by
    calc Real.sqrt (∫ x in omegaDelta Ω Γ δ, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2)
        ≤ (Real.sqrt (volume.real (omegaDelta Ω Γ δ)) + 1) * (C₂ * h ^ r) :=
          sqrt_setIntegral_norm_sq_le_of_pointwise volume
            (measurableSet_omegaDelta hΩ_open.measurableSet Γ δ)
            ((hΩ_bdd.subset (omegaDelta_subset Ω Γ δ)).measure_lt_top)
            (mul_nonneg hC₂.le (Real.rpow_nonneg hq.nonneg_h r)) hcont
            fun x hx ↦ hpt hq x (subset_closure hx)
      _ = Cbar * h ^ r := by dsimp [Cbar]; ring
  have hnn : 0 ≤ ∫ x in omegaDelta Ω Γ δ, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨fun x hx ↦ hpt hq x (subset_closure hx), hsqrt, ?_⟩
  calc (∫ x in omegaDelta Ω Γ δ, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2)
      = (Real.sqrt (∫ x in omegaDelta Ω Γ δ,
          ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
    _ ≤ (Cbar * h ^ r) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

private lemma proposition2_uStar_L2_surface_and_curve_kernel.{u} {d : ℕ}
    {G : Euc d → Euc d → (Euc d →L[ℝ] Euc d)} {Γ U S Γ_tilde : Set (Euc d)}
    {Q : Euc d → ℝ} {n : Euc d → Euc d} {k : ℕ} {r C : ℝ}
    (hS_cpt : IsCompact S) (hS_fin : μHE[d - 1] S < ⊤)
    (hΓt_cpt : IsCompact Γ_tilde) (hΓt_fin : μHE[1] Γ_tilde < ⊤)
    (hpt_S_all : ∃ C₂ > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ x ∈ S, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ C₂ * h ^ r)
    (hpt_Γt_all : ∃ C₂ > 0, ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      ∀ x ∈ Γ_tilde, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ≤ C₂ * h ^ r)
    (hcdH_S : ∀ {ι : Type u} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      (∀ j ∈ s, node j ∈ Γ) → ContDiffOn ℝ ⊤ (uStarH G s w node Q n) S)
    (hcdU_S : ContDiffOn ℝ 1 (uStar G Γ Q n) S)
    (hcdH_Γt : ∀ {ι : Type u} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
      (∀ j ∈ s, node j ∈ Γ) → ContDiffOn ℝ ⊤ (uStarH G s w node Q n) Γ_tilde)
    (hcdU_Γt : ContDiffOn ℝ 1 (uStar G Γ Q n) Γ_tilde) :
    ∃ C_S > 0, ∃ C_tilde > 0,
      ∀ {ι : Type u} {h : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d},
        IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
        Real.sqrt (∫ x in S,
          ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ∂μHE[d - 1]) ≤ C_S * h ^ r ∧
        Real.sqrt (∫ x in Γ_tilde,
          ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ∂μHE[1]) ≤ C_tilde * h ^ r := by
  obtain ⟨C₂_S, hC₂_S, hpt_S⟩ := hpt_S_all
  obtain ⟨C₂_Γt, hC₂_Γt, hpt_Γt⟩ := hpt_Γt_all
  let C_S : ℝ := (Real.sqrt ((μHE[d - 1]).real S) + 1) * C₂_S
  let C_tilde : ℝ := (Real.sqrt ((μHE[1]).real Γ_tilde) + 1) * C₂_Γt
  refine ⟨C_S, by positivity, C_tilde, by positivity, fun {ι} {h} {s} {w} {node} hq ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · calc Real.sqrt (∫ x in S, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ∂μHE[d - 1])
        ≤ (Real.sqrt ((μHE[d - 1]).real S) + 1) * (C₂_S * h ^ r) :=
          sqrt_setIntegral_norm_sq_le_of_pointwise μHE[d - 1] hS_cpt.measurableSet hS_fin
            (mul_nonneg hC₂_S.le (Real.rpow_nonneg hq.nonneg_h r))
            (((hcdH_S (fun j hj ↦ hq.node_mem hj)).continuousOn).sub hcdU_S.continuousOn)
            (hpt_S hq)
      _ = C_S * h ^ r := by dsimp [C_S]; ring
  · calc Real.sqrt (∫ x in Γ_tilde, ‖uStarH G s w node Q n x - uStar G Γ Q n x‖ ^ 2 ∂μHE[1])
        ≤ (Real.sqrt ((μHE[1]).real Γ_tilde) + 1) * (C₂_Γt * h ^ r) :=
          sqrt_setIntegral_norm_sq_le_of_pointwise μHE[1] hΓt_cpt.measurableSet hΓt_fin
            (mul_nonneg hC₂_Γt.le (Real.rpow_nonneg hq.nonneg_h r))
            (((hcdH_Γt (fun j hj ↦ hq.node_mem hj)).continuousOn).sub hcdU_Γt.continuousOn)
            (hpt_Γt hq)
      _ = C_tilde * h ^ r := by dsimp [C_tilde]; ring

/-- **Proposition 1 (`\label{corr1}`)** for `kelvinGreenTensor`: uniform pointwise and
$L^2(\Omega_\delta)$ error bounds on $\Omega_\delta$ ($\delta > 0$). -/
theorem proposition1_uStar_pointwise_and_L2_kelvinGreenTensor
    {d : ℕ} (E ν : ℝ) {Ω Γ U : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C δ : ℝ} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hδ : 0 < δ) :
    ∃ C₂ > 0, ∃ Cbar > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      (∀ x ∈ omegaDelta Ω Γ δ, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n x -
        uStar (kelvinGreenTensor d E ν) Γ Q n x‖ ≤ C₂ * h ^ r) ∧
      Real.sqrt (∫ x in omegaDelta Ω Γ δ, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n x -
        uStar (kelvinGreenTensor d E ν) Γ Q n x‖ ^ 2) ≤ Cbar * h ^ r ∧
      (∫ x in omegaDelta Ω Γ δ, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n x -
        uStar (kelvinGreenTensor d E ν) Γ Q n x‖ ^ 2) ≤ (Cbar * h ^ r) ^ 2 :=
  proposition1_uStar_pointwise_and_L2_kernel hΩ_open hΩ_bdd
    (exists_const_norm_uStarH_sub_uStar_le_kelvinGreenTensor E ν hΓ_cpt hQn
      (isCompact_closure_omegaDelta hΩ_bdd Γ δ) (disjoint_closure_omegaDelta Ω Γ hδ))
    (fun hnode ↦ contDiffOn_uStarH_kelvinGreenTensor E ν _ _ _ hnode
      (disjoint_omegaDelta_of_nonneg Ω Γ hδ.le))
    (contDiffOn_uStar_kelvinGreenTensor E ν hΓ_cpt hQn (disjoint_omegaDelta_of_nonneg Ω Γ hδ.le))

/-- **Proposition 1 (`\label{corr1}`)** for `paperGreenTensor`: uniform pointwise and
$L^2(\Omega_\delta)$ error bounds on $\Omega_\delta$ ($\delta > 0$). -/
theorem proposition1_uStar_pointwise_and_L2_paperGreenTensor
    {d : ℕ} (E ν : ℝ) {Ω Γ U : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C δ : ℝ} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hδ : 0 < δ) :
    ∃ C₂ > 0, ∃ Cbar > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      (∀ x ∈ omegaDelta Ω Γ δ, ‖uStarH (paperGreenTensor d E ν) s w node Q n x -
        uStar (paperGreenTensor d E ν) Γ Q n x‖ ≤ C₂ * h ^ r) ∧
      Real.sqrt (∫ x in omegaDelta Ω Γ δ, ‖uStarH (paperGreenTensor d E ν) s w node Q n x -
        uStar (paperGreenTensor d E ν) Γ Q n x‖ ^ 2) ≤ Cbar * h ^ r ∧
      (∫ x in omegaDelta Ω Γ δ, ‖uStarH (paperGreenTensor d E ν) s w node Q n x -
        uStar (paperGreenTensor d E ν) Γ Q n x‖ ^ 2) ≤ (Cbar * h ^ r) ^ 2 :=
  proposition1_uStar_pointwise_and_L2_kernel hΩ_open hΩ_bdd
    (exists_const_norm_uStarH_sub_uStar_le_paperGreenTensor E ν hΓ_cpt hQn
      (isCompact_closure_omegaDelta hΩ_bdd Γ δ) (disjoint_closure_omegaDelta Ω Γ hδ))
    (fun hnode ↦ contDiffOn_uStarH_paperGreenTensor E ν _ _ _ hnode
      (disjoint_omegaDelta_of_nonneg Ω Γ hδ.le))
    (contDiffOn_uStar_paperGreenTensor E ν hΓ_cpt hQn (disjoint_omegaDelta_of_nonneg Ω Γ hδ.le))

/-- **Proposition 2 (`\label{corr2}`)** for `kelvinGreenTensor`: off-interface $L^2(S)$ and
$L^2(\tilde{\Gamma})$ error bounds on compact $S, \tilde{\Gamma}$ disjoint from $\Gamma$. -/
theorem proposition2_uStar_L2_surface_and_curve_kelvinGreenTensor
    {d : ℕ} (E ν : ℝ) {Γ U S Γ_tilde : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C : ℝ} (hΓ_cpt : IsCompact Γ)
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hS_cpt : IsCompact S) (hS_disj : Disjoint S Γ) (hS_fin : μHE[d - 1] S < ⊤)
    (hΓt_cpt : IsCompact Γ_tilde) (hΓt_disj : Disjoint Γ_tilde Γ)
    (hΓt_fin : μHE[1] Γ_tilde < ⊤) :
    ∃ C_S > 0, ∃ C_tilde > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      Real.sqrt (∫ x in S, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n x -
        uStar (kelvinGreenTensor d E ν) Γ Q n x‖ ^ 2 ∂μHE[d - 1]) ≤ C_S * h ^ r ∧
      Real.sqrt (∫ x in Γ_tilde, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n x -
        uStar (kelvinGreenTensor d E ν) Γ Q n x‖ ^ 2 ∂μHE[1]) ≤ C_tilde * h ^ r :=
  proposition2_uStar_L2_surface_and_curve_kernel hS_cpt hS_fin hΓt_cpt hΓt_fin
    (exists_const_norm_uStarH_sub_uStar_le_kelvinGreenTensor E ν hΓ_cpt hQn hS_cpt hS_disj)
    (exists_const_norm_uStarH_sub_uStar_le_kelvinGreenTensor E ν hΓ_cpt hQn hΓt_cpt hΓt_disj)
    (fun hnode ↦ contDiffOn_uStarH_kelvinGreenTensor E ν _ _ _ hnode hS_disj)
    (contDiffOn_uStar_kelvinGreenTensor E ν hΓ_cpt hQn hS_disj)
    (fun hnode ↦ contDiffOn_uStarH_kelvinGreenTensor E ν _ _ _ hnode hΓt_disj)
    (contDiffOn_uStar_kelvinGreenTensor E ν hΓ_cpt hQn hΓt_disj)

/-- **Proposition 2 (`\label{corr2}`)** for `paperGreenTensor`: off-interface $L^2(S)$ and
$L^2(\tilde{\Gamma})$ error bounds on compact $S, \tilde{\Gamma}$ disjoint from $\Gamma$. -/
theorem proposition2_uStar_L2_surface_and_curve_paperGreenTensor
    {d : ℕ} (E ν : ℝ) {Γ U S Γ_tilde : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {r C : ℝ} (hΓ_cpt : IsCompact Γ)
    (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hS_cpt : IsCompact S) (hS_disj : Disjoint S Γ) (hS_fin : μHE[d - 1] S < ⊤)
    (hΓt_cpt : IsCompact Γ_tilde) (hΓt_disj : Disjoint Γ_tilde Γ)
    (hΓt_fin : μHE[1] Γ_tilde < ⊤) :
    ∃ C_S > 0, ∃ C_tilde > 0, ∀ {ι : Type*} {h : ℝ} {s : Finset ι} {w : ι → ℝ}
      {node : ι → EuclideanSpace ℝ (Fin d)},
      IsForceQuadratureOrder Γ Γ U Q n k r C h s w node →
      Real.sqrt (∫ x in S, ‖uStarH (paperGreenTensor d E ν) s w node Q n x -
        uStar (paperGreenTensor d E ν) Γ Q n x‖ ^ 2 ∂μHE[d - 1]) ≤ C_S * h ^ r ∧
      Real.sqrt (∫ x in Γ_tilde, ‖uStarH (paperGreenTensor d E ν) s w node Q n x -
        uStar (paperGreenTensor d E ν) Γ Q n x‖ ^ 2 ∂μHE[1]) ≤ C_tilde * h ^ r :=
  proposition2_uStar_L2_surface_and_curve_kernel hS_cpt hS_fin hΓt_cpt hΓt_fin
    (exists_const_norm_uStarH_sub_uStar_le_paperGreenTensor E ν hΓ_cpt hQn hS_cpt hS_disj)
    (exists_const_norm_uStarH_sub_uStar_le_paperGreenTensor E ν hΓ_cpt hQn hΓt_cpt hΓt_disj)
    (fun hnode ↦ contDiffOn_uStarH_paperGreenTensor E ν _ _ _ hnode hS_disj)
    (contDiffOn_uStar_paperGreenTensor E ν hΓ_cpt hQn hS_disj)
    (fun hnode ↦ contDiffOn_uStarH_paperGreenTensor E ν _ _ _ hnode hΓt_disj)
    (contDiffOn_uStar_paperGreenTensor E ν hΓ_cpt hQn hΓt_disj)

end Propositions1And2

/-! ### 3. Second-Order ($r = 2$) Polygonal Midpoint and Triangulated Centroid Corollaries -/

section SecondOrderSpecializations

private lemma norm_uStarH_sub_uStar_le_of_quadrature_two {d : ℕ} {ι : Type*}
    {G : Euc d → Euc d → (Euc d →L[ℝ] Euc d)} {Γ U K₁ : Set (Euc d)}
    {Q : Euc d → ℝ} {n : Euc d → Euc d} {C h M : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d}
    (hG : ContDiffOn ℝ ⊤ G.uncurry {p | p.1 ≠ p.2})
    (hΓ_cpt : IsCompact Γ) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hdisj : Disjoint K₁ Γ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ K₁, ∀ k' ≤ 2, ∀ y ∈ Γ, ‖iteratedFDeriv ℝ k' (fun w ↦ G z w) y‖ ≤ M)
    (hq : IsForceQuadratureOrder Γ Γ U Q n 2 2 C h s w node) {z : Euc d} (hz : z ∈ K₁) :
    ‖uStarH G s w node Q n z - uStar G Γ Q n z‖ ≤
      ((d : ℝ) * (d : ℝ) * |C| * M + 1) * h ^ (2 : ℕ) := by
  have hzΓ : z ∉ Γ := Set.disjoint_left.mp hdisj hz
  have hGx_cd : ContDiffOn ℝ 2 (fun y : Euc d ↦ G z y) {y | y ≠ z} :=
    (hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ Ne.symm hy).of_le le_top
  have herr := norm_integral_sub_sum_clm_le_of_isForceQuadratureOrder
    (isForceQuadratureOrder_of_isCompact_compl hq hΓ_cpt hzΓ) isOpen_ne
    hΓ_cpt.measurableSet Subset.rfl (fun y hy heq ↦ hzΓ (heq ▸ hy)) hQn hGx_cd hM0 (hM z hz)
  rw [norm_sub_rev, ← uStar_apply, ← uStarH_apply,
    show h ^ (2 : ℝ) = h ^ (2 : ℕ) by norm_cast] at herr
  have hC_le : (d : ℝ) * (d : ℝ) * C * M ≤ (d : ℝ) * (d : ℝ) * |C| * M + 1 := by
    have := le_abs_self C; nlinarith [show 0 ≤ (d : ℝ) * (d : ℝ) * M by positivity]
  exact herr.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg h))

private lemma kelvin_set_L2_of_quadrature_two {d : ℕ} {ι : Type*}
    (E ν : ℝ) {Γ_p U T_set : Set (Euc d)} {Q : Euc d → ℝ} {n : Euc d → Euc d}
    (μ : Measure (Euc d)) {C h M : ℝ} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc d}
    (hΓ_comp : IsCompact Γ_p) (hQn : IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[d - 1])
    (hT_meas : MeasurableSet T_set) (hT_disj : Disjoint T_set Γ_p) (hT_fin : μ T_set < ⊤)
    (hM0 : 0 ≤ M)
    (hpt : ∀ z ∈ T_set, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n z -
      uStar (kelvinGreenTensor d E ν) Γ_p Q n z‖ ≤ ((d : ℝ) * (d : ℝ) * |C| * M + 1) * h ^ (2 : ℕ))
    (hq : IsForceQuadratureOrder Γ_p Γ_p U Q n 2 2 C h s w node) :
    Real.sqrt (∫ z in T_set, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n z -
      uStar (kelvinGreenTensor d E ν) Γ_p Q n z‖ ^ 2 ∂μ) ≤
      ((Real.sqrt (μ.real T_set) + 1) * ((d : ℝ) * (d : ℝ) * |C| * M + 1)) * h ^ (2 : ℕ) := by
  have hcont : ContinuousOn (fun z ↦ uStarH (kelvinGreenTensor d E ν) s w node Q n z -
      uStar (kelvinGreenTensor d E ν) Γ_p Q n z) T_set :=
    ((contDiffOn_uStarH_kelvinGreenTensor E ν _ _ _
      (fun j hj ↦ hq.node_mem hj) hT_disj).continuousOn).sub
      (contDiffOn_uStar_kelvinGreenTensor E ν hΓ_comp hQn hT_disj).continuousOn
  calc Real.sqrt (∫ z in T_set, ‖uStarH (kelvinGreenTensor d E ν) s w node Q n z -
        uStar (kelvinGreenTensor d E ν) Γ_p Q n z‖ ^ 2 ∂μ)
      ≤ (Real.sqrt (μ.real T_set) + 1) *
          (((d : ℝ) * (d : ℝ) * |C| * M + 1) * h ^ (2 : ℕ)) :=
        sqrt_setIntegral_norm_sq_le_of_pointwise μ hT_meas hT_fin
          (mul_nonneg (by positivity) (sq_nonneg _)) hcont hpt
    _ = ((Real.sqrt (μ.real T_set) + 1) * ((d : ℝ) * (d : ℝ) * |C| * M + 1)) * h ^ (2 : ℕ) := by
        ring

private lemma paper_three_sub_eq_half {ι : Type*} (E ν : ℝ) {Γ_p : Set (Euc 3)}
    {Q : Euc 3 → ℝ} {n : Euc 3 → Euc 3} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc 3}
    (z : Euc 3) :
    uStarH (paperGreenTensor 3 E ν) s w node Q n z -
      uStar (paperGreenTensor 3 E ν) Γ_p Q n z = (1 / 2 : ℝ) •
      (uStarH (kelvinGreenTensor 3 E ν) s w node Q n z -
        uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z) := by
  simp only [uStarH_apply, uStar_apply, paperGreenTensor_three_eq_half_kelvin,
    smul_apply, smul_comm _ (1 / 2 : ℝ), ← Finset.smul_sum, integral_smul, ← smul_sub]

private lemma paper_three_L2_of_kelvin {ι : Type*} (E ν : ℝ) {Γ_p S : Set (Euc 3)}
    {Q : Euc 3 → ℝ} {n : Euc 3 → Euc 3} {s : Finset ι} {w : ι → ℝ} {node : ι → Euc 3}
    {μ : Measure (Euc 3)} {C_L2 h : ℝ} (hC_L2 : 0 < C_L2)
    (hL2 : Real.sqrt (∫ z in S, ‖uStarH (kelvinGreenTensor 3 E ν) s w node Q n z -
      uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2 ∂μ) ≤ C_L2 * h ^ (2 : ℕ)) :
    Real.sqrt (∫ z in S, ‖uStarH (paperGreenTensor 3 E ν) s w node Q n z -
      uStar (paperGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2 ∂μ) ≤ C_L2 * h ^ (2 : ℕ) := by
  simp_rw [paper_three_sub_eq_half, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * Real.sqrt (∫ z in S, ‖uStarH (kelvinGreenTensor 3 E ν) s w node Q n z -
        uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2 ∂μ)
      ≤ (1 / 2 : ℝ) * (C_L2 * h ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hL2 (by norm_num)
    _ ≤ C_L2 * h ^ (2 : ℕ) := by nlinarith [sq_nonneg h]

/-- Second-order ($r = 2$) specialization of Proposition 1 (`kelvinGreenTensor`) to 2D composite
polygonal midpoint quadrature. -/
theorem proposition1_uStar_polygonMidpoint_kelvinGreenTensor
    (E ν : ℝ) {Ω Γ_p U : Set (EuclideanSpace ℝ (Fin 2))} {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₂ > 0, ∃ Cbar > 0, ∀ (m : ℕ) (hm : 0 < m) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
      (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      x (Fin.last m) = x 0 → (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩ segment ℝ (x j.castSucc) (x j.succ)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 2), ‖nj‖ ≤ 1 ∧
        n ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) = nj ∧
        ∀ᵐ y ∂(μHE[1]).restrict (segment ℝ (x j.castSucc) (x j.succ)), n y = nj) →
      (∀ z ∈ omegaDelta Ω Γ_p δ,
        ‖uStarH (kelvinGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (kelvinGreenTensor 2 E ν) Γ_p Q n z‖ ≤ C₂ * (polygonMeshSize hm x) ^ (2 : ℕ)) ∧
      Real.sqrt (∫ z in omegaDelta Ω Γ_p δ,
        ‖uStarH (kelvinGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (kelvinGreenTensor 2 E ν) Γ_p Q n z‖ ^ 2) ≤
        Cbar * (polygonMeshSize hm x) ^ (2 : ℕ) := by
  obtain ⟨C, _, hquad⟩ := exists_isForceQuadratureOrder_polygonMidpoint hU hΓ_comp hΓU hQ
  obtain ⟨_, _, _, _, M, hM0, hM⟩ := exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν 2
    (isCompact_closure_omegaDelta hΩ_bdd Γ_p δ) hΓ_comp (disjoint_closure_omegaDelta Ω Γ_p hδ)
  let C₂ : ℝ := (2 : ℝ) * (2 : ℝ) * |C| * M + 1
  let Cbar : ℝ := (Real.sqrt (volume.real (omegaDelta Ω Γ_p δ)) + 1) * C₂
  refine ⟨C₂, by positivity, Cbar, by positivity, fun m hm x n hx_closed hcover hdisj hn ↦ ?_⟩
  have hQn : IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[2 - 1] :=
    integrableOn_polygon_of_ae_const (hQ.continuousOn.mono hΓU) x hcover fun j ↦ by
      obtain ⟨nj, _, _, hnj⟩ := hn j; exact ⟨nj, hnj⟩
  have hq := hquad m hm x n hx_closed hcover hdisj hn
  have hpt : ∀ z ∈ omegaDelta Ω Γ_p δ,
      ‖uStarH (kelvinGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
        (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
        uStar (kelvinGreenTensor 2 E ν) Γ_p Q n z‖ ≤ C₂ * (polygonMeshSize hm x) ^ (2 : ℕ) :=
    fun z hz ↦ norm_uStarH_sub_uStar_le_of_quadrature_two
      (contDiffOn_kelvinGreenTensor_offDiag 2 E ν) hΓ_comp hQn
      (disjoint_closure_omegaDelta Ω Γ_p hδ) hM0
      (fun w hw k' hk' y hy ↦ ((hM w hw).2.2 k' hk' y hy).1) hq (subset_closure hz)
  exact ⟨hpt, kelvin_set_L2_of_quadrature_two E ν volume hΓ_comp hQn
    (measurableSet_omegaDelta hΩ_open.measurableSet Γ_p δ)
    (disjoint_omegaDelta_of_nonneg Ω Γ_p hδ.le)
    ((hΩ_bdd.subset (omegaDelta_subset Ω Γ_p δ)).measure_lt_top) hM0 hpt hq⟩

/-- Second-order ($r = 2$) specialization of Proposition 1 (`paperGreenTensor`) to 2D composite
polygonal midpoint quadrature. -/
theorem proposition1_uStar_polygonMidpoint_paperGreenTensor
    (E ν : ℝ) {Ω Γ_p U : Set (EuclideanSpace ℝ (Fin 2))} {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₂ > 0, ∃ Cbar > 0, ∀ (m : ℕ) (hm : 0 < m) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
      (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      x (Fin.last m) = x 0 → (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩ segment ℝ (x j.castSucc) (x j.succ)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 2), ‖nj‖ ≤ 1 ∧
        n ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) = nj ∧
        ∀ᵐ y ∂(μHE[1]).restrict (segment ℝ (x j.castSucc) (x j.succ)), n y = nj) →
      (∀ z ∈ omegaDelta Ω Γ_p δ,
        ‖uStarH (paperGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (paperGreenTensor 2 E ν) Γ_p Q n z‖ ≤ C₂ * (polygonMeshSize hm x) ^ (2 : ℕ)) ∧
      Real.sqrt (∫ z in omegaDelta Ω Γ_p δ,
        ‖uStarH (paperGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (paperGreenTensor 2 E ν) Γ_p Q n z‖ ^ 2) ≤
        Cbar * (polygonMeshSize hm x) ^ (2 : ℕ) := by
  obtain ⟨C₂, hC₂, Cbar, hCbar, hmain⟩ :=
    proposition1_uStar_polygonMidpoint_kelvinGreenTensor E ν hΩ_open hΩ_bdd hU hΓ_comp hΓU hQ hδ
  refine ⟨C₂, hC₂, Cbar, hCbar, fun m hm x n hx_closed hcover hdisj hn ↦ ?_⟩
  simp_rw [uStarH_apply, uStar_apply, paperGreenTensor_two_eq_kelvin]
  simpa only [uStarH_apply, uStar_apply] using hmain m hm x n hx_closed hcover hdisj hn

/-- Second-order ($r = 2$) specialization of Proposition 1 (`kelvinGreenTensor`) to 3D composite
triangulated centroid quadrature. -/
theorem proposition1_uStar_triangleCentroid_kelvinGreenTensor
    (E ν : ℝ) {Ω Γ_p U : Set (EuclideanSpace ℝ (Fin 3))} {Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₂ > 0, ∃ Cbar > 0, ∀ (m : ℕ) (hm : 0 < m)
      (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩ triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 3), ‖nj‖ ≤ 1 ∧
        n (triangleCentroid (v₁ j) (v₂ j) (v₃ j)) = nj ∧
        ∀ᵐ y ∂(μHE[2]).restrict (triangleElem (v₁ j) (v₂ j) (v₃ j)), n y = nj) →
      (∀ z ∈ omegaDelta Ω Γ_p δ,
        ‖uStarH (kelvinGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z‖ ≤
          C₂ * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ)) ∧
      Real.sqrt (∫ z in omegaDelta Ω Γ_p δ,
        ‖uStarH (kelvinGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2) ≤
        Cbar * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) := by
  obtain ⟨C, _, hquad⟩ := exists_isForceQuadratureOrder_triangleCentroid hU hΓ_comp hΓU hQ
  obtain ⟨_, _, _, _, M, hM0, hM⟩ := exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν 2
    (isCompact_closure_omegaDelta hΩ_bdd Γ_p δ) hΓ_comp (disjoint_closure_omegaDelta Ω Γ_p hδ)
  let C₂ : ℝ := (3 : ℝ) * (3 : ℝ) * |C| * M + 1
  let Cbar : ℝ := (Real.sqrt (volume.real (omegaDelta Ω Γ_p δ)) + 1) * C₂
  refine ⟨C₂, by positivity, Cbar, by positivity, fun m hm v₁ v₂ v₃ n hcover hdisj hn ↦ ?_⟩
  have hQn : IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[3 - 1] :=
    integrableOn_triangulation_of_ae_const (hQ.continuousOn.mono hΓU) v₁ v₂ v₃ hcover fun j ↦ by
      obtain ⟨nj, _, _, hnj⟩ := hn j; exact ⟨nj, hnj⟩
  have hq := hquad m hm v₁ v₂ v₃ n hcover hdisj hn
  have hpt : ∀ z ∈ omegaDelta Ω Γ_p δ,
      ‖uStarH (kelvinGreenTensor 3 E ν) Finset.univ
        (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
        (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
        uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z‖ ≤
        C₂ * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) :=
    fun z hz ↦ norm_uStarH_sub_uStar_le_of_quadrature_two
      (contDiffOn_kelvinGreenTensor_offDiag 3 E ν) hΓ_comp hQn
      (disjoint_closure_omegaDelta Ω Γ_p hδ) hM0
      (fun w hw k' hk' y hy ↦ ((hM w hw).2.2 k' hk' y hy).1) hq (subset_closure hz)
  exact ⟨hpt, kelvin_set_L2_of_quadrature_two E ν volume hΓ_comp hQn
    (measurableSet_omegaDelta hΩ_open.measurableSet Γ_p δ)
    (disjoint_omegaDelta_of_nonneg Ω Γ_p hδ.le)
    ((hΩ_bdd.subset (omegaDelta_subset Ω Γ_p δ)).measure_lt_top) hM0 hpt hq⟩

/-- Second-order ($r = 2$) specialization of Proposition 1 (`paperGreenTensor`) to 3D composite
triangulated centroid quadrature. -/
theorem proposition1_uStar_triangleCentroid_paperGreenTensor
    (E ν : ℝ) {Ω Γ_p U : Set (EuclideanSpace ℝ (Fin 3))} {Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₂ > 0, ∃ Cbar > 0, ∀ (m : ℕ) (hm : 0 < m)
      (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩ triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 3), ‖nj‖ ≤ 1 ∧
        n (triangleCentroid (v₁ j) (v₂ j) (v₃ j)) = nj ∧
        ∀ᵐ y ∂(μHE[2]).restrict (triangleElem (v₁ j) (v₂ j) (v₃ j)), n y = nj) →
      (∀ z ∈ omegaDelta Ω Γ_p δ,
        ‖uStarH (paperGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (paperGreenTensor 3 E ν) Γ_p Q n z‖ ≤
          C₂ * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ)) ∧
      Real.sqrt (∫ z in omegaDelta Ω Γ_p δ,
        ‖uStarH (paperGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (paperGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2) ≤
        Cbar * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) := by
  obtain ⟨C₂, hC₂, Cbar, hCbar, hmain⟩ :=
    proposition1_uStar_triangleCentroid_kelvinGreenTensor E ν hΩ_open hΩ_bdd hU hΓ_comp hΓU hQ hδ
  refine ⟨C₂, hC₂, Cbar, hCbar, fun m hm v₁ v₂ v₃ n hcover hdisj hn ↦ ?_⟩
  obtain ⟨hpt_k, hL2_k⟩ := hmain m hm v₁ v₂ v₃ n hcover hdisj hn
  refine ⟨fun z hz ↦ ?_, paper_three_L2_of_kelvin E ν hCbar hL2_k⟩
  rw [paper_three_sub_eq_half, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * ‖_‖ ≤ (1 / 2 : ℝ) * (C₂ * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left (hpt_k z hz) (by norm_num)
    _ ≤ C₂ * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (triangulationMeshSize hm v₁ v₂ v₃)]

/-- Second-order ($r = 2$) specialization of Proposition 2 (`kelvinGreenTensor`) to 2D composite
polygonal midpoint quadrature. -/
theorem proposition2_uStar_polygonMidpoint_kelvinGreenTensor
    (E ν : ℝ) {Γ_p U S Γ_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ} (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p)
    (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) (hS_cpt : IsCompact S)
    (hS_disj : Disjoint S Γ_p) (hS_fin : μHE[2 - 1] S < ⊤) (hΓt_cpt : IsCompact Γ_tilde)
    (hΓt_disj : Disjoint Γ_tilde Γ_p) (hΓt_fin : μHE[1] Γ_tilde < ⊤) :
    ∃ C_S > 0, ∃ C_tilde > 0, ∀ (m : ℕ) (hm : 0 < m)
      (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
      (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      x (Fin.last m) = x 0 → (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩ segment ℝ (x j.castSucc) (x j.succ)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 2), ‖nj‖ ≤ 1 ∧
        n ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) = nj ∧
        ∀ᵐ y ∂(μHE[1]).restrict (segment ℝ (x j.castSucc) (x j.succ)), n y = nj) →
      Real.sqrt (∫ z in S,
        ‖uStarH (kelvinGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (kelvinGreenTensor 2 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[2 - 1]) ≤
        C_S * (polygonMeshSize hm x) ^ (2 : ℕ) ∧
      Real.sqrt (∫ z in Γ_tilde,
        ‖uStarH (kelvinGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (kelvinGreenTensor 2 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[1]) ≤
        C_tilde * (polygonMeshSize hm x) ^ (2 : ℕ) := by
  obtain ⟨C, _, hquad⟩ := exists_isForceQuadratureOrder_polygonMidpoint hU hΓ_comp hΓU hQ
  obtain ⟨_, _, _, _, M_S, hMS0, hMS⟩ :=
    exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν 2 hS_cpt hΓ_comp hS_disj
  obtain ⟨_, _, _, _, M_Γt, hMΓt0, hMΓt⟩ :=
    exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν 2 hΓt_cpt hΓ_comp hΓt_disj
  let C_S : ℝ := (Real.sqrt ((μHE[2 - 1]).real S) + 1) * ((2 : ℝ) * (2 : ℝ) * |C| * M_S + 1)
  let C_tilde : ℝ :=
    (Real.sqrt ((μHE[1]).real Γ_tilde) + 1) * ((2 : ℝ) * (2 : ℝ) * |C| * M_Γt + 1)
  refine ⟨C_S, by positivity, C_tilde, by positivity, fun m hm x n hx_closed hcover hdisj hn ↦ ?_⟩
  have hQn : IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[2 - 1] :=
    integrableOn_polygon_of_ae_const (hQ.continuousOn.mono hΓU) x hcover fun j ↦ by
      obtain ⟨nj, _, _, hnj⟩ := hn j; exact ⟨nj, hnj⟩
  have hq := hquad m hm x n hx_closed hcover hdisj hn
  exact ⟨kelvin_set_L2_of_quadrature_two E ν μHE[2 - 1] hΓ_comp hQn hS_cpt.measurableSet
      hS_disj hS_fin hMS0 (fun z hz ↦ norm_uStarH_sub_uStar_le_of_quadrature_two
        (contDiffOn_kelvinGreenTensor_offDiag 2 E ν) hΓ_comp hQn hS_disj hMS0
        (fun w hw k' hk' y hy ↦ ((hMS w hw).2.2 k' hk' y hy).1) hq hz) hq,
    kelvin_set_L2_of_quadrature_two E ν μHE[1] hΓ_comp hQn hΓt_cpt.measurableSet
      hΓt_disj hΓt_fin hMΓt0 (fun z hz ↦ norm_uStarH_sub_uStar_le_of_quadrature_two
        (contDiffOn_kelvinGreenTensor_offDiag 2 E ν) hΓ_comp hQn hΓt_disj hMΓt0
        (fun w hw k' hk' y hy ↦ ((hMΓt w hw).2.2 k' hk' y hy).1) hq hz) hq⟩

/-- Second-order ($r = 2$) specialization of Proposition 2 (`paperGreenTensor`) to 2D composite
polygonal midpoint quadrature. -/
theorem proposition2_uStar_polygonMidpoint_paperGreenTensor
    (E ν : ℝ) {Γ_p U S Γ_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ} (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p)
    (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) (hS_cpt : IsCompact S)
    (hS_disj : Disjoint S Γ_p) (hS_fin : μHE[2 - 1] S < ⊤) (hΓt_cpt : IsCompact Γ_tilde)
    (hΓt_disj : Disjoint Γ_tilde Γ_p) (hΓt_fin : μHE[1] Γ_tilde < ⊤) :
    ∃ C_S > 0, ∃ C_tilde > 0, ∀ (m : ℕ) (hm : 0 < m)
      (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
      (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      x (Fin.last m) = x 0 → (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩ segment ℝ (x j.castSucc) (x j.succ)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 2), ‖nj‖ ≤ 1 ∧
        n ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) = nj ∧
        ∀ᵐ y ∂(μHE[1]).restrict (segment ℝ (x j.castSucc) (x j.succ)), n y = nj) →
      Real.sqrt (∫ z in S,
        ‖uStarH (paperGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (paperGreenTensor 2 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[2 - 1]) ≤
        C_S * (polygonMeshSize hm x) ^ (2 : ℕ) ∧
      Real.sqrt (∫ z in Γ_tilde,
        ‖uStarH (paperGreenTensor 2 E ν) Finset.univ (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
          (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) Q n z -
          uStar (paperGreenTensor 2 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[1]) ≤
        C_tilde * (polygonMeshSize hm x) ^ (2 : ℕ) := by
  obtain ⟨C_S, hC_S, C_tilde, hC_tilde, hmain⟩ :=
    proposition2_uStar_polygonMidpoint_kelvinGreenTensor E ν hU hΓ_comp hΓU hQ
      hS_cpt hS_disj hS_fin hΓt_cpt hΓt_disj hΓt_fin
  refine ⟨C_S, hC_S, C_tilde, hC_tilde, fun m hm x n hx_closed hcover hdisj hn ↦ ?_⟩
  simp_rw [uStarH_apply, uStar_apply, paperGreenTensor_two_eq_kelvin]
  simpa only [uStarH_apply, uStar_apply] using hmain m hm x n hx_closed hcover hdisj hn

/-- Second-order ($r = 2$) specialization of Proposition 2 (`kelvinGreenTensor`) to 3D composite
triangulated centroid quadrature. -/
theorem proposition2_uStar_triangleCentroid_kelvinGreenTensor
    (E ν : ℝ) {Γ_p U S Γ_tilde : Set (EuclideanSpace ℝ (Fin 3))}
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ} (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p)
    (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) (hS_cpt : IsCompact S)
    (hS_disj : Disjoint S Γ_p) (hS_fin : μHE[3 - 1] S < ⊤) (hΓt_cpt : IsCompact Γ_tilde)
    (hΓt_disj : Disjoint Γ_tilde Γ_p) (hΓt_fin : μHE[1] Γ_tilde < ⊤) :
    ∃ C_S > 0, ∃ C_tilde > 0, ∀ (m : ℕ) (hm : 0 < m)
      (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩ triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 3), ‖nj‖ ≤ 1 ∧
        n (triangleCentroid (v₁ j) (v₂ j) (v₃ j)) = nj ∧
        ∀ᵐ y ∂(μHE[2]).restrict (triangleElem (v₁ j) (v₂ j) (v₃ j)), n y = nj) →
      Real.sqrt (∫ z in S,
        ‖uStarH (kelvinGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[3 - 1]) ≤
        C_S * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) ∧
      Real.sqrt (∫ z in Γ_tilde,
        ‖uStarH (kelvinGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (kelvinGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[1]) ≤
        C_tilde * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) := by
  obtain ⟨C, _, hquad⟩ := exists_isForceQuadratureOrder_triangleCentroid hU hΓ_comp hΓU hQ
  obtain ⟨_, _, _, _, M_S, hMS0, hMS⟩ :=
    exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν 2 hS_cpt hΓ_comp hS_disj
  obtain ⟨_, _, _, _, M_Γt, hMΓt0, hMΓt⟩ :=
    exists_uniform_iteratedFDeriv_kelvinGreenTensor_le E ν 2 hΓt_cpt hΓ_comp hΓt_disj
  let C_S : ℝ := (Real.sqrt ((μHE[3 - 1]).real S) + 1) * ((3 : ℝ) * (3 : ℝ) * |C| * M_S + 1)
  let C_tilde : ℝ :=
    (Real.sqrt ((μHE[1]).real Γ_tilde) + 1) * ((3 : ℝ) * (3 : ℝ) * |C| * M_Γt + 1)
  refine ⟨C_S, by positivity, C_tilde, by positivity, fun m hm v₁ v₂ v₃ n hcover hdisj hn ↦ ?_⟩
  have hQn : IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[3 - 1] :=
    integrableOn_triangulation_of_ae_const (hQ.continuousOn.mono hΓU) v₁ v₂ v₃ hcover fun j ↦ by
      obtain ⟨nj, _, _, hnj⟩ := hn j; exact ⟨nj, hnj⟩
  have hq := hquad m hm v₁ v₂ v₃ n hcover hdisj hn
  exact ⟨kelvin_set_L2_of_quadrature_two E ν μHE[3 - 1] hΓ_comp hQn hS_cpt.measurableSet
      hS_disj hS_fin hMS0 (fun z hz ↦ norm_uStarH_sub_uStar_le_of_quadrature_two
        (contDiffOn_kelvinGreenTensor_offDiag 3 E ν) hΓ_comp hQn hS_disj hMS0
        (fun w hw k' hk' y hy ↦ ((hMS w hw).2.2 k' hk' y hy).1) hq hz) hq,
    kelvin_set_L2_of_quadrature_two E ν μHE[1] hΓ_comp hQn hΓt_cpt.measurableSet
      hΓt_disj hΓt_fin hMΓt0 (fun z hz ↦ norm_uStarH_sub_uStar_le_of_quadrature_two
        (contDiffOn_kelvinGreenTensor_offDiag 3 E ν) hΓ_comp hQn hΓt_disj hMΓt0
        (fun w hw k' hk' y hy ↦ ((hMΓt w hw).2.2 k' hk' y hy).1) hq hz) hq⟩

/-- Second-order ($r = 2$) specialization of Proposition 2 (`paperGreenTensor`) to 3D composite
triangulated centroid quadrature. -/
theorem proposition2_uStar_triangleCentroid_paperGreenTensor
    (E ν : ℝ) {Γ_p U S Γ_tilde : Set (EuclideanSpace ℝ (Fin 3))}
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ} (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p)
    (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) (hS_cpt : IsCompact S)
    (hS_disj : Disjoint S Γ_p) (hS_fin : μHE[3 - 1] S < ⊤) (hΓt_cpt : IsCompact Γ_tilde)
    (hΓt_disj : Disjoint Γ_tilde Γ_p) (hΓt_fin : μHE[1] Γ_tilde < ⊤) :
    ∃ C_S > 0, ∃ C_tilde > 0, ∀ (m : ℕ) (hm : 0 < m)
      (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩ triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 3), ‖nj‖ ≤ 1 ∧
        n (triangleCentroid (v₁ j) (v₂ j) (v₃ j)) = nj ∧
        ∀ᵐ y ∂(μHE[2]).restrict (triangleElem (v₁ j) (v₂ j) (v₃ j)), n y = nj) →
      Real.sqrt (∫ z in S,
        ‖uStarH (paperGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (paperGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[3 - 1]) ≤
        C_S * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) ∧
      Real.sqrt (∫ z in Γ_tilde,
        ‖uStarH (paperGreenTensor 3 E ν) Finset.univ
          (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
          (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) Q n z -
          uStar (paperGreenTensor 3 E ν) Γ_p Q n z‖ ^ 2 ∂μHE[1]) ≤
        C_tilde * (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℕ) := by
  obtain ⟨C_S, hC_S, C_tilde, hC_tilde, hmain⟩ :=
    proposition2_uStar_triangleCentroid_kelvinGreenTensor E ν hU hΓ_comp hΓU hQ
      hS_cpt hS_disj hS_fin hΓt_cpt hΓt_disj hΓt_fin
  refine ⟨C_S, hC_S, C_tilde, hC_tilde, fun m hm v₁ v₂ v₃ n hcover hdisj hn ↦ ?_⟩
  obtain ⟨hS_k, hΓt_k⟩ := hmain m hm v₁ v₂ v₃ n hcover hdisj hn
  exact ⟨paper_three_L2_of_kelvin E ν hC_S hS_k, paper_three_L2_of_kelvin E ν hC_tilde hΓt_k⟩

end SecondOrderSpecializations

end Papers.arxiv_2410_10436
