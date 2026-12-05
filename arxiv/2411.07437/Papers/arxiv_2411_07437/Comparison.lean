module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07437.SublinearPDE

import PaperLib.Analysis.PDE.SemilinearHeat.Barriers
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Parabolic Comparison Principles, Classical Uniqueness, and Sandwich Bounds for $[F(p)]$

This module establishes the weak and strong parabolic comparison principles, uniqueness of
classical solutions, the spatially homogeneous upper ODE barrier, and the strict interior sandwich
bounds for the one-dimensional sublinear Fujita evolution problem $[F(p)]$ studied in Needham and
Meyer (`arXiv:2411.07437v1`):
$$u_t - u_{xx} = [u^p]^+, \qquad 0 < p < 1, \qquad u_0 \in K^+(\mathbb{R}).$$

## Main declarations

* `Papers.«arxiv-2411.07437».supersol_slab_nonneg`, `Papers.«arxiv-2411.07437».supersol_slab_pos`,
  `Papers.«arxiv-2411.07437».homogeneousSublinearState_le_of_supersol_slab`: nonnegativity, strict
  interior positivity, and the universal homogeneous state lower bound
  $((1 - p)(t - t_0))^{1 / (1 - p)} \le v(x, t)$ for nontrivial nonnegative supersolutions.
* `Papers.«arxiv-2411.07437».weak_comparison_sublinear_slab`,
  `Papers.«arxiv-2411.07437».weak_comparison_sublinearFujita`,
  `Papers.«arxiv-2411.07437».le_of_isSublinearFujitaSubsol`,
  `Papers.«arxiv-2411.07437».le_of_isSublinearFujitaSupersol`,
  `Papers.«arxiv-2411.07437».le_of_isSublinearFujitaSubsolFrom`,
  `Papers.«arxiv-2411.07437».le_of_isSublinearFujitaSupersolFrom`: weak parabolic comparison for
  $[F(p)]$ on $\overline{D}_T$ and shifted slabs $\mathbb{R} \times [t_0, T]$.
* `Papers.«arxiv-2411.07437».strong_comparison_sublinear_slab_of_ne_initial`,
  `Papers.«arxiv-2411.07437».strong_comparison_sublinear_slab_of_eq_at`,
  `Papers.«arxiv-2411.07437».strong_comparison_sublinearFujita_of_ne_initial`,
  `Papers.«arxiv-2411.07437».strong_comparison_sublinearFujita_of_eq_at`: strong parabolic
  comparison for $[F(p)]$.
* `Papers.«arxiv-2411.07437».eq_of_isSublinearFujitaSolSlab`,
  `Papers.«arxiv-2411.07437».eq_of_isSublinearFujitaGlobalSol`: uniqueness of classical solutions
  on $\overline{D}_T$ and $\overline{D}_\infty$.
* `Papers.«arxiv-2411.07437».upperODEBarrier`,
  `Papers.«arxiv-2411.07437».homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».lt_upperODEBarrier_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».mem_Ioo_of_isSublinearFujitaGlobalSol`: spatially homogeneous upper
  ODE barrier and strict sandwich inequalities on $D_\infty$.

## Source correspondence

* `\label{thm1.1}` (items 1, 2, 4): `eq_of_isSublinearFujitaSolSlab`,
  `eq_of_isSublinearFujitaGlobalSol`, `upperODEBarrier`,
  `homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol`,
  `lt_upperODEBarrier_of_isSublinearFujitaGlobalSol`, `mem_Ioo_of_isSublinearFujitaGlobalSol`,
  `weak_comparison_sublinear_slab`, `weak_comparison_sublinearFujita`,
  `le_of_isSublinearFujitaSubsol`, `le_of_isSublinearFujitaSupersol`,
  `le_of_isSublinearFujitaSubsolFrom`, `le_of_isSublinearFujitaSupersolFrom`,
  `strong_comparison_sublinear_slab_of_ne_initial`, `strong_comparison_sublinear_slab_of_eq_at`,
  `strong_comparison_sublinearFujita_of_ne_initial`,
  `strong_comparison_sublinearFujita_of_eq_at`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open MeasureTheory Real Set Filter Topology InnerProductSpace Laplacian TauCeti.PDE
open scoped ContDiff Convolution Interval NNReal

/-! ### 1. Universal Supersolution Lower Bound and Parabolic Comparison -/

section Comparison

private lemma laplacian_eq_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    Δ f x = deriv (deriv f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ deriv (deriv f) x := by
  rw [← laplacian_eq_deriv_deriv]
  by_contra hlt
  exact TauCeti.not_isLocalMin_of_laplacian_neg hf (not_le.mp hlt) hmin

private lemma deriv_deriv_sub_of_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun y ↦ f y - g y)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have hd1 : deriv (fun y ↦ f y - g y) = fun y ↦ deriv f y - deriv g y :=
    funext fun y ↦ deriv_sub (hf.differentiable (by decide) y) (hg.differentiable (by decide) y)
  rw [hd1]
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hg1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg)).2.2
  exact deriv_sub (hf1.differentiable one_ne_zero x) (hg1.differentiable one_ne_zero x)

private lemma continuous_slice_of_slab {t₀ T s : ℝ} {z : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry z) (parabolicSlabClosed t₀ T)) (hs : s ∈ Icc t₀ T) :
    Continuous (fun y ↦ z y s) := by
  rw [parabolicSlabClosed_def] at hcont
  exact continuousOn_univ.mp (hcont.comp (continuousOn_id.prodMk continuousOn_const)
    fun y _ ↦ ⟨mem_univ y, hs⟩)

private lemma sub_pde_le_of_subsol_supersol {p t₀ T : ℝ} {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearPDESubsolSlab p t₀ T u_sub)
    (hsup : IsSublinearPDESupersolSlab p t₀ T u_sup) :
    ∀ x, ∀ t ∈ Ioo t₀ T,
      deriv (fun s ↦ u_sub x s - u_sup x s) t -
        deriv (deriv (fun y ↦ u_sub y t - u_sup y t)) x ≤
        sublinearReaction p (u_sub x t) - sublinearReaction p (u_sup x t) := by
  rw [isSublinearPDESubsolSlab_def] at hsub
  rw [isSublinearPDESupersolSlab_def] at hsup
  obtain ⟨_, hreg_sub, _, hpde_sub⟩ := hsub
  obtain ⟨_, hreg_sup, _, hpde_sup⟩ := hsup
  intro x t ht
  have h1 := hpde_sub x t (Ioo_subset_Ioc_self ht)
  have h2 := hpde_sup x t (Ioo_subset_Ioc_self ht)
  rw [sublinearFujitaOpSlab_eq_of_mem_Ioo u_sub x ht, sublinearFujitaOp_def] at h1
  rw [sublinearFujitaOpSlab_eq_of_mem_Ioo u_sup x ht, sublinearFujitaOp_def] at h2
  have hdt := deriv_fun_sub
    (hreg_sub.differentiableAt_time x ht) (hreg_sup.differentiableAt_time x ht)
  have hdxx := deriv_deriv_sub_of_contDiff
    (hreg_sub.contDiff_space (Ioo_subset_Ioc_self ht))
    (hreg_sup.contDiff_space (Ioo_subset_Ioc_self ht)) x
  linarith

/-- Any bounded superharmonic function $z$ on $\mathbb{R} \times [t_0, T]$ with
$z(\cdot, t_0) \ge 0$ lies above the Cauchy heat potential of $y \mapsto \min(z(y, t_0), 1)$. -/
private lemma heatCauchyPotential_min_one_le_of_superharmonic_slab {t₀ T : ℝ} (hT : t₀ < T)
    {z : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry z) (parabolicSlabClosed t₀ T))
    (hbdd : IsBoundedOnSlab t₀ T z)
    (hcd : ∀ t ∈ Ioo t₀ T, ContDiff ℝ 2 (fun y ↦ z y t))
    (hdt : ∀ x, ∀ t ∈ Ioo t₀ T, DifferentiableAt ℝ (z x) t)
    (hsup : ∀ x, ∀ t ∈ Ioo t₀ T, 0 ≤ deriv (z x) t - deriv (deriv (fun y ↦ z y t)) x)
    (hinit : ∀ x, 0 ≤ z x t₀) :
    ∀ x, ∀ t ∈ Icc t₀ T,
      TauCeti.heatCauchyPotential (fun y ↦ min (z y t₀) 1) (t - t₀) x ≤ z x t := by
  set g : ℝ → ℝ := fun y ↦ min (z y t₀) 1
  have hg_cont : Continuous g := (continuous_slice_of_slab hcont ⟨le_rfl, hT.le⟩).min
    continuous_const
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ le_min (hinit y) zero_le_one
  have hg_norm : ∀ y, ‖g y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]; exact min_le_right _ _
  set H : ℝ → ℝ → ℝ := fun x t ↦ TauCeti.heatCauchyPotential g (t - t₀) x
  have hH_cont : Continuous (Function.uncurry H) :=
    (TauCeti.continuous_heatCauchyPotential hg_cont hg_norm).comp
      ((continuous_snd.sub continuous_const).prodMk continuous_fst)
  rw [isBoundedOnSlab_def] at hbdd
  obtain ⟨Mz, hMz⟩ := hbdd
  have hle := le_zero_of_sub_heat_le_zero_slab (w := fun x t ↦ H x t - z x t) hT
    (hH_cont.continuousOn.sub hcont)
    ⟨1 + max Mz 0, fun x t ht ↦ by
      have h1 : H x t ≤ 1 := (le_abs_self _).trans
        (by simpa [H, Real.norm_eq_abs] using
          TauCeti.norm_heatCauchyPotential_le hg_norm (t - t₀) x)
      have h2 : -z x t ≤ max Mz 0 := (neg_le_abs _).trans ((hMz x t ht).trans (le_max_left _ _))
      linarith⟩
    (fun t ht x ↦ by
      have hcd_H : ContDiff ℝ ∞ (fun y ↦ H y t) := by
        change ContDiff ℝ ∞ (TauCeti.heatCauchyPotential g (t - t₀))
        rw [TauCeti.heatCauchyPotential_eq_convolution_fun g (sub_pos.mpr ht.1)]
        exact TauCeti.contDiff_heatKernel_convolution (sub_pos.mpr ht.1) (ae_of_all _ hg_norm)
      exact ((hcd_H.of_le (by norm_cast)).sub (hcd t ht)).contDiffAt)
    (fun t ht x ↦ by
      have hda_H := (TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (E := ℝ) (F := ℝ) (ae_of_all _ hg_norm)
        (sub_pos.mpr ht.1) x).scomp t ((hasDerivAt_id t).sub_const t₀)
      exact hda_H.differentiableAt.sub (hdt x t ht))
    (fun x t ht ↦ by
      have hτ : 0 < t - t₀ := sub_pos.mpr ht.1
      have hda_H : HasDerivAt (H x) (deriv (deriv (fun y ↦ H y t)) x) t := by
        have h1 := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
          (E := ℝ) (F := ℝ) (ae_of_all _ hg_norm) hτ x
        rw [laplacian_eq_deriv_deriv] at h1
        exact (h1.scomp t ((hasDerivAt_id t).sub_const t₀)).congr_deriv (one_smul ℝ _)
      have hcd_H : ContDiff ℝ 2 (fun y ↦ H y t) := by
        change ContDiff ℝ 2 (TauCeti.heatCauchyPotential g (t - t₀))
        rw [TauCeti.heatCauchyPotential_eq_convolution_fun g hτ]
        exact (TauCeti.contDiff_heatKernel_convolution hτ (ae_of_all _ hg_norm)).of_le
          (by norm_cast)
      rw [deriv_fun_sub hda_H.differentiableAt (hdt x t ht), hda_H.deriv,
        deriv_deriv_sub_of_contDiff hcd_H (hcd t ht) x]
      linarith [hsup x t ht])
    (fun x ↦ by
      simp only [H, sub_self, TauCeti.heatCauchyPotential_zero, g]
      linarith [min_le_left (z x t₀) 1])
  exact fun x t ht ↦ sub_nonpos.mp (hle x t ht)

private lemma deriv_sub_uxx_nonneg_of_supersol {p t₀ T : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsSublinearPDESupersolSlab p t₀ T v) :
    ∀ x, ∀ t ∈ Ioo t₀ T, 0 ≤ deriv (v x) t - deriv (deriv (fun y ↦ v y t)) x := by
  rw [isSublinearPDESupersolSlab_def] at hv
  obtain ⟨_, _, _, hpde⟩ := hv
  intro x t ht
  have h1 := hpde x t (Ioo_subset_Ioc_self ht)
  rw [sublinearFujitaOpSlab_eq_of_mem_Ioo v x ht, sublinearFujitaOp_def] at h1
  linarith [sublinearReaction_nonneg p (v x t)]

/-- **Nonnegativity of supersolutions.** Any supersolution $v$ on $\mathbb{R} \times [t_0, T]$ with
$v(\cdot, t_0) \ge 0$ satisfies $v(x, t) \ge 0$ on $\mathbb{R} \times [t_0, T]$. -/
theorem supersol_slab_nonneg {p t₀ T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsSublinearPDESupersolSlab p t₀ T v) (hinit : ∀ x, 0 ≤ v x t₀) :
    ∀ x, ∀ t ∈ Icc t₀ T, 0 ≤ v x t := by
  have hsup := deriv_sub_uxx_nonneg_of_supersol hv
  rw [isSublinearPDESupersolSlab_def] at hv
  obtain ⟨hT, hreg, hbdd, _⟩ := hv
  intro x t ht
  exact (heatCauchyPotential_nonneg (fun y ↦ le_min (hinit y) zero_le_one) (t - t₀) x).trans
    (heatCauchyPotential_min_one_le_of_superharmonic_slab hT hreg.continuousOn hbdd
      (fun s hs ↦ hreg.contDiff_space (Ioo_subset_Ioc_self hs))
      (fun y s hs ↦ hreg.differentiableAt_time y hs) hsup hinit x t ht)

/-- **Strict positivity of nontrivial nonnegative supersolutions.** If $v$ is a supersolution on
$\mathbb{R} \times [t_0, T]$ with $v(\cdot, t_0) \ge 0$ and $v(x_0, t_0) > 0$ for some $x_0$, then
$v(x, t) > 0$ for all $x \in \mathbb{R}$ and $t \in (t_0, T]$. -/
theorem supersol_slab_pos {p t₀ T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsSublinearPDESupersolSlab p t₀ T v)
    (hinit : ∀ x, 0 ≤ v x t₀) (hpos : ∃ x₀, 0 < v x₀ t₀) :
    ∀ x, ∀ t ∈ Ioc t₀ T, 0 < v x t := by
  have hsup := deriv_sub_uxx_nonneg_of_supersol hv
  rw [isSublinearPDESupersolSlab_def] at hv
  obtain ⟨hT, hreg, hbdd, _⟩ := hv
  obtain ⟨x₀, hx₀⟩ := hpos
  have hg_cont : Continuous (fun y ↦ min (v y t₀) 1) :=
    (continuous_slice_of_slab hreg.continuousOn ⟨le_rfl, hT.le⟩).min continuous_const
  intro x t ht
  have hle := heatCauchyPotential_min_one_le_of_superharmonic_slab hT hreg.continuousOn hbdd
    (fun s hs ↦ hreg.contDiff_space (Ioo_subset_Ioc_self hs))
    (fun y s hs ↦ hreg.differentiableAt_time y hs) hsup hinit x t (Ioc_subset_Icc_self ht)
  exact (heatCauchyPotential_pos_of_continuous_of_exists_pos (M := 1) hg_cont
    (fun y ↦ by rw [abs_of_nonneg (le_min (hinit y) zero_le_one)]; exact min_le_right _ _)
    (fun y ↦ le_min (hinit y) zero_le_one) ⟨x₀, lt_min hx₀ zero_lt_one⟩
    (sub_pos.mpr ht.1) x).trans_le hle

/-- Cosine barrier computation for the universal homogeneous lower bound. -/
private lemma cosine_barrier_strict_subsol {p t₁ s₀ T t₀ θ ε R xstar : ℝ}
    (hp₁ : p < 1) (ht₁ : t₀ < t₁) (hs₀ : s₀ < T)
    (hθ : θ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1) (hR : 0 < R)
    (hR_small : (Real.pi / (2 * R)) ^ 2 * ((1 - p) * (T - t₀) + 1) < 1 - θ) :
    let S : ℝ → ℝ := fun s ↦ θ * (1 - p) * (s - t₁) + ε ^ (1 - p)
    let A : ℝ → ℝ := fun s ↦ S s ^ (1 / (1 - p))
    let c : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * (x - xstar) / (2 * R))
    let ψ : ℝ → ℝ → ℝ := fun x s ↦ A s * c x
    ∀ x ∈ Ioo (xstar - R) (xstar + R), ∀ s ∈ Icc t₁ s₀,
      HasDerivAt (ψ x) (θ * A s ^ p * c x) s ∧
      ContDiff ℝ 2 (fun y ↦ ψ y s) ∧
      deriv (ψ x) s - deriv (deriv (fun y ↦ ψ y s)) x - sublinearReaction p (ψ x s) < 0 := by
  intro S A c ψ x hx s hs
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hS_pos : 0 < S s := by
    have h1 : 0 ≤ θ * (1 - p) * (s - t₁) :=
      mul_nonneg (mul_nonneg hθ.1.le h1p.le) (sub_nonneg.mpr hs.1)
    linarith [Real.rpow_pos_of_pos hε.1 (1 - p)]
  have hS_le : S s ≤ (1 - p) * (T - t₀) + 1 := by
    have h1 : θ * ((1 - p) * (s - t₁)) ≤ (1 - p) * (s - t₁) :=
      mul_le_of_le_one_left (mul_nonneg h1p.le (sub_nonneg.mpr hs.1)) hθ.2.le
    rw [← mul_assoc] at h1
    have h2 : (1 - p) * (s - t₁) ≤ (1 - p) * (T - t₀) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) h1p.le
    have h3 : ε ^ (1 - p) ≤ 1 := Real.rpow_le_one hε.1.le hε.2.le h1p.le
    linarith
  have hA_pos : 0 < A s := Real.rpow_pos_of_pos hS_pos _
  have hAp : A s ^ p = S s ^ (p / (1 - p)) := by
    dsimp only [A]; rw [← Real.rpow_mul hS_pos.le, one_div_mul_eq_div]
  have hAS : A s = A s ^ p * S s := by
    rw [hAp, ← Real.rpow_add_one hS_pos.ne']
    dsimp only [A]; congr 1; field_simp [h1p.ne']; ring
  have hA_da : HasDerivAt A (θ * A s ^ p) s := by
    have hS_da : HasDerivAt S (θ * (1 - p)) s := by
      dsimp only [S]
      simpa using (((hasDerivAt_id s).sub_const t₁).const_mul (θ * (1 - p))).add_const (ε ^ (1 - p))
    refine (hS_da.rpow_const (Or.inl hS_pos.ne')).congr_deriv ?_
    rw [hAp, show 1 / (1 - p) - 1 = p / (1 - p) by field_simp [h1p.ne']; ring]
    field_simp [h1p.ne']
  have hψ_da : HasDerivAt (ψ x) (θ * A s ^ p * c x) s := by
    simpa [ψ, mul_assoc] using hA_da.mul_const (c x)
  set lam : ℝ := Real.pi / (2 * R)
  have hc_d1 : ∀ y, HasDerivAt c (-lam * Real.sin (lam * (y - xstar))) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ Real.pi * (z - xstar) / (2 * R)) lam y := by
      simpa [lam, mul_div_assoc] using
        (((hasDerivAt_id y).sub_const xstar).const_mul Real.pi).div_const (2 * R)
    have harg : Real.pi * (y - xstar) / (2 * R) = lam * (y - xstar) := by
      simp only [lam]; ring
    refine ((Real.hasDerivAt_cos _).comp y hlin).congr_deriv ?_
    rw [harg]; ring
  have hc_d2 : HasDerivAt (deriv c) (-lam ^ 2 * c x) x := by
    rw [show deriv c = fun y ↦ -lam * Real.sin (lam * (y - xstar)) from
      funext fun y ↦ (hc_d1 y).deriv]
    have hlin : HasDerivAt (fun z ↦ lam * (z - xstar)) lam x := by
      simpa using ((hasDerivAt_id x).sub_const xstar).const_mul lam
    have harg : Real.pi * (x - xstar) / (2 * R) = lam * (x - xstar) := by
      simp only [lam]; ring
    refine (((Real.hasDerivAt_sin (lam * (x - xstar))).comp x hlin).const_mul (-lam)).congr_deriv ?_
    simp only [c, harg]; ring
  have hψ_cd : ContDiff ℝ 2 (fun y ↦ ψ y s) :=
    contDiff_const.mul (Real.contDiff_cos.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _))
  have hψ_d2 : deriv (deriv (fun y ↦ ψ y s)) x = -lam ^ 2 * ψ x s := by
    have hd1 : deriv (fun y ↦ ψ y s) = fun y ↦ A s * deriv c y :=
      funext fun y ↦ by rw [show (fun z ↦ ψ z s) = fun z ↦ A s * c z from rfl,
        ((hc_d1 y).const_mul (A s)).deriv, (hc_d1 y).deriv]
    rw [hd1, (hc_d2.const_mul (A s)).deriv]
    simp only [ψ]; ring
  have hcx_pos : 0 < c x := by
    apply Real.cos_pos_of_mem_Ioo
    have hR2 : 0 < 2 * R := by positivity
    constructor
    · rw [lt_div_iff₀ hR2]; nlinarith [Real.pi_pos, hx.1]
    · rw [div_lt_iff₀ hR2]; nlinarith [Real.pi_pos, hx.2]
  have hcx_p : c x ≤ c x ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hcx_pos (Real.cos_le_one _) hp₁.le
  have hreact : sublinearReaction p (ψ x s) = A s ^ p * c x ^ p := by
    rw [sublinearReaction_of_nonneg (mul_pos hA_pos hcx_pos).le,
      Real.mul_rpow hA_pos.le hcx_pos.le]
  refine ⟨hψ_da, hψ_cd, ?_⟩
  rw [hψ_da.deriv, hψ_d2, hreact]
  have hcalc : θ * A s ^ p * c x - -lam ^ 2 * ψ x s - A s ^ p * c x ^ p ≤
      A s ^ p * c x * (θ + lam ^ 2 * S s - 1) := by
    have hψ_eq : ψ x s = A s ^ p * S s * c x := by simp only [ψ]; rw [← hAS]
    have hmul : A s ^ p * c x ≤ A s ^ p * c x ^ p :=
      mul_le_mul_of_nonneg_left hcx_p (Real.rpow_pos_of_pos hA_pos p).le
    rw [hψ_eq]; linarith
  refine hcalc.trans_lt ?_
  have hfac_neg : θ + lam ^ 2 * S s - 1 < 0 := by
    have hlamS : lam ^ 2 * S s ≤ lam ^ 2 * ((1 - p) * (T - t₀) + 1) :=
      mul_le_mul_of_nonneg_left hS_le (sq_nonneg lam)
    linarith
  exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hA_pos p) hcx_pos) hfac_neg

/-- **Universal homogeneous lower bound for supersolutions.** Any supersolution $v$ of $[F(p)]$ on
$\mathbb{R} \times [t_0, T]$ with $p < 1$, $v(\cdot, t_0) \ge 0$, and $v(x_0, t_0) > 0$ for
some $x_0$ satisfies $((1 - p)(t - t_0))^{1 / (1 - p)} \le v(x, t)$ for all $(x, t) \in
\mathbb{R} \times [t_0, T]$. -/
theorem homogeneousSublinearState_le_of_supersol_slab {p t₀ T : ℝ} (hp₁ : p < 1)
    {v : ℝ → ℝ → ℝ} (hv : IsSublinearPDESupersolSlab p t₀ T v)
    (hnonneg : ∀ x, 0 ≤ v x t₀) (hpos : ∃ x₀, 0 < v x₀ t₀) :
    ∀ x, ∀ t ∈ Icc t₀ T, homogeneousSublinearState p (t - t₀) ≤ v x t := by
  have hv_pos := supersol_slab_pos hv hnonneg hpos
  rw [isSublinearPDESupersolSlab_def] at hv
  obtain ⟨hT, hreg, _, hpde⟩ := hv
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hcore : ∀ xstar : ℝ, ∀ s₀ ∈ Ioo t₀ T, ∀ t₁ ∈ Ioo t₀ s₀, ∀ θ ∈ Ioo (0 : ℝ) 1,
      (θ * (1 - p) * (s₀ - t₁)) ^ (1 / (1 - p)) ≤ v xstar s₀ := by
    intro xstar s₀ hs₀ t₁ ht₁ θ hθ
    set B : ℝ := (1 - p) * (T - t₀) + 1
    have hB : 0 < B := by positivity
    set δ : ℝ := √((1 - θ) / (2 * B))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hθ.2) (by positivity))
    set R : ℝ := Real.pi / δ
    have hR : 0 < R := div_pos Real.pi_pos hδ
    have hR_small : (Real.pi / (2 * R)) ^ 2 * B < 1 - θ := by
      have hlam : Real.pi / (2 * R) = δ / 2 := by
        simp only [R]; field_simp [Real.pi_ne_zero, hδ.ne']
      rw [hlam, div_pow, Real.sq_sqrt (div_nonneg (sub_pos.mpr hθ.2).le (by positivity))]
      have hBne : B ≠ 0 := hB.ne'
      have hsimp : (1 - θ) / (2 * B) / 2 ^ 2 * B = (1 - θ) / 8 := by field_simp; ring
      linarith [sub_pos.mpr hθ.2]
    set K : Set ℝ := Icc (xstar - R) (xstar + R)
    obtain ⟨xmin, _, hxmin⟩ := (isCompact_Icc : IsCompact K).exists_isMinOn
      ⟨xstar, by linarith, by linarith⟩
      (continuous_slice_of_slab hreg.continuousOn ⟨ht₁.1.le, (ht₁.2.trans hs₀.2).le⟩).continuousOn
    have hv_min_pos : 0 < v xmin t₁ := hv_pos xmin t₁ ⟨ht₁.1, (ht₁.2.trans hs₀.2).le⟩
    set ε : ℝ := min (v xmin t₁ / 2) (1 / 2)
    have hε : ε ∈ Ioo 0 1 := ⟨lt_min (half_pos hv_min_pos) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    set S : ℝ → ℝ := fun s ↦ θ * (1 - p) * (s - t₁) + ε ^ (1 - p)
    set A : ℝ → ℝ := fun s ↦ S s ^ (1 / (1 - p))
    set c : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * (x - xstar) / (2 * R))
    set ψ : ℝ → ℝ → ℝ := fun x s ↦ A s * c x
    set d : ℝ → ℝ → ℝ := fun x s ↦ v x s - ψ x s
    set Q : Set (ℝ × ℝ) := K ×ˢ Icc t₁ s₀
    have hQ_sub : Q ⊆ parabolicSlabClosed t₀ T := fun q hq ↦
      mem_parabolicSlabClosed.mpr ⟨ht₁.1.le.trans hq.2.1, hq.2.2.trans hs₀.2.le⟩
    have hψ_cont : Continuous (Function.uncurry ψ) := by
      have hA_c : Continuous A := (by fun_prop : Continuous S).rpow_const
        fun _ ↦ Or.inr (by positivity)
      exact (hA_c.comp continuous_snd).mul ((by fun_prop : Continuous c).comp continuous_fst)
    have hd_cont : ContinuousOn (Function.uncurry d) Q :=
      (hreg.continuousOn.mono hQ_sub).sub hψ_cont.continuousOn
    suffices hall : ∀ q ∈ Q, 0 < d q.1 q.2 by
      have h0 : 0 < d xstar s₀ :=
        hall (xstar, s₀) ⟨⟨by linarith, by linarith⟩, ⟨ht₁.2.le, le_rfl⟩⟩
      have hc_center : c xstar = 1 := by simp [c]
      have hle_A : (θ * (1 - p) * (s₀ - t₁)) ^ (1 / (1 - p)) ≤ A s₀ :=
        Real.rpow_le_rpow (mul_nonneg (mul_nonneg hθ.1.le h1p.le) (sub_nonneg.mpr ht₁.2.le))
          (by simp only [S]; linarith [Real.rpow_pos_of_pos hε.1 (1 - p)]) (by positivity)
      simp only [d, ψ, hc_center, mul_one] at h0
      linarith
    by_contra hnot
    push Not at hnot
    obtain ⟨q₀, hq₀Q, hq₀le⟩ := hnot
    set Z : Set (ℝ × ℝ) := Q ∩ Function.uncurry d ⁻¹' Iic 0
    have hZ_compact : IsCompact Z :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hd_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic)
        inter_subset_left
    obtain ⟨⟨xm, tm⟩, hm_mem, hm_min⟩ :=
      hZ_compact.exists_isMinOn ⟨q₀, hq₀Q, hq₀le⟩ continuous_snd.continuousOn
    have hxmK : xm ∈ K := hm_mem.1.1
    have htm_Icc : tm ∈ Icc t₁ s₀ := hm_mem.1.2
    have hdm_le : d xm tm ≤ 0 := hm_mem.2
    have hpos_before : ∀ x ∈ K, ∀ s ∈ Ico t₁ tm, 0 < d x s := fun x hx s hs ↦ by
      by_contra hle
      exact hs.2.not_ge (isMinOn_iff.mp hm_min (x, s)
        ⟨⟨hx, hs.1, hs.2.le.trans htm_Icc.2⟩, not_lt.mp hle⟩)
    have hd_t₁_pos : ∀ x ∈ K, 0 < d x t₁ := fun x hx ↦ by
      have hAt₁ : A t₁ = ε := by
        simp only [A, S, sub_self, mul_zero, zero_add, ← Real.rpow_mul hε.1.le,
          mul_one_div_cancel h1p.ne', Real.rpow_one]
      have hψ_le : ψ x t₁ ≤ ε := by
        dsimp only [ψ]; rw [hAt₁]
        exact mul_le_of_le_one_right hε.1.le (Real.cos_le_one _)
      have hε_lt : ε < v x t₁ :=
        (min_le_left _ _).trans_lt ((half_lt_self hv_min_pos).trans_le (isMinOn_iff.mp hxmin x hx))
      linarith [show d x t₁ = v x t₁ - ψ x t₁ from rfl]
    have htm_gt : t₁ < tm :=
      htm_Icc.1.lt_of_ne fun heq ↦ (hd_t₁_pos xm hxmK).not_ge (heq ▸ hdm_le)
    have hge_at_tm : ∀ x ∈ K, 0 ≤ d x tm := fun x hx ↦ by
      have hcomp : ContinuousOn (d x) (Icc t₁ tm) :=
        hd_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hx, hs.1, hs.2.trans htm_Icc.2⟩
      have hcw : ContinuousWithinAt (d x) (Ico t₁ tm) tm :=
        (hcomp tm ⟨htm_Icc.1, le_rfl⟩).mono Ico_subset_Icc_self
      exact continuousWithinAt_const.closure_le
        (by rw [closure_Ico htm_gt.ne]; exact ⟨htm_Icc.1, le_rfl⟩)
        hcw fun s hs ↦ (hpos_before x hx s hs).le
    have hdm_eq : d xm tm = 0 := le_antisymm hdm_le (hge_at_tm xm hxmK)
    have htm_Ioo : tm ∈ Ioo t₀ T := ⟨ht₁.1.trans htm_gt, htm_Icc.2.trans_lt hs₀.2⟩
    have hxm_Ioo : xm ∈ Ioo (xstar - R) (xstar + R) := by
      refine ⟨lt_of_le_of_ne hxmK.1 fun heq ↦ ?_, lt_of_le_of_ne hxmK.2 fun heq ↦ ?_⟩
      · have hc0 : c (xstar - R) = 0 := by
          simp only [c, sub_sub_cancel_left]
          rw [show Real.pi * -R / (2 * R) = -(Real.pi / 2) by field_simp [hR.ne'],
            Real.cos_neg, Real.cos_pi_div_two]
        have hv_bdry := hv_pos (xstar - R) tm (Ioo_subset_Ioc_self htm_Ioo)
        have hd_bdry : d (xstar - R) tm = v (xstar - R) tm := by simp [d, ψ, hc0]
        linarith [heq.symm ▸ hdm_eq]
      · have hc0 : c (xstar + R) = 0 := by
          simp only [c, add_sub_cancel_left]
          rw [show Real.pi * R / (2 * R) = Real.pi / 2 by field_simp [hR.ne'],
            Real.cos_pi_div_two]
        have hv_bdry := hv_pos (xstar + R) tm (Ioo_subset_Ioc_self htm_Ioo)
        have hd_bdry : d (xstar + R) tm = v (xstar + R) tm := by simp [d, ψ, hc0]
        linarith [heq.symm ▸ hdm_eq]
    obtain ⟨hψ_da, hψ_cd, hψ_strict⟩ :=
      cosine_barrier_strict_subsol hp₁ ht₁.1 hs₀.2 hθ hε hR hR_small xm hxm_Ioo tm htm_Icc
    have hv_cd : ContDiff ℝ 2 (fun y ↦ v y tm) := hreg.contDiff_space (Ioo_subset_Ioc_self htm_Ioo)
    have hd_locmin : IsLocalMin (fun y ↦ d y tm) xm :=
      Filter.eventually_of_mem (Ioo_mem_nhds hxm_Ioo.1 hxm_Ioo.2) fun y hy ↦ by
        dsimp only; rw [hdm_eq]; exact hge_at_tm y (Ioo_subset_Icc_self hy)
    have hdd_nonneg : 0 ≤ deriv (deriv (fun y ↦ v y tm)) xm -
        deriv (deriv (fun y ↦ ψ y tm)) xm := by
      rw [← deriv_deriv_sub_of_contDiff hv_cd hψ_cd xm]
      exact deriv_deriv_nonneg_of_isLocalMin (hv_cd.sub hψ_cd).contDiffAt hd_locmin
    have hd_da_t : HasDerivAt (d xm) (deriv (v xm) tm - deriv (ψ xm) tm) tm := by
      rw [hψ_da.deriv]
      exact (hreg.differentiableAt_time xm htm_Ioo).hasDerivAt.sub hψ_da
    have hd_left_min : IsLocalMinOn (d xm) (Iic tm) tm :=
      Filter.mem_of_superset (Icc_mem_nhdsLE htm_gt) fun s hs ↦ by
        rw [hdm_eq]
        rcases hs.2.eq_or_lt with rfl | hlt
        · exact hdm_eq.ge
        · exact (hpos_before xm hxmK s ⟨hs.1, hlt⟩).le
    have hdt_nonpos : deriv (v xm) tm - deriv (ψ xm) tm ≤ 0 := by
      have h1 := hd_left_min.neg.hasDerivWithinAt_Iic_nonneg hd_da_t.neg.hasDerivWithinAt
      linarith
    have hv_eq_ψ : v xm tm = ψ xm tm := sub_eq_zero.mp hdm_eq
    have hpde_at := hpde xm tm (Ioo_subset_Ioc_self htm_Ioo)
    rw [sublinearFujitaOpSlab_eq_of_mem_Ioo v xm htm_Ioo, sublinearFujitaOp_def, hv_eq_ψ] at hpde_at
    linarith
  have huh_cont : Continuous (homogeneousSublinearState p) := by
    rw [funext (homogeneousSublinearState_def p)]
    exact (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)
  have hIoo : ∀ x, ∀ s₀ ∈ Ioo t₀ T, homogeneousSublinearState p (s₀ - t₀) ≤ v x s₀ := by
    intro x s₀ hs₀
    have h_t₁ : ∀ t₁ ∈ Ioo t₀ s₀, homogeneousSublinearState p (s₀ - t₁) ≤ v x s₀ := by
      intro t₁ ht₁
      have htend : Tendsto (fun θ : ℝ ↦ (θ * (1 - p) * (s₀ - t₁)) ^ (1 / (1 - p)))
          (𝓝[<] 1) (𝓝 (homogeneousSublinearState p (s₀ - t₁))) := by
        rw [homogeneousSublinearState_def]
        have hc : Continuous (fun θ : ℝ ↦ (θ * (1 - p) * (s₀ - t₁)) ^ (1 / (1 - p))) :=
          ((continuous_id.mul continuous_const).mul continuous_const).rpow_const
            fun _ ↦ Or.inr (by positivity)
        simpa [one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto htend
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
          fun θ hθ ↦ hcore x s₀ hs₀ t₁ ht₁ θ hθ)
    have htend₀ : Tendsto (fun t₁ : ℝ ↦ homogeneousSublinearState p (s₀ - t₁))
        (𝓝[>] t₀) (𝓝 (homogeneousSublinearState p (s₀ - t₀))) :=
      ((huh_cont.comp (continuous_const.sub continuous_id)).tendsto t₀).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend₀
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs₀.1) fun t₁ ht₁ ↦ h_t₁ t₁ ht₁)
  intro x t ht
  rcases ht.1.eq_or_lt with rfl | ht_gt
  · rw [sub_self, homogeneousSublinearState_zero hp₁]; exact hnonneg x
  rcases ht.2.lt_or_eq with ht_lt | rfl
  · exact hIoo x t ⟨ht_gt, ht_lt⟩
  · have hcw_lhs : ContinuousWithinAt (fun s ↦ homogeneousSublinearState p (s - t₀))
        (Ioo t₀ t) t :=
      (huh_cont.comp (continuous_id.sub continuous_const)).continuousWithinAt
    have hcw_rhs : ContinuousWithinAt (v x) (Ioo t₀ t) t := by
      have hc := hreg.continuousOn
      rw [parabolicSlabClosed_def] at hc
      exact ((hc.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨mem_univ x, hs⟩) t ht).mono Ioo_subset_Icc_self
    exact hcw_lhs.closure_le (by rw [closure_Ioo hT.ne]; exact ht) hcw_rhs
      fun s hs ↦ hIoo x s hs

private def bootstrapExp (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => p * bootstrapExp p k + 1

private lemma bootstrapExp_pos {p : ℝ} (hp₀ : 0 < p) : ∀ k, 0 < bootstrapExp p k
  | 0 => one_pos
  | k + 1 => by simp only [bootstrapExp]; linarith [mul_pos hp₀ (bootstrapExp_pos hp₀ k)]

private lemma bootstrapExp_closed_form {p : ℝ} (hp₁ : p < 1) (k : ℕ) :
    bootstrapExp p k = (1 - p ^ (k + 1)) / (1 - p) := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp₁).ne'
  induction k with
  | zero => simp [bootstrapExp, pow_one, div_self h1p]
  | succ k ih => simp only [bootstrapExp, ih, pow_succ]; field_simp [h1p]; ring

private lemma exists_bootstrapExp_gt {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ k : ℕ, p / (1 - p) < bootstrapExp p k := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos h1p) hp₁
  refine ⟨k, ?_⟩
  rw [bootstrapExp_closed_form hp₁ k, div_lt_div_iff_of_pos_right h1p]
  have hpk : p ^ (k + 1) < (1 - p) / 2 :=
    (mul_lt_of_lt_one_right (pow_pos hp₀ k) hp₁).trans hk
  linarith

private lemma slab_diff_holder_bootstrap {p t₀ T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearPDESubsolSlab p t₀ T u_sub)
    (hsup : IsSublinearPDESupersolSlab p t₀ T u_sup)
    (hinit : ∀ x, u_sub x t₀ ≤ u_sup x t₀) :
    ∀ k : ℕ, ∃ C ≥ 0, ∀ x, ∀ t ∈ Icc t₀ T,
      u_sub x t - u_sup x t ≤ C * (t - t₀) ^ bootstrapExp p k := by
  have hw_pde := sub_pde_le_of_subsol_supersol hsub hsup
  rw [isSublinearPDESubsolSlab_def] at hsub
  rw [isSublinearPDESupersolSlab_def] at hsup
  obtain ⟨hT, hreg_sub, hbdd_sub, _⟩ := hsub
  obtain ⟨_, hreg_sup, hbdd_sup, _⟩ := hsup
  rw [isBoundedOnSlab_def] at hbdd_sub hbdd_sup
  obtain ⟨Msub, hMsub⟩ := hbdd_sub
  obtain ⟨Msup, hMsup⟩ := hbdd_sup
  set w : ℝ → ℝ → ℝ := fun x t ↦ u_sub x t - u_sup x t
  have hw_reg := hreg_sub.sub hreg_sup
  have hw_bdd : ∀ x, ∀ t ∈ Icc t₀ T, w x t ≤ max Msub 0 + max Msup 0 := fun x t ht ↦ by
    have h1 : u_sub x t ≤ max Msub 0 :=
      (le_abs_self _).trans ((hMsub x t ht).trans (le_max_left Msub 0))
    have h2 : -u_sup x t ≤ max Msup 0 :=
      (neg_le_abs _).trans ((hMsup x t ht).trans (le_max_left Msup 0))
    linarith [show w x t = u_sub x t - u_sup x t from rfl]
  intro k
  induction k with
  | zero =>
      set C₀ : ℝ := max Msub 0 ^ p
      refine ⟨C₀, by positivity, fun x t ht ↦ ?_⟩
      simp only [bootstrapExp, Real.rpow_one]
      have hle := le_zero_of_sub_heat_le_zero_slab (w := fun x t ↦ w x t - C₀ * (t - t₀)) hT
        (hw_reg.continuousOn.sub (continuousOn_const.mul
          (continuousOn_snd.sub continuousOn_const)))
        ⟨max Msub 0 + max Msup 0, fun y s hs ↦ by
          have hnn : 0 ≤ C₀ * (s - t₀) := mul_nonneg (by positivity) (sub_nonneg.mpr hs.1)
          linarith [hw_bdd y s hs]⟩
        (fun s hs y ↦ ((hw_reg.contDiff_space (Ioo_subset_Ioc_self hs)).sub
          contDiff_const).contDiffAt)
        (fun s hs y ↦ (hw_reg.differentiableAt_time y hs).sub
          (((hasDerivAt_id s).sub_const t₀).const_mul C₀).differentiableAt)
        (fun y s hs ↦ by
          have hd_lin : HasDerivAt (fun r ↦ C₀ * (r - t₀)) C₀ s := by
            simpa using ((hasDerivAt_id s).sub_const t₀).const_mul C₀
          have hdxx_sub : deriv (deriv (fun z ↦ w z s - C₀ * (s - t₀))) y =
              deriv (deriv (fun z ↦ w z s)) y := by
            rw [show deriv (fun z ↦ w z s - C₀ * (s - t₀)) = deriv (fun z ↦ w z s) from
              funext fun _ ↦ deriv_sub_const _]
          rw [deriv_fun_sub (hw_reg.differentiableAt_time y hs) hd_lin.differentiableAt,
            hd_lin.deriv, hdxx_sub]
          have hub : sublinearReaction p (u_sub y s) ≤ C₀ := by
            have hle_M : u_sub y s ≤ max Msub 0 := (le_abs_self _).trans
              ((hMsub y s (Ioo_subset_Icc_self hs)).trans (le_max_left Msub 0))
            simpa [C₀, sublinearReaction_of_nonneg (le_max_right Msub 0)] using
              sublinearReaction_mono hp₀.le hle_M
          linarith [hw_pde y s hs, sublinearReaction_nonneg p (u_sup y s)])
        (fun y ↦ by simp only [sub_self, mul_zero, sub_zero]; exact sub_nonpos.mpr (hinit y))
        x t ht
      linarith
  | succ k ih =>
      obtain ⟨Ck, hCk_nn, hCk⟩ := ih
      set αk : ℝ := bootstrapExp p k
      set αnext : ℝ := bootstrapExp p (k + 1)
      have hαnext_eq : αnext = p * αk + 1 := rfl
      have hαnext_pos : 0 < αnext := bootstrapExp_pos hp₀ (k + 1)
      set Cnext : ℝ := Ck ^ p / αnext
      refine ⟨Cnext, by positivity, fun x t ht ↦ ?_⟩
      set Φ : ℝ → ℝ := fun s ↦ Cnext * (s - t₀) ^ αnext
      have hΦ_cont : Continuous Φ :=
        continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr hαnext_pos.le)
      have hΦ_da : ∀ s ∈ Ioo t₀ T, HasDerivAt Φ (Ck ^ p * (s - t₀) ^ (p * αk)) s := fun s hs ↦ by
        have hst : 0 < s - t₀ := sub_pos.mpr hs.1
        refine ((((hasDerivAt_id s).sub_const t₀).rpow_const
          (Or.inl hst.ne')).const_mul Cnext).congr_deriv ?_
        have hαne : p * αk + 1 ≠ 0 := hαnext_eq ▸ hαnext_pos.ne'
        simp only [Cnext, id_eq, hαnext_eq, add_sub_cancel_right]
        field_simp [hαne]
      have hle := le_zero_of_sub_heat_le_zero_slab (w := fun y s ↦ w y s - Φ s) hT
        (hw_reg.continuousOn.sub (hΦ_cont.comp continuous_snd).continuousOn)
        ⟨max Msub 0 + max Msup 0, fun y s hs ↦ by
          have hnn : 0 ≤ Φ s :=
            mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hs.1) _)
          linarith [hw_bdd y s hs]⟩
        (fun s hs y ↦ ((hw_reg.contDiff_space (Ioo_subset_Ioc_self hs)).sub
          contDiff_const).contDiffAt)
        (fun s hs y ↦ (hw_reg.differentiableAt_time y hs).sub (hΦ_da s hs).differentiableAt)
        (fun y s hs ↦ by
          have hdxx_sub : deriv (deriv (fun z ↦ w z s - Φ s)) y =
              deriv (deriv (fun z ↦ w z s)) y := by
            rw [show deriv (fun z ↦ w z s - Φ s) = deriv (fun z ↦ w z s) from
              funext fun _ ↦ deriv_sub_const _]
          rw [deriv_fun_sub (hw_reg.differentiableAt_time y hs) (hΦ_da s hs).differentiableAt,
            (hΦ_da s hs).deriv, hdxx_sub]
          have hreact : sublinearReaction p (u_sub y s) - sublinearReaction p (u_sup y s) ≤
              Ck ^ p * (s - t₀) ^ (p * αk) := by
            rcases le_or_gt (u_sub y s) (u_sup y s) with hle_u | hgt_u
            · have hle_r := sublinearReaction_mono hp₀.le hle_u
              have hnn : 0 ≤ Ck ^ p * (s - t₀) ^ (p * αk) :=
                mul_nonneg (Real.rpow_nonneg hCk_nn _)
                  (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
              linarith
            · have hdiff := (le_abs_self _).trans
                (abs_sublinearReaction_sub_le hp₀ hp₁.le (u_sub y s) (u_sup y s))
              rw [abs_of_pos (sub_pos.mpr hgt_u)] at hdiff
              have hw_le := hCk y s (Ioo_subset_Icc_self hs)
              have hrp : (w y s) ^ p ≤ (Ck * (s - t₀) ^ αk) ^ p :=
                Real.rpow_le_rpow (sub_pos.mpr hgt_u).le hw_le hp₀.le
              rw [Real.mul_rpow hCk_nn (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _),
                ← Real.rpow_mul (sub_nonneg.mpr hs.1.le), mul_comm αk p] at hrp
              exact hdiff.trans hrp
          linarith [hw_pde y s hs])
        (fun y ↦ by
          simp only [Φ, sub_self, Real.zero_rpow hαnext_pos.ne', mul_zero, sub_zero]
          exact sub_nonpos.mpr (hinit y))
        x t ht
      linarith

/-- **Weak parabolic comparison on a slab.** Let $0 < p < 1$, $u_{\mathrm{sub}}$ be a subsolution
and $u_{\mathrm{sup}}$ a supersolution on $\mathbb{R} \times [t_0, T]$ with
$u_{\mathrm{sub}}(\cdot, t_0) \le u_{\mathrm{sup}}(\cdot, t_0)$. If either
$u_{\mathrm{sup}}(\cdot, t_0) \ge 0$ is nontrivial or $u_{\mathrm{sub}} \le 0$ on the slab, then
$u_{\mathrm{sub}} \le u_{\mathrm{sup}}$ throughout $\mathbb{R} \times [t_0, T]$. -/
theorem weak_comparison_sublinear_slab {p t₀ T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearPDESubsolSlab p t₀ T u_sub)
    (hsup : IsSublinearPDESupersolSlab p t₀ T u_sup)
    (hinit : ∀ x, u_sub x t₀ ≤ u_sup x t₀)
    (hpos : ((∀ x, 0 ≤ u_sup x t₀) ∧ ∃ x₀, 0 < u_sup x₀ t₀) ∨
      (∀ x, ∀ t ∈ Icc t₀ T, u_sub x t ≤ 0)) :
    ∀ x, ∀ t ∈ Icc t₀ T, u_sub x t ≤ u_sup x t := by
  have hw_pde := sub_pde_le_of_subsol_supersol hsub hsup
  have hsub' := hsub; have hsup' := hsup
  rw [isSublinearPDESubsolSlab_def] at hsub'
  rw [isSublinearPDESupersolSlab_def] at hsup'
  obtain ⟨hT, hreg_sub, hbdd_sub, _⟩ := hsub'
  obtain ⟨_, hreg_sup, hbdd_sup, _⟩ := hsup'
  rw [isBoundedOnSlab_def] at hbdd_sub hbdd_sup
  obtain ⟨Msub, hMsub⟩ := hbdd_sub
  obtain ⟨Msup, hMsup⟩ := hbdd_sup
  set w : ℝ → ℝ → ℝ := fun x t ↦ u_sub x t - u_sup x t
  have hw_reg := hreg_sub.sub hreg_sup
  rcases hpos with ⟨hsup_nn, hsup_pos⟩ | hsub_nonpos
  · have h1p : 0 < 1 - p := sub_pos.mpr hp₁
    have hlow := homogeneousSublinearState_le_of_supersol_slab hp₁ hsup hsup_nn hsup_pos
    obtain ⟨k, hk⟩ := exists_bootstrapExp_gt hp₀ hp₁
    obtain ⟨Ck, hCk_nn, hCk⟩ := slab_diff_holder_bootstrap hp₀ hp₁ hsub hsup hinit k
    set q : ℝ := p / (1 - p)
    have hq_pos : 0 < q := div_pos hp₀ h1p
    set β : ℝ := bootstrapExp p k - q
    have hβ_pos : 0 < β := sub_pos.mpr hk
    have hδ_bound : ∀ δ ∈ Ioo 0 (T - t₀), ∀ x, ∀ t ∈ Icc (t₀ + δ) T,
        w x t ≤ Ck * δ ^ β * (t - t₀) ^ q := by
      intro δ hδ
      set τmax : ℝ := T - (t₀ + δ)
      let U : ℝ → ℝ → ℝ := fun s x ↦ w x (s + t₀ + δ)
      let V : ℝ → ℝ → ℝ := fun s _ ↦ Ck * δ ^ β * (s + δ) ^ q
      let coeff : ℝ → ℝ → ℝ := fun s x ↦ if 0 ≤ U s x then q / (s + δ) else 0
      have hV_da : ∀ s > -δ, HasDerivAt (fun r ↦ Ck * δ ^ β * (r + δ) ^ q)
          (q / (s + δ) * (Ck * δ ^ β * (s + δ) ^ q)) s := fun s hs ↦ by
        have hsd : 0 < s + δ := by linarith
        refine ((((hasDerivAt_id s).add_const δ).rpow_const
          (Or.inl hsd.ne')).const_mul (Ck * δ ^ β)).congr_deriv ?_
        rw [id_eq, one_mul, Real.rpow_sub_one hsd.ne']; ring
      have hc_le : ∀ ⦃s⦄, s ∈ Ioo 0 τmax → ∀ x, coeff s x ≤ q / δ := fun s hs x ↦ by
        simp only [coeff]; split_ifs
        · exact div_le_div_of_nonneg_left hq_pos.le hδ.1 (by linarith [hs.1])
        · exact (div_pos hq_pos hδ.1).le
      have hU_cont : ContinuousOn (Function.uncurry U) (Icc 0 τmax ×ˢ univ) := by
        have hc := hw_reg.continuousOn
        rw [parabolicSlabClosed_def] at hc
        exact hc.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1 + t₀ + δ)).continuousOn
          fun p hp ↦ ⟨mem_univ p.2, by linarith [hp.1.1, hδ.1], by linarith [hp.1.2]⟩
      have hV_cont : ContinuousOn (Function.uncurry V) (Icc 0 τmax ×ˢ univ) := by
        have hc : Continuous (fun s : ℝ ↦ Ck * δ ^ β * (s + δ) ^ q) :=
          continuous_const.mul ((continuous_id.add continuous_const).rpow_const
            fun _ ↦ Or.inr hq_pos.le)
        exact (hc.comp continuous_fst).continuousOn
      have hUV_bdd : BddAbove (Function.uncurry (U - V) '' (Icc 0 τmax ×ˢ univ)) := by
        refine ⟨max Msub 0 + max Msup 0, ?_⟩
        rintro _ ⟨⟨s, x⟩, ⟨hs, _⟩, rfl⟩
        have ht_mem : s + t₀ + δ ∈ Icc t₀ T := ⟨by linarith [hs.1, hδ.1], by linarith [hs.2]⟩
        have h1 : u_sub x (s + t₀ + δ) ≤ max Msub 0 :=
          (le_abs_self _).trans ((hMsub x _ ht_mem).trans (le_max_left Msub 0))
        have h2 : -u_sup x (s + t₀ + δ) ≤ max Msup 0 :=
          (neg_le_abs _).trans ((hMsup x _ ht_mem).trans (le_max_left Msup 0))
        have hV_nn : 0 ≤ V s x := mul_nonneg (mul_nonneg hCk_nn (Real.rpow_nonneg hδ.1.le _))
          (Real.rpow_nonneg (by linarith [hs.1, hδ.1]) _)
        change U s x - V s x ≤ _
        linarith [show U s x = u_sub x (s + t₀ + δ) - u_sup x (s + t₀ + δ) from rfl]
      have hUV_pde : ∀ ⦃s⦄, s ∈ Ioo 0 τmax → ∀ x,
          deriv (fun r ↦ U r x) s -
            (1 * deriv (deriv (U s)) x + 0 * deriv (U s) x + coeff s x * U s x) ≤
          deriv (fun r ↦ V r x) s -
            (1 * deriv (deriv (V s)) x + 0 * deriv (V s) x + coeff s x * V s x) := by
        intro s hs x
        set t : ℝ := s + t₀ + δ
        have ht_Ioo : t ∈ Ioo t₀ T := ⟨by linarith [hs.1, hδ.1], by linarith [hs.2]⟩
        have hsd_pos : 0 < s + δ := by linarith [hs.1, hδ.1]
        have hU_dt : deriv (fun r ↦ U r x) s = deriv (w x) t := by
          have hd := deriv_comp_add_const (w x) (t₀ + δ) s
          simpa only [U, t, add_assoc] using hd
        have hV_dt : deriv (fun r ↦ V r x) s = q / (s + δ) * V s x :=
          (hV_da s (by linarith [hs.1, hδ.1])).deriv
        have hV_dxx : deriv (deriv (V s)) x = 0 := by simp [V]
        simp only [one_mul, zero_mul, add_zero]
        rw [hU_dt, hV_dt, hV_dxx]
        have hlow_t := hlow x t (Ioo_subset_Icc_self ht_Ioo)
        have hb_pos : 0 < homogeneousSublinearState p (t - t₀) :=
          homogeneousSublinearState_pos hp₁ (by linarith [ht_Ioo.1])
        have htan := sublinearReaction_sub_le_mul_rpow_max (a := u_sub x t) hp₀ hp₁
          (hb_pos.trans_le hlow_t)
        have hrpow_le : u_sup x t ^ (p - 1) ≤ ((1 - p) * (s + δ))⁻¹ := by
          have hle1 : u_sup x t ^ (p - 1) ≤ (homogeneousSublinearState p (t - t₀)) ^ (p - 1) :=
            Real.rpow_le_rpow_of_nonpos hb_pos hlow_t (by linarith)
          have heq1 : (homogeneousSublinearState p (t - t₀)) ^ (p - 1) =
              ((1 - p) * (s + δ))⁻¹ := by
            rw [homogeneousSublinearState_def, show t - t₀ = s + δ by ring,
              ← Real.rpow_mul (by positivity : 0 ≤ (1 - p) * (s + δ)),
              show 1 / (1 - p) * (p - 1) = -1 by field_simp [h1p.ne']; ring,
              Real.rpow_neg_one]
          exact hle1.trans_eq heq1
        have hreact_le : sublinearReaction p (u_sub x t) - sublinearReaction p (u_sup x t) ≤
            coeff s x * U s x := by
          have hmax_nn : 0 ≤ max (w x t) 0 := le_max_right _ _
          have hstep : p * u_sup x t ^ (p - 1) * max (w x t) 0 ≤
              q / (s + δ) * max (w x t) 0 := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow_le hp₀.le) hmax_nn
            refine h1.trans_eq ?_
            simp only [q]; field_simp [h1p.ne', hsd_pos.ne']
          have hcu : q / (s + δ) * max (w x t) 0 = coeff s x * U s x := by
            simp only [coeff, U, t]
            split_ifs with hnn
            · rw [max_eq_left hnn]
            · rw [max_eq_right (le_of_not_ge hnn), mul_zero, zero_mul]
          exact htan.trans (hstep.trans_eq hcu)
        have hV_rhs : 0 ≤ q / (s + δ) * V s x - coeff s x * V s x := by
          have hV_nn : 0 ≤ V s x := mul_nonneg
            (mul_nonneg hCk_nn (Real.rpow_nonneg hδ.1.le _)) (Real.rpow_nonneg hsd_pos.le _)
          simp only [coeff, sub_nonneg]; split_ifs
          · exact le_rfl
          · rw [zero_mul]; exact mul_nonneg (div_nonneg hq_pos.le hsd_pos.le) hV_nn
        have hpde_t := hw_pde x t ht_Ioo
        have hU_dxx : deriv (deriv (U s)) x = deriv (deriv (fun y ↦ w y t)) x := rfl
        rw [hU_dxx]
        linarith
      have hUV_init : ∀ x, U 0 x ≤ V 0 x := fun x ↦ by
        simp only [U, V, zero_add]
        rw [mul_assoc, ← Real.rpow_add hδ.1, show β + q = bootstrapExp p k by simp [β] ]
        simpa only [w, add_sub_cancel_left] using
          hCk x (t₀ + δ) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      have hmp := le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
        (a := fun _ _ ↦ 1) (b := 0) (c := coeff) (u := U) (v := V) (T := τmax)
        (Lam := 1) (β := 0) (γ := q / δ)
        (fun _ _ _ ↦ zero_le_one) (fun _ _ x ↦ by nlinarith [sq_nonneg x])
        (fun _ _ _ ↦ by simp) hc_le hU_cont hV_cont hUV_bdd
        (fun s hs x ↦ (hw_reg.contDiff_space
          ⟨by linarith [hs.1, hδ.1], by linarith [hs.2]⟩).contDiffAt)
        (fun _ _ _ ↦ contDiffAt_const)
        (fun s hs x ↦ (hw_reg.differentiableAt_time x
          ⟨by linarith [hs.1, hδ.1], by linarith [hs.2]⟩).comp s
          ((differentiableAt_id.add_const t₀).add_const δ))
        (fun s hs _ ↦ (hV_da s (by linarith [hs.1, hδ.1])).differentiableAt)
        hUV_pde hUV_init
      intro x t ht
      have hm := hmp (t := t - (t₀ + δ)) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
      simpa only [U, V, show t - (t₀ + δ) + t₀ + δ = t by ring,
        show t - (t₀ + δ) + δ = t - t₀ by ring] using hm
    intro x t ht
    rcases ht.1.eq_or_lt with rfl | ht_gt
    · exact hinit x
    · suffices hw_le : w x t ≤ 0 from sub_nonpos.mp hw_le
      have htend : Tendsto (fun δ : ℝ ↦ Ck * δ ^ β * (t - t₀) ^ q) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ ↦ Ck * δ ^ β * (t - t₀) ^ q) :=
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ_pos.le)).mul
            continuous_const
        simpa [Real.zero_rpow hβ_pos.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr ht_gt)) fun δ hδ ↦ ?_)
      exact hδ_bound δ ⟨hδ.1, hδ.2.trans_le (sub_le_sub_right ht.2 t₀)⟩ x t
        ⟨by linarith [hδ.2], ht.2⟩
  · have hle := le_zero_of_sub_heat_le_zero_slab (w := w) hT hw_reg.continuousOn
      ⟨max Msub 0 + max Msup 0, fun x t ht ↦ by
        have h1 : u_sub x t ≤ max Msub 0 :=
          (le_abs_self _).trans ((hMsub x t ht).trans (le_max_left Msub 0))
        have h2 : -u_sup x t ≤ max Msup 0 :=
          (neg_le_abs _).trans ((hMsup x t ht).trans (le_max_left Msup 0))
        linarith [show w x t = u_sub x t - u_sup x t from rfl]⟩
      (fun t ht x ↦ (hw_reg.contDiff_space (Ioo_subset_Ioc_self ht)).contDiffAt)
      (fun t ht x ↦ hw_reg.differentiableAt_time x ht)
      (fun x t ht ↦ by
        have h1 := sublinearReaction_of_nonpos hp₀ (hsub_nonpos x t (Ioo_subset_Icc_self ht))
        linarith [hw_pde x t ht, h1, sublinearReaction_nonneg p (u_sup x t)])
      (fun x ↦ sub_nonpos.mpr (hinit x))
    exact fun x t ht ↦ sub_nonpos.mp (hle x t ht)

private lemma unpack_subsol_supersol_fujita {p T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearFujitaSubsol p T u₀ u_sub)
    (hsup : IsSublinearFujitaSupersol p T u₀ u_sup) :
    IsSublinearPDESubsolSlab p 0 T u_sub ∧
      IsSublinearPDESupersolSlab p 0 T u_sup ∧
      (∀ x, u_sub x 0 ≤ u_sup x 0) ∧
      ((∀ x, 0 ≤ u_sup x 0) ∧ ∃ x₀, 0 < u_sup x₀ 0) := by
  rw [isSublinearFujitaSubsol_def] at hsub
  rw [isSublinearFujitaSupersol_def] at hsup
  obtain ⟨x₀, _, hx₀⟩ := hu₀.exists_pos_mem_Ioo
  exact ⟨hsub.1, hsup.1, fun x ↦ (hsub.2 x).trans (hsup.2 x),
    fun x ↦ (hu₀.nonneg x).trans (hsup.2 x), x₀, hx₀.trans_le (hsup.2 x₀)⟩

/-- **Weak parabolic comparison for $[F(p)]$ on $\overline{D}_T$.** For $0 < p < 1$ and
$u_0 \in K^+(\mathbb{R})$, every subsolution to $[F(p)]$ on $\overline{D}_T$ lies below every
supersolution to $[F(p)]$ on $\overline{D}_T$. -/
theorem weak_comparison_sublinearFujita {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearFujitaSubsol p T u₀ u_sub)
    (hsup : IsSublinearFujitaSupersol p T u₀ u_sup) :
    ∀ x, ∀ t ∈ Icc 0 T, u_sub x t ≤ u_sup x t := by
  obtain ⟨hsub_pde, hsup_pde, hord, hpos⟩ := unpack_subsol_supersol_fujita hu₀ hsub hsup
  exact weak_comparison_sublinear_slab hp₀ hp₁ hsub_pde hsup_pde hord (Or.inl hpos)

/-- A subsolution to $[F(p)]$ on $\overline{D}_T$ lies below any global solution. -/
theorem le_of_isSublinearFujitaSubsol {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u v : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u)
    (hv : IsSublinearFujitaSubsol p T u₀ v) :
    ∀ x, ∀ t ∈ Icc 0 T, v x t ≤ u x t := by
  have hv' := hv
  rw [isSublinearFujitaSubsol_def, isSublinearPDESubsolSlab_def] at hv'
  exact weak_comparison_sublinearFujita hp₀ hp₁ hu₀ hv
    ((isSublinearFujitaGlobalSol_iff_forall_slab.mp hu) T hv'.1.1).toSupersol

/-- A supersolution to $[F(p)]$ on $\overline{D}_T$ lies above any global solution. -/
theorem le_of_isSublinearFujitaSupersol {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u v : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u)
    (hv : IsSublinearFujitaSupersol p T u₀ v) :
    ∀ x, ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  have hv' := hv
  rw [isSublinearFujitaSupersol_def, isSublinearPDESupersolSlab_def] at hv'
  exact weak_comparison_sublinearFujita hp₀ hp₁ hu₀
    ((isSublinearFujitaGlobalSol_iff_forall_slab.mp hu) T hv'.1.1).toSubsol hv

/-- A shifted subsolution starting from $u(\cdot, t_0)$ ($t_0 \ge 0$) lies below $u$ on $[t_0, T]$.
-/
theorem le_of_isSublinearFujitaSubsolFrom {p t₀ T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht₀ : 0 ≤ t₀) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u v : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u)
    (hv : IsSublinearFujitaSubsolFrom p t₀ T u v) :
    ∀ x, ∀ t ∈ Icc t₀ T, v x t ≤ u x t := by
  rw [isSublinearFujitaSubsolFrom_def] at hv
  obtain ⟨hv_pde, hv_init⟩ := hv
  have hv_pde' := hv_pde; rw [isSublinearPDESubsolSlab_def] at hv_pde'
  have hT_gt : t₀ < T := hv_pde'.1
  have hT_pos : 0 < T := ht₀.trans_lt hT_gt
  have hu_slab0 := (isSublinearFujitaGlobalSol_iff_forall_slab.mp hu) T hT_pos
  have hu' := hu; rw [isSublinearFujitaGlobalSol_def] at hu'
  obtain ⟨hu_reg, hu_bdd, hu_init, hu_pde⟩ := hu'
  have hu_sup_t₀ : IsSublinearPDESupersolSlab p t₀ T u := by
    rw [isSublinearPDESupersolSlab_def]
    refine ⟨hT_gt, (hu_reg.mono ht₀).toSlab T,
      (hu_bdd T hT_pos).mono ht₀ le_rfl, fun x t ht ↦ ?_⟩
    rw [sublinearFujitaOpSlab_eq_of_global (hu_reg.mono ht₀) x ht, hu_pde x t (ht₀.trans_lt ht.1)]
  obtain ⟨x₀, _, hx₀⟩ := hu₀.exists_pos_mem_Ioo
  have hu_sup_0 : IsSublinearPDESupersolSlab p 0 T u := by
    have hs := hu_slab0.toSupersol; rw [isSublinearFujitaSupersol_def] at hs; exact hs.1
  have hu_nn_t₀ : ∀ x, 0 ≤ u x t₀ := fun x ↦
    supersol_slab_nonneg hu_sup_0 (fun y ↦ by rw [hu_init y]; exact hu₀.nonneg y)
      x t₀ ⟨ht₀, hT_gt.le⟩
  have hu_pos_t₀ : ∃ y₀, 0 < u y₀ t₀ := by
    rcases ht₀.eq_or_lt with rfl | ht₀_pos
    · exact ⟨x₀, by rwa [hu_init x₀]⟩
    · exact ⟨0, supersol_slab_pos hu_sup_0 (fun y ↦ by rw [hu_init y]; exact hu₀.nonneg y)
        ⟨x₀, by rwa [hu_init x₀]⟩ 0 t₀ ⟨ht₀_pos, hT_gt.le⟩⟩
  exact weak_comparison_sublinear_slab hp₀ hp₁ hv_pde hu_sup_t₀ hv_init
    (Or.inl ⟨hu_nn_t₀, hu_pos_t₀⟩)

/-- A shifted supersolution starting from $u(\cdot, t_0)$ ($t_0 \ge 0$) lies above $u$ on
$[t_0, T]$. -/
theorem le_of_isSublinearFujitaSupersolFrom {p t₀ T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht₀ : 0 ≤ t₀) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u v : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u)
    (hv : IsSublinearFujitaSupersolFrom p t₀ T u v) :
    ∀ x, ∀ t ∈ Icc t₀ T, u x t ≤ v x t := by
  rw [isSublinearFujitaSupersolFrom_def] at hv
  obtain ⟨hv_pde, hv_init⟩ := hv
  have hv_pde' := hv_pde; rw [isSublinearPDESupersolSlab_def] at hv_pde'
  have hT_gt : t₀ < T := hv_pde'.1
  have hT_pos : 0 < T := ht₀.trans_lt hT_gt
  have hu_slab0 := (isSublinearFujitaGlobalSol_iff_forall_slab.mp hu) T hT_pos
  have hu' := hu; rw [isSublinearFujitaGlobalSol_def] at hu'
  obtain ⟨hu_reg, hu_bdd, hu_init, hu_pde⟩ := hu'
  have hu_sub_t₀ : IsSublinearPDESubsolSlab p t₀ T u := by
    rw [isSublinearPDESubsolSlab_def]
    refine ⟨hT_gt, (hu_reg.mono ht₀).toSlab T,
      (hu_bdd T hT_pos).mono ht₀ le_rfl, fun x t ht ↦ ?_⟩
    rw [sublinearFujitaOpSlab_eq_of_global (hu_reg.mono ht₀) x ht, hu_pde x t (ht₀.trans_lt ht.1)]
  obtain ⟨x₀, _, hx₀⟩ := hu₀.exists_pos_mem_Ioo
  have hu_sup_0 : IsSublinearPDESupersolSlab p 0 T u := by
    have hs := hu_slab0.toSupersol; rw [isSublinearFujitaSupersol_def] at hs; exact hs.1
  have hv_nn_t₀ : ∀ x, 0 ≤ v x t₀ := fun x ↦
    (supersol_slab_nonneg hu_sup_0 (fun y ↦ by rw [hu_init y]; exact hu₀.nonneg y)
      x t₀ ⟨ht₀, hT_gt.le⟩).trans (hv_init x)
  have hv_pos_t₀ : ∃ y₀, 0 < v y₀ t₀ := by
    rcases ht₀.eq_or_lt with rfl | ht₀_pos
    · exact ⟨x₀, (by rwa [hu_init x₀] : 0 < u x₀ 0).trans_le (hv_init x₀)⟩
    · exact ⟨0, (supersol_slab_pos hu_sup_0 (fun y ↦ by rw [hu_init y]; exact hu₀.nonneg y)
        ⟨x₀, by rwa [hu_init x₀]⟩ 0 t₀ ⟨ht₀_pos, hT_gt.le⟩).trans_le (hv_init 0)⟩
  exact weak_comparison_sublinear_slab hp₀ hp₁ hu_sub_t₀ hv_pde hv_init
    (Or.inl ⟨hv_nn_t₀, hv_pos_t₀⟩)

private lemma superharmonic_of_ordered_subsol_supersol {p t₀ T : ℝ} (hp₀ : 0 < p)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearPDESubsolSlab p t₀ T u_sub)
    (hsup : IsSublinearPDESupersolSlab p t₀ T u_sup)
    (hw : ∀ x, ∀ t ∈ Icc t₀ T, u_sub x t ≤ u_sup x t) :
    ∀ x, ∀ t ∈ Ioo t₀ T,
      0 ≤ deriv (fun s ↦ u_sup x s - u_sub x s) t -
        deriv (deriv (fun y ↦ u_sup y t - u_sub y t)) x := by
  have hpde := sub_pde_le_of_subsol_supersol hsub hsup
  rw [isSublinearPDESubsolSlab_def] at hsub
  rw [isSublinearPDESupersolSlab_def] at hsup
  obtain ⟨_, hreg_sub, _, _⟩ := hsub
  obtain ⟨_, hreg_sup, _, _⟩ := hsup
  intro x t ht
  have h1 := hpde x t ht
  have hdt1 := deriv_fun_sub
    (hreg_sub.differentiableAt_time x ht) (hreg_sup.differentiableAt_time x ht)
  have hdt2 := deriv_fun_sub
    (hreg_sup.differentiableAt_time x ht) (hreg_sub.differentiableAt_time x ht)
  have hdxx1 := deriv_deriv_sub_of_contDiff
    (hreg_sub.contDiff_space (Ioo_subset_Ioc_self ht))
    (hreg_sup.contDiff_space (Ioo_subset_Ioc_self ht)) x
  have hdxx2 := deriv_deriv_sub_of_contDiff
    (hreg_sup.contDiff_space (Ioo_subset_Ioc_self ht))
    (hreg_sub.contDiff_space (Ioo_subset_Ioc_self ht)) x
  have hmono := sublinearReaction_mono hp₀.le (hw x t (Ioo_subset_Icc_self ht))
  linarith

/-- **Strong parabolic comparison on a slab (strict separation form).** Under the hypotheses of weak
comparison, if $u_{\mathrm{sub}}(x_1, t_0) \ne u_{\mathrm{sup}}(x_1, t_0)$ for some
$x_1 \in \mathbb{R}$, then $u_{\mathrm{sub}}(x, t) < u_{\mathrm{sup}}(x, t)$ for all
$x \in \mathbb{R}$ and $t \in (t_0, T]$. -/
theorem strong_comparison_sublinear_slab_of_ne_initial {p t₀ T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearPDESubsolSlab p t₀ T u_sub)
    (hsup : IsSublinearPDESupersolSlab p t₀ T u_sup)
    (hinit : ∀ x, u_sub x t₀ ≤ u_sup x t₀)
    (hpos : ((∀ x, 0 ≤ u_sup x t₀) ∧ ∃ x₀, 0 < u_sup x₀ t₀) ∨
      (∀ x, ∀ t ∈ Icc t₀ T, u_sub x t ≤ 0))
    (hne : ∃ x₁, u_sub x₁ t₀ ≠ u_sup x₁ t₀) :
    ∀ x, ∀ t ∈ Ioc t₀ T, u_sub x t < u_sup x t := by
  have hw := weak_comparison_sublinear_slab hp₀ hp₁ hsub hsup hinit hpos
  have hz_super := superharmonic_of_ordered_subsol_supersol hp₀ hsub hsup hw
  rw [isSublinearPDESubsolSlab_def] at hsub
  rw [isSublinearPDESupersolSlab_def] at hsup
  obtain ⟨hT, hreg_sub, hbdd_sub, _⟩ := hsub
  obtain ⟨_, hreg_sup, hbdd_sup, _⟩ := hsup
  set z : ℝ → ℝ → ℝ := fun x t ↦ u_sup x t - u_sub x t
  have hz_reg := hreg_sup.sub hreg_sub
  have hz_nn : ∀ x, 0 ≤ z x t₀ := fun x ↦ sub_nonneg.mpr (hinit x)
  obtain ⟨x₁, hx₁⟩ := hne
  have hz_pos₀ : 0 < z x₁ t₀ := sub_pos.mpr (lt_of_le_of_ne (hinit x₁) hx₁)
  have hg_cont : Continuous (fun y ↦ min (z y t₀) 1) :=
    (continuous_slice_of_slab hz_reg.continuousOn ⟨le_rfl, hT.le⟩).min continuous_const
  intro x t ht
  have hle := heatCauchyPotential_min_one_le_of_superharmonic_slab hT hz_reg.continuousOn
    (hbdd_sup.sub hbdd_sub)
    (fun s hs ↦ hz_reg.contDiff_space (Ioo_subset_Ioc_self hs))
    (fun y s hs ↦ hz_reg.differentiableAt_time y hs) hz_super hz_nn x t (Ioc_subset_Icc_self ht)
  have hpot_pos := heatCauchyPotential_pos_of_continuous_of_exists_pos (M := 1) hg_cont
    (fun y ↦ by rw [abs_of_nonneg (le_min (hz_nn y) zero_le_one)]; exact min_le_right _ _)
    (fun y ↦ le_min (hz_nn y) zero_le_one) ⟨x₁, lt_min hz_pos₀ zero_lt_one⟩
    (sub_pos.mpr ht.1) x
  exact sub_pos.mp (hpot_pos.trans_le hle)

/-- **Strong parabolic comparison on a slab (interior touching rigidity).** Under the hypotheses of
weak comparison, if $u_{\mathrm{sub}}(x^*, t^*) = u_{\mathrm{sup}}(x^*, t^*)$ at some
$(x^*, t^*) \in \mathbb{R} \times (t_0, T]$, then $u_{\mathrm{sub}}(x, t) = u_{\mathrm{sup}}(x, t)$
for all $(x, t) \in \mathbb{R} \times [t_0, t^*]$. -/
theorem strong_comparison_sublinear_slab_of_eq_at {p t₀ T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearPDESubsolSlab p t₀ T u_sub)
    (hsup : IsSublinearPDESupersolSlab p t₀ T u_sup)
    (hinit : ∀ x, u_sub x t₀ ≤ u_sup x t₀)
    (hpos : ((∀ x, 0 ≤ u_sup x t₀) ∧ ∃ x₀, 0 < u_sup x₀ t₀) ∨
      (∀ x, ∀ t ∈ Icc t₀ T, u_sub x t ≤ 0))
    {xstar tstar : ℝ} (htstar : tstar ∈ Ioc t₀ T) (heq : u_sub xstar tstar = u_sup xstar tstar) :
    ∀ x, ∀ t ∈ Icc t₀ tstar, u_sub x t = u_sup x t := by
  have hw := weak_comparison_sublinear_slab hp₀ hp₁ hsub hsup hinit hpos
  have hz_super := superharmonic_of_ordered_subsol_supersol hp₀ hsub hsup hw
  rw [isSublinearPDESubsolSlab_def] at hsub
  rw [isSublinearPDESupersolSlab_def] at hsup
  obtain ⟨_, hreg_sub, hbdd_sub, _⟩ := hsub
  obtain ⟨_, hreg_sup, hbdd_sup, _⟩ := hsup
  set z : ℝ → ℝ → ℝ := fun x t ↦ u_sup x t - u_sub x t
  have hz_reg := hreg_sup.sub hreg_sub
  have hz_bdd := hbdd_sup.sub hbdd_sub
  have hz_nn : ∀ x, ∀ t ∈ Icc t₀ T, 0 ≤ z x t := fun x t ht ↦ sub_nonneg.mpr (hw x t ht)
  have hIco : ∀ s ∈ Ico t₀ tstar, ∀ x, z x s = 0 := by
    intro s hs x
    have hs_Icc : s ∈ Icc t₀ T := ⟨hs.1, hs.2.le.trans htstar.2⟩
    refine le_antisymm ?_ (hz_nn x s hs_Icc)
    by_contra hlt
    have hz_pos_s : 0 < z x s := not_le.mp hlt
    have hsub_dom : parabolicSlabClosed s tstar ⊆ parabolicSlabClosed t₀ T := fun q hq ↦
      mem_parabolicSlabClosed.mpr ⟨hs.1.trans (mem_parabolicSlabClosed.mp hq).1,
        (mem_parabolicSlabClosed.mp hq).2.trans htstar.2⟩
    have hle := heatCauchyPotential_min_one_le_of_superharmonic_slab hs.2
      (hz_reg.continuousOn.mono hsub_dom) (hz_bdd.mono hs.1 htstar.2)
      (fun r hr ↦ hz_reg.contDiff_space ⟨lt_of_le_of_lt hs.1 hr.1, hr.2.le.trans htstar.2⟩)
      (fun y r hr ↦ hz_reg.differentiableAt_time y
        ⟨lt_of_le_of_lt hs.1 hr.1, hr.2.trans_le htstar.2⟩)
      (fun y r hr ↦ hz_super y r ⟨lt_of_le_of_lt hs.1 hr.1, hr.2.trans_le htstar.2⟩)
      (fun y ↦ hz_nn y s hs_Icc) xstar tstar ⟨hs.2.le, le_rfl⟩
    have hgs_cont : Continuous (fun y ↦ min (z y s) 1) :=
      (continuous_slice_of_slab hz_reg.continuousOn hs_Icc).min continuous_const
    have hpot_pos := heatCauchyPotential_pos_of_continuous_of_exists_pos (M := 1) hgs_cont
      (fun y ↦ by
        rw [abs_of_nonneg (le_min (hz_nn y s hs_Icc) zero_le_one)]; exact min_le_right _ _)
      (fun y ↦ le_min (hz_nn y s hs_Icc) zero_le_one) ⟨x, lt_min hz_pos_s zero_lt_one⟩
      (sub_pos.mpr hs.2) xstar
    have hz_zero : z xstar tstar = 0 := sub_eq_zero.mpr heq.symm
    linarith [hpot_pos.trans_le hle]
  intro x t ht
  suffices h0 : z x t = 0 from (sub_eq_zero.mp h0).symm
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact hIco t ⟨ht.1, hlt⟩ x
  · refine le_antisymm ?_ (hz_nn x t ⟨ht.1, htstar.2⟩)
    have hcw : ContinuousWithinAt (z x) (Ico t₀ t) t := by
      have hc := hz_reg.continuousOn
      rw [parabolicSlabClosed_def] at hc
      have hcomp : ContinuousOn (z x) (Icc t₀ t) :=
        hc.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨mem_univ x, hs.1, hs.2.trans htstar.2⟩
      exact (hcomp t ⟨ht.1, le_rfl⟩).mono Ico_subset_Icc_self
    exact hcw.closure_le (by rw [closure_Ico htstar.1.ne]; exact ⟨ht.1, le_rfl⟩)
      continuousWithinAt_const fun s hs ↦ (hIco s hs x).le

/-- **Strong parabolic comparison for $[F(p)]$ on $\overline{D}_T$ (strict separation).** For
$0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, if a subsolution and supersolution to $[F(p)]$ on
$\overline{D}_T$ do not coincide identically at $t = 0$, then $u_{\mathrm{sub}}(x, t) <
u_{\mathrm{sup}}(x, t)$ throughout $D_T$. -/
theorem strong_comparison_sublinearFujita_of_ne_initial {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearFujitaSubsol p T u₀ u_sub)
    (hsup : IsSublinearFujitaSupersol p T u₀ u_sup)
    (hne : ∃ x₁, u_sub x₁ 0 ≠ u_sup x₁ 0) :
    ∀ x, ∀ t ∈ Ioc 0 T, u_sub x t < u_sup x t := by
  obtain ⟨hsub_pde, hsup_pde, hord, hpos⟩ := unpack_subsol_supersol_fujita hu₀ hsub hsup
  exact strong_comparison_sublinear_slab_of_ne_initial hp₀ hp₁ hsub_pde hsup_pde hord
    (Or.inl hpos) hne

/-- **Strong parabolic comparison for $[F(p)]$ on $\overline{D}_T$ (interior touching rigidity).**
For $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, if a subsolution and supersolution to $[F(p)]$ on
$\overline{D}_T$ agree at $(x^*, t^*) \in D_T$, then they agree throughout $\overline{D}_{t^*}$. -/
theorem strong_comparison_sublinearFujita_of_eq_at {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u_sub u_sup : ℝ → ℝ → ℝ}
    (hsub : IsSublinearFujitaSubsol p T u₀ u_sub)
    (hsup : IsSublinearFujitaSupersol p T u₀ u_sup)
    {xstar tstar : ℝ} (htstar : tstar ∈ Ioc 0 T) (heq : u_sub xstar tstar = u_sup xstar tstar) :
    ∀ x, ∀ t ∈ Icc 0 tstar, u_sub x t = u_sup x t := by
  obtain ⟨hsub_pde, hsup_pde, hord, hpos⟩ := unpack_subsol_supersol_fujita hu₀ hsub hsup
  exact strong_comparison_sublinear_slab_of_eq_at hp₀ hp₁ hsub_pde hsup_pde hord
    (Or.inl hpos) htstar heq

/-- **Uniqueness of classical solutions to $[F(p)]$ on $\overline{D}_T$.** -/
theorem eq_of_isSublinearFujitaSolSlab {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsSublinearFujitaSolSlab p T u₀ u₁)
    (hu₂ : IsSublinearFujitaSolSlab p T u₀ u₂) :
    ∀ x, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t := by
  have h1 := weak_comparison_sublinearFujita hp₀ hp₁ hu₀ hu₁.toSubsol hu₂.toSupersol
  have h2 := weak_comparison_sublinearFujita hp₀ hp₁ hu₀ hu₂.toSubsol hu₁.toSupersol
  exact fun x t ht ↦ le_antisymm (h1 x t ht) (h2 x t ht)

/-- **Uniqueness of global classical solutions to $[F(p)]$ on $\overline{D}_\infty$.** For
$0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, any two global classical solutions of $[F(p)]$ coincide
for all $x \in \mathbb{R}$ and $t \ge 0$. -/
theorem eq_of_isSublinearFujitaGlobalSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsSublinearFujitaGlobalSol p u₀ u₁)
    (hu₂ : IsSublinearFujitaGlobalSol p u₀ u₂) :
    ∀ x, ∀ t ≥ 0, u₁ x t = u₂ x t := by
  intro x t ht
  exact eq_of_isSublinearFujitaSolSlab hp₀ hp₁ hu₀
    ((isSublinearFujitaGlobalSol_iff_forall_slab.mp hu₁) (t + 1) (by linarith))
    ((isSublinearFujitaGlobalSol_iff_forall_slab.mp hu₂) (t + 1) (by linarith))
    x t ⟨ht, by linarith⟩

end Comparison

/-! ### 2. Upper ODE Barrier and Strict Sandwich Bounds -/

section UpperODEBarrier

/-- Spatially homogeneous upper ODE barrier
$\overline{u}_{\mathrm{ODE}}(p, u_0, t) = (\|u_0\|_\infty^{1 - p} + (1 - p)t)^{1 / (1 - p)}$. -/
def upperODEBarrier (p : ℝ) (u₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (supNorm u₀ ^ (1 - p) + (1 - p) * t) ^ (1 / (1 - p))

theorem upperODEBarrier_def (p : ℝ) (u₀ : ℝ → ℝ) (t : ℝ) :
    upperODEBarrier p u₀ t = (supNorm u₀ ^ (1 - p) + (1 - p) * t) ^ (1 / (1 - p)) := by rfl

@[simp, grind =]
theorem upperODEBarrier_zero {p : ℝ} (hp₁ : p < 1) (u₀ : ℝ → ℝ) :
    upperODEBarrier p u₀ 0 = supNorm u₀ := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp₁).ne'
  rw [upperODEBarrier_def, mul_zero, add_zero, ← Real.rpow_mul (supNorm_nonneg u₀),
    mul_one_div_cancel h1p, Real.rpow_one]

/-- Strict positivity of `upperODEBarrier p u₀ t` for $p < 1$, $u_0 \in K^+(\mathbb{R})$, and
$t \ge 0$. -/
theorem upperODEBarrier_pos {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < upperODEBarrier p u₀ t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have ha : 0 < supNorm u₀ ^ (1 - p) := Real.rpow_pos_of_pos hu₀.supNorm_pos _
  rw [upperODEBarrier_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Monotonicity of `upperODEBarrier p u₀` on $[0, \infty)$ for $p < 1$ and
$u_0 \in K^+(\mathbb{R})$. -/
theorem upperODEBarrier_mono {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    upperODEBarrier p u₀ t₁ ≤ upperODEBarrier p u₀ t₂ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have ha : 0 < supNorm u₀ ^ (1 - p) := Real.rpow_pos_of_pos hu₀.supNorm_pos _
  rw [upperODEBarrier_def, upperODEBarrier_def]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)

/-- Exact ODE derivative $\frac{d}{dt} \overline{u}_{\mathrm{ODE}}(p, u_0, t) =
\overline{u}_{\mathrm{ODE}}(p, u_0, t)^p$ for $p < 1$, $u_0 \in K^+(\mathbb{R})$, and $t \ge 0$. -/
theorem hasDerivAt_upperODEBarrier {p : ℝ} (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (upperODEBarrier p u₀) ((upperODEBarrier p u₀ t) ^ p) t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have ha : 0 < supNorm u₀ ^ (1 - p) := Real.rpow_pos_of_pos hu₀.supNorm_pos _
  set S : ℝ := supNorm u₀ ^ (1 - p) + (1 - p) * t
  have hS : 0 < S := by positivity
  have hlin : HasDerivAt (fun s ↦ supNorm u₀ ^ (1 - p) + (1 - p) * s) (1 - p) t := by
    simpa using ((hasDerivAt_id t).const_mul (1 - p)).const_add (supNorm u₀ ^ (1 - p))
  refine (hlin.rpow_const (Or.inl hS.ne')).congr_deriv ?_
  rw [upperODEBarrier_def, show supNorm u₀ ^ (1 - p) + (1 - p) * t = S from rfl,
    ← Real.rpow_mul hS.le, one_div_mul_eq_div,
    show 1 / (1 - p) - 1 = p / (1 - p) by field_simp [h1p.ne']; ring]
  field_simp [h1p.ne']

/-- Global classical regularity $C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$ for the spatially
homogeneous barrier `(x, t) ↦ upperODEBarrier p u₀ t`. -/
theorem isParabolicC21Global_upperODEBarrier {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsParabolicC21Global 0 (fun _ t ↦ upperODEBarrier p u₀ t) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hcont : Continuous (upperODEBarrier p u₀) := by
    rw [funext (upperODEBarrier_def p u₀)]
    exact (continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (by positivity)
  refine IsParabolicC21Global.of_uxx_ut
    ((hcont.comp continuous_snd).continuousOn)
    (fun _ _ ↦ contDiff_const)
    (fun _ _ ht ↦ (hasDerivAt_upperODEBarrier hp₁ hu₀ ht.le).differentiableAt)
    (by simpa using continuousOn_const) ?_
  have hdt_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
      deriv (upperODEBarrier p u₀) q.2 = (upperODEBarrier p u₀ q.2) ^ p :=
    fun q hq ↦ (hasDerivAt_upperODEBarrier hp₁ hu₀ hq.2.le).deriv
  exact (((hcont.rpow_const fun _ ↦ Or.inr hp₀.le).comp continuous_snd).continuousOn).congr
    fun q hq ↦ hdt_eq q hq

/-- `(x, t) ↦ upperODEBarrier p u₀ t` solves $\mathcal{N}(\overline{u}_{\mathrm{ODE}}) = 0$ for
$p < 1$, $u_0 \in K^+(\mathbb{R})$, and $t \ge 0$. -/
theorem sublinearFujitaOp_upperODEBarrier {p : ℝ} (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) {x t : ℝ} (ht : 0 ≤ t) :
    sublinearFujitaOp p (fun _ s ↦ upperODEBarrier p u₀ s) x t = 0 := by
  rw [sublinearFujitaOp_def, (hasDerivAt_upperODEBarrier hp₁ hu₀ ht).deriv,
    sublinearReaction_of_nonneg (upperODEBarrier_pos hp₁ hu₀ ht).le]
  simp

/-- `(x, t) ↦ upperODEBarrier p u₀ t` is a supersolution to $[F(p)]$ on $\overline{D}_T$ for every
$T > 0$, $0 < p < 1$, and $u_0 \in K^+(\mathbb{R})$. -/
theorem isSublinearFujitaSupersol_upperODEBarrier {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsSublinearFujitaSupersol p T u₀ (fun _ t ↦ upperODEBarrier p u₀ t) := by
  rw [isSublinearFujitaSupersol_def]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSublinearPDESupersolSlab_def]
    refine ⟨hT, (isParabolicC21Global_upperODEBarrier hp₀ hp₁ hu₀).toSlab T, ?_, fun x t ht ↦ ?_⟩
    · rw [isBoundedOnSlab_def]
      refine ⟨upperODEBarrier p u₀ T, fun _ t ht ↦ ?_⟩
      rw [abs_of_pos (upperODEBarrier_pos hp₁ hu₀ ht.1)]
      exact upperODEBarrier_mono hp₁ hu₀ ht.1 ht.2
    · rw [sublinearFujitaOpSlab_eq_of_global
          (isParabolicC21Global_upperODEBarrier hp₀ hp₁ hu₀) x ht,
        sublinearFujitaOp_upperODEBarrier hp₁ hu₀ ht.1.le]
  · rw [upperODEBarrier_zero hp₁]
    exact hu₀.le_supNorm x

/-- **Strict homogeneous lower bound on $D_\infty$:** for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$,
and any global solution $u$ of $[F(p)]$, $((1 - p)t)^{1 / (1 - p)} < u(x, t)$ for all
$x \in \mathbb{R}$ and $t > 0$. -/
theorem homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∀ x, ∀ t > 0, homogeneousSublinearState p t < u x t := by
  intro x t ht
  have hu_slab := (isSublinearFujitaGlobalSol_iff_forall_slab.mp hu) t ht
  have hsub : IsSublinearFujitaSubsol p t u₀ (fun _ s ↦ homogeneousSublinearState p s) := by
    rw [isSublinearFujitaSubsol_def]
    refine ⟨isSublinearPDESubsolSlab_homogeneousSublinearState hp₁ le_rfl ht,
      fun y ↦ by rw [homogeneousSublinearState_zero hp₁]; exact hu₀.nonneg y⟩
  have hu_init : ∀ y, u y 0 = u₀ y := (isSublinearFujitaGlobalSol_def p u₀ u |>.mp hu).2.2.1
  obtain ⟨x₁, _, hx₁⟩ := hu₀.exists_pos_mem_Ioo
  exact strong_comparison_sublinearFujita_of_ne_initial hp₀ hp₁ hu₀ hsub hu_slab.toSupersol
    ⟨x₁, by rw [homogeneousSublinearState_zero hp₁, hu_init x₁]; exact hx₁.ne⟩
    x t ⟨ht, le_rfl⟩

/-- **Strict ODE upper bound on $D_\infty$:** for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$, and any
global solution $u$ of $[F(p)]$, $u(x, t) < (\|u_0\|_\infty^{1 - p} + (1 - p)t)^{1 / (1 - p)}$
for all $x \in \mathbb{R}$ and $t > 0$. -/
theorem lt_upperODEBarrier_of_isSublinearFujitaGlobalSol {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∀ x, ∀ t > 0, u x t < upperODEBarrier p u₀ t := by
  intro x t ht
  have hu_slab := (isSublinearFujitaGlobalSol_iff_forall_slab.mp hu) t ht
  have hu_init : ∀ y, u y 0 = u₀ y := (isSublinearFujitaGlobalSol_def p u₀ u |>.mp hu).2.2.1
  obtain ⟨x₁, hx₁⟩ := hu₀.exists_lt_supNorm
  exact strong_comparison_sublinearFujita_of_ne_initial hp₀ hp₁ hu₀ hu_slab.toSubsol
    (isSublinearFujitaSupersol_upperODEBarrier hp₀ hp₁ ht hu₀)
    ⟨x₁, by rw [hu_init x₁, upperODEBarrier_zero hp₁]; exact hx₁.ne⟩
    x t ⟨ht, le_rfl⟩

/-- **Strict sandwich bounds on $D_\infty$:** for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, every
global classical solution $u$ of $[F(p)]$ satisfies
$$((1 - p)t)^{1 / (1 - p)} < u(x, t) <
  \bigl(\|u_0\|_\infty^{1 - p} + (1 - p)t\bigr)^{1 / (1 - p)}$$
at every $(x, t) \in D_\infty$. -/
theorem mem_Ioo_of_isSublinearFujitaGlobalSol {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u)
    {x t : ℝ} (hxt : (x, t) ∈ parabolicDomainInfty) :
    u x t ∈ Ioo (homogeneousSublinearState p t) (upperODEBarrier p u₀ t) := by
  rw [mem_parabolicDomainInfty] at hxt
  exact ⟨homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t hxt,
    lt_upperODEBarrier_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t hxt⟩

end UpperODEBarrier

end Papers.arxiv_2411_07437
