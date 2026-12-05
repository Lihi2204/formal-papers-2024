module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v2), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.BandConvergence
public import Papers.arxiv_2411_17564.DiamondMesh

import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concrete 4-Triangle Diamond Thin-Cap-Band Joint Non-Vacuity Witness

This module formalizes a concrete non-degenerate 4-triangle diamond triangulation with a thin cap
element (`bandMesh = {diamondCapTri hε}`) and quartic Dirichlet bubble solution
`diamondQuarticFun` on `diamondOpen`, jointly inhabiting all hypotheses of Theorem 4
(`thm_FEM_modified`) and Theorem 6 (`thm_FEM_modified_band_opt`) of `arXiv:2411.17564v2` under
standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`): Section 3.1 (Theorem 4 and Theorem 6).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian Matrix RealInnerProductSpace
  Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d


section JointNonVacuityWitness

/-- Quartic Dirichlet bubble `u(x, y) = (1 - (x - 1 + y)^2) * (1 - (x - 1 - y)^2)` vanishing on
`frontier diamondOpen`. -/
@[expose] def diamondQuarticFun (x : Euc[2]) : ℝ :=
  (1 - (x.ofLp 0 - 1 + x.ofLp 1) ^ 2) * (1 - (x.ofLp 0 - 1 - x.ofLp 1) ^ 2)

theorem diamondQuarticFun_def (x : Euc[2]) :
    diamondQuarticFun x =
      (1 - (x.ofLp 0 - 1 + x.ofLp 1) ^ 2) * (1 - (x.ofLp 0 - 1 - x.ofLp 1) ^ 2) := by rfl

theorem contDiff_diamondQuarticFun : ContDiff ℝ ⊤ diamondQuarticFun := by
  have h0 : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff
  have hp : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 0 - 1 + x.ofLp 1) :=
    ((h0.sub contDiff_const).add h1)
  have hm : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 0 - 1 - x.ofLp 1) :=
    ((h0.sub contDiff_const).sub h1)
  exact (contDiff_const.sub (hp.pow 2)).mul (contDiff_const.sub (hm.pow 2))

theorem gradient_diamondQuarticFun_eq (x : Euc[2]) :
    let u := x.ofLp 0 - 1 + x.ofLp 1
    let v := x.ofLp 0 - 1 - x.ofLp 1
    let g0 := -2 * u * (1 - v ^ 2) - 2 * v * (1 - u ^ 2)
    let g1 := -2 * u * (1 - v ^ 2) + 2 * v * (1 - u ^ 2)
    gradient diamondQuarticFun x = diamondPt g0 g1 := by
  intro u v g0 g1
  let pr0 : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let pr1 : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let hu_fd := ((pr0.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) x)).add
    pr1.hasFDerivAt).congr_fderiv (congrArg (· + pr1) (sub_zero pr0))
  let hv_fd := ((pr0.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) x)).sub
    pr1.hasFDerivAt).congr_fderiv (congrArg (· - pr1) (sub_zero pr0))
  let hu2_fd : HasFDerivAt ((fun _ : Euc[2] ↦ (1 : ℝ)) - ((⇑pr0 - fun _ ↦ 1) + ⇑pr1) ^ 2)
      ((-(2 * u)) • (pr0 + pr1)) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub (hu_fd.pow 2)).congr_fderiv (by
      ext h
      simp only [sub_apply, zero_apply, smul_apply, add_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul, pr0, pr1, EuclideanSpace.proj, PiLp.proj_apply]
      dsimp only [u]; ring)
  let hv2_fd : HasFDerivAt ((fun _ : Euc[2] ↦ (1 : ℝ)) - ((⇑pr0 - fun _ ↦ 1) - ⇑pr1) ^ 2)
      ((-(2 * v)) • (pr0 - pr1)) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub (hv_fd.pow 2)).congr_fderiv (by
      ext h
      simp only [sub_apply, zero_apply, smul_apply, Pi.sub_apply, smul_eq_mul, pr0, pr1,
        EuclideanSpace.proj, PiLp.proj_apply]
      dsimp only [v]; ring)
  have hclm : ((1 - u ^ 2) • ((-(2 * v)) • (pr0 - pr1)) +
      (1 - v ^ 2) • ((-(2 * u)) • (pr0 + pr1))) = innerSL ℝ (diamondPt g0 g1) := by
    ext h
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, pr0, pr1, EuclideanSpace.proj,
      PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, diamondPt_0,
      diamondPt_1, RCLike.inner_apply, conj_trivial]
    dsimp only [g0, g1, u, v]; ring
  let hmul := (hu2_fd.mul hv2_fd).congr_fderiv hclm
  have hfun_eq : (((fun _ : Euc[2] ↦ (1 : ℝ)) - ((⇑pr0 - fun _ ↦ 1) + ⇑pr1) ^ 2) *
      ((fun _ : Euc[2] ↦ (1 : ℝ)) - ((⇑pr0 - fun _ ↦ 1) - ⇑pr1) ^ 2)) =
      diamondQuarticFun := funext fun _ ↦ rfl
  rw [gradient, ← hfun_eq, hmul.fderiv]
  exact (InnerProductSpace.toDual ℝ Euc[2]).symm_apply_apply _

theorem contDiff_gradient_diamondQuarticFun :
    ContDiff ℝ ⊤ (gradient diamondQuarticFun) := by
  have h0 : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 0 - 1 + x.ofLp 1) :=
    ((h0.sub contDiff_const).add h1)
  have hv : ContDiff ℝ ⊤ (fun x : Euc[2] ↦ x.ofLp 0 - 1 - x.ofLp 1) :=
    ((h0.sub contDiff_const).sub h1)
  have htu : ContDiff ℝ ⊤ (fun x : Euc[2] ↦
      -2 * (x.ofLp 0 - 1 + x.ofLp 1) * (1 - (x.ofLp 0 - 1 - x.ofLp 1) ^ 2)) :=
    ((contDiff_const.mul hu).mul (contDiff_const.sub (hv.pow 2)))
  have htv : ContDiff ℝ ⊤ (fun x : Euc[2] ↦
      2 * (x.ofLp 0 - 1 - x.ofLp 1) * (1 - (x.ofLp 0 - 1 + x.ofLp 1) ^ 2)) :=
    ((contDiff_const.mul hv).mul (contDiff_const.sub (hu.pow 2)))
  have heq : gradient diamondQuarticFun = fun x ↦
      ((-2 * (x.ofLp 0 - 1 + x.ofLp 1) * (1 - (x.ofLp 0 - 1 - x.ofLp 1) ^ 2) -
        2 * (x.ofLp 0 - 1 - x.ofLp 1) * (1 - (x.ofLp 0 - 1 + x.ofLp 1) ^ 2)) • diamondPt 1 0) +
      ((-2 * (x.ofLp 0 - 1 + x.ofLp 1) * (1 - (x.ofLp 0 - 1 - x.ofLp 1) ^ 2) +
        2 * (x.ofLp 0 - 1 - x.ofLp 1) * (1 - (x.ofLp 0 - 1 + x.ofLp 1) ^ 2)) •
        diamondPt 0 1) := by
    ext x i; rw [gradient_diamondQuarticFun_eq x]; fin_cases i <;> simp
  rw [heq]
  exact ((htu.sub htv).smul contDiff_const).add ((htu.add htv).smul contDiff_const)

theorem diamondQuarticFun_eq_zero_on_frontier {x : Euc[2]} (hx : x ∈ frontier diamondOpen) :
    diamondQuarticFun x = 0 := by
  rw [frontier_diamondOpen, mem_ofPred_eq] at hx
  rw [diamondQuarticFun_def]
  rcases abs_cases (x.ofLp 0 - 1) with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
    rcases abs_cases (x.ofLp 1) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · have : (x.ofLp 0 - 1 + x.ofLp 1) ^ 2 = 1 := by
      rw [show x.ofLp 0 - 1 + x.ofLp 1 = 1 by linarith]; ring
    rw [this, sub_self, zero_mul]
  · have : (x.ofLp 0 - 1 - x.ofLp 1) ^ 2 = 1 := by
      rw [show x.ofLp 0 - 1 - x.ofLp 1 = 1 by linarith]; ring
    rw [this, sub_self, mul_zero]
  · have : (x.ofLp 0 - 1 - x.ofLp 1) ^ 2 = 1 := by
      rw [show x.ofLp 0 - 1 - x.ofLp 1 = -1 by linarith]; ring
    rw [this, sub_self, mul_zero]
  · have : (x.ofLp 0 - 1 + x.ofLp 1) ^ 2 = 1 := by
      rw [show x.ofLp 0 - 1 + x.ofLp 1 = -1 by linarith]; ring
    rw [this, sub_self, zero_mul]

private lemma weak_poisson_diamondQuarticFun_aux
    (f : Lp ℝ 2 (volume.restrict (diamondOpens : Set Euc[2])))
    (u₀ : TauCeti.w1p0Submodule volume diamondOpens 2)
    (hf_ae : (f : Euc[2] → ℝ) =ᵐ[volume.restrict (diamondOpens : Set Euc[2])]
      fun x ↦ -Δ diamondQuarticFun x)
    (hu2_grad : (TauCeti.W1p.gradient u₀.1 : Euc[2] → Euc[2]) =ᵐ[volume.restrict
      (diamondOpens : Set Euc[2])] gradient diamondQuarticFun) :
    IsWeakPoissonSolution diamondOpens f u₀ := by
  have hint_u_grad : ∀ ψ : 𝓓(diamondOpens, ℝ),
      ∫ x in (diamondOpens : Set Euc[2]), ⟪TauCeti.W1p.gradient u₀.1 x,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) x⟫ =
        ∫ x in (diamondOpens : Set Euc[2]), (f : Euc[2] → ℝ) x *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) x := by
    intro ψ
    have hgv := TauCeti.W1p.gradient_ofTestFunctionₗ
      (mu := volume) (Omega := diamondOpens) (p := 2) ψ
    have hvv := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := diamondOpens)
      (p := 2) ψ
    have hlhs : ∫ x in (diamondOpens : Set Euc[2]), ⟪TauCeti.W1p.gradient u₀.1 x,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) x⟫ =
        ∫ x, ⟪gradient diamondQuarticFun x, gradient (ψ : Euc[2] → ℝ) x⟫ := by
      have hg_ae : (TauCeti.W1p.gradient
          (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) : Euc[2] → Euc[2])
          =ᵐ[volume.restrict (diamondOpens : Set Euc[2])] gradient (ψ : Euc[2] → ℝ) := by
        rw [hgv]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
      have hsub : ∫ x in (diamondOpens : Set Euc[2]), ⟪TauCeti.W1p.gradient u₀.1 x,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) x⟫ =
          ∫ x in (diamondOpens : Set Euc[2]),
            ⟪gradient diamondQuarticFun x, gradient (ψ : Euc[2] → ℝ) x⟫ :=
        integral_congr_ae (hu2_grad.mp (hg_ae.mono fun _ h1 h2 ↦ by dsimp only; rw [h1, h2]))
      rw [hsub]
      exact TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient ψ
        (gradient diamondQuarticFun) ψ.tsupport_subset
    have hrhs : ∫ x in (diamondOpens : Set Euc[2]), (f : Euc[2] → ℝ) x *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) x =
        -∫ x, (ψ : Euc[2] → ℝ) x * Δ diamondQuarticFun x := by
      have h1 : ∫ x in (diamondOpens : Set Euc[2]), (f : Euc[2] → ℝ) x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) x =
          ∫ x in (diamondOpens : Set Euc[2]), -((ψ : Euc[2] → ℝ) x * Δ diamondQuarticFun x) :=
        integral_congr_ae (hf_ae.mp (hvv.mono fun x hx1 hx2 ↦ by
          dsimp only; rw [hx1, hx2]; ring))
      rw [h1, integral_neg, ← neg_inj, neg_neg, neg_neg]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : (ψ : Euc[2] → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hts ↦ hx (ψ.tsupport_subset hts)
        rw [h0, zero_mul]
    rw [hlhs, hrhs]
    exact TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (contDiff_diamondQuarticFun.of_le (by simp)) (ψ.contDiff.of_le (by simp))
      ψ.hasCompactSupport
  let F : TauCeti.W1p volume diamondOpens 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (TauCeti.W1p.gradient u₀.1)).comp TauCeti.W1p.gradientL) -
      ((innerSL ℝ f).comp TauCeti.W1p.valueL)
  have hclosed : IsClosed {w : TauCeti.W1p volume diamondOpens 2 | F w = 0} :=
    isClosed_singleton.preimage F.continuous
  have hF_eval (w : TauCeti.W1p volume diamondOpens 2) :
      F w = (∫ x in (diamondOpens : Set Euc[2]),
          ⟪TauCeti.W1p.gradient u₀.1 x, TauCeti.W1p.gradient w x⟫) -
        ∫ x in (diamondOpens : Set Euc[2]), (f : Euc[2] → ℝ) x * TauCeti.W1p.value w x := by
    simp only [F, sub_apply, ContinuousLinearMap.comp_apply,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply, innerSL_apply_apply]
    change ⟪TauCeti.W1p.gradient u₀.1, TauCeti.W1p.gradient w⟫ - ⟪f, TauCeti.W1p.value w⟫ = _
    rw [L2.inner_def, L2.inner_def]
    refine congrArg₂ (· - ·) rfl ?_
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  intro v
  have hv0 : F v.1 = 0 := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ by
    change F (TauCeti.W1p.ofTestFunctionₗ volume diamondOpens 2 ψ) = 0
    rw [hF_eval]; exact sub_eq_zero.mpr (hint_u_grad ψ)) v.2
  rw [hF_eval] at hv0
  exact sub_eq_zero.mp hv0

private lemma exists_wkp_diamondQuarticFun :
    ∃ u : TauCeti.Wkp volume diamondOpens ∞ 2,
      (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] diamondQuarticFun := by
  have hcomp_c : IsCompact diamondClosed := by
    rw [← closure_diamondOpen]; exact diamondOpen_isBounded.isCompact_closure
  have hsub_c : (diamondOpens : Set Euc[2]) ⊆ diamondClosed := fun _ hx ↦
    closure_diamondOpen ▸ subset_closure hx
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := diamondOpens) (p := (∞ : ℝ≥0∞)) 2 isOpen_univ
    (contDiff_diamondQuarticFun.of_le le_top).contDiffOn hcomp_c hsub_c (Set.subset_univ _)

private lemma exists_w1p0_diamondQuarticFun :
    ∃ u₀ : TauCeti.w1p0Submodule volume diamondOpens 2,
      (TauCeti.W1p.value u₀.1 : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] diamondQuarticFun := by
  have hcomp_c : IsCompact diamondClosed := by
    rw [← closure_diamondOpen]; exact diamondOpen_isBounded.isCompact_closure
  have hsub_c : (diamondOpens : Set Euc[2]) ⊆ diamondClosed := fun _ hx ↦
    closure_diamondOpen ▸ subset_closure hx
  obtain ⟨u2, hu2_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := diamondOpens) (p := 2) 1 isOpen_univ
    (contDiff_diamondQuarticFun.of_le le_top).contDiffOn hcomp_c hsub_c (Set.subset_univ _)
  have hu2_ae' : TauCeti.W1p.value u2 =ᵐ[volume.restrict diamondOpen] diamondQuarticFun := by
    simpa only [TauCeti.Wkp.value_one, coe_diamondOpens] using hu2_ae
  have hu2_mem : u2 ∈ TauCeti.w1p0Submodule volume diamondOpens 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) diamondOpen_isBounded
      contDiff_diamondQuarticFun.continuous.continuousOn
      (fun _ hx ↦ diamondQuarticFun_eq_zero_on_frontier hx) hu2_ae'
  exact ⟨⟨u2, hu2_mem⟩, hu2_ae'⟩

private lemma exists_forcing_diamondQuarticFun :
    ∃ f : Lp ℝ 2 (volume.restrict diamondOpen),
      (f : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] fun x ↦ -Δ diamondQuarticFun x := by
  have hcomp_c : IsCompact diamondClosed := by
    rw [← closure_diamondOpen]; exact diamondOpen_isBounded.isCompact_closure
  have hsub_c : (diamondOpens : Set Euc[2]) ⊆ diamondClosed := fun _ hx ↦
    closure_diamondOpen ▸ subset_closure hx
  let negΔu : Euc[2] → ℝ := fun x ↦ -Δ diamondQuarticFun x
  have hnegΔu_cont : Continuous negΔu :=
    (contDiff_diamondQuarticFun.of_le le_top).continuous_laplacian.neg
  obtain ⟨C, hC⟩ := hcomp_c.exists_bound_of_continuousOn hnegΔu_cont.continuousOn
  have : IsFiniteMeasure (volume.restrict diamondOpen) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact diamondOpen_isBounded.measure_lt_top⟩
  have hnegΔu_mem : MemLp negΔu 2 (volume.restrict diamondOpen) :=
    MeasureTheory.memLp_of_bounded
      ((ae_restrict_iff' isOpen_diamondOpen.measurableSet).mpr
        (.of_forall fun x hx ↦ abs_le.mp (hC x (hsub_c hx))))
      hnegΔu_cont.aestronglyMeasurable 2
  exact ⟨hnegΔu_mem.toLp negΔu, hnegΔu_mem.coeFn_toLp⟩

/-- Weak Poisson problem `-Δ(diamondQuarticFun) = f` on `diamondOpens` with zero Dirichlet
trace `u₀ ∈ H^1_0(diamondOpen)`. -/
theorem exists_weak_diamondQuarticFun :
    ∃ (f : Lp ℝ 2 (volume.restrict diamondOpen))
      (u : TauCeti.Wkp volume diamondOpens ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume diamondOpens 2),
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] diamondQuarticFun) ∧
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen]
        TauCeti.W1p.value u₀.1) ∧
      IsWeakPoissonSolution diamondOpens f u₀ := by
  obtain ⟨u, hu_ae⟩ := exists_wkp_diamondQuarticFun
  obtain ⟨u₀, hu2_ae'⟩ := exists_w1p0_diamondQuarticFun
  obtain ⟨f, hf_ae⟩ := exists_forcing_diamondQuarticFun
  have hu_u0 : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen]
      TauCeti.W1p.value u₀.1 := hu_ae.trans hu2_ae'.symm
  have hu2_grad : (TauCeti.W1p.gradient u₀.1 : Euc[2] → Euc[2]) =ᵐ[volume.restrict diamondOpen]
      gradient diamondQuarticFun := by
    have hcl := ((TauCeti.W1p.hasWeakFDerivOn u₀.1).congr_ae hu2_ae').ae_eq_fderiv
      ((contDiff_diamondQuarticFun.continuous_fderiv (by simp)).continuousOn.locallyIntegrableOn
        isOpen_diamondOpen.measurableSet)
      (fun x _ ↦ (contDiff_diamondQuarticFun.differentiable (by simp)).differentiableAt)
    filter_upwards [hcl] with x hx
    rw [gradient, ← hx]; exact ((InnerProductSpace.toDual ℝ Euc[2]).symm_apply_apply _).symm
  exact ⟨f, u, u₀, hu_ae, hu_u0, weak_poisson_diamondQuarticFun_aux f u₀ hf_ae hu2_grad⟩

private lemma exists_weak_diamondQuarticFun_of_opens (U : Opens Euc[2])
    (hU : (U : Set Euc[2]) = diamondOpen) :
    ∃ (f : Lp ℝ 2 (volume.restrict (U : Set Euc[2])))
      (u : TauCeti.Wkp volume U ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume U 2),
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] diamondQuarticFun) ∧
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen]
        TauCeti.W1p.value u₀.1) ∧
      IsWeakPoissonSolution U f u₀ := by
  rcases U with ⟨s, hs⟩
  simp only [Opens.coe_mk] at hU
  subst hU
  exact exists_weak_diamondQuarticFun

theorem norm_lp_top_pos_of_ae_eq_continuous {F : Type*} [NormedAddCommGroup F]
    {U : Set Euc[2]} (hU : IsOpen U) {G : Lp F ∞ (volume.restrict U)} {g : Euc[2] → F}
    (hg : Continuous g) (hae : (G : Euc[2] → F) =ᵐ[volume.restrict U] g)
    {x₀ : Euc[2]} (hx₀ : x₀ ∈ U) (hg0 : g x₀ ≠ 0) : 0 < ‖G‖ := by
  by_contra hle
  have hnorm0 : ‖G‖ ≤ 0 := not_lt.mp hle
  have hV_open : IsOpen (U ∩ {x | 0 < ‖g x‖}) := hU.inter (isOpen_lt continuous_const hg.norm)
  have hnull : (volume.restrict U) (U ∩ {x | 0 < ‖g x‖}) = 0 := by
    have hae0 : ∀ᵐ x ∂volume.restrict U, ‖g x‖ ≤ 0 := by
      filter_upwards [hae, MeasureTheory.Lp.ae_norm_le_norm_top G] with x hx1 hx2
      rw [← hx1]; exact hx2.trans hnorm0
    exact measure_mono_null (fun x hx ↦ not_le.mpr hx.2) (ae_iff.mp hae0)
  rw [Measure.restrict_apply' hU.measurableSet,
    Set.inter_eq_self_of_subset_left Set.inter_subset_left] at hnull
  exact hV_open.measure_ne_zero volume ⟨x₀, ⟨hx₀, norm_pos_iff.mpr hg0⟩⟩ hnull

private lemma diamond_w1_w2_pos {ε : ℝ} (hε : 0 < ε) (hεlt : ε < 1)
    (hmesh : IsConformingSimplicialMesh diamondOpen (diamondMesh hε hεlt))
    (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
    (hu_quartic : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen]
      diamondQuarticFun) :
    let bandMesh : Finset (Affine.Triangle ℝ Euc[2]) := {diamondCapTri hε}
    let hband : bandMesh ⊆ diamondMesh hε hεlt :=
      Finset.singleton_subset_iff.mpr (diamondCapTri_mem_diamondMesh hε hεlt)
    0 < w1InfBandSeminorm hmesh hband u ∧ 0 < w2InfBandSeminorm hmesh hband u := by
  intro bandMesh hband
  let Tc := diamondCapTri hε
  have hTc_m : Tc ∈ diamondMesh hε hεlt := diamondCapTri_mem_diamondMesh hε hεlt
  let uTc := w2InfOnSimplex hmesh u hTc_m
  have hx0_int : diamondPt 1 (ε / 2) ∈ (FiniteElement.simplexOpenInterior Tc : Set Euc[2]) := by
    rw [FiniteElement.coe_simplexOpenInterior, mem_diamondCapTri_int]
    simp only [diamondPt_0, diamondPt_1]; exact ⟨by linarith, by nlinarith, by nlinarith⟩
  have hgrad_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uTc) : Euc[2] → Euc[2]) =ᵐ[
      volume.restrict (FiniteElement.simplexOpenInterior Tc : Set Euc[2])]
      gradient diamondQuarticFun := by
    have h1 := gradient_w2InfOnSimplex_ae hmesh u hTc_m
    have hu_loc : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → ℝ) =ᵐ[
        volume.restrict diamondOpen] diamondQuarticFun := by
      simpa only [TauCeti.Wkp.value_firstOrder] using hu_quartic
    have h2 := ((TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 u)).congr_ae
      hu_loc).ae_eq_fderiv
      ((contDiff_diamondQuarticFun.continuous_fderiv (by simp)).continuousOn.locallyIntegrableOn
        isOpen_diamondOpen.measurableSet)
      (fun x _ ↦ (contDiff_diamondQuarticFun.differentiable (by simp)).differentiableAt)
    have h3 : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → Euc[2])
        =ᵐ[volume.restrict diamondOpen] gradient diamondQuarticFun := by
      filter_upwards [h2] with x hx
      rw [gradient, ← hx]; exact ((InnerProductSpace.toDual ℝ Euc[2]).symm_apply_apply _).symm
    exact h1.trans (ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset hTc_m) h3)
  have hw1_pos : 0 < w1InfBandSeminorm hmesh hband u := by
    have hw1_eq : w1InfBandSeminorm hmesh hband u =
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uTc)‖ :=
      w1InfBandSeminorm_singleton hmesh hband u
    have hg0 : gradient diamondQuarticFun (diamondPt 1 (ε / 2)) ≠ 0 := fun hzero ↦ by
      have hev := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hzero
      rw [gradient_diamondQuarticFun_eq] at hev
      simp only [diamondPt_0, diamondPt_1, sub_self, zero_add, zero_sub, WithLp.ofLp_zero,
        Pi.zero_apply] at hev
      nlinarith
    rw [hw1_eq]
    exact norm_lp_top_pos_of_ae_eq_continuous (FiniteElement.simplexOpenInterior Tc).isOpen
      contDiff_gradient_diamondQuarticFun.continuous hgrad_ae hx0_int hg0
  have hw2_pos : 0 < w2InfBandSeminorm hmesh hband u := by
    have hw2_eq : w2InfBandSeminorm hmesh hband u = ‖TauCeti.Wkp.iteratedGradient 1 uTc‖ :=
      w2InfBandSeminorm_singleton hmesh hband u
    have hweak2 : TauCeti.HasWeakFDerivOn volume (FiniteElement.simplexOpenInterior Tc)
        (gradient diamondQuarticFun) (TauCeti.Wkp.iteratedGradient 1 uTc) := by
      refine (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 uTc).congr_ae ?_
      rw [← TauCeti.Wkp.gradient_firstOrder_one uTc]; exact hgrad_ae
    have hhess_ae : (TauCeti.Wkp.iteratedGradient 1 uTc : Euc[2] → Euc[2] →L[ℝ] Euc[2]) =ᵐ[
        volume.restrict (FiniteElement.simplexOpenInterior Tc : Set Euc[2])]
        fderiv ℝ (gradient diamondQuarticFun) :=
      hweak2.ae_eq_fderiv
        ((contDiff_gradient_diamondQuarticFun.continuous_fderiv
          (by simp)).continuousOn.locallyIntegrableOn
          (FiniteElement.simplexOpenInterior Tc).isOpen.measurableSet)
        (fun x _ ↦
          (contDiff_gradient_diamondQuarticFun.differentiable (by simp)).differentiableAt)
    have hfderiv_ne : fderiv ℝ (gradient diamondQuarticFun) (diamondPt 1 (ε / 2)) ≠ 0 := by
      let gradY : ℝ → ℝ := fun y ↦ (gradient diamondQuarticFun (diamondPt 1 y)).ofLp 1
      have hgradY_eq : ∀ y : ℝ, gradY y = -4 * y + 4 * y ^ 3 := fun y ↦ by
        dsimp only [gradY]; rw [gradient_diamondQuarticFun_eq]
        simp only [diamondPt_0, diamondPt_1]; ring
      have hd_poly : HasDerivAt gradY (-4 + 12 * (ε / 2) ^ 2) (ε / 2) := by
        have hp : HasDerivAt (fun y : ℝ ↦ -4 * y + 4 * y ^ 3)
            (-4 * 1 + 4 * (3 * (ε / 2) ^ 2)) (ε / 2) :=
          ((hasDerivAt_id (ε / 2)).const_mul (-4)).fun_add
            ((hasDerivAt_pow 3 (ε / 2)).const_mul 4)
        convert hp.congr_of_eventuallyEq (Filter.Eventually.of_forall hgradY_eq) using 1; ring
      have hd_chain : HasDerivAt gradY
          ((fderiv ℝ (gradient diamondQuarticFun) (diamondPt 1 (ε / 2))
            (diamondPt 0 1)).ofLp 1) (ε / 2) := by
        have hpath_eq :
            (fun t : ℝ ↦ diamondPt 1 t) = fun t ↦ diamondPt 1 0 + t • diamondPt 0 1 := by
          ext t i; fin_cases i <;> simp
        have hpath : HasDerivAt (fun t : ℝ ↦ diamondPt 1 t) (diamondPt 0 1) (ε / 2) := by
          rw [hpath_eq]
          simpa using
            ((hasDerivAt_id (ε / 2)).smul_const (diamondPt 0 1)).const_add (diamondPt 1 0)
        have hg_fd : HasFDerivAt (gradient diamondQuarticFun)
            (fderiv ℝ (gradient diamondQuarticFun) (diamondPt 1 (ε / 2)))
            (diamondPt 1 (ε / 2)) :=
          (contDiff_gradient_diamondQuarticFun.differentiable (by simp) _).hasFDerivAt
        exact (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          (ε / 2) (hg_fd.comp_hasDerivAt (ε / 2) hpath)
      have hval := hd_chain.unique hd_poly
      intro hzero; rw [hzero] at hval
      simp only [zero_apply, WithLp.ofLp_zero, Pi.zero_apply] at hval; nlinarith
    rw [hw2_eq]
    exact norm_lp_top_pos_of_ae_eq_continuous (FiniteElement.simplexOpenInterior Tc).isOpen
      (contDiff_gradient_diamondQuarticFun.continuous_fderiv (by simp))
      hhess_ae hx0_int hfderiv_ne
  exact ⟨hw1_pos, hw2_pos⟩

private lemma diamond_bulk_and_band_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hεlt : ε < 1) :
    let bandMesh : Finset (Affine.Triangle ℝ Euc[2]) := {diamondCapTri hε}
    volume.real (bandSet bandMesh) ≤ (ε / 2) * 4 ∧
    (∀ K ∈ bulkMesh (diamondMesh hε hεlt) bandMesh,
      FiniteElement.maxTriangleAngle K ≤ 3 * Real.pi / 4) ∧
    (∀ K ∈ bulkMesh (diamondMesh hε hεlt) bandMesh, Metric.diam K.closedInterior ≤ 2) ∧
    (∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ 2) ∧
    (∀ K ∈ bandMesh, ε / 2 ≤ FiniteElement.simplexMinAltitude K) := by
  intro bandMesh
  have hvol : volume.real (bandSet bandMesh) ≤ (ε / 2) * 4 := by
    dsimp only [bandMesh]
    rw [bandSet_def, Finset.set_biUnion_singleton, volume_real_diamondCapTri hε]
    linarith
  obtain ⟨hang_b, hang_l, hang_r⟩ := maxTriangleAngle_diamondBulk_le hε hε1
  have hbulk_ang : ∀ K ∈ bulkMesh (diamondMesh hε hεlt) bandMesh,
      FiniteElement.maxTriangleAngle K ≤ 3 * Real.pi / 4 := fun K hK ↦ by
    have hKm := (mem_bulkMesh_iff.mp hK).1
    rw [mem_diamondMesh_iff] at hKm
    rcases hKm with rfl | rfl | rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) (mem_bulkMesh_iff.mp hK).2
    · exact hang_b
    · exact hang_l
    · exact hang_r
  obtain ⟨hd_b, hd_l, hd_r⟩ := diam_diamondBulk_le hε hε1
  have hbulk_diam : ∀ K ∈ bulkMesh (diamondMesh hε hεlt) bandMesh,
      Metric.diam K.closedInterior ≤ 2 := fun K hK ↦ by
    have hKm := (mem_bulkMesh_iff.mp hK).1
    rw [mem_diamondMesh_iff] at hKm
    rcases hKm with rfl | rfl | rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) (mem_bulkMesh_iff.mp hK).2
    · exact hd_b
    · exact hd_l
    · exact hd_r
  have hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ 2 := fun K hK ↦ by
    rw [Finset.mem_singleton.mp hK]; exact (diam_diamondCapTri_eq hε hε1).le
  have hband_alt : ∀ K ∈ bandMesh, ε / 2 ≤ FiniteElement.simplexMinAltitude K := fun K hK ↦ by
    rw [Finset.mem_singleton.mp hK]; exact simplexMinAltitude_diamondCapTri_ge hε hε1
  exact ⟨hvol, hbulk_ang, hbulk_diam, hband_diam, hband_alt⟩

private lemma diamond_joint_witness_thm4_thm7_core {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hεlt : ε < 1) (hmesh : IsConformingSimplicialMesh diamondOpen (diamondMesh hε hεlt))
    (hband : ({diamondCapTri hε} : Finset (Affine.Triangle ℝ Euc[2])) ⊆ diamondMesh hε hεlt) :
    let bandMesh : Finset (Affine.Triangle ℝ Euc[2]) := {diamondCapTri hε}
    ∃ (f : Lp ℝ 2 (volume.restrict (hmesh.openDomain : Set Euc[2])))
      (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
      (u_h : ConformingP1Space hmesh),
      let w1 := w1InfBandSeminorm hmesh hband u
      let w2 := w2InfBandSeminorm hmesh hband u
      let D := bandOptD FiniteElement.planarCircumradiusConst 2 (ε / 2) w1 w2
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen]
        TauCeti.W1p.value u₀.1) ∧
      IsWeakPoissonSolution hmesh.openDomain f u₀ ∧
      IsTemperedFEMSolution hmesh bandMesh D f u_h ∧
      0 < w1 ∧ 0 < w2 ∧ 0 < D ∧ D ≤ 1 ∧
        (h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h ≤
          4 * (FiniteElement.maxAngleInterpConst (3 * Real.pi / 4)) ^ 2 * 2 ^ 2 *
              h2BulkSeminormSq hmesh bandMesh u +
            (4 / D) * volume.real (bandSet bandMesh) * w1 ^ 2 +
            6 * D * volume.real (bandSet bandMesh) *
              FiniteElement.planarCircumradiusConst ^ 2 * (2 ^ 4 / (ε / 2) ^ 2) * w2 ^ 2) ∧
        h1BulkError hmesh bandMesh u u_h + Real.sqrt D * h1BandError hmesh bandMesh u u_h ≤
          bandErrorConst (FiniteElement.maxAngleInterpConst (3 * Real.pi / 4))
            FiniteElement.planarCircumradiusConst 4 (h2BulkSeminorm hmesh bandMesh u)
            w1 w2 * 2 := by
  intro bandMesh
  obtain ⟨f, u, u₀, hu_quartic, hu, hweak⟩ :=
    exists_weak_diamondQuarticFun_of_opens hmesh.openDomain hmesh.coe_openDomain
  let hbar := ε / 2
  have hhbar : 0 < hbar := by positivity
  let w1 := w1InfBandSeminorm hmesh hband u
  let w2 := w2InfBandSeminorm hmesh hband u
  let D := bandOptD FiniteElement.planarCircumradiusConst 2 hbar w1 w2
  obtain ⟨hvol, hbulk_ang, hbulk_diam, hband_diam, hband_alt⟩ :=
    diamond_bulk_and_band_bounds hε hε1 hεlt
  have hw12 := diamond_w1_w2_pos hε hεlt hmesh u hu_quartic
  have hw1_pos : 0 < w1 := hw12.1
  have hw2_pos : 0 < w2 := hw12.2
  have hD_pos : 0 < D := by
    dsimp only [D]; rw [bandOptD_def]; refine lt_min ?_ one_pos
    rw [bandOptDUnclipped_def]; have hCc := FiniteElement.planarCircumradiusConst_pos; positivity
  have hCc_ge : 2 ≤ FiniteElement.planarCircumradiusConst := by
    linarith [FiniteElement.four_lt_planarCircumradiusConst]
  have hang_lt : (3 * Real.pi / 4 : ℝ) < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨u_h, hu_h, _⟩ := existsUnique_temperedFEMSolution hmesh bandMesh hD_pos f
  have h7 := thm_FEM_modified_band_opt hmesh hband
    (by norm_num : (0 : ℝ) < 2) hhbar hCc_ge hang_lt (by norm_num : (0 : ℝ) < 4)
    hvol hbulk_ang hbulk_diam hband_diam hband_alt hu hweak hw1_pos hw2_pos hu_h
  have hD_le : D ≤ 1 := h7.2.1
  have hbound7 := h7.2.2
  have hbound4 := thm_FEM_modified hmesh hband hD_pos hD_le hang_lt hhbar hCc_ge
    hbulk_ang hbulk_diam hband_diam hband_alt hu hweak hu_h
  refine ⟨f, u, u₀, u_h, hu, hweak, hu_h, hw1_pos, hw2_pos, hD_pos, hD_le, ?_, ?_⟩
  · simpa only [w1, w2, D, hbar] using hbound4
  · simpa only [w1, w2, D, hbar] using hbound7

/-- **Joint non-vacuity witness for Theorems 4 and 6**: for any cap thickness `0 < ε ≤ 1 / 4`,
the 4-triangle conforming diamond mesh `diamondMesh hε hε1` with thin cap band
`bandMesh = {diamondCapTri hε}`, coupled with the quartic Dirichlet solution `diamondQuarticFun` on
`diamondOpen`, simultaneously satisfies EVERY hypothesis and conclusion of `thm_FEM_modified` and
`thm_FEM_modified_band_opt` (`volume.real (bandSet {Tc}) = ε ≤ hbar * 4`, `0 < w1InfBandSeminorm`,
`0 < w2InfBandSeminorm`, `IsWeakPoissonSolution`, `IsTemperedFEMSolution`), proving non-vacuity
of both main convergence theorems on genuine domains and finite element spaces. -/
theorem diamond_joint_witness_thm4_thm7 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let hmesh := isConformingSimplicialMesh_diamondMesh hε (by linarith : ε < 1)
    let bandMesh : Finset (Affine.Triangle ℝ Euc[2]) := {diamondCapTri hε}
    ∃ (f : Lp ℝ 2 (volume.restrict (hmesh.openDomain : Set Euc[2])))
      (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
      (u_h : ConformingP1Space hmesh),
      let hband : bandMesh ⊆ diamondMesh hε (by linarith : ε < 1) :=
        Finset.singleton_subset_iff.mpr (diamondCapTri_mem_diamondMesh hε (by linarith : ε < 1))
      let w1 := w1InfBandSeminorm hmesh hband u
      let w2 := w2InfBandSeminorm hmesh hband u
      let D := bandOptD FiniteElement.planarCircumradiusConst 2 (ε / 2) w1 w2
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen]
        TauCeti.W1p.value u₀.1) ∧
      IsWeakPoissonSolution hmesh.openDomain f u₀ ∧
      IsTemperedFEMSolution hmesh bandMesh D f u_h ∧
      0 < w1 ∧ 0 < w2 ∧ 0 < D ∧ D ≤ 1 ∧
        (h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h ≤
          4 * (FiniteElement.maxAngleInterpConst (3 * Real.pi / 4)) ^ 2 * 2 ^ 2 *
              h2BulkSeminormSq hmesh bandMesh u +
            (4 / D) * volume.real (bandSet bandMesh) * w1 ^ 2 +
            6 * D * volume.real (bandSet bandMesh) *
              FiniteElement.planarCircumradiusConst ^ 2 * (2 ^ 4 / (ε / 2) ^ 2) * w2 ^ 2) ∧
        h1BulkError hmesh bandMesh u u_h + Real.sqrt D * h1BandError hmesh bandMesh u u_h ≤
          bandErrorConst (FiniteElement.maxAngleInterpConst (3 * Real.pi / 4))
            FiniteElement.planarCircumradiusConst 4 (h2BulkSeminorm hmesh bandMesh u)
            w1 w2 * 2 :=
  diamond_joint_witness_thm4_thm7_core hε hε1 (by linarith : ε < 1)
    (isConformingSimplicialMesh_diamondMesh hε (by linarith : ε < 1))
    (Finset.singleton_subset_iff.mpr (diamondCapTri_mem_diamondMesh hε (by linarith : ε < 1)))

end JointNonVacuityWitness

end Papers.arxiv_2411_17564

end
