module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryPotential
public import PaperLib.Analysis.EllipticPDE.DirichletResolvent
public import PaperLib.Analysis.LipschitzMaxwellRegularity.ConvexDirichletShift
public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2412_01918.NarrowConvexSobolev
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian

import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Elliptic Regularity, Integration by Parts, and Compactness Toolkit

This module supplies the remaining Section 3 functional-analytic and PDE prerequisites for
`arXiv:2412.01918v1`:

* `wkpLaplacianL`, `wkpLaplacian`: the strong Laplacian $\Delta u = \mathrm{tr}(D^2 u) \in
  L^2(\Omega)$ for $u \in W^{2,2}(\Omega)$.
* `setIntegral_inner_gradient_wkp2_w1p0` and `setIntegral_inner_gradient_mul_self_wkp2_w1p0`:
  Green's integration-by-parts identities $\int_\Omega \langle \nabla u, \nabla v \rangle =
  -\int_\Omega (\Delta u) v$ and $\int_\Omega \langle \nabla u, 2 w \nabla w \rangle =
  -\int_\Omega (\Delta u) w^2$ for $u \in W^{2,2}(\Omega)$ and $v, w \in H^1_0(\Omega)$.
* `exists_grad_wkp2_l4_bound`: $W^{2,2}(\Omega) \hookrightarrow W^{1,4}(\Omega)$ gradient bound
  $\|\nabla u\|_{L^4(\Omega)} \le C \|u\|_{W^{2,2}(\Omega)}$ for $N \in \{2, 3\}$.
* `exists_convex_dirichlet_poisson_h2` and `convexDirichletLaplacianCLE`: Grisvard's global
  $W^{2,2}(\Omega) \cap H^1_0(\Omega)$ solvability and $H^2$ estimate for $-\Delta W = f \in
  L^2(\Omega)$ on nonempty bounded open convex domains $\Omega \subset \mathbb{R}^N$
  ($N \in \{2, 3\}$).
* `tendsto_l4_of_tendsto_weak_w1p0`, `negPart_mem_w1p0Submodule_of_sub_mem`, `separableSpace_w1p0`,
  and `surjective_inclusionInDoubleDual_w1p0`: Rellich–Kondrachov weak-to-$L^4$ compactness,
  Stampacchia negative-part zero-trace preservation, and separability/reflexivity of
  $H^1_0(\Omega)$.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_01918

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real Topology

section StrongLaplacian

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}

/-- The strong Laplacian $\Delta u = \mathrm{tr}(D^2 u) \in L^2(\Omega)$ as a continuous linear map
`Wkp volume Omega 2 2 →L[ℝ] Lp ℝ 2 (volume.restrict Omega)`. -/
def wkpLaplacianL (N : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))).compLpL 2
    (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).comp
    (TauCeti.Wkp.iteratedGradientL 1)

/-- The strong Laplacian $\Delta u \in L^2(\Omega)$ of $u \in W^{2,2}(\Omega)$. -/
@[expose] def wkpLaplacian (u : TauCeti.Wkp volume Omega 2 2) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  wkpLaplacianL N Omega u

/-- Definitional unfolding of `wkpLaplacianL` as `wkpLaplacian`. -/
theorem wkpLaplacianL_apply (u : TauCeti.Wkp volume Omega 2 2) :
    wkpLaplacianL N Omega u = wkpLaplacian u :=
  rfl

/-- Almost-everywhere evaluation of `wkpLaplacian u` as
`LinearMap.trace ℝ _ (iteratedGradient 1 u x)`. -/
theorem wkpLaplacian_apply_ae (u : TauCeti.Wkp volume Omega 2 2) :
    (wkpLaplacian u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (TauCeti.Wkp.iteratedGradient 1 u x :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
  change (((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))).compLpL 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (TauCeti.Wkp.iteratedGradientL 1 u) :
      EuclideanSpace ℝ (Fin N) → ℝ)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] _
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
    (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N)))
    (TauCeti.Wkp.iteratedGradientL 1 u)] with x hx
  rw [hx, TauCeti.Wkp.iteratedGradientL_apply, TauCeti.traceCLM_apply]

/-- Norm bound `‖wkpLaplacian u‖ ≤ ‖wkpLaplacianL N Omega‖ * ‖u‖`. -/
theorem norm_wkpLaplacian_le (u : TauCeti.Wkp volume Omega 2 2) :
    ‖wkpLaplacian u‖ ≤ ‖wkpLaplacianL N Omega‖ * ‖u‖ :=
  (wkpLaplacianL N Omega).le_opNorm u

/-- Green's integration by parts `∫_Ω ⟪∇ u, ∇ v⟫ = - ∫_Ω (Δ u) v` for `u ∈ W^{2,2}(Ω)` and
`v ∈ H^1_0(Ω)`. -/
theorem setIntegral_inner_gradient_wkp2_w1p0 (u : TauCeti.Wkp volume Omega 2 2)
    (v : TauCeti.W1p0 volume Omega 2) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          wkpLaplacian u x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
  let L : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
    (innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).comp
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
  let R : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
    -(innerSL ℝ (wkpLaplacian u)).comp
      (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
  have hclosed : IsClosed {w : TauCeti.W1p volume Omega 2 | L w = R w} :=
    isClosed_eq L.continuous R.continuous
  have htest : ∀ φ : 𝓓(Omega, ℝ),
      L (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
        R (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) := by
    intro φ
    have hLφ : L (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ := by
      simp only [L, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply,
        innerSL_apply_apply, L2.inner_def]
      have h1 : ∫ x in (Omega : Set _),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x⟫_ℝ =
          ∫ x in (Omega : Set _),
            ⟪gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x,
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ := by
        refine integral_congr_ae ?_
        have hgrad := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        filter_upwards [hgrad] with x hx
        rw [hx, real_inner_comm]
      have hsupp : ∀ x ∉ (Omega : Set _),
          ⟪gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin N) → ℝ) :=
          fun hm ↦ hx (φ.tsupport_subset hm)
        have hev : (φ : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hnot
        have hgd : gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
          simp [gradient, hev.fderiv_eq]
        rw [hgd, inner_zero_left]
      rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hRφ : R (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
        - ∫ x, (φ : EuclideanSpace ℝ (Fin N) → ℝ) x •
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (TauCeti.Wkp.iteratedGradient 1 u x) := by
      simp only [R, neg_apply, ContinuousLinearMap.comp_apply,
        TauCeti.W1p.valueL_apply, innerSL_apply_apply, L2.inner_def, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      congr 1
      have h1 : ∫ x in (Omega : Set _),
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x *
            wkpLaplacian u x =
          ∫ x in (Omega : Set _),
            (φ : EuclideanSpace ℝ (Fin N) → ℝ) x *
              LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
                (TauCeti.Wkp.iteratedGradient 1 u x) := by
        refine integral_congr_ae ?_
        filter_upwards [wkpLaplacian_apply_ae u,
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x ha hb
        rw [ha, hb]
      have hsupp : ∀ x ∉ (Omega : Set _),
          (φ : EuclideanSpace ℝ (Fin N) → ℝ) x *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
              (TauCeti.Wkp.iteratedGradient 1 u x) = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin N) → ℝ) :=
          fun hm ↦ hx (φ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    rw [hLφ, hRφ]
    have h0 := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one] at h0
    exact h0.integral_inner_gradient_eq_neg_integral_smul_trace φ
  have heq : L (v : TauCeti.W1p volume Omega 2) = R (v : TauCeti.W1p volume Omega 2) :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest v.2
  simp only [L, R, ContinuousLinearMap.comp_apply, neg_apply,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply, innerSL_apply_apply,
    L2.inner_def, RCLike.inner_apply, conj_trivial] at heq
  simpa only [mul_comm] using heq

end StrongLaplacian

section GradientBoundsAndQuadraticIBP

/-- Coordinate $i$ of $\nabla u$ as an element of $W^{1,2}(\Omega)$ for $u \in W^{2,2}(\Omega)$. -/
def wkpCoordPartial {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp volume Omega 2 2) (i : Fin N) :
    TauCeti.W1p volume Omega 2 :=
  let pr : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      EuclideanSpace ℝ (Fin N) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.adjoint (EuclideanSpace.single i 1)
        map_add' := fun T₁ T₂ ↦ by simp
        map_smul' := fun c T ↦ by simp }
      1
      fun T ↦ by
        rw [one_mul]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [ContinuousLinearMap.adjoint.norm_map]
        have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp
        exact mul_le_of_le_one_right (norm_nonneg _) h1
  have hwd : TauCeti.HasWeakFDerivOn volume Omega
      (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)))
      (fun x ↦ innerSL ℝ ((pr.compLpL 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.Wkp.iteratedGradient 1 u)) x)) := by
    have h0 := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one] at h0
    have hcomp := (h0.clm_comp (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).congr_ae (by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))] with x hx
      rw [hx.symm])
    refine hcomp.congr_ae_deriv ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL pr
      (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
    rw [hx]
    ext v
    simp [pr, ContinuousLinearMap.adjoint_inner_left]
  TauCeti.W1p.mk _ _ hwd

/-- Every $u \in W^{1,2}(\Omega)$ has $L^4(\Omega)$ value on a bounded open convex domain
$\Omega \subset \mathbb{R}^N$ ($N \in \{2, 3\}$). -/
theorem memLp_value_l4_of_convex {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.W1p volume Omega 2) :
    MemLp (TauCeti.W1p.value u) 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have : NeZero N := ⟨by omega⟩
  let e := euclideanSplitFirst N
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    ⟨e '' (Omega : Set _), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
  obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_of_convex Omega.isOpen hbdd hconv
  have hbdd' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) :=
    e.lipschitzWith.isBounded_image hbdd
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) = N := by
    rw [← e.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
  have hgain : (2 : ℝ≥0∞)⁻¹ <
      (4 : ℝ≥0∞)⁻¹ +
        (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) : ℝ≥0∞)⁻¹ := by
    rw [hdim]
    rcases hN with rfl | rfl
    · change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ < ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast; norm_num
    · change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ < ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_add,
        ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast
      have hnum : (1 : ℝ) / 2 < 1 / 4 + 1 / 3 := by norm_num
      linarith
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
      (p := 2) (s := 4) (by simp) hgain hLip hbdd'
  have hpre : (Ω' : Set _) = e.symm ⁻¹' (Omega : Set _) := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set _)) :=
    TauCeti.PDE.measurePreserving_restrict_of_lie e.symm hpre
  let u' : TauCeti.W1p volume Ω' 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hpre u
  have heq_norm : eLpNorm (TauCeti.W1p.value u) 4 (volume.restrict (Omega : Set _)) =
      eLpNorm (TauCeti.W1p.value u') 4 (volume.restrict (Ω' : Set _)) := by
    rw [eLpNorm_congr_ae
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hpre u)]
    exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
  change eLpNorm (TauCeti.W1p.value u) 4 (volume.restrict (Omega : Set _)) < ⊤
  rw [heq_norm]
  exact lt_of_le_of_lt (hC₀ u') (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp [eNorm_lt_top]))

/-- Continuous embedding $W^{2,2}(\Omega) \hookrightarrow W^{1,4}(\Omega)$: there is $C > 0$
depending only on $N, \Omega$ such that $\|\nabla u\|_{L^4(\Omega)} \le C \|u\|_{W^{2,2}(\Omega)}$
on bounded open convex domains in $\mathbb{R}^N$ ($N \in \{2, 3\}$). -/
theorem exists_grad_wkp2_l4_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.Wkp volume Omega 2 2,
      (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4
        (volume.restrict (Omega : Set _))).toReal ≤ C * ‖u‖ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C₁, hC₁, hbd⟩ := exists_h1_l4_bound hN hbdd hconv
  refine ⟨(N : ℝ) * C₁ + 1, by positivity, fun u ↦ ?_⟩
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hnorm_coord : ∀ i : Fin N, ‖wkpCoordPartial u i‖ ≤ ‖u‖ := by
    intro i
    have hsq : ‖wkpCoordPartial u i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
        TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u]
      have hlo : ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u)‖ ^ 2 +
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ ^ 2 =
          ‖TauCeti.Wkp.lowerOrder 1 u‖ ^ 2 := by
        rw [← TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          TauCeti.Wkp.firstOrder_one]
        rfl
      rw [← hlo]
      have hv_le : ‖TauCeti.W1p.value (wkpCoordPartial u i)‖ ≤
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ := by
        dsimp only [wkpCoordPartial]
        rw [TauCeti.W1p.value_mk]
        let L₁ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
        have h1 : ‖L₁‖ ≤ 1 := by
          dsimp only [L₁]
          rw [innerSL_apply_norm]
          simp
        calc ‖L₁.compLpL 2 μ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))‖
            ≤ ‖L₁.compLpL 2 μ‖ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ :=
              (L₁.compLpL 2 μ).le_opNorm _
          _ ≤ ‖L₁‖ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le L₁) (norm_nonneg _)
          _ ≤ 1 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ := one_mul _
      have hg_le : ‖TauCeti.Wkp.iteratedGradient 1 u‖ ≥
          ‖TauCeti.W1p.gradient (wkpCoordPartial u i)‖ := by
        dsimp only [wkpCoordPartial]
        rw [TauCeti.W1p.gradient_mk]
        let L₂ : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
            EuclideanSpace ℝ (Fin N) :=
          LinearMap.mkContinuous
            { toFun := fun T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦
                T.adjoint (EuclideanSpace.single i 1)
              map_add' := fun T₁ T₂ ↦ by simp
              map_smul' := fun c T ↦ by simp } 1 fun T ↦ by
            have hnorm_adj : ‖T.adjoint‖ ≤ ‖T‖ := by rw [LinearIsometryEquiv.norm_map]
            have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp
            calc ‖T.adjoint (EuclideanSpace.single i 1)‖
                ≤ ‖T.adjoint‖ * ‖EuclideanSpace.single i 1‖ := T.adjoint.le_opNorm _
              _ ≤ ‖T‖ * 1 := mul_le_mul hnorm_adj hsingle (norm_nonneg _) (norm_nonneg _)
              _ = 1 * ‖T‖ := by ring
        have h1 : ‖L₂‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        calc ‖L₂.compLpL 2 μ (TauCeti.Wkp.iteratedGradient 1 u)‖
            ≤ ‖L₂.compLpL 2 μ‖ * ‖TauCeti.Wkp.iteratedGradient 1 u‖ :=
              (L₂.compLpL 2 μ).le_opNorm _
          _ ≤ ‖L₂‖ * ‖TauCeti.Wkp.iteratedGradient 1 u‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le L₂) (norm_nonneg _)
          _ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 1 u‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := one_mul _
      nlinarith [norm_nonneg (TauCeti.W1p.value (wkpCoordPartial u i)),
        norm_nonneg (TauCeti.W1p.gradient (wkpCoordPartial u i)),
        norm_nonneg (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u))]
    nlinarith [norm_nonneg (wkpCoordPartial u i), norm_nonneg u]
  have hpt : ∀ᵐ x ∂μ, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ ≤
      ∑ i : Fin N, ‖TauCeti.W1p.value (wkpCoordPartial u i) x‖ := by
    have hae_i : ∀ i : Fin N, ∀ᵐ x ∂μ,
        TauCeti.W1p.value (wkpCoordPartial u i) x =
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i := by
      intro i
      dsimp only [wkpCoordPartial]
      rw [TauCeti.W1p.value_mk]
      filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))] with x hx
      rw [hx]
      simp [EuclideanSpace.inner_single_left]
    rw [← eventually_all] at hae_i
    filter_upwards [hae_i] with x hx
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, |TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hsq_le : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ ^ 2 ≤
        (∑ i : Fin N, |TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm_sq : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i‖ ^ 2 ≤
            |TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i| ^ 2 := fun i _ ↦ by
        rw [Real.norm_eq_abs]
      exact (Finset.sum_le_sum hterm_sq).trans
        (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _)
    have hle_abs : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ ≤
        ∑ i : Fin N, |TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i| := by
      nlinarith [norm_nonneg (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)]
    refine hle_abs.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hx i, Real.norm_eq_abs]
  have hmono1 : eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4 μ ≤
      eLpNorm (fun x ↦ ∑ i : Fin N, ‖TauCeti.W1p.value (wkpCoordPartial u i) x‖) 4 μ :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hpt.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
      exact hx)
  have hmono : eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4 μ ≤
      ∑ i : Fin N, eLpNorm (TauCeti.W1p.value (wkpCoordPartial u i)) 4 μ := by
    have hsum : eLpNorm (∑ i : Fin N, fun x ↦ ‖TauCeti.W1p.value (wkpCoordPartial u i) x‖) 4 μ ≤
        ∑ i : Fin N, eLpNorm (fun x ↦ ‖TauCeti.W1p.value (wkpCoordPartial u i) x‖) 4 μ :=
      eLpNorm_sum_le (by norm_num)
    have heq_f : (fun x ↦ ∑ i : Fin N, ‖TauCeti.W1p.value (wkpCoordPartial u i) x‖) =
        ∑ i : Fin N, fun x ↦ ‖TauCeti.W1p.value (wkpCoordPartial u i) x‖ := by
      ext x; simp
    rw [heq_f] at hmono1
    refine hmono1.trans (hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    exact eLpNorm_norm (TauCeti.W1p.value (wkpCoordPartial u i))
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (wkpCoordPartial u i)))
  have hfin : ∀ i : Fin N, eLpNorm (TauCeti.W1p.value (wkpCoordPartial u i)) 4 μ ≠ ⊤ := fun i ↦
    (memLp_value_l4_of_convex hN hbdd hconv (wkpCoordPartial u i)).eLpNorm_ne_top
  calc (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4 μ).toReal
      ≤ (∑ i : Fin N, eLpNorm (TauCeti.W1p.value (wkpCoordPartial u i)) 4 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ hfin i) hmono
    _ = ∑ i : Fin N, (eLpNorm (TauCeti.W1p.value (wkpCoordPartial u i)) 4 μ).toReal :=
        ENNReal.toReal_sum fun i _ ↦ hfin i
    _ ≤ ∑ i : Fin N, C₁ * ‖wkpCoordPartial u i‖ :=
        Finset.sum_le_sum fun i _ ↦ hbd (wkpCoordPartial u i)
    _ ≤ ∑ _i : Fin N, C₁ * ‖u‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hnorm_coord i) hC₁.le
    _ = (N : ℝ) * C₁ * ‖u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ((N : ℝ) * C₁ + 1) * ‖u‖ := by nlinarith [norm_nonneg u]

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma setIntegral_abs_mul_le_l2 {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : MemLp g 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), |f x| * |g x| ≤
      (eLpNorm f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
        (eLpNorm g 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hht221 : ENNReal.HolderTriple 2 2 1 := ⟨by
    change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num⟩
  have hmul := eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hpqr := hht221)
  have hint : Integrable (fun x ↦ |f x| * |g x|) μ := hf.norm.integrable_mul hg.norm
  have hof : ENNReal.ofReal (∫ x in (Omega : Set _), |f x| * |g x|) =
      ∫⁻ x, ‖(f • g) x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (|f x| * |g x|) = ‖f x * g x‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  have hle_enn : ENNReal.ofReal (∫ x in (Omega : Set _), |f x| * |g x|) ≤
      eLpNorm f 2 μ * eLpNorm g 2 μ := by
    rw [hof,
      ← eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)]
    exact hmul
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle_enn
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul] at hto

private lemma abs_setIntegral_inner_mul_le {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : MemLp g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : MemLp h 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    IntegrableOn (fun x ↦ ⟪f x, g x • h x⟫_ℝ) (Omega : Set (EuclideanSpace ℝ (Fin N))) volume ∧
      |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), ⟪f x, g x • h x⟫_ℝ| ≤
        (eLpNorm f 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
          (eLpNorm g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
          (eLpNorm h 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have h44 : MemLp (fun x ↦ |g x| * ‖f x‖) 2 μ := hg.norm.fun_mul hf.norm
  have hprod : Integrable (fun x ↦ (|g x| * ‖f x‖) * ‖h x‖) μ := h44.integrable_mul hh.norm
  have hint : IntegrableOn (fun x ↦ ⟪f x, g x • h x⟫_ℝ) (Omega : Set _) volume := by
    refine hprod.mono' (hf.aestronglyMeasurable.inner (𝕜 := ℝ)
      (hg.aestronglyMeasurable.fun_smul hh.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, inner_smul_right, abs_mul]
    calc |g x| * |⟪f x, h x⟫_ℝ|
        ≤ |g x| * (‖f x‖ * ‖h x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = (|g x| * ‖f x‖) * ‖h x‖ := by ring
  refine ⟨hint, ?_⟩
  have habs_le : |∫ x in (Omega : Set _), ⟪f x, g x • h x⟫_ℝ| ≤
      ∫ x in (Omega : Set _), (|g x| * ‖f x‖) * ‖h x‖ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hprod
      (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [inner_smul_right, abs_mul]
    calc |g x| * |⟪f x, h x⟫_ℝ|
        ≤ |g x| * (‖f x‖ * ‖h x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = (|g x| * ‖f x‖) * ‖h x‖ := by ring
  have hcs : ∫ x in (Omega : Set _), (|g x| * ‖f x‖) * ‖h x‖ ≤
      (eLpNorm (fun x ↦ |g x| * ‖f x‖) 2 μ).toReal * (eLpNorm h 2 μ).toReal := by
    have h1 := setIntegral_abs_mul_le_l2 h44 hh.norm
    have heq1 : ∫ x in (Omega : Set _), abs (|g x| * ‖f x‖) * |‖h x‖| =
        ∫ x in (Omega : Set _), (|g x| * ‖f x‖) * ‖h x‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (a := |g x| * ‖f x‖) (by positivity),
        abs_of_nonneg (a := ‖h x‖) (norm_nonneg _)]
    rw [heq1, eLpNorm_norm h hh.aestronglyMeasurable] at h1
    exact h1
  have h2 : (eLpNorm (fun x ↦ |g x| * ‖f x‖) 2 μ).toReal ≤
      (eLpNorm g 4 μ).toReal * (eLpNorm f 4 μ).toReal := by
    have hmul := eLpNorm_smul_le_mul_eLpNorm hg.norm.aestronglyMeasurable
      hf.norm.aestronglyMeasurable (hpqr := holderTriple_four_four_two)
    rw [eLpNorm_norm g hg.aestronglyMeasurable, eLpNorm_norm f hf.aestronglyMeasurable] at hmul
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hf.eLpNorm_ne_top) hmul
    rwa [ENNReal.toReal_mul] at hto
  calc |∫ x in (Omega : Set _), ⟪f x, g x • h x⟫_ℝ|
      ≤ (eLpNorm (fun x ↦ |g x| * ‖f x‖) 2 μ).toReal * (eLpNorm h 2 μ).toReal :=
        habs_le.trans hcs
    _ ≤ ((eLpNorm g 4 μ).toReal * (eLpNorm f 4 μ).toReal) * (eLpNorm h 2 μ).toReal :=
        mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg
    _ = (eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal * (eLpNorm h 2 μ).toReal := by ring

private lemma abs_setIntegral_mul_mul_le {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : MemLp g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : MemLp h 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * (g x * h x)| ≤
      (eLpNorm f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
        ((eLpNorm g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
          (eLpNorm h 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hgh : MemLp (fun x ↦ g x * h x) 2 μ := hg.fun_mul hh
  have habs_le : |∫ x in (Omega : Set _), f x * (g x * h x)| ≤
      ∫ x in (Omega : Set _), |f x| * |g x * h x| := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hf.norm.integrable_mul hgh.norm)
      (Filter.Eventually.of_forall fun x ↦ le_of_eq (abs_mul _ _)))
  have hcs := setIntegral_abs_mul_le_l2 hf hgh
  have hmul := eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hh.aestronglyMeasurable
    (hpqr := holderTriple_four_four_two)
  have h2 : (eLpNorm (fun x ↦ g x * h x) 2 μ).toReal ≤
      (eLpNorm g 4 μ).toReal * (eLpNorm h 4 μ).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hh.eLpNorm_ne_top) hmul
    rwa [ENNReal.toReal_mul] at hto
  calc |∫ x in (Omega : Set _), f x * (g x * h x)|
      ≤ (eLpNorm f 2 μ).toReal * (eLpNorm (fun x ↦ g x * h x) 2 μ).toReal := habs_le.trans hcs
    _ ≤ (eLpNorm f 2 μ).toReal * ((eLpNorm g 4 μ).toReal * (eLpNorm h 4 μ).toReal) :=
        mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg

private lemma continuous_quadratic_lhs {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp volume Omega 2 2)
    {C_grad C_val : ℝ} (hCg_pos : 0 < C_grad) (hCv_pos : 0 < C_val)
    (hCg : (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4
      (volume.restrict (Omega : Set _))).toReal ≤ C_grad * ‖u‖)
    (hCv : ∀ z : TauCeti.W1p volume Omega 2,
      (eLpNorm (TauCeti.W1p.value z) 4 (volume.restrict (Omega : Set _))).toReal ≤ C_val * ‖z‖)
    (hmem_grad_u : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4
      (volume.restrict (Omega : Set _)))
    (hmem_val_4 : ∀ z : TauCeti.W1p volume Omega 2,
      MemLp (TauCeti.W1p.value z) 4 (volume.restrict (Omega : Set _))) :
    Continuous (fun z : TauCeti.W1p volume Omega 2 ↦
      ∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * TauCeti.W1p.value z x) • TauCeti.W1p.gradient z x⟫_ℝ) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hgrad_le : ∀ z : TauCeti.W1p volume Omega 2,
      (eLpNorm (TauCeti.W1p.gradient z) 2 μ).toReal ≤ ‖z‖ := fun z ↦ by
    rw [← Lp.norm_def]; exact TauCeti.W1p.norm_gradient_le z
  have hval_sub_le : ∀ z₁ z₂ : TauCeti.W1p volume Omega 2,
      (eLpNorm (fun x ↦ TauCeti.W1p.value z₁ x - TauCeti.W1p.value z₂ x) 4 μ).toReal ≤
        C_val * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hae : (fun x ↦ TauCeti.W1p.value z₁ x - TauCeti.W1p.value z₂ x) =ᵐ[μ]
        TauCeti.W1p.value (z₁ - z₂) := by
      have hv : TauCeti.W1p.value (z₁ - z₂) = TauCeti.W1p.value z₁ - TauCeti.W1p.value z₂ := by
        rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hv]; exact (Lp.coeFn_sub (TauCeti.W1p.value z₁) (TauCeti.W1p.value z₂)).symm
    rw [eLpNorm_congr_ae hae]; exact hCv (z₁ - z₂)
  have hgrad_sub_le : ∀ z₁ z₂ : TauCeti.W1p volume Omega 2,
      (eLpNorm (fun x ↦ TauCeti.W1p.gradient z₁ x - TauCeti.W1p.gradient z₂ x) 2 μ).toReal ≤
        ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hae : (fun x ↦ TauCeti.W1p.gradient z₁ x - TauCeti.W1p.gradient z₂ x) =ᵐ[μ]
        TauCeti.W1p.gradient (z₁ - z₂) := by
      have hg : TauCeti.W1p.gradient (z₁ - z₂) =
          TauCeti.W1p.gradient z₁ - TauCeti.W1p.gradient z₂ := by
        rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
          TauCeti.W1p.gradientL_apply]
      rw [hg]; exact (Lp.coeFn_sub (TauCeti.W1p.gradient z₁) (TauCeti.W1p.gradient z₂)).symm
    rw [eLpNorm_congr_ae hae]; exact hgrad_le (z₁ - z₂)
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  obtain ⟨M₁, hM₁_def⟩ : ∃ M₁ : ℝ, M₁ = 2 * C_val * C_grad * ‖u‖ + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = ‖z₀‖ + 1 := ⟨_, rfl⟩
  have hM₁ : 0 < M₁ := by rw [hM₁_def]; positivity
  have hB : 0 < B := by rw [hB_def]; positivity
  refine ⟨min 1 (ε / (M₁ * (B + ‖z₀‖) + 1)), by positivity, fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz
  rw [Real.dist_eq]
  have hz1 : ‖z - z₀‖ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_norm : ‖z‖ ≤ B := by
    have := norm_sub_norm_le z z₀
    linarith [hB_def]
  obtain ⟨hintz, _⟩ := abs_setIntegral_inner_mul_le hmem_grad_u
    ((hmem_val_4 z).const_mul 2) (Lp.memLp (TauCeti.W1p.gradient z))
  obtain ⟨hintz0, _⟩ := abs_setIntegral_inner_mul_le hmem_grad_u
    ((hmem_val_4 z₀).const_mul 2) (Lp.memLp (TauCeti.W1p.gradient z₀))
  obtain ⟨hint1, hbd1⟩ := abs_setIntegral_inner_mul_le hmem_grad_u
    (((hmem_val_4 z).sub (hmem_val_4 z₀)).const_mul 2) (Lp.memLp (TauCeti.W1p.gradient z))
  obtain ⟨hint2, hbd2⟩ := abs_setIntegral_inner_mul_le hmem_grad_u
    ((hmem_val_4 z₀).const_mul 2)
    ((Lp.memLp (TauCeti.W1p.gradient z)).sub (Lp.memLp (TauCeti.W1p.gradient z₀)))
  have hdiff : (∫ x in (Omega : Set _),
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        (2 * TauCeti.W1p.value z x) • TauCeti.W1p.gradient z x⟫_ℝ) -
      (∫ x in (Omega : Set _),
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        (2 * TauCeti.W1p.value z₀ x) • TauCeti.W1p.gradient z₀ x⟫_ℝ) =
      (∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) •
            TauCeti.W1p.gradient z x⟫_ℝ) +
      ∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * TauCeti.W1p.value z₀ x) •
            (TauCeti.W1p.gradient z x - TauCeti.W1p.gradient z₀ x)⟫_ℝ := by
    have hsum_eq : (∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) •
            TauCeti.W1p.gradient z x⟫_ℝ) +
        ∫ x in (Omega : Set _),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            (2 * TauCeti.W1p.value z₀ x) •
              (TauCeti.W1p.gradient z x - TauCeti.W1p.gradient z₀ x)⟫_ℝ =
        ∫ x in (Omega : Set _),
          (⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            (2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) •
              TauCeti.W1p.gradient z x⟫_ℝ +
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            (2 * TauCeti.W1p.value z₀ x) •
              (TauCeti.W1p.gradient z x - TauCeti.W1p.gradient z₀ x)⟫_ℝ) :=
      by
        simpa only [Pi.sub_apply] using (integral_add hint1 hint2).symm
    rw [← integral_sub hintz hintz0, hsum_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [inner_smul_right, inner_sub_right]
    ring
  have h2v_sub :
      (eLpNorm (fun x ↦ 2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) 4 μ).toReal ≤
        2 * (C_val * ‖z - z₀‖) := by
    have hconst := eLpNorm_const_smul (2 : ℝ)
      (fun x ↦ TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) 4 μ
    change eLpNorm (fun x ↦ 2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) 4 μ =
      ‖(2 : ℝ)‖ₑ * eLpNorm (fun x ↦ TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) 4 μ at hconst
    rw [hconst, ENNReal.toReal_mul]
    have h2norm : ‖(2 : ℝ)‖ₑ.toReal = 2 := by simp
    rw [h2norm]
    exact mul_le_mul_of_nonneg_left (hval_sub_le z z₀) (by positivity)
  have h2v_z0 : (eLpNorm (fun x ↦ 2 * TauCeti.W1p.value z₀ x) 4 μ).toReal ≤
      2 * (C_val * ‖z₀‖) := by
    have hconst := eLpNorm_const_smul (2 : ℝ) (TauCeti.W1p.value z₀) 4 μ
    change eLpNorm (fun x ↦ 2 * TauCeti.W1p.value z₀ x) 4 μ =
      ‖(2 : ℝ)‖ₑ * eLpNorm (TauCeti.W1p.value z₀) 4 μ at hconst
    rw [hconst, ENNReal.toReal_mul]
    have h2norm : ‖(2 : ℝ)‖ₑ.toReal = 2 := by simp
    rw [h2norm]
    exact mul_le_mul_of_nonneg_left (hCv z₀) (by positivity)
  have hM1_ge : 2 * C_val * C_grad * ‖u‖ ≤ M₁ := by linarith [hM₁_def]
  have hterm1 : |∫ x in (Omega : Set _),
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        (2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) •
          TauCeti.W1p.gradient z x⟫_ℝ| ≤ M₁ * B * ‖z - z₀‖ := by
    calc |∫ x in (Omega : Set _),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            (2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) •
              TauCeti.W1p.gradient z x⟫_ℝ|
        ≤ (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4 μ).toReal *
            (eLpNorm (fun x ↦ 2 * (TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x)) 4 μ).toReal *
            (eLpNorm (TauCeti.W1p.gradient z) 2 μ).toReal := hbd1
      _ ≤ (C_grad * ‖u‖) * (2 * (C_val * ‖z - z₀‖)) * B :=
          mul_le_mul (mul_le_mul hCg h2v_sub ENNReal.toReal_nonneg (by positivity))
            ((hgrad_le z).trans hz_norm) ENNReal.toReal_nonneg (by positivity)
      _ = (2 * C_val * C_grad * ‖u‖) * B * ‖z - z₀‖ := by ring
      _ ≤ M₁ * B * ‖z - z₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1_ge hB.le) (norm_nonneg _)
  have hterm2 : |∫ x in (Omega : Set _),
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        (2 * TauCeti.W1p.value z₀ x) •
          (TauCeti.W1p.gradient z x - TauCeti.W1p.gradient z₀ x)⟫_ℝ| ≤
      M₁ * ‖z₀‖ * ‖z - z₀‖ := by
    calc |∫ x in (Omega : Set _),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            (2 * TauCeti.W1p.value z₀ x) •
              (TauCeti.W1p.gradient z x - TauCeti.W1p.gradient z₀ x)⟫_ℝ|
        ≤ (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4 μ).toReal *
            (eLpNorm (fun x ↦ 2 * TauCeti.W1p.value z₀ x) 4 μ).toReal *
            (eLpNorm (fun x ↦ TauCeti.W1p.gradient z x - TauCeti.W1p.gradient z₀ x) 2 μ).toReal :=
          hbd2
      _ ≤ (C_grad * ‖u‖) * (2 * (C_val * ‖z₀‖)) * ‖z - z₀‖ :=
          mul_le_mul (mul_le_mul hCg h2v_z0 ENNReal.toReal_nonneg (by positivity))
            (hgrad_sub_le z z₀) ENNReal.toReal_nonneg (by positivity)
      _ = (2 * C_val * C_grad * ‖u‖) * ‖z₀‖ * ‖z - z₀‖ := by ring
      _ ≤ M₁ * ‖z₀‖ * ‖z - z₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1_ge (norm_nonneg _))
            (norm_nonneg _)
  have hz2 : ‖z - z₀‖ < ε / (M₁ * (B + ‖z₀‖) + 1) := lt_of_lt_of_le hz (min_le_right _ _)
  have hden : 0 < M₁ * (B + ‖z₀‖) + 1 := by positivity
  calc |(∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * TauCeti.W1p.value z x) • TauCeti.W1p.gradient z x⟫_ℝ) -
        (∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * TauCeti.W1p.value z₀ x) • TauCeti.W1p.gradient z₀ x⟫_ℝ)|
      ≤ M₁ * B * ‖z - z₀‖ + M₁ * ‖z₀‖ * ‖z - z₀‖ := by
        rw [hdiff]; exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = M₁ * (B + ‖z₀‖) * ‖z - z₀‖ := by ring
    _ ≤ (M₁ * (B + ‖z₀‖) + 1) * ‖z - z₀‖ := by nlinarith [norm_nonneg (z - z₀)]
    _ < (M₁ * (B + ‖z₀‖) + 1) * (ε / (M₁ * (B + ‖z₀‖) + 1)) :=
        mul_lt_mul_of_pos_left hz2 hden
    _ = ε := mul_div_cancel₀ _ hden.ne'

private lemma continuous_quadratic_rhs {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp volume Omega 2 2)
    {C_val : ℝ} (hCv_pos : 0 < C_val)
    (hCv : ∀ z : TauCeti.W1p volume Omega 2,
      (eLpNorm (TauCeti.W1p.value z) 4 (volume.restrict (Omega : Set _))).toReal ≤ C_val * ‖z‖)
    (hmem_val_4 : ∀ z : TauCeti.W1p volume Omega 2,
      MemLp (TauCeti.W1p.value z) 4 (volume.restrict (Omega : Set _))) :
    Continuous (fun z : TauCeti.W1p volume Omega 2 ↦
      - ∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z x) ^ 2) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hval_sub_le : ∀ z₁ z₂ : TauCeti.W1p volume Omega 2,
      (eLpNorm (fun x ↦ TauCeti.W1p.value z₁ x - TauCeti.W1p.value z₂ x) 4 μ).toReal ≤
        C_val * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hae : (fun x ↦ TauCeti.W1p.value z₁ x - TauCeti.W1p.value z₂ x) =ᵐ[μ]
        TauCeti.W1p.value (z₁ - z₂) := by
      have hv : TauCeti.W1p.value (z₁ - z₂) = TauCeti.W1p.value z₁ - TauCeti.W1p.value z₂ := by
        rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hv]; exact (Lp.coeFn_sub (TauCeti.W1p.value z₁) (TauCeti.W1p.value z₂)).symm
    rw [eLpNorm_congr_ae hae]; exact hCv (z₁ - z₂)
  have hrhs_int : ∀ z : TauCeti.W1p volume Omega 2,
      IntegrableOn (fun x ↦ wkpLaplacian u x * (TauCeti.W1p.value z x) ^ 2)
        (Omega : Set _) volume := by
    intro z
    have hsq : MemLp (fun x ↦ (TauCeti.W1p.value z x) ^ 2) 2 μ := by
      simpa [sq] using (hmem_val_4 z).fun_mul (hmem_val_4 z)
    exact (Lp.memLp (wkpLaplacian u)).integrable_mul hsq
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  obtain ⟨M₂, hM₂_def⟩ : ∃ M₂ : ℝ, M₂ = ‖wkpLaplacian u‖ * C_val ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = ‖z₀‖ + 1 := ⟨_, rfl⟩
  have hM₂ : 0 < M₂ := by rw [hM₂_def]; positivity
  have hB : 0 < B := by rw [hB_def]; positivity
  refine ⟨min 1 (ε / (M₂ * (B + ‖z₀‖) + 1)), by positivity, fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz
  rw [Real.dist_eq]
  have hz1 : ‖z - z₀‖ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_norm : ‖z‖ ≤ B := by
    have := norm_sub_norm_le z z₀
    linarith [hB_def]
  have hdiff : (-∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z x) ^ 2) -
      (-∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z₀ x) ^ 2) =
      - ∫ x in (Omega : Set _),
        wkpLaplacian u x * ((TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) *
          (TauCeti.W1p.value z x + TauCeti.W1p.value z₀ x)) := by
    have hneg_eq :
        (-∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z x) ^ 2) -
          (-∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z₀ x) ^ 2) =
        - ((∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z x) ^ 2) -
          ∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z₀ x) ^ 2) := by ring
    rw [hneg_eq, ← integral_sub (hrhs_int z) (hrhs_int z₀)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hbd_rhs : |∫ x in (Omega : Set _),
      wkpLaplacian u x * ((TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) *
        (TauCeti.W1p.value z x + TauCeti.W1p.value z₀ x))| ≤
      (eLpNorm (wkpLaplacian u) 2 μ).toReal *
        ((eLpNorm (fun x ↦ TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) 4 μ).toReal *
          (eLpNorm (fun x ↦ TauCeti.W1p.value z x + TauCeti.W1p.value z₀ x) 4 μ).toReal) :=
    abs_setIntegral_mul_mul_le (Lp.memLp (wkpLaplacian u))
      ((hmem_val_4 z).sub (hmem_val_4 z₀)) ((hmem_val_4 z).add (hmem_val_4 z₀))
  have hlap_eq : (eLpNorm (wkpLaplacian u) 2 μ).toReal = ‖wkpLaplacian u‖ :=
    (Lp.norm_def (wkpLaplacian u)).symm
  have hv_add_le : (eLpNorm (fun x ↦ TauCeti.W1p.value z x + TauCeti.W1p.value z₀ x) 4 μ).toReal ≤
      C_val * (B + ‖z₀‖) := by
    have hae : (fun x ↦ TauCeti.W1p.value z x + TauCeti.W1p.value z₀ x) =ᵐ[μ]
        TauCeti.W1p.value (z + z₀) := by
      have hv : TauCeti.W1p.value (z + z₀) = TauCeti.W1p.value z + TauCeti.W1p.value z₀ := by
        rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hv]; exact (Lp.coeFn_add (TauCeti.W1p.value z) (TauCeti.W1p.value z₀)).symm
    rw [eLpNorm_congr_ae hae]
    exact (hCv (z + z₀)).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le z z₀).trans (by linarith)) hCv_pos.le)
  have hprod_le : (eLpNorm (fun x ↦ TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) 4 μ).toReal *
      (eLpNorm (fun x ↦ TauCeti.W1p.value z x + TauCeti.W1p.value z₀ x) 4 μ).toReal ≤
      (C_val * ‖z - z₀‖) * (C_val * (B + ‖z₀‖)) :=
    mul_le_mul (hval_sub_le z z₀) hv_add_le ENNReal.toReal_nonneg (by positivity)
  have hM2_ge : ‖wkpLaplacian u‖ * C_val ^ 2 ≤ M₂ := by linarith [hM₂_def]
  have hz2 : ‖z - z₀‖ < ε / (M₂ * (B + ‖z₀‖) + 1) := lt_of_lt_of_le hz (min_le_right _ _)
  have hden : 0 < M₂ * (B + ‖z₀‖) + 1 := by positivity
  calc |(-∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z x) ^ 2) -
        (-∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z₀ x) ^ 2)|
      = |∫ x in (Omega : Set _),
          wkpLaplacian u x * ((TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) *
            (TauCeti.W1p.value z x + TauCeti.W1p.value z₀ x))| := by rw [hdiff, abs_neg]
    _ ≤ ‖wkpLaplacian u‖ * ((C_val * ‖z - z₀‖) * (C_val * (B + ‖z₀‖))) := by
        rw [hlap_eq] at hbd_rhs
        exact hbd_rhs.trans (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
    _ = (‖wkpLaplacian u‖ * C_val ^ 2) * (B + ‖z₀‖) * ‖z - z₀‖ := by ring
    _ ≤ M₂ * (B + ‖z₀‖) * ‖z - z₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM2_ge (add_nonneg hB.le (norm_nonneg _))) (norm_nonneg _)
    _ ≤ (M₂ * (B + ‖z₀‖) + 1) * ‖z - z₀‖ := by nlinarith [norm_nonneg (z - z₀)]
    _ < (M₂ * (B + ‖z₀‖) + 1) * (ε / (M₂ * (B + ‖z₀‖) + 1)) :=
        mul_lt_mul_of_pos_left hz2 hden
    _ = ε := mul_div_cancel₀ _ hden.ne'

/-- Quadratic integration-by-parts identity `∫_Ω ⟪∇ u, (2 w) • ∇ w⟫ = - ∫_Ω (Δ u) w^2` for
`u ∈ W^{2,2}(Ω)` and `w ∈ H^1_0(Ω)` on bounded open convex domains in $\mathbb{R}^N$
($N \in \{2, 3\}$). -/
theorem setIntegral_inner_gradient_mul_self_wkp2_w1p0 {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.Wkp volume Omega 2 2) (w : TauCeti.W1p0 volume Omega 2) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          wkpLaplacian u x * (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) x) ^ 2 := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨C_grad, hCg_pos, hCg⟩ := exists_grad_wkp2_l4_bound hN hbdd hconv
  obtain ⟨C_val, hCv_pos, hCv⟩ := exists_h1_l4_bound hN hbdd hconv
  have hmem_grad_u : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4 μ := by
    have hcoord : ∀ i : Fin N,
        MemLp (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i) 4 μ := by
      intro i
      have hae : TauCeti.W1p.value (wkpCoordPartial u i) =ᵐ[μ]
          fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i := by
        dsimp only [wkpCoordPartial]
        rw [TauCeti.W1p.value_mk]
        filter_upwards [ContinuousLinearMap.coeFn_compLpL
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))] with x hx
        rw [hx]
        simp [EuclideanSpace.inner_single_left]
      exact (memLp_value_l4_of_convex hN hbdd hconv (wkpCoordPartial u i)).ae_eq hae
    have hsum : ∀ s : Finset (Fin N), MemLp (fun x ↦ ∑ i ∈ s,
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i) •
          EuclideanSpace.single i (1 : ℝ)) 4 μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha_mem : MemLp (fun x ↦
            (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x a) •
              EuclideanSpace.single a (1 : ℝ)) 4 μ :=
          (hcoord a).norm.mono' ((hcoord a).aestronglyMeasurable.smul_const _)
            (Filter.Eventually.of_forall fun x ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (by simp))
        simp only [Finset.sum_insert ha]
        exact ha_mem.add ih
    refine (hsum Finset.univ).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
    ext j
    simp [Pi.single_apply]
  have hmem_val_4 : ∀ z : TauCeti.W1p volume Omega 2, MemLp (TauCeti.W1p.value z) 4 μ := fun z ↦
    memLp_value_l4_of_convex hN hbdd hconv z
  let lhsFn : TauCeti.W1p volume Omega 2 → ℝ := fun z ↦
    ∫ x in (Omega : Set _),
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        (2 * TauCeti.W1p.value z x) • TauCeti.W1p.gradient z x⟫_ℝ
  let rhsFn : TauCeti.W1p volume Omega 2 → ℝ := fun z ↦
    - ∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value z x) ^ 2
  have hlhs_cont : Continuous lhsFn :=
    continuous_quadratic_lhs u hCg_pos hCv_pos (hCg u) hCv hmem_grad_u hmem_val_4
  have hrhs_cont : Continuous rhsFn :=
    continuous_quadratic_rhs u hCv_pos hCv hmem_val_4
  have hclosed : IsClosed {z : TauCeti.W1p volume Omega 2 | lhsFn z = rhsFn z} :=
    isClosed_eq hlhs_cont hrhs_cont
  have htest : ∀ φ : 𝓓(Omega, ℝ),
      lhsFn (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
        rhsFn (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) := by
    intro φ
    have hsupp2 : tsupport (fun x ↦ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x ^ 2) ⊆
        (Omega : Set (EuclideanSpace ℝ (Fin N))) := by
      refine (closure_mono fun x hx ↦ ?_).trans φ.tsupport_subset
      exact Function.mem_support.2 fun h0 ↦ Function.mem_support.1 hx (by simp [h0])
    let φ2 : 𝓓(Omega, ℝ) :=
      ⟨fun x ↦ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x ^ 2,
        φ.contDiff.pow 2,
        φ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [h0]),
        hsupp2⟩
    have hibp := setIntegral_inner_gradient_wkp2_w1p0 u
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ2,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ2⟩
    have hgrad_φ2 : ∀ x, gradient (φ2 : EuclideanSpace ℝ (Fin N) → ℝ) x =
        (2 * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) •
          gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
      intro x
      have hfd : HasFDerivAt (fun y ↦ (φ : EuclideanSpace ℝ (Fin N) → ℝ) y ^ 2)
          ((2 * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) •
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) x := by
        simpa [two_mul, add_smul] using
          ((φ.contDiff.differentiable (by simp) x).hasFDerivAt).pow 2
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
        (fderiv ℝ (fun y ↦ (φ : EuclideanSpace ℝ (Fin N) → ℝ) y ^ 2) x) =
        (2 * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x)
      rw [hfd.fderiv, map_smul]
    have hL : lhsFn (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in (Omega : Set _),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ2) x⟫_ℝ := by
      dsimp only [lhsFn]
      rw [TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ,
        TauCeti.W1p.gradient_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ,
        TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ,
        TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ2] with
        x hv hg hg2
      rw [hv, hg, hg2, hgrad_φ2]
    have hR : rhsFn (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
        - ∫ x in (Omega : Set _),
          wkpLaplacian u x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ2) x := by
      dsimp only [rhsFn]
      congr 1
      rw [TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.value_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ,
        TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ2] with x hv hv2
      rw [hv, hv2]
      rfl
    rw [hL, hR]
    exact hibp
  have heq : lhsFn (w : TauCeti.W1p volume Omega 2) = rhsFn (w : TauCeti.W1p volume Omega 2) :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest w.2
  exact heq

end GradientBoundsAndQuadraticIBP

end Papers.arxiv_2412_01918
