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
public import PaperLib.Analysis.EllipticPDE.DirichletOperator
public import PaperLib.Analysis.EllipticPDE.DirichletResolvent
public import PaperLib.Analysis.LipschitzMaxwellRegularity.ConvexDirichletShift
public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2412_01918.ConvexEllipticTools
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian

import Papers.arxiv_2412_01918.NarrowConvexSobolev
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Convex Dirichlet Poisson $H^2$ Regularity and Compactness Toolkit

This module provides:
* `exists_convex_dirichlet_poisson_h2_three`: Grisvard's global $W^{2,2}(\Omega) \cap H^1_0(\Omega)$
  solvability and $H^2$ estimate for $-\Delta W = f \in L^2(\Omega)$ in $N = 3$.
* `tendsto_l4_of_tendsto_weak_w1p0`: Rellich–Kondrachov weak-to-$L^4$ sequential convergence in
  $H^1_0(\Omega)$ on bounded open convex domains in $\mathbb{R}^N$ ($N \in \{2, 3\}$).
* `negPart_mem_w1p0Submodule_of_sub_mem`, `separableSpace_w1p0`, and
  `surjective_inclusionInDoubleDual_w1p0`: Stampacchia negative-part zero-trace preservation,
  separability, and reflexivity of $H^1_0(\Omega)$.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal TopologicalSpace

namespace Papers.arxiv_2412_01918

section ConvexPoissonH2

private lemma neg_wkpLaplacian_eq_of_weak_poisson {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (W_raw : TauCeti.Wkp volume Omega 2 2)
    (u : TauCeti.W1p0 volume Omega 2)
    (hW_low : TauCeti.Wkp.lowerOrder 1 W_raw = (u : TauCeti.W1p volume Omega 2))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hu_sol : ∀ v : TauCeti.W1p0 volume Omega 2,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) :
    -wkpLaplacian W_raw = f := by
  refine Lp.ext ?_
  have hiff := (TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff (mu := volume)
    (Omega := Omega) (p := 2) W_raw (f := fun x ↦ -f x)
    ((MeasureTheory.Lp.locallyIntegrableOn f (by norm_num)).neg)).1
  have hae := hiff (fun φ ↦ by
    rw [TauCeti.Wkp.integral_laplacian_smul_value_eq]
    let φw : TauCeti.W1p0 volume Omega 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hibp := setIntegral_inner_gradient_wkp2_w1p0 W_raw φw
    rw [TauCeti.Wkp.firstOrder_one, hW_low] at hibp
    have hweak := hu_sol φw
    have hsupp1 : ∀ x ∉ (Omega : Set _),
        (φ : EuclideanSpace ℝ (Fin N) → ℝ) x •
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (TauCeti.Wkp.iteratedGradient 1 W_raw x) = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), zero_smul]
    have hsupp2 : ∀ x ∉ (Omega : Set _),
        (φ : EuclideanSpace ℝ (Fin N) → ℝ) x • (-f x) = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2]
    have h1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (φ : EuclideanSpace ℝ (Fin N) → ℝ) x •
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (TauCeti.Wkp.iteratedGradient 1 W_raw x) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          wkpLaplacian W_raw x * TauCeti.W1p.value (φw : TauCeti.W1p volume Omega 2) x := by
      refine integral_congr_ae ?_
      filter_upwards [wkpLaplacian_apply_ae W_raw,
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx1 hx2
      dsimp only [φw]
      rw [hx1, hx2, smul_eq_mul, mul_comm]
    have h2 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (φ : EuclideanSpace ℝ (Fin N) → ℝ) x • (-f x) =
        - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          f x * TauCeti.W1p.value (φw : TauCeti.W1p volume Omega 2) x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
      dsimp only [φw]
      rw [hx, smul_eq_mul]
      ring
    rw [h1, h2]
    linarith)
  filter_upwards [Lp.coeFn_neg (wkpLaplacian W_raw), wkpLaplacian_apply_ae W_raw, hae] with
    x hneg hlap htr
  rw [hneg, Pi.neg_apply, hlap]
  linarith

private lemma mul_le_of_mul_sq_le_mul {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsq : c * x ^ 2 ≤ y * x) : x ≤ c⁻¹ * y := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact mul_nonneg (inv_nonneg.2 hc.le) hy
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have h1 : c * x ≤ y := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
    rwa [inv_mul_cancel_left₀ hc.ne'] at h2

private lemma exists_weak_dirichlet_poisson_three
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 3))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))),
        ∃ u : TauCeti.W1p0 volume Omega 2,
          (∀ v : TauCeti.W1p0 volume Omega 2,
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 3))),
              ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
                TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 3))),
              f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) ∧
          ‖(u : TauCeti.W1p volume Omega 2)‖ ≤ c₀⁻¹ * ‖f‖ := by
  obtain ⟨x₀, _hx₀⟩ := hne
  obtain ⟨R, _hR, hsub⟩ := hbdd.subset_ball_lt 0 x₀
  have hΩ_slab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 3))),
      x (0 : Fin 3) ∈ Icc (x₀ 0 - R) (x₀ 0 + R) := by
    intro x hx
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall]
    exact (PiLp.dist_apply_le x x₀ 0).trans (Metric.mem_ball.1 (hsub hx)).le
  let D_cle : TauCeti.W1p0 volume Omega 2 ≃L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
    TauCeti.W1p0.dirichletLaplacianCLE (Omega := Omega) hΩ_slab
  let c₀ : ℝ := (1 + max (x₀ 0 + R - (x₀ 0 - R)) 0 ^ 2)⁻¹
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, fun f ↦ ?_⟩
  let Tf : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
    (innerSL ℝ f).comp (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))
  refine ⟨D_cle.symm Tf, fun v ↦ ?_, ?_⟩
  · have hD : D_cle (D_cle.symm Tf) v = Tf v :=
      congrArg (fun g : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ g v)
        (D_cle.apply_symm_apply Tf)
    have h2 : D_cle (D_cle.symm Tf) v =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪TauCeti.W1p.gradient ((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) :
              TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
      TauCeti.W1p0.dirichletLaplacianCLE_apply hΩ_slab (D_cle.symm Tf) v
    have h4 : Tf v = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 3))),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
      simp [Tf, TauCeti.W1p0.valueL_apply, innerSL_apply_apply, L2.inner_def, mul_comm]
    exact h2.symm.trans (hD.trans h4)
  · have hTf_norm : ‖Tf‖ ≤ ‖f‖ := by
      calc ‖Tf‖
          ≤ ‖innerSL ℝ f‖ *
              ‖TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖f‖ * 1 := by
            gcongr
            · rw [innerSL_apply_norm]
            · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
                simpa [TauCeti.W1p0.valueL_apply] using
                  TauCeti.W1p.norm_value_le (w : TauCeti.W1p volume Omega 2)
        _ = ‖f‖ := mul_one _
    have hcoer := TauCeti.W1p0.mul_norm_sq_le_dirichletLaplacianCLE_self
      (Omega := Omega) hΩ_slab (D_cle.symm Tf)
    have hD : D_cle (D_cle.symm Tf) (D_cle.symm Tf) = Tf (D_cle.symm Tf) :=
      congrArg (fun g : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ g (D_cle.symm Tf))
        (D_cle.apply_symm_apply Tf)
    have hsq : c₀ * ‖D_cle.symm Tf‖ ^ 2 ≤ ‖f‖ * ‖D_cle.symm Tf‖ := by
      calc c₀ * ‖D_cle.symm Tf‖ ^ 2
          ≤ D_cle (D_cle.symm Tf) (D_cle.symm Tf) := hcoer
        _ = Tf (D_cle.symm Tf) := hD
        _ ≤ |Tf (D_cle.symm Tf)| := le_abs_self _
        _ = ‖Tf (D_cle.symm Tf)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Tf‖ * ‖D_cle.symm Tf‖ := Tf.le_opNorm _
        _ ≤ ‖f‖ * ‖D_cle.symm Tf‖ := mul_le_mul_of_nonneg_right hTf_norm (norm_nonneg _)
    exact mul_le_of_mul_sq_le_mul hc₀ (norm_nonneg _) (norm_nonneg _) hsq

/-- In `N = 3`, Grisvard global $H^2$ solvability for `-Δ W = f` on nonempty bounded open convex
domains. -/
theorem exists_convex_dirichlet_poisson_h2_three
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 3))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))),
        ∃ W : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2,
          -wkpLaplacian (W : TauCeti.Wkp volume Omega 2 2) = f ∧
          ‖W‖ ≤ C_reg * ‖f‖ := by
  obtain ⟨c₀, hc₀, hweak⟩ := exists_weak_dirichlet_poisson_three hne hbdd
  obtain ⟨C_shift, hCs_nonneg, hshift⟩ :=
    MeasureTheory.exists_convex_dirichlet_poisson_wkp_two_shift Omega.isOpen hbdd hconv one_pos
  refine ⟨max 1 (C_shift * (1 + c₀⁻¹)), by positivity, fun f ↦ ?_⟩
  obtain ⟨u, hgrad_inner, hu_norm⟩ := hweak f
  have hu_sol : ∀ v : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume Omega 2) (v : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 3))),
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
    intro v
    have h3 : TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (u : TauCeti.W1p volume Omega 2) (v : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
      rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [TauCeti.PDE.matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
    exact h3.trans (hgrad_inner v)
  obtain ⟨W_raw, hW_low, hW_norm⟩ := hshift f u (fun v ↦ by simpa only [one_smul] using hu_sol v)
  have hW_mem : W_raw ∈ TauCeti.PDE.DirichletW2p.zeroTraceW2pSubmodule volume Omega 2 := by
    rw [TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule, TauCeti.Wkp.firstOrder_one, hW_low]
    exact u.2
  refine ⟨⟨W_raw, hW_mem⟩, neg_wkpLaplacian_eq_of_weak_poisson W_raw u hW_low f hgrad_inner, ?_⟩
  have h1 : C_shift * (‖f‖ + ‖(u : TauCeti.W1p volume Omega 2)‖) ≤
      C_shift * (‖f‖ + c₀⁻¹ * ‖f‖) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hu_norm ‖f‖) hCs_nonneg
  have h2 : C_shift * (‖f‖ + c₀⁻¹ * ‖f‖) ≤ max 1 (C_shift * (1 + c₀⁻¹)) * ‖f‖ := by
    calc C_shift * (‖f‖ + c₀⁻¹ * ‖f‖)
        = C_shift * (1 + c₀⁻¹) * ‖f‖ := by ring
      _ ≤ max 1 (C_shift * (1 + c₀⁻¹)) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact hW_norm.trans (h1.trans h2)

end ConvexPoissonH2

section CompactnessAndNegativePart

private lemma sobolev_l4_exponent_gain {N : ℕ} (hN : N = 2 ∨ N = 3)
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :
    (2 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ +
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) : ℝ≥0∞)⁻¹ := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) = N := by
    rw [← e.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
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

private lemma compose_compact_sobolev_l4_op {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))}
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
    (hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set _)))
    (h4 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩)
    (S : TauCeti.W1p volume Ω' 2 →L[ℝ]
      Lp ℝ 4 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))))))
    (hS_comp : IsCompactOperator S)
    (hS_ae : ∀ u : TauCeti.W1p volume Ω' 2,
      (S u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
        TauCeti.W1p.value u)
    (ι : TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p volume Ω' 2)
    (hι_ae : ∀ w : TauCeti.W1p0 volume Omega 2,
      TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω' : Set _)]
        fun z ↦ TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) (e.symm z))
    (P : Lp ℝ 4 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))))) →ₗᵢ[ℝ]
      Lp ℝ 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ T : TauCeti.W1p0 volume Omega 2 →L[ℝ]
        Lp ℝ 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
      IsCompactOperator T ∧
      ∀ w : TauCeti.W1p0 volume Omega 2,
        (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)) 4
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal = ‖T w‖ := by
  have := h4
  refine ⟨P.toContinuousLinearMap.comp (S.comp ι),
    (hS_comp.comp_clm ι).clm_comp P.toContinuousLinearMap, fun w ↦ ?_⟩
  have h1 : eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)) 4
      (volume.restrict (Omega : Set _)) =
      eLpNorm (TauCeti.W1p.value (ι w)) 4 (volume.restrict (Ω' : Set _)) := by
    rw [eLpNorm_congr_ae (hι_ae w)]
    exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
  have h2 : eLpNorm (TauCeti.W1p.value (ι w)) 4 (volume.restrict (Ω' : Set _)) =
      eLpNorm ((S.comp ι) w) 4 (volume.restrict (Ω' : Set _)) :=
    eLpNorm_congr_ae (hS_ae (ι w)).symm
  calc (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)) 4
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal
      = (eLpNorm (TauCeti.W1p.value (ι w)) 4 (volume.restrict (Ω' : Set _))).toReal :=
          congrArg ENNReal.toReal h1
    _ = (eLpNorm ((S.comp ι) w) 4 (volume.restrict (Ω' : Set _))).toReal :=
          congrArg ENNReal.toReal h2
    _ = ‖(S.comp ι) w‖ := (Lp.norm_def _).symm
    _ = ‖P ((S.comp ι) w)‖ := (P.norm_map _).symm
    _ = ‖(P.toContinuousLinearMap.comp (S.comp ι)) w‖ := rfl

private lemma exists_compact_sobolev_l4_op_on_domain {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))
    (Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))))
    (hpre : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) =
      e.symm ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hbdd' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))))
    {L : ℝ≥0}
    (hLip : IsLipschitzDomainWith
      (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) L)
    (h4 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩) :
    ∃ T : TauCeti.W1p0 volume Omega 2 →L[ℝ]
        Lp ℝ 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
      IsCompactOperator T ∧
      ∀ w : TauCeti.W1p0 volume Omega 2,
        (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)) 4
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal = ‖T w‖ := by
  have := h4
  obtain ⟨S, hS_comp, hS_ae⟩ :=
    TauCeti.W1p.exists_isCompactOperator_of_isLipschitzDomainWith
      (p := 2) (q := 4) (by simp) (sobolev_l4_exponent_gain hN e) hLip hbdd'
  have hpre' : (Omega : Set (EuclideanSpace ℝ (Fin N))) =
      e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) := by
    rw [hpre]
    ext x
    simp
  have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set _)) :=
    TauCeti.PDE.measurePreserving_restrict_of_lie e.symm hpre
  have hmp' : MeasurePreserving e (volume.restrict (Omega : Set _))
      (volume.restrict (Ω' : Set _)) :=
    TauCeti.PDE.measurePreserving_restrict_of_lie e hpre'
  exact compose_compact_sobolev_l4_op e hmp h4 S hS_comp hS_ae
    ((TauCeti.W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hpre).comp
      (TauCeti.w1p0Submodule volume Omega 2).subtypeL)
    (fun w ↦ TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hpre _)
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 4) e hmp')

private lemma exists_compact_sobolev_l4_op {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (h4 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩) :
    ∃ T : TauCeti.W1p0 volume Omega 2 →L[ℝ]
        Lp ℝ 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
      IsCompactOperator T ∧
      ∀ w : TauCeti.W1p0 volume Omega 2,
        (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)) 4
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal = ‖T w‖ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_of_convex Omega.isOpen hbdd hconv
  let e := euclideanSplitFirst N
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    ⟨e '' (Omega : Set _), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
  have hpre : (Ω' : Set _) = e.symm ⁻¹' (Omega : Set _) := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  exact exists_compact_sobolev_l4_op_on_domain hN e Ω' hpre
    (e.lipschitzWith.isBounded_image hbdd) hLip h4

private lemma tendsto_of_isCompactOperator_of_tendsto_weak {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (h4 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩)
    (T : TauCeti.W1p0 volume Omega 2 →L[ℝ]
      Lp ℝ 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hT_comp : IsCompactOperator T)
    {uSeq : ℕ → TauCeti.W1p0 volume Omega 2} {u : TauCeti.W1p0 volume Omega 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) (uSeq n))
      atTop (nhds (toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u))) :
    Tendsto (fun n ↦ T (uSeq n)) atTop (nhds (T u)) := by
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose φ hφ_ge hφ_dist using hfreq
  let ψ : ℕ → ℕ := Nat.rec (φ 0) fun k prev ↦ φ (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hφ_ge (ψ k + 1))
  have hψ_dist : ∀ k, ε ≤ dist (T (uSeq (ψ k))) (T u) := by
    intro k
    cases k with
    | zero => exact hφ_dist 0
    | succ k => exact hφ_dist (ψ k + 1)
  have hweak_sub : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) (uSeq (ψ k)))
      atTop (nhds (toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u)) :=
    hweak.comp hψ_mono.tendsto_atTop
  have hbdd_seq : ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ, ‖uSeq (ψ k)‖ ≤ R := by
    have hpoint : ∀ ℓ : StrongDual ℝ (TauCeti.W1p0 volume Omega 2),
        ∃ C : ℝ, ∀ k : ℕ, ‖ℓ (uSeq (ψ k))‖ ≤ C := by
      intro ℓ
      have hlim : Tendsto (fun k ↦ ℓ (uSeq (ψ k))) atTop (nhds (ℓ u)) := by
        have hc : Continuous (fun w : WeakSpace ℝ (TauCeti.W1p0 volume Omega 2) ↦
            ℓ ((toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2)).symm w)) :=
          WeakBilin.eval_continuous (topDualPairing ℝ (TauCeti.W1p0 volume Omega 2)).flip ℓ
        exact (hc.tendsto ((toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2)) u)).comp hweak_sub
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
      let s : Finset ℝ := insert (‖ℓ u‖ + 1)
        ((Finset.range N₀).image fun k ↦ ‖ℓ (uSeq (ψ k))‖)
      refine ⟨s.max' (Finset.insert_nonempty _ _), fun k ↦ ?_⟩
      by_cases hk : k < N₀
      · exact Finset.le_max' s _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)))
      · have h1 := hN₀ k (not_lt.1 hk)
        rw [Real.dist_eq] at h1
        have h2 : ‖ℓ (uSeq (ψ k))‖ ≤ ‖ℓ u‖ + 1 := by
          have := abs_sub_abs_le_abs_sub (ℓ (uSeq (ψ k))) (ℓ u)
          simp only [Real.norm_eq_abs] at this ⊢
          linarith
        exact h2.trans (Finset.le_max' s _ (Finset.mem_insert_self _ _))
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k ↦
      (NormedSpace.inclusionInDoubleDual ℝ ↥(TauCeti.W1p0 volume Omega 2)) (uSeq (ψ k)))
      (fun ℓ ↦ by simpa using hpoint ℓ)
    refine ⟨max 1 C, by positivity, fun k ↦ ?_⟩
    have hnorm_dd : ‖uSeq (ψ k)‖ ≤ C := by
      calc ‖uSeq (ψ k)‖
          = ‖(NormedSpace.inclusionInDoubleDual ℝ
              ↥(TauCeti.W1p0 volume Omega 2)) (uSeq (ψ k))‖ :=
            ((NormedSpace.inclusionInDoubleDualLi
              (𝕜 := ℝ) (E := ↥(TauCeti.W1p0 volume Omega 2))).norm_map (uSeq (ψ k))).symm
        _ ≤ C := hC k
    exact hnorm_dd.trans (le_max_right _ _)
  obtain ⟨R, hR, hR_bd⟩ := hbdd_seq
  obtain ⟨K, hK_cpt, hK_sub⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap hR).1 hT_comp
  have hmemK : ∀ k : ℕ, T (uSeq (ψ k)) ∈ K := fun k ↦
    hK_sub ⟨uSeq (ψ k), Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hR_bd k), rfl⟩
  obtain ⟨y, hyK, θ, hθ_mono, hθ_lim⟩ := hK_cpt.tendsto_subseq hmemK
  have hy_eq : y = T u := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
    have h1 : Tendsto (fun m ↦ ℓ (T (uSeq (ψ (θ m))))) atTop (nhds (ℓ y)) :=
      (ℓ.continuous.tendsto y).comp hθ_lim
    have h2 : Tendsto (fun m ↦ (ℓ.comp T) (uSeq (ψ (θ m)))) atTop (nhds ((ℓ.comp T) u)) := by
      have hc : Continuous (fun w : WeakSpace ℝ (TauCeti.W1p0 volume Omega 2) ↦
          (ℓ.comp T) ((toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2)).symm w)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ (TauCeti.W1p0 volume Omega 2)).flip
          (ℓ.comp T)
      exact (hc.tendsto ((toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2)) u)).comp
        (hweak_sub.comp hθ_mono.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  rw [hy_eq] at hθ_lim
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 hθ_lim ε hε
  have hlt : dist (T (uSeq (ψ (θ M₀)))) (T u) < ε := hM₀ M₀ le_rfl
  linarith [hlt, hψ_dist (θ M₀)]

/-- Rellich–Kondrachov weak-to-$L^4$ sequential convergence in $H^1_0(\Omega)$ on bounded open
convex domains in $\mathbb{R}^N$ ($N \in \{2, 3\}$). -/
theorem tendsto_l4_of_tendsto_weak_w1p0 {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {uSeq : ℕ → TauCeti.W1p0 volume Omega 2} {u : TauCeti.W1p0 volume Omega 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) (uSeq n))
      atTop (nhds (toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u)))
    (h4 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩) :
    Tendsto (fun n ↦
      (eLpNorm (TauCeti.W1p.value (uSeq n : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)) 4
        (volume.restrict (Omega : Set _))).toReal) atTop (nhds 0) := by
  obtain ⟨T, hT_comp, hnorm_eq⟩ := exists_compact_sobolev_l4_op hN hbdd hconv h4
  let dSeq : ℕ → TauCeti.W1p0 volume Omega 2 := fun n ↦
    ⟨(uSeq n : TauCeti.W1p volume Omega 2) - (u : TauCeti.W1p volume Omega 2),
      (TauCeti.w1p0Submodule volume Omega 2).sub_mem (uSeq n).2 u.2⟩
  have hweak_d : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) (dSeq n))
      atTop (nhds (toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) 0)) := by
    have h1 : Tendsto (fun n ↦
        toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) (uSeq n) -
          toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u) atTop
        (nhds (toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u -
          toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u)) :=
      hweak.sub tendsto_const_nhds
    have h2 : ∀ n : ℕ,
        toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) (uSeq n) -
          toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u =
        toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) (dSeq n) := fun n ↦ rfl
    have h3 : toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u -
        toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) u =
        toWeakSpace ℝ (TauCeti.W1p0 volume Omega 2) 0 := sub_self _
    simp_rw [h2, h3] at h1
    exact h1
  have hT0 : Tendsto (fun n ↦ T (dSeq n)) atTop (nhds 0) := by
    have h := tendsto_of_isCompactOperator_of_tendsto_weak h4 T hT_comp hweak_d
    rw [map_zero] at h
    exact h
  have hsub_lim : Tendsto (fun n ↦ ‖T (dSeq n)‖) atTop (nhds 0) := by
    have h := hT0.norm
    rw [norm_zero] at h
    exact h
  have hval : ∀ n : ℕ,
      TauCeti.W1p.value (dSeq n : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.value (uSeq n : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) := fun n ↦ by
    dsimp only [dSeq]
    simp only [← TauCeti.W1p.valueL_apply, map_sub]
  simp_rw [← hnorm_eq, hval] at hsub_lim
  exact hsub_lim

/-- Stampacchia negative-part zero-trace preservation: if `u - a ∈ H^1_0(Ω)` and `0 ≤ a` a.e. on
`Ω`, then `u⁻ := W1p.posPart (-u) ∈ H^1_0(Ω)`. -/
theorem negPart_mem_w1p0Submodule_of_sub_mem {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {u a : TauCeti.W1p volume Omega 2}
    (hua : u - a ∈ TauCeti.w1p0Submodule volume Omega 2)
    (ha_nonneg : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value a x) :
    TauCeti.W1p.posPart (by norm_num) (-u) ∈ TauCeti.w1p0Submodule volume Omega 2 := by
  have hneg_sub : (-u) - (-a) ∈ TauCeti.w1p0Submodule volume Omega 2 := by
    have heq : (-u) - (-a) = -(u - a) := by abel
    rw [heq]
    exact (TauCeti.w1p0Submodule volume Omega 2).neg_mem hua
  have hpos_neg_a : TauCeti.W1p.posPart (by norm_num) (-a - 0) = 0 := by
    rw [sub_zero]
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    rw [TauCeti.W1p.value_posPart]
    have hva : TauCeti.W1p.value (-a) = -TauCeti.W1p.value a := by
      rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
    have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (-a)),
      Lp.coeFn_neg (TauCeti.W1p.value a), ha_nonneg,
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))] with
      x hpos hneg ha hz
    rw [hpos, hva, hneg, Pi.neg_apply, hv0, hz, Pi.zero_apply]
    exact max_eq_right (neg_nonpos.2 ha)
  have hmem0 : TauCeti.W1p.posPart (by norm_num) (-a - 0) ∈
      TauCeti.w1p0Submodule volume Omega 2 := by
    rw [hpos_neg_a]
    exact (TauCeti.w1p0Submodule volume Omega 2).zero_mem
  have hres := TauCeti.PDE.posPart_sub_mem_w1p0Submodule hneg_sub hmem0
  simpa using hres

/-- `H^1_0(Ω)` on an open subset of `ℝ^N` is separable. -/
theorem separableSpace_w1p0 {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N))) :
    TopologicalSpace.SeparableSpace (TauCeti.W1p0 volume Omega 2) :=
  TauCeti.W1p0.separableSpace (by norm_num)

/-- `H^1_0(Ω)` is reflexive (its canonical embedding into the double dual is surjective). -/
theorem surjective_inclusionInDoubleDual_w1p0 {N : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin N))) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.W1p0 volume Omega 2)) :=
  TauCeti.W1p0.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)

end CompactnessAndNegativePart

end Papers.arxiv_2412_01918
