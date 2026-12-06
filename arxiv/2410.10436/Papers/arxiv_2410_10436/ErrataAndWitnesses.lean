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

public import Papers.arxiv_2410_10436.MainConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Counterexamples and Joint Non-Vacuity Witnesses

Compiling counterexamples on canonical domain objects for the two discrepancies identified in
`sn-article.tex`, together with an intended-domain joint
non-vacuity witness on the ball `B(0, 2) ⊆ ℝ²` with a polygonal interface and Table 1 material
parameters.

## Main declarations

* `Papers.arxiv_2410_10436.erratum1_paperGreenTensor_three_ne_kelvinGreenTensor`
* `Papers.arxiv_2410_10436.erratum2_l2_boundary_not_control_h1_extension`
* `Papers.arxiv_2410_10436.joint_nonvacuity_witness_2d_ball`

## Source correspondence

Cites `sn-article.tex`:
* `\label{10}` (line 170) — `erratum1_paperGreenTensor_three_ne_kelvinGreenTensor`.
* Section 3 (line 463) & Appendix (line 700) —
  `erratum2_l2_boundary_not_control_h1_extension`.
* Section 4 Table 1 (`\label{Table:para_2D}`) — `joint_nonvacuity_witness_2d_ball`.

-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

/-- **Erratum 1 counterexample (`\label{10}`, `sn-article.tex` line 170)**: at the source paper's
Table 1 parameters `E = 10^7`, `ν = 0.25` and off-diagonal points `x = (1, 0, 0)`, `y = (0, 0, 0)`,
the literal 3D tensor `paperGreenTensor` disagrees with the true Kelvin fundamental solution
`kelvinGreenTensor` by a factor of `1 / 2`. -/
theorem erratum1_paperGreenTensor_three_ne_kelvinGreenTensor :
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 3) := 0
    paperGreenTensor 3 (10 ^ 7) (1 / 4) x y ≠ kelvinGreenTensor 3 (10 ^ 7) (1 / 4) x y := by
  intro x y h
  rw [paperGreenTensor_three_eq_half_kelvin] at h
  have h1 : ((1 / 2 : ℝ) • kelvinGreenTensor 3 (10 ^ 7) (1 / 4) x y) x 0 =
      (kelvinGreenTensor 3 (10 ^ 7) (1 / 4) x y) x 0 :=
    congrArg (fun T ↦ T x 0) h
  have hnorm : ‖x - y‖ = 1 := by simp [x, y, PiLp.norm_single]
  have hinner : ⟪x - y, x⟫_ℝ = 1 := by simp [x, y]
  rw [smul_apply, PiLp.smul_apply, smul_eq_mul, kelvinGreenTensor_three_def] at h1
  simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, outerSelfCLM_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hnorm, hinner] at h1
  have hx0 : x.ofLp 0 = 1 := by simp [x]
  have hxy0 : (x - y).ofLp 0 = 1 := by simp [x, y]
  rw [hx0, hxy0] at h1
  norm_num at h1

private lemma lp_norm_sq_eq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : MeasureTheory.Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : α → E) x‖ ^ 2 ∂μ := by
  rw [MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (MeasureTheory.Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have h2 : (fun x ↦ ‖(f : α → E) x‖ₑ ^ (2 : ℕ)) =
      fun x ↦ ‖‖(f : α → E) x‖ ^ 2‖ₑ := by
    ext x; simp
  have hm : AEStronglyMeasurable (fun x ↦ ‖(f : α → E) x‖ ^ 2) μ :=
    (MeasureTheory.Lp.aestronglyMeasurable f).norm.pow 2
  rw [h2, ← integral_norm_eq_lintegral_eNorm hm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp

private def toComplex2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

private lemma toComplex2CLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex2CLM x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by
  simp [toComplex2CLM, smul_eq_mul]

private lemma norm_toComplex2CLM (x : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplex2CLM x‖ = ‖x‖ := by
  refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg x))
      (le_of_sq_le_sq ?_ (norm_nonneg _)) <;>
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply,
      toComplex2CLM_apply]
    simp [Real.norm_eq_abs, sq_abs]
    linarith

private def harmPoly (c : ℂ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (c * (toComplex2CLM x) ^ m).re

private lemma contDiff_harmPoly (c : ℂ) (m : ℕ) : ContDiff ℝ 1 (harmPoly c m) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul (toComplex2CLM.contDiff.pow m))

private lemma fderiv_harmPoly_apply (c : ℂ) (m : ℕ) (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (harmPoly c m) x v =
      (toComplex2CLM v * (c * ((m : ℂ) * (toComplex2CLM x) ^ (m - 1)))).re := by
  have h1 : HasDerivAt (fun w : ℂ ↦ c * w ^ m)
      (c * ((m : ℂ) * (toComplex2CLM x) ^ (m - 1))) (toComplex2CLM x) :=
    (hasDerivAt_pow m (toComplex2CLM x)).const_mul c
  have h2 := Complex.reCLM.hasFDerivAt.comp x
    ((h1.hasFDerivAt.restrictScalars ℝ).comp x toComplex2CLM.hasFDerivAt)
  change HasFDerivAt (harmPoly c m) _ x at h2
  rw [h2.fderiv]
  simp

private lemma inner_single_gradient_harmPoly (c : ℂ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    ⟪EuclideanSpace.single i (1 : ℝ), ∇ (harmPoly c m) x⟫_ℝ =
      (toComplex2CLM (EuclideanSpace.single i (1 : ℝ)) *
        (c * ((m : ℂ) * (toComplex2CLM x) ^ (m - 1)))).re := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, fderiv_harmPoly_apply]

private lemma gradient_harmPoly_zero (c : ℂ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (∇ (harmPoly c m) x) 0 = harmPoly (c * (m : ℂ)) (m - 1) x := by
  have h1 : (∇ (harmPoly c m) x) 0 =
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ∇ (harmPoly c m) x⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [h1, inner_single_gradient_harmPoly]
  have he0 : toComplex2CLM (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    simp [toComplex2CLM_apply]
  rw [he0, one_mul, harmPoly]
  congr 1; ring

private lemma gradient_harmPoly_one (c : ℂ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (∇ (harmPoly c m) x) 1 = harmPoly (c * (m : ℂ) * Complex.I) (m - 1) x := by
  have h1 : (∇ (harmPoly c m) x) 1 =
      ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ∇ (harmPoly c m) x⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [h1, inner_single_gradient_harmPoly]
  have he1 : toComplex2CLM (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = Complex.I := by
    simp [toComplex2CLM_apply]
  rw [he1, harmPoly]
  congr 1; ring

private lemma norm_gradient_harmPoly_sq (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (harmPoly 1 N) x‖ ^ 2 = (N : ℝ) ^ 2 * ‖x‖ ^ (2 * (N - 1)) := by
  let w : ℂ := (N : ℂ) * (toComplex2CLM x) ^ (N - 1)
  have h0 : (∇ (harmPoly 1 N) x) 0 = w.re := by
    rw [gradient_harmPoly_zero, harmPoly, one_mul]
  have h1 : (∇ (harmPoly 1 N) x) 1 = -w.im := by
    rw [gradient_harmPoly_one, harmPoly, one_mul,
      show (N : ℂ) * Complex.I * (toComplex2CLM x) ^ (N - 1) = Complex.I * w by dsimp [w]; ring]
    simp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
  simp only [Real.norm_eq_abs, sq_abs, neg_sq]
  have hnsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnsq]
  dsimp [w]
  rw [norm_mul, Complex.norm_natCast, norm_pow, norm_toComplex2CLM, mul_pow, ← pow_mul,
    mul_comm (N - 1) 2]

private lemma harmPoly_dirichlet_orth {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1) (N : ℕ)
    (u : TauCeti.W1p volume Ω 2)
    (hu_grad : (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] ∇ (harmPoly 1 N)) :
    ∀ w ∈ TauCeti.w1p0Submodule volume Ω 2,
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ = 0 := by
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := harmPoly (N : ℂ) (N - 1)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := harmPoly ((N : ℂ) * Complex.I) (N - 1)
  obtain ⟨u₀, hu0_val, hu0_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
      (contDiff_harmPoly (N : ℂ) (N - 1)).contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hsub (subset_univ _)
  obtain ⟨u₁, hu1_val, hu1_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
      (contDiff_harmPoly ((N : ℂ) * Complex.I) (N - 1)).contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hsub (subset_univ _)
  have hclosed : IsClosed
      {w : TauCeti.W1p volume Ω 2 | ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ = 0} := by
    have hcont : Continuous fun w : TauCeti.W1p volume Ω 2 ↦
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ := by
      have h1 : Continuous fun w : TauCeti.W1p volume Ω 2 ↦
          ⟪TauCeti.W1p.gradient u,
            TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) w⟫_ℝ :=
        Continuous.inner (𝕜 := ℝ) continuous_const
          (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous
      simpa only [TauCeti.W1p.gradientL_apply] using h1
    exact isClosed_singleton.preimage hcont
  refine fun w hw ↦ TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hw
  change ⟪TauCeti.W1p.gradient u,
    TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0
  rw [MeasureTheory.L2.inner_def]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hgrad_phi : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hinner_eq :
      (fun x ↦ ⟪(TauCeti.W1p.gradient u : _ → _) x,
        (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) : _ → _) x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x e₀ * g₀ x + lineDeriv ℝ (φ : _ → ℝ) x e₁ * g₁ x := by
    filter_upwards [hu_grad, hgrad_phi] with x hx1 hx2
    rw [hx1, hx2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]
    have hdiff_phi : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
      (φ.contDiff.differentiable (by simp)).differentiableAt
    have hld0 : lineDeriv ℝ (φ : _ → ℝ) x e₀ = (∇ (φ : _ → ℝ) x) 0 := by
      rw [hdiff_phi.lineDeriv_eq_fderiv, ← InnerProductSpace.toDual_symm_apply, ← gradient,
        real_inner_comm]
      dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
    have hld1 : lineDeriv ℝ (φ : _ → ℝ) x e₁ = (∇ (φ : _ → ℝ) x) 1 := by
      rw [hdiff_phi.lineDeriv_eq_fderiv, ← InnerProductSpace.toDual_symm_apply, ← gradient,
        real_inner_comm]
      dsimp only [e₁]; rw [EuclideanSpace.inner_single_left]; simp
    rw [hld0, hld1, gradient_harmPoly_zero, gradient_harmPoly_one, one_mul]
  rw [integral_congr_ae hinner_eq]
  have hw0 := (TauCeti.mem_w1pSubmodule_iff u₀.1).mp u₀.2 φ e₀
  have hw1 := (TauCeti.mem_w1pSubmodule_iff u₁.1).mp u₁.2 φ e₁
  simp only [← TauCeti.W1p.value_coe, TauCeti.Sobolev1JetLp.candidateWeakFDeriv_apply,
    ← TauCeti.W1p.gradient_coe] at hw0 hw1
  have hint_part : ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : TauCeti.W1p volume Ω 2),
      Integrable (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v * TauCeti.W1p.value w x +
        φ x * ⟪v, (TauCeti.W1p.gradient w : _ → _) x⟫_ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := fun v w ↦ by
    have hd : MemLp (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      let ψ := TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ v φ
      have hmem := TauCeti.memLp_testFunction (mu := volume) 2 ψ
      rwa [TestFunction.coe_lineDerivCLM] at hmem
    have hcand : MemLp (fun x ↦ ⟪v, (TauCeti.W1p.gradient w : _ → _) x⟫_ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient w)).const_inner (𝕜 := ℝ) v
    exact (hd.integrable_mul (MeasureTheory.Lp.memLp (TauCeti.W1p.value w))).add
      ((TauCeti.memLp_testFunction (mu := volume) 2 φ).integrable_mul hcand)
  have hsum : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ((lineDeriv ℝ (φ : _ → ℝ) x e₀ * TauCeti.W1p.value u₀ x +
        φ x * ⟪e₀, (TauCeti.W1p.gradient u₀ : _ → _) x⟫_ℝ) +
       (lineDeriv ℝ (φ : _ → ℝ) x e₁ * TauCeti.W1p.value u₁ x +
        φ x * ⟪e₁, (TauCeti.W1p.gradient u₁ : _ → _) x⟫_ℝ)) = 0 := by
    rw [integral_add (hint_part e₀ u₀) (hint_part e₁ u₁), hw0, hw1, add_zero]
  rw [← hsum]
  refine integral_congr_ae ?_
  filter_upwards [hu0_val, hu0_grad, hu1_val, hu1_grad] with x hx0v hx0g hx1v hx1g
  rw [hx0v, hx0g, hx1v, hx1g]
  have hlap0 : ⟪e₀, ∇ g₀ x⟫_ℝ = harmPoly ((N : ℂ) * ((N - 1 : ℕ) : ℂ)) (N - 2) x := by
    have h0 : ⟪e₀, ∇ g₀ x⟫_ℝ = (∇ g₀ x) 0 := by
      dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
    rw [h0, gradient_harmPoly_zero, Nat.sub_sub]
  have hlap1 : ⟪e₁, ∇ g₁ x⟫_ℝ =
      harmPoly (((N : ℂ) * Complex.I) * ((N - 1 : ℕ) : ℂ) * Complex.I) (N - 2) x := by
    have h1 : ⟪e₁, ∇ g₁ x⟫_ℝ = (∇ g₁ x) 1 := by
      dsimp only [e₁]; rw [EuclideanSpace.inner_single_left]; simp
    rw [h1, gradient_harmPoly_one, Nat.sub_sub]
  have hlap : ⟪e₀, ∇ g₀ x⟫_ℝ + ⟪e₁, ∇ g₁ x⟫_ℝ = 0 := by
    rw [hlap0, hlap1, harmPoly, harmPoly, ← Complex.add_re]
    have hzero : (N : ℂ) * ((N - 1 : ℕ) : ℂ) * toComplex2CLM x ^ (N - 2) +
        (N : ℂ) * Complex.I * ((N - 1 : ℕ) : ℂ) * Complex.I * toComplex2CLM x ^ (N - 2) = 0 := by
      calc _ = (N : ℂ) * ((N - 1 : ℕ) : ℂ) * (1 + Complex.I * Complex.I) *
            toComplex2CLM x ^ (N - 2) := by ring
        _ = 0 := by simp [Complex.I_mul_I]
    rw [hzero, Complex.zero_re]
  linear_combination -φ x * hlap

private lemma harmPoly_gradient_norm_sq_ge (N : ℕ) (hN2 : 2 ≤ N)
    (u : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2)
    (hu_grad : (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] ∇ (harmPoly 1 N)) :
    Real.sqrt (N : ℝ) / 64 ≤ ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := harmPoly 1 N
  let b : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 1 - 1 / (4 * (N : ℝ)) ≤ x 0 ∧ x 0 ≤ 1 - 1 / (8 * (N : ℝ)) ∧
      0 ≤ x 1 ∧ x 1 ≤ 1 / (4 * Real.sqrt (N : ℝ))}
  have hb_sub : b ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
    simp only [Metric.mem_ball, dist_zero_right]
    have hx0_nn : 0 ≤ x 0 := by
      have : 1 / (4 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hx0_sq : x 0 ^ 2 ≤ (1 - 1 / (8 * (N : ℝ))) ^ 2 := pow_le_pow_left₀ hx0_nn hx0_hi 2
    have hx1_sq : x 1 ^ 2 ≤ 1 / (16 * (N : ℝ)) := by
      have h1 := pow_le_pow_left₀ hx1_lo hx1_hi 2
      have h2 : (1 / (4 * Real.sqrt (N : ℝ))) ^ 2 = 1 / (16 * (N : ℝ)) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
      linarith
    have hsum_lt : x 0 ^ 2 + x 1 ^ 2 < 1 := by
      have h1 : (1 - 1 / (8 * (N : ℝ))) ^ 2 + 1 / (16 * (N : ℝ)) =
          1 - (12 * (N : ℝ) - 1) / (64 * (N : ℝ) ^ 2) := by
        field_simp; ring
      have hpos : 0 < (12 * (N : ℝ) - 1) / (64 * (N : ℝ) ^ 2) :=
        div_pos (by linarith) (by positivity)
      linarith
    have hsq : ‖x‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa only [Real.norm_eq_abs, sq_abs] using hsum_lt
    nlinarith [norm_nonneg x]
  have hb_meas : MeasurableSet b := by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact ((isClosed_le continuous_const hc0).inter
      ((isClosed_le hc0 continuous_const).inter
        ((isClosed_le continuous_const hc1).inter
          (isClosed_le hc1 continuous_const)))).measurableSet
  have hb_vol : volume.real b = 1 / (32 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_finTwoArrow ℝ).comp (@PiLp.volume_preserving_ofLp (Fin 2) _)
    let R_box : Set (ℝ × ℝ) :=
      Icc (1 - 1 / (4 * (N : ℝ))) (1 - 1 / (8 * (N : ℝ))) ×ˢ
        Icc 0 (1 / (4 * Real.sqrt (N : ℝ)))
    have hpre : e ⁻¹' R_box = b := by ext x; simp [e, R_box, b, mem_Icc]; tauto
    rw [Measure.real_def, ← hpre, hmp.measure_preimage_emb e.measurableEmbedding]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have hdiff : (1 - 1 / (8 * (N : ℝ))) - (1 - 1 / (4 * (N : ℝ))) = 1 / (8 * (N : ℝ)) := by
      field_simp; ring
    rw [hdiff, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    field_simp; ring
  rw [lp_norm_sq_eq_integral (TauCeti.W1p.gradient u)]
  have hae_sq : (fun x ↦ ‖(TauCeti.W1p.gradient u :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x‖ ^ 2)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      fun x ↦ ‖∇ f x‖ ^ 2 := by
    filter_upwards [hu_grad] with x hx; rw [hx]
  dsimp only [TopologicalSpace.Opens.coe_mk]
  rw [integral_congr_ae hae_sq]
  have hint_Ω : IntegrableOn (fun x ↦ ‖∇ f x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
    rw [IntegrableOn, integrable_congr hae_sq.symm]
    have hi := (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u)).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
    simpa [Real.rpow_natCast] using hi
  refine le_trans ?_ (setIntegral_mono_set hint_Ω (ae_of_all _ fun _ ↦ sq_nonneg _)
    hb_sub.eventuallySubset)
  have hb_low : ∀ x ∈ b, (N : ℝ) ^ 2 / 2 ≤ ‖∇ f x‖ ^ 2 := fun x ⟨hx0_lo, _, _, _⟩ ↦ by
    rw [norm_gradient_harmPoly_sq]
    have hbase_nn : 0 ≤ 1 - 1 / (4 * (N : ℝ)) := by
      have : 1 / (4 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hbase_le1 : 1 - 1 / (4 * (N : ℝ)) ≤ 1 := by
      linarith [show (0 : ℝ) < 1 / (4 * (N : ℝ)) by positivity]
    have hx_ge : 1 - 1 / (4 * (N : ℝ)) ≤ ‖x‖ :=
      hx0_lo.trans ((le_abs_self (x 0)).trans (by simpa using PiLp.norm_apply_le x 0))
    have hbern : 1 / 2 ≤ (1 - 1 / (4 * (N : ℝ))) ^ (2 * N) := by
      have h1 := one_add_mul_le_pow (a := -(1 / (4 * (N : ℝ)))) (by
        have : 1 / (4 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith) (2 * N)
      have hlhs : 1 + ((2 * N : ℕ) : ℝ) * -(1 / (4 * (N : ℝ))) = 1 / 2 := by
        push_cast; field_simp; ring
      have hrhs : (1 + -(1 / (4 * (N : ℝ)))) = 1 - 1 / (4 * (N : ℝ)) := by ring
      rw [hlhs, hrhs] at h1; exact h1
    have hpow_ge : 1 / 2 ≤ ‖x‖ ^ (2 * (N - 1)) := by
      calc (1 / 2 : ℝ) ≤ (1 - 1 / (4 * (N : ℝ))) ^ (2 * N) := hbern
        _ ≤ (1 - 1 / (4 * (N : ℝ))) ^ (2 * (N - 1)) :=
            pow_le_pow_of_le_one hbase_nn hbase_le1 (by omega)
        _ ≤ ‖x‖ ^ (2 * (N - 1)) := pow_le_pow_left₀ hbase_nn hx_ge _
    nlinarith [sq_nonneg (N : ℝ)]
  have hb_fin : volume b < ⊤ :=
    ((Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset
      hb_sub).measure_lt_top
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (N : ℝ) ^ 2 / 2) b volume :=
    integrableOn_const (hs := hb_fin.ne)
  refine le_trans ?_ (setIntegral_mono_on hint_c (hint_Ω.mono_set hb_sub) hb_meas hb_low)
  rw [setIntegral_const, smul_eq_mul, hb_vol]
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hdiv : (1 / (32 * (N : ℝ) * Real.sqrt (N : ℝ))) * ((N : ℝ) ^ 2 / 2) =
      Real.sqrt (N : ℝ) / 64 := by
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    field_simp; nlinarith [hsq]
  rw [hdiv]

/-- **Erratum 2 counterexample (`sn-article.tex` lines 463 and 700)**: on the unit disk
`Ω = B(0, 1) ⊆ ℝ²`, for every `C : ℝ` there exists a smooth harmonic polynomial
`u ∈ H¹(Ω)` (`u_N(x) = Re((x₀ + i x₁)^N)`) whose boundary trace has uniformly bounded
`L²(∂Ω)` norm `‖γ(u)‖ ≤ √(σ_∂(∂Ω))`, yet by Dirichlet's principle *every* `v ∈ H¹(Ω)` with
`γ(v) = γ(u)` satisfies `C * ‖γ(v)‖_{L²(∂Ω)} < ‖v‖_{H¹(Ω)}`, refuting any `L²(∂Ω) → H¹(Ω)`
right-inverse trace extension bound. -/
theorem erratum2_l2_boundary_not_control_h1_extension :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0)
        le_rfl le_rfl le_rfl zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    ∀ C : ℝ, ∃ u : TauCeti.W1p volume Ω 2,
      ∀ v : TauCeti.W1p volume Ω 2,
        TauCeti.PDE.frontierTraceEuclidL (by decide : 0 < 2) hLip v =
          TauCeti.PDE.frontierTraceEuclidL (by decide : 0 < 2) hLip u →
        C * ‖TauCeti.PDE.frontierTraceEuclidL (by decide : 0 < 2) hLip v‖ < ‖v‖ := by
  intro Ω hLip C
  let tr := TauCeti.PDE.frontierTraceEuclidL (by decide : 0 < 2) hLip
  let μS := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hS_fin : μS Set.univ < ⊤ := by
    have h1 := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hLip
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_univ,
      ← Set.inter_self (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      ← TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet]
  let M_bd : ℝ := (|C| + 1) * Real.sqrt (μS.real Set.univ) + 1
  have hM_pos : 0 < M_bd := by dsimp [M_bd]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((64 * M_bd ^ 2) ^ 2)
  let N : ℕ := max k 2
  have hN2 : 2 ≤ N := le_max_right k 2
  have hNk : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left k 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := harmPoly 1 N
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ (contDiff_harmPoly 1 N).contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.ball_subset_closedBall (subset_univ _)
  have h_orth : ∀ w ∈ TauCeti.w1p0Submodule volume Ω 2,
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ = 0 :=
    harmPoly_dirichlet_orth Metric.ball_subset_closedBall N u hu_grad
  have hu_tr : (tr u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μS] f :=
    TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn
      (by decide : 0 < 2) hLip (contDiff_harmPoly 1 N).continuous.continuousOn hu_val
  have hfr_ae : ∀ᵐ x ∂μS, x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [μS]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have htr_norm : ‖tr u‖ ≤ Real.sqrt (μS.real Set.univ) := by
    have hfin : IsFiniteMeasure μS := ⟨hS_fin⟩
    have hint_c : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) μS :=
      integrable_const 1
    have hf_le_one : ∀ᵐ x ∂μS, ‖(tr u : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 ≤ 1 := by
      filter_upwards [hu_tr, hfr_ae] with x hx hxfr
      have hxnorm : ‖x‖ = 1 := by
        have hmem : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          simpa [Ω, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hxfr
        simpa [Metric.mem_sphere, dist_zero_right] using hmem
      have habs : |f x| ≤ 1 := by
        calc |f x| = |((toComplex2CLM x) ^ N).re| := by simp [f, harmPoly]
          _ ≤ ‖(toComplex2CLM x) ^ N‖ := Complex.abs_re_le_norm _
          _ = ‖toComplex2CLM x‖ ^ N := norm_pow _ N
          _ = 1 := by rw [norm_toComplex2CLM, hxnorm, one_pow]
      rw [hx, Real.norm_eq_abs]
      nlinarith [abs_nonneg (f x)]
    have hint_sq : Integrable (fun x ↦ ‖(tr u : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) μS := by
      refine hint_c.mono' ((MeasureTheory.Lp.aestronglyMeasurable (tr u)).norm.pow 2) ?_
      filter_upwards [hf_le_one] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hle_int : (∫ x, ‖(tr u : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 ∂μS) ≤ μS.real Set.univ :=
      (integral_mono_ae hint_sq hint_c hf_le_one).trans_eq (by simp [Measure.real_def])
    have hnorm_sq : ‖tr u‖ ^ 2 = ∫ x, ‖(tr u : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 ∂μS :=
      lp_norm_sq_eq_integral (tr u)
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    simp only [Measure.real_def] at hle_int ⊢
    rw [hnorm_sq, Real.sq_sqrt ENNReal.toReal_nonneg]; exact hle_int
  have hgrad_sq_Ω : Real.sqrt (N : ℝ) / 64 ≤ ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    harmPoly_gradient_norm_sq_ge N hN2 u hu_grad
  refine ⟨u, fun v hv_tr ↦ ?_⟩
  have htr_sub : tr (v - u) = 0 := by rw [map_sub, hv_tr, sub_self]
  have hw0 : v - u ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero
      (by decide : 0 < 2) hLip (v - u)).mpr htr_sub
  have horth_vu : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (v - u)⟫_ℝ = 0 :=
    h_orth (v - u) hw0
  have hgrad_split : TauCeti.W1p.gradient v =
      TauCeti.W1p.gradient u + TauCeti.W1p.gradient (v - u) := by
    have h := (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).map_add u (v - u)
    simp only [TauCeti.W1p.gradientL_apply, add_sub_cancel] at h
    exact h
  have hv_grad_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    rw [hgrad_split, norm_add_sq_real, horth_vu, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hv_sq : Real.sqrt (N : ℝ) / 64 ≤ ‖v‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    exact (hgrad_sq_Ω.trans hv_grad_sq).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hC_le : C * ‖tr v‖ ≤ M_bd := by
    rw [hv_tr]
    calc C * ‖tr u‖ ≤ |C| * ‖tr u‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ (|C| + 1) * Real.sqrt (μS.real Set.univ) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) htr_norm (norm_nonneg _) (by positivity)
      _ ≤ M_bd := le_add_of_nonneg_right zero_le_one
  have hM_sq_lt : M_bd ^ 2 < Real.sqrt (N : ℝ) / 64 := by
    have h1 : 64 * M_bd ^ 2 < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 64 * M_bd ^ 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hk.trans_le hNk)
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr (by rw [mul_comm]; exact h1)
  have hM_lt_v : M_bd < ‖v‖ := by
    calc M_bd = Real.sqrt (M_bd ^ 2) := (Real.sqrt_sq hM_pos.le).symm
      _ < Real.sqrt (‖v‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (hM_sq_lt.trans_le hv_sq)
      _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)
  exact hC_le.trans_lt hM_lt_v

/-- **Joint non-vacuity witness on a concrete 2D domain**: on the open ball `Ω = B(0, 2) ⊆ ℝ²`
(`IsBoundedCkHolderDomain 1 0 Ω`, hence `IsBoundedLipschitzDomain Ω`) with Table 1 material moduli
`E = 10^7 > 0`, `ν = 0.25 ∈ (-1, 1/2)`, a concrete 4-segment square interface `Γ_p ⊂ B(0, 2)` of
half-side `0.3` around the origin, and separation `δ = 0.1 > 0`, all geometric, analytic, and
quadrature hypotheses of Lemma 1, Theorem 1, and Theorem 2 hold jointly and non-vacuously. -/
theorem joint_nonvacuity_witness_2d_ball :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let E : ℝ := 10 ^ 7
    let ν : ℝ := 1 / 4
    let r : ℝ := 3 / 10
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![
      WithLp.toLp 2 ![r, r],
      WithLp.toLp 2 ![-r, r],
      WithLp.toLp 2 ![-r, -r],
      WithLp.toLp 2 ![r, -r],
      WithLp.toLp 2 ![r, r]
    ]
    let Γ_p : Set (EuclideanSpace ℝ (Fin 2)) :=
      ⋃ j : Fin 4, segment ℝ (x j.castSucc) (x j.succ)
    TauCeti.PDE.IsBoundedCkHolderDomain 1 0 (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < E ∧ -1 < ν ∧ ν < 1 / 2 ∧
      IsCompact Γ_p ∧
      Γ_p ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      x (Fin.last 4) = x 0 ∧
      0 < polygonMeshSize (by decide : 0 < 4) x ∧
      (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin 2))) Γ_p (1 / 10)).Nonempty := by
  intro Ω E ν r x Γ_p
  have hΩ_ck : TauCeti.PDE.IsBoundedCkHolderDomain 1 0 (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0)
      le_rfl le_rfl le_rfl zero_le_one (by norm_num : (0 : ℝ) < 2) 0
  have hv_norm : ∀ i : Fin 5, ‖x i‖ ≤ 1 / 2 := by
    intro i
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [x, r] <;> norm_num
  have hΓ_sub : Γ_p ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨j, hj⟩
    rw [segment_eq_image'] at hj
    rcases hj with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Ω, TopologicalSpace.Opens.coe_mk, Metric.mem_ball, dist_zero_right]
    have htri : ‖x j.castSucc + t • (x j.succ - x j.castSucc)‖ ≤
        (1 - t) * ‖x j.castSucc‖ + t * ‖x j.succ‖ := by
      have hrew : x j.castSucc + t • (x j.succ - x j.castSucc) =
          (1 - t) • x j.castSucc + t • x j.succ := by module
      rw [hrew]
      calc ‖(1 - t) • x j.castSucc + t • x j.succ‖
          ≤ ‖(1 - t) • x j.castSucc‖ + ‖t • x j.succ‖ := norm_add_le _ _
        _ = (1 - t) * ‖x j.castSucc‖ + t * ‖x j.succ‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht0]
    have h1 := hv_norm j.castSucc
    have h2 := hv_norm j.succ
    nlinarith
  have hΓ_cpt : IsCompact Γ_p :=
    isCompact_iUnion fun j ↦ isCompact_segment_euclid (x j.castSucc) (x j.succ)
  have hclosed : x (Fin.last 4) = x 0 := by ext i; fin_cases i <;> simp [x]
  have hmesh_pos : 0 < polygonMeshSize (by decide : 0 < 4) x := by
    have h0 : 0 < ‖x (0 : Fin 4).succ - x (0 : Fin 4).castSucc‖ := by
      rw [norm_pos_iff]; intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [x, r] at hc
      linarith
    exact h0.trans_le (norm_sub_le_polygonMeshSize (by decide : 0 < 4) x 0)
  have hωδ_ne : (omegaDelta (Ω : Set (EuclideanSpace ℝ (Fin 2))) Γ_p (1 / 10)).Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    rw [mem_omegaDelta_iff]
    refine ⟨?_, ?_⟩
    · simp [Ω, Metric.mem_ball, dist_zero_right, PiLp.norm_single]
    · have hΓ_ne : Γ_p.Nonempty := ⟨x 0, mem_iUnion.mpr ⟨0, left_mem_segment ℝ _ _⟩⟩
      obtain ⟨y, hy, heq⟩ := hΓ_cpt.exists_infDist_eq_dist hΓ_ne (EuclideanSpace.single 0 1)
      rw [heq, dist_eq_norm]
      have hy_norm : ‖y‖ ≤ 1 / 2 := by
        rcases mem_iUnion.mp hy with ⟨j, hj⟩
        rw [segment_eq_image'] at hj
        rcases hj with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only
        have hrew : x j.castSucc + t • (x j.succ - x j.castSucc) =
            (1 - t) • x j.castSucc + t • x j.succ := by module
        rw [hrew]
        have h1 := hv_norm j.castSucc
        have h2 := hv_norm j.succ
        calc ‖(1 - t) • x j.castSucc + t • x j.succ‖
            ≤ (1 - t) * ‖x j.castSucc‖ + t * ‖x j.succ‖ :=
              (norm_add_le _ _).trans (by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg ht0])
          _ ≤ 1 / 2 := by nlinarith
      have hsingle : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp [PiLp.norm_single]
      have hrev := norm_sub_norm_le (EuclideanSpace.single 0 (1 : ℝ)) y
      linarith
  exact ⟨hΩ_ck, by norm_num [E], by norm_num [ν], by norm_num [ν],
    hΓ_cpt, hΓ_sub, hclosed, hmesh_pos, hωδ_ne⟩

end Papers.arxiv_2410_10436
