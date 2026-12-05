module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter H. Nickeler, Michaela Kraus, "Rings,
   shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear
   hydrodynamics", arXiv:2401.08416 (v1), https://arxiv.org/abs/2401.08416v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Papers.arxiv_2401_08416.Incompressible3D
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 2D Stream Function, Grad–Shafranov Reduction, and Keplerian Disk/Ring Solutions

Formalization of Section 2.2.1 (equations (9)–(22)) of Nickeler and Kraus,
*Rings, shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear
hydrodynamics* (`arXiv:2401.08416v1`).

## Main declarations

* `planarLift`, `planarStreamVector`: embedding of 2D planar scalar fields into $\mathbb{R}^3$
  ($\partial_z = 0$) and the planar streaming vector
  $\mathbf{w} = \nabla \psi \times \mathbf{e}_z = (\partial_y \psi, -\partial_x \psi, 0)$ (eq. (9)).
* `pointwiseDiv_planarStreamVector`, `inner_planarStreamVector_grad_comp`: divergence-freeness
  $\nabla \cdot \mathbf{w} = 0$ and density-streamline orthogonality
  $\langle \mathbf{w}, \nabla \rho(\psi) \rangle = 0$ (eq. (10)).
* `vecCurl_planarStreamVector`, `cross_planarStreamVector_curl`: planar vorticity
  $\nabla \times \mathbf{w} = (-\Delta \psi)\,\mathbf{e}_z$ and Lamb–Weber cross product
  $\mathbf{w} \times (\nabla \times \mathbf{w}) = \Delta \psi\,\nabla \psi$ (eq. (11)).
* `planar_bernoulli_grad_expansion`, `gradShafranov_pdes_of_nonparallel`,
  `gradShafranov_bernoulli_and_pde`, `gradShafranov_linear_density_poisson`: 2D Grad–Shafranov
  reduction (eqs. (12)–(16)) and linear density reduction to the Poisson equation
  $\Delta \psi = \lambda \phi$ (eqs. (17)–(18)).
* `laplacian_eq_four_wirtinger`, `laplacian_norm_complex_eq_inv`,
  `wirtinger_general_solution_poisson`: Wirtinger calculus identity $\Delta \psi = 4 \partial_u
  \partial_v \psi$ and general solution $\psi = -\lambda G M_* \sqrt{uv} + \psi_1(u) + \psi_2(v)$
  (eqs. (18)–(20)).
* `keplerianStreamFun`, `keplerianGravPotential`, `keplerian_quasi_keplerian_flow`,
  `keplerian_limit_rho0_zero`: axisymmetric Keplerian/quasi-Keplerian velocity and pressure
  (eqs. (20)–(22)) and the exact Keplerian limit at $\rho_0 = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08416

open Complex EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE TauCeti.PDE
open scoped Gradient Laplacian RealInnerProductSpace Topology

/-! ### Private coordinate and calculus helpers -/

private def proj2DCLM : Vec3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      (proj i.castSucc : Vec3 →L[ℝ] ℝ))

private lemma proj2DCLM_apply (x : Vec3) :
    proj2DCLM x = WithLp.toLp 2 ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

private lemma proj2DCLM_single_zero :
    proj2DCLM (single (0 : Fin 3) (1 : ℝ)) = single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [proj2DCLM_apply]

private lemma proj2DCLM_single_one :
    proj2DCLM (single (1 : Fin 3) (1 : ℝ)) = single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [proj2DCLM_apply]

private lemma proj2DCLM_single_two :
    proj2DCLM (single (2 : Fin 3) (1 : ℝ)) = 0 := by
  ext i; fin_cases i <;> simp [proj2DCLM_apply]

private lemma grad3_apply_eq_fderiv_single_aux (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma grad2_apply_eq_fderiv_single_aux (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ∇ f q i = fderiv ℝ f q (single i 1) := by
  have h : ∇ f q i = ⟪∇ f q, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma snd_fderiv_symm3_aux {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x)
    (i j : Fin 3) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (single j 1)) x (single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (single i 1)) x (single j 1) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hφ.isSymmSndFDerivAt (by simp) (single i 1) (single j 1)

private def euclideanFinTwoEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun q := ⟨q 0, q 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv q := by ext i; fin_cases i <;> rfl
  right_inv z := by cases z; rfl
  map_add' q₁ q₂ := by apply Complex.ext <;> rfl
  map_smul' c q := by apply Complex.ext <;> simp
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq]

private lemma euclideanFinTwoEquivComplex_apply (q : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex q = ⟨q 0, q 1⟩ := rfl

private lemma laplacian_ofReal_eq_four_wirtinger_aux {ψ : ℂ → ℝ} {z : ℂ}
    (hψ : ContDiffAt ℝ 2 ψ z) :
    Δ ψ z =
      4 * (TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun ζ ↦ (ψ ζ : ℂ)) w 1) z 1).re := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let g : ℂ → ℂ := fun ζ ↦ (ψ ζ : ℂ)
  have hg : ContDiffAt ℝ 2 g z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hψ
  have hhd := hg.hasFDerivAt_conjWirtingerDeriv_apply (1 : ℂ)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hf',
    fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _),
    TauCeti.wirtingerDeriv_apply, hhd.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero,
    zero_add, smul_eq_mul, mul_one]
  have hsymm : fderiv ℝ (fderiv ℝ g) z I 1 = fderiv ℝ (fderiv ℝ g) z 1 I :=
    hg.isSymmSndFDerivAt (by simp) I 1
  have hfg : ∀ u v : ℂ, fderiv ℝ (fderiv ℝ g) z u v =
      ((fderiv ℝ (fderiv ℝ ψ) z u v : ℝ) : ℂ) := by
    intro u v
    have hfderiv_g : fderiv ℝ g = fun w ↦ Complex.ofRealCLM.comp (fderiv ℝ ψ w) := funext fun w ↦ by
      by_cases hw : DifferentiableAt ℝ ψ w
      · exact (Complex.ofRealCLM.hasFDerivAt.comp w hw.hasFDerivAt).fderiv
      · have hng : ¬ DifferentiableAt ℝ g w := fun hgw ↦
          hw (Complex.reCLM.differentiableAt.comp w hgw)
        rw [fderiv_zero_of_not_differentiableAt hw, fderiv_zero_of_not_differentiableAt hng]
        simp
    rw [hfderiv_g]
    have hcomp := (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp
      z hf'.hasFDerivAt
    change ((fderiv ℝ (⇑((ContinuousLinearMap.compL ℝ ℂ ℝ ℂ) Complex.ofRealCLM) ∘
      fderiv ℝ ψ) z) u) v = _
    rw [hcomp.fderiv]; rfl
  rw [hfg 1 1, hfg I I, hsymm, hfg 1 I]
  have hlin : (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
      (((fderiv ℝ (fderiv ℝ ψ) z 1 1 : ℝ) : ℂ) +
        I * ((fderiv ℝ (fderiv ℝ ψ) z 1 I : ℝ) : ℂ)) -
      I * ((2 : ℂ)⁻¹ * (((fderiv ℝ (fderiv ℝ ψ) z 1 I : ℝ) : ℂ) +
        I * ((fderiv ℝ (fderiv ℝ ψ) z I I : ℝ) : ℂ)))) =
      (((1 / 4 : ℝ) * (fderiv ℝ (fderiv ℝ ψ) z 1 1 +
        fderiv ℝ (fderiv ℝ ψ) z I I) : ℝ) : ℂ) := by
    push_cast
    linear_combination -(1 / 4 : ℂ) * ((fderiv ℝ (fderiv ℝ ψ) z I I : ℝ) : ℂ) * I_sq
  rw [hlin, Complex.ofReal_re]
  ring

private lemma harmonic_re_of_holomorphic_aux {f : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) :
    ContDiffAt ℝ 2 (fun w ↦ (f w).re) z ∧ Δ (fun w ↦ (f w).re) z = 0 := by
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hf
  have hdiffOn : DifferentiableOn ℂ f (Metric.ball z r) := fun w hw ↦
    (hr (by simpa [dist_eq_norm] using hw)).differentiableWithinAt
  have hana : AnalyticAt ℂ f z :=
    hdiffOn.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrpos))
  have hcdC : ContDiffAt ℂ 2 f z := hana.contDiffAt
  have hcdR : ContDiffAt ℝ 2 f z := hcdC.restrict_scalars ℝ
  have hre_cd : ContDiffAt ℝ 2 (fun w ↦ (f w).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z hcdR
  refine ⟨hre_cd, ?_⟩
  have hf_deriv_hol : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (deriv f) w := by
    filter_upwards [Metric.ball_mem_nhds z hrpos] with w hw
    exact ((hdiffOn.analyticAt (Metric.isOpen_ball.mem_nhds hw)).deriv).differentiableAt
  have hconj_ev : (fun w ↦ TauCeti.conjWirtingerDeriv (fun ζ ↦ ((f ζ).re : ℂ)) w 1) =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * starRingEnd ℂ (deriv f w) := by
    filter_upwards [Metric.ball_mem_nhds z hrpos] with w hw
    have hfw : DifferentiableAt ℂ f w := hr (by simpa [dist_eq_norm] using hw)
    have hfwR : DifferentiableAt ℝ f w := hfw.restrictScalars ℝ
    have hre_eq : (fun ζ ↦ ((f ζ).re : ℂ)) =
        (2 : ℂ)⁻¹ • (fun ζ ↦ f ζ + starRingEnd ℂ (f ζ)) := funext fun ζ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.re_eq_add_conj]
      ring
    have hconj_diff : DifferentiableAt ℝ (fun ζ ↦ starRingEnd ℂ (f ζ)) w :=
      Complex.conjCLE.differentiableAt.comp w hfwR
    rw [hre_eq, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul,
      show (fun ζ ↦ f ζ + starRingEnd ℂ (f ζ)) = f + fun ζ ↦ starRingEnd ℂ (f ζ) from rfl,
      TauCeti.conjWirtingerDeriv_add hfwR hconj_diff, add_apply,
      hfw.conjWirtingerDeriv_eq_zero, zero_apply, zero_add]
    have hconj_cw : TauCeti.conjWirtingerDeriv (fun ζ ↦ starRingEnd ℂ (f ζ)) w 1 =
        starRingEnd ℂ (TauCeti.wirtingerDeriv f w 1) := by
      have hfderiv_conj : fderiv ℝ (fun ζ ↦ starRingEnd ℂ (f ζ)) w =
          (Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ f w) :=
        (Complex.conjCLE.hasFDerivAt.comp w hfwR.hasFDerivAt).fderiv
      rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hfderiv_conj]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, map_mul, map_sub, smul_eq_mul, Complex.conj_I,
        mul_one, map_inv₀, map_ofNat]
      ring
    rw [hconj_cw, hfw.wirtingerDeriv_eq_fderiv, fderiv_eq_smul_deriv]
    simp
  have hwd_zero : TauCeti.wirtingerDeriv
      (fun w ↦ TauCeti.conjWirtingerDeriv (fun ζ ↦ ((f ζ).re : ℂ)) w 1) z 1 = 0 := by
    rw [hconj_ev.wirtingerDeriv_eq]
    rw [TauCeti.wirtingerDeriv_apply,
      show (fun w ↦ (2 : ℂ)⁻¹ * starRingEnd ℂ (deriv f w)) =
        (2 : ℂ)⁻¹ • (fun w ↦ starRingEnd ℂ (deriv f w)) from rfl]
    have hfderiv_smul : fderiv ℝ ((2 : ℂ)⁻¹ • fun w ↦ starRingEnd ℂ (deriv f w)) z =
        (2 : ℂ)⁻¹ • fderiv ℝ (fun w ↦ starRingEnd ℂ (deriv f w)) z := by
      have hd : DifferentiableAt ℝ (fun w ↦ starRingEnd ℂ (deriv f w)) z :=
        Complex.conjCLE.differentiableAt.comp z (hf_deriv_hol.self_of_nhds.restrictScalars ℝ)
      exact (hd.hasFDerivAt.const_smul (2 : ℂ)⁻¹).fderiv
    have hfderiv_conj : fderiv ℝ (fun w ↦ starRingEnd ℂ (deriv f w)) z =
        (Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ (deriv f) z) :=
      (Complex.conjCLE.hasFDerivAt.comp z
        (hf_deriv_hol.self_of_nhds.restrictScalars ℝ).hasFDerivAt).fderiv
    rw [hfderiv_smul, hfderiv_conj]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, mul_one]
    have hC : fderiv ℝ (deriv f) z I = I * fderiv ℝ (deriv f) z 1 := by
      rw [(hf_deriv_hol.self_of_nhds.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp [fderiv_eq_smul_deriv, mul_comm]
    rw [hC, map_mul, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  rw [laplacian_ofReal_eq_four_wirtinger_aux hre_cd, hwd_zero, Complex.zero_re, mul_zero]

/-! ### 1. 2D stream function and planar streaming vector (Section 2.2.1, eq. (9)) -/

/-- Lift of a 2D planar scalar field $f(x, y)$ to a $z$-independent field on $\mathbb{R}^3$:
`planarLift f x = f (WithLp.toLp 2 ![x 0, x 1])`. -/
def planarLift (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) : ℝ :=
  f (WithLp.toLp 2 ![x 0, x 1])

/-- Definitional formula for `planarLift`. -/
theorem planarLift_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    planarLift f x = f (WithLp.toLp 2 ![x 0, x 1]) := by
  unfold planarLift; rfl

/-- Evaluation formula for `planarLift`. -/
@[simp, grind =]
theorem planarLift_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    planarLift f x = f (WithLp.toLp 2 ![x 0, x 1]) := by
  unfold planarLift; rfl

/-- Fréchet differentiability of `planarLift f` at $x \in \mathbb{R}^3$. -/
theorem differentiableAt_planarLift {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 ![x 0, x 1])) :
    DifferentiableAt ℝ (planarLift f) x := by
  have heq : planarLift f = f ∘ proj2DCLM := funext fun y ↦ by
    simp [planarLift_apply, proj2DCLM_apply]
  have hx : proj2DCLM x = WithLp.toLp 2 ![x 0, x 1] := proj2DCLM_apply x
  rw [heq]
  rw [← hx] at hf
  exact hf.comp x proj2DCLM.differentiableAt

/-- $C^n$ regularity at $x \in \mathbb{R}^3$ of `planarLift f`. -/
theorem contDiffAt_planarLift {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ n f (WithLp.toLp 2 ![x 0, x 1])) :
    ContDiffAt ℝ n (planarLift f) x := by
  have heq : planarLift f = f ∘ proj2DCLM := funext fun y ↦ by
    simp [planarLift_apply, proj2DCLM_apply]
  have hx : proj2DCLM x = WithLp.toLp 2 ![x 0, x 1] := proj2DCLM_apply x
  rw [heq]
  rw [← hx] at hf
  exact hf.comp x proj2DCLM.contDiff.contDiffAt

/-- Vertical derivative $\partial_z (\mathrm{planarLift}\,f)(x) = 0$. -/
theorem fderiv_planarLift_single_two (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    fderiv ℝ (planarLift f) x (single 2 1) = 0 := by
  have heq : planarLift f = f ∘ proj2DCLM := funext fun y ↦ by
    simp [planarLift_apply, proj2DCLM_apply]
  rw [heq]
  by_cases hf : DifferentiableAt ℝ f (proj2DCLM x)
  · rw [(hf.hasFDerivAt.comp x proj2DCLM.hasFDerivAt).fderiv]
    simp [proj2DCLM_single_two]
  · have hnf : ¬ DifferentiableAt ℝ (f ∘ proj2DCLM) x := by
      intro hcomp
      let embed : EuclideanSpace ℝ (Fin 2) → Vec3 := fun q ↦ WithLp.toLp 2 ![q 0, q 1, x 2]
      have hembed_diff : DifferentiableAt ℝ embed (proj2DCLM x) := by
        have hemb_eq : embed = fun q ↦ q 0 • single 0 1 + q 1 • single 1 1 + x 2 • single 2 1 := by
          ext q i; fin_cases i <;> simp [embed]
        rw [hemb_eq]
        exact (((proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.smul
          (differentiableAt_const _)).add
          ((proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.smul
            (differentiableAt_const _))).add (differentiableAt_const _)
      have hleft : (f ∘ proj2DCLM) ∘ embed = f := funext fun q ↦ by
        simp only [Function.comp_apply, proj2DCLM_apply]
        congr 1; ext i; fin_cases i <;> simp [embed]
      have hx_eq : embed (proj2DCLM x) = x := by
        ext i; fin_cases i <;> simp [embed, proj2DCLM_apply]
      rw [← hx_eq] at hcomp
      have hc := hcomp.comp (proj2DCLM x) hembed_diff
      rw [hleft] at hc
      exact hf hc
    rw [fderiv_zero_of_not_differentiableAt hnf]
    simp

/-- First component of the 3D gradient of `planarLift f` agrees with $\partial_x f$. -/
theorem grad_planarLift_apply_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 ![x 0, x 1])) :
    ∇ (planarLift f) x 0 = ∇ f (WithLp.toLp 2 ![x 0, x 1]) 0 := by
  have heq : planarLift f = f ∘ proj2DCLM := funext fun y ↦ by
    simp [planarLift_apply, proj2DCLM_apply]
  have hx : proj2DCLM x = WithLp.toLp 2 ![x 0, x 1] := proj2DCLM_apply x
  have hf' : DifferentiableAt ℝ f (proj2DCLM x) := hx.symm ▸ hf
  rw [grad3_apply_eq_fderiv_single_aux, grad2_apply_eq_fderiv_single_aux, heq,
    (hf'.hasFDerivAt.comp x proj2DCLM.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hx, proj2DCLM_single_zero]

/-- Second component of the 3D gradient of `planarLift f` agrees with $\partial_y f$. -/
theorem grad_planarLift_apply_one {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 ![x 0, x 1])) :
    ∇ (planarLift f) x 1 = ∇ f (WithLp.toLp 2 ![x 0, x 1]) 1 := by
  have heq : planarLift f = f ∘ proj2DCLM := funext fun y ↦ by
    simp [planarLift_apply, proj2DCLM_apply]
  have hx : proj2DCLM x = WithLp.toLp 2 ![x 0, x 1] := proj2DCLM_apply x
  have hf' : DifferentiableAt ℝ f (proj2DCLM x) := hx.symm ▸ hf
  rw [grad3_apply_eq_fderiv_single_aux, grad2_apply_eq_fderiv_single_aux, heq,
    (hf'.hasFDerivAt.comp x proj2DCLM.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hx, proj2DCLM_single_one]

/-- Third component of the 3D gradient of `planarLift f` vanishes:
$(\nabla(\mathrm{planarLift}\,f))_2 = 0$. -/
theorem grad_planarLift_apply_two (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    ∇ (planarLift f) x 2 = 0 := by
  rw [grad3_apply_eq_fderiv_single_aux, fderiv_planarLift_single_two]

/-- Planar streaming vector $\mathbf{w}(x) = \nabla(\mathrm{planarLift}\,\psi)(x) \times
\mathbf{e}_z = (\partial_y \psi, -\partial_x \psi, 0)$ (eq. (9)). -/
def planarStreamVector (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) : Vec3 :=
  crossProduct3D (∇ (planarLift ψ) x) (single 2 1)

/-- Definitional formula for `planarStreamVector`. -/
theorem planarStreamVector_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    planarStreamVector ψ x = crossProduct3D (∇ (planarLift ψ) x) (single 2 1) := by
  unfold planarStreamVector; rfl

/-- Evaluation formula for `planarStreamVector`. -/
theorem planarStreamVector_apply (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    planarStreamVector ψ x = crossProduct3D (∇ (planarLift ψ) x) (single 2 1) := by
  unfold planarStreamVector; rfl

/-- First component of the planar streaming vector: $w_0(x) = \partial_y \psi(x_0, x_1)$. -/
theorem planarStreamVector_apply_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hψ : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![x 0, x 1])) :
    planarStreamVector ψ x 0 = ∇ ψ (WithLp.toLp 2 ![x 0, x 1]) 1 := by
  simp [planarStreamVector_apply, grad_planarLift_apply_one hψ]

/-- Second component of the planar streaming vector: $w_1(x) = -\partial_x \psi(x_0, x_1)$. -/
theorem planarStreamVector_apply_one {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hψ : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![x 0, x 1])) :
    planarStreamVector ψ x 1 = -∇ ψ (WithLp.toLp 2 ![x 0, x 1]) 0 := by
  simp [planarStreamVector_apply, grad_planarLift_apply_zero hψ]

/-- Third component of the planar streaming vector vanishes: $w_2(x) = 0$. -/
@[simp, grind =]
theorem planarStreamVector_apply_two (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    planarStreamVector ψ x 2 = 0 := by
  simp [planarStreamVector_apply]

/-! ### 2. Solenoidality, density orthogonality, and planar vorticity (eqs. (10)–(11)) -/

/-- **Solenoidality of the planar streaming vector (eq. (10), second conjunct).**
For any $C^2$ stream function $\psi$, $\nabla \cdot (\nabla \psi \times \mathbf{e}_z) = 0$. -/
theorem pointwiseDiv_planarStreamVector {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ (WithLp.toLp 2 ![x 0, x 1])) :
    pointwiseDiv (planarStreamVector ψ) x = 0 := by
  have hlift : ContDiffAt ℝ 2 (planarLift ψ) x := contDiffAt_planarLift hψ
  have hf' : DifferentiableAt ℝ (fderiv ℝ (planarLift ψ)) x :=
    (hlift.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw_eq : planarStreamVector ψ = fun y : Vec3 ↦
      fderiv ℝ (planarLift ψ) y (single 1 1) • single 0 1 +
        (-fderiv ℝ (planarLift ψ) y (single 0 1)) • single 1 1 := funext fun y ↦ by
    ext i; fin_cases i <;>
      simp [planarStreamVector_apply, grad3_apply_eq_fderiv_single_aux]
  have hd1 : DifferentiableAt ℝ (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 1 1)) x :=
    (hf'.clm_apply (differentiableAt_const _))
  have hd0 : DifferentiableAt ℝ (fun y : Vec3 ↦ -fderiv ℝ (planarLift ψ) y (single 0 1)) x :=
    (hf'.clm_apply (differentiableAt_const _)).neg
  have hfd : fderiv ℝ (planarStreamVector ψ) x =
      (fderiv ℝ (fun y ↦ fderiv ℝ (planarLift ψ) y (single 1 1)) x).smulRight (single 0 1) +
        (fderiv ℝ (fun y ↦ -fderiv ℝ (planarLift ψ) y (single 0 1)) x).smulRight (single 1 1) := by
    rw [hw_eq]
    exact ((hd1.hasFDerivAt.smul_const (single 0 1)).add
      (hd0.hasFDerivAt.smul_const (single 1 1))).fderiv
  rw [pointwiseDiv_apply, hfd]
  change LinearMap.trace ℝ Vec3
      (((fderiv ℝ (fun y ↦ fderiv ℝ (planarLift ψ) y (single 1 1)) x : Vec3 →ₗ[ℝ] ℝ).smulRight
          (single 0 1)) +
        ((fderiv ℝ (fun y ↦ -fderiv ℝ (planarLift ψ) y (single 0 1)) x : Vec3 →ₗ[ℝ] ℝ).smulRight
          (single 1 1))) = 0
  rw [map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change fderiv ℝ (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 1 1)) x (single 0 1) +
      fderiv ℝ (fun y : Vec3 ↦ -fderiv ℝ (planarLift ψ) y (single 0 1)) x (single 1 1) = 0
  rw [fderiv_fun_neg, neg_apply, snd_fderiv_symm3_aux hlift 0 1]
  ring

/-- **Density–streamline orthogonality (eq. (10), first conjunct).**
When $\rho = \rho(\psi)$, $\langle \mathbf{w}(x), \nabla \rho(x) \rangle = 0$. -/
theorem inner_planarStreamVector_grad_comp {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ_fn : ℝ → ℝ} {x : Vec3}
    (hψ : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![x 0, x 1]))
    (hρ : DifferentiableAt ℝ ρ_fn (ψ (WithLp.toLp 2 ![x 0, x 1]))) :
    ⟪planarStreamVector ψ x, ∇ (planarLift (ρ_fn ∘ ψ)) x⟫_ℝ = 0 := by
  have hcomp : planarLift (ρ_fn ∘ ψ) = ρ_fn ∘ planarLift ψ := rfl
  have hlift_diff : DifferentiableAt ℝ (planarLift ψ) x := differentiableAt_planarLift hψ
  have hgrad : ∇ (planarLift (ρ_fn ∘ ψ)) x = deriv ρ_fn (planarLift ψ x) • ∇ (planarLift ψ) x := by
    rw [hcomp, gradient, (hρ.hasDerivAt.comp_hasFDerivAt x hlift_diff.hasFDerivAt).fderiv,
      map_smul]
    rfl
  rw [hgrad, real_inner_smul_right, planarStreamVector_apply, real_inner_comm,
    inner_crossProduct3D_left, mul_zero]

/-- **Planar vorticity identity (eq. (11), curl factor).**
For any $C^2$ stream function $\psi$,
$(\nabla \times \mathbf{w})(x) = (-\Delta \psi(x_0, x_1))\,\mathbf{e}_z$. -/
theorem vecCurl_planarStreamVector {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ (WithLp.toLp 2 ![x 0, x 1])) :
    vecCurl (planarStreamVector ψ) x =
      (-Δ ψ (WithLp.toLp 2 ![x 0, x 1])) • single 2 1 := by
  have hlift : ContDiffAt ℝ 2 (planarLift ψ) x := contDiffAt_planarLift hψ
  have hf' : DifferentiableAt ℝ (fderiv ℝ (planarLift ψ)) x :=
    (hlift.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf2' : DifferentiableAt ℝ (fderiv ℝ ψ) (WithLp.toLp 2 ![x 0, x 1]) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h0_eq : (fun y : Vec3 ↦ planarStreamVector ψ y 0) =
      fun y ↦ fderiv ℝ (planarLift ψ) y (single 1 1) := funext fun y ↦ by
    simp [planarStreamVector_apply, grad3_apply_eq_fderiv_single_aux]
  have h1_eq : (fun y : Vec3 ↦ planarStreamVector ψ y 1) =
      fun y ↦ -fderiv ℝ (planarLift ψ) y (single 0 1) := funext fun y ↦ by
    simp [planarStreamVector_apply, grad3_apply_eq_fderiv_single_aux]
  have h2_eq : (fun y : Vec3 ↦ planarStreamVector ψ y 2) = fun _ ↦ 0 := funext fun y ↦ by
    simp
  have hdz_0 :
      fderiv ℝ (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 0 1)) x (single 2 1) = 0 := by
    rw [snd_fderiv_symm3_aux hlift 2 0]
    have hconst : (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 2 1)) = fun _ ↦ 0 :=
      funext fun y ↦ fderiv_planarLift_single_two ψ y
    rw [hconst]; simp
  have hdz_1 :
      fderiv ℝ (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 1 1)) x (single 2 1) = 0 := by
    rw [snd_fderiv_symm3_aux hlift 2 1]
    have hconst : (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 2 1)) = fun _ ↦ 0 :=
      funext fun y ↦ fderiv_planarLift_single_two ψ y
    rw [hconst]; simp
  have hxx : fderiv ℝ (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 0 1)) x (single 0 1) =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 0 1))
        (WithLp.toLp 2 ![x 0, x 1]) (single 0 1) := by
    have hfn : (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 0 1)) =
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 0 1)) ∘ proj2DCLM :=
      funext fun y ↦ by
        dsimp only [Function.comp_apply]
        rw [← grad3_apply_eq_fderiv_single_aux, ← grad2_apply_eq_fderiv_single_aux, proj2DCLM_apply]
        by_cases hy : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![y 0, y 1])
        · exact grad_planarLift_apply_zero hy
        · have hny : ¬ DifferentiableAt ℝ (planarLift ψ) y := fun hly ↦ by
            have hemb : DifferentiableAt ℝ
                (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![q 0, q 1, y 2])
                (WithLp.toLp 2 ![y 0, y 1]) := by
              have hlin : (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![q 0, q 1, y 2]) =
                  fun q ↦ q 0 • single 0 1 + q 1 • single 1 1 + y 2 • single 2 1 := by
                ext q i; fin_cases i <;> simp
              rw [hlin]
              exact (((proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.smul
                (differentiableAt_const _)).add
                ((proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.smul
                  (differentiableAt_const _))).add (differentiableAt_const _)
            have hcomp_eq : planarLift ψ ∘
                (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![q 0, q 1, y 2]) = ψ :=
              funext fun q ↦ by
                simp only [Function.comp_apply, planarLift_apply]
                congr 1; ext i; fin_cases i <;> simp
            have hy_eq : (WithLp.toLp 2 ![y 0, y 1, y 2] : Vec3) = y := by
              ext i; fin_cases i <;> rfl
            rw [← hy_eq] at hly
            have hc := hly.comp (WithLp.toLp 2 ![y 0, y 1]) hemb
            rw [hcomp_eq] at hc
            exact hy hc
          simp [gradient, fderiv_zero_of_not_differentiableAt hy,
            fderiv_zero_of_not_differentiableAt hny]
    have hdq : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 0 1)) (proj2DCLM x) := by
      rw [proj2DCLM_apply]
      exact hf2'.clm_apply (differentiableAt_const _)
    rw [hfn, (hdq.hasFDerivAt.comp x proj2DCLM.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, proj2DCLM_apply]
    congr 1; ext j; fin_cases j <;> simp
  have hyy : fderiv ℝ (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 1 1)) x (single 1 1) =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 1 1))
        (WithLp.toLp 2 ![x 0, x 1]) (single 1 1) := by
    have hfn : (fun y : Vec3 ↦ fderiv ℝ (planarLift ψ) y (single 1 1)) =
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 1 1)) ∘ proj2DCLM :=
      funext fun y ↦ by
        dsimp only [Function.comp_apply]
        rw [← grad3_apply_eq_fderiv_single_aux, ← grad2_apply_eq_fderiv_single_aux, proj2DCLM_apply]
        by_cases hy : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![y 0, y 1])
        · exact grad_planarLift_apply_one hy
        · have hny : ¬ DifferentiableAt ℝ (planarLift ψ) y := fun hly ↦ by
            have hemb : DifferentiableAt ℝ
                (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![q 0, q 1, y 2])
                (WithLp.toLp 2 ![y 0, y 1]) := by
              have hlin : (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![q 0, q 1, y 2]) =
                  fun q ↦ q 0 • single 0 1 + q 1 • single 1 1 + y 2 • single 2 1 := by
                ext q i; fin_cases i <;> simp
              rw [hlin]
              exact (((proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.smul
                (differentiableAt_const _)).add
                ((proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.smul
                  (differentiableAt_const _))).add (differentiableAt_const _)
            have hcomp_eq : planarLift ψ ∘
                (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![q 0, q 1, y 2]) = ψ :=
              funext fun q ↦ by
                simp only [Function.comp_apply, planarLift_apply]
                congr 1; ext i; fin_cases i <;> simp
            have hy_eq : (WithLp.toLp 2 ![y 0, y 1, y 2] : Vec3) = y := by
              ext i; fin_cases i <;> rfl
            rw [← hy_eq] at hly
            have hc := hly.comp (WithLp.toLp 2 ![y 0, y 1]) hemb
            rw [hcomp_eq] at hc
            exact hy hc
          simp [gradient, fderiv_zero_of_not_differentiableAt hy,
            fderiv_zero_of_not_differentiableAt hny]
    have hdq : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 1 1)) (proj2DCLM x) := by
      rw [proj2DCLM_apply]
      exact hf2'.clm_apply (differentiableAt_const _)
    rw [hfn, (hdq.hasFDerivAt.comp x proj2DCLM.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, proj2DCLM_apply]
    congr 1; ext j; fin_cases j <;> simp
  let b2 := basisFun (Fin 2) ℝ
  have hb2 : ∀ i : Fin 2, b2 i = single i (1 : ℝ) := fun i ↦ by simp [b2]
  have hlap2 : Δ ψ (WithLp.toLp 2 ![x 0, x 1]) =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 0 1))
        (WithLp.toLp 2 ![x 0, x 1]) (single 0 1) +
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ ψ q (single 1 1))
        (WithLp.toLp 2 ![x 0, x 1]) (single 1 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b2 hf2', Fin.sum_univ_two, hb2 0, hb2 1]
  ext m
  fin_cases m
  · simp only [Fin.zero_eta, vecCurl_apply, curlIndexPair_zero]
    rw [h2_eq, h1_eq]
    simp [hdz_0]
  · simp only [Fin.mk_one, vecCurl_apply, curlIndexPair_one]
    rw [h0_eq, h2_eq]
    simp [hdz_1]
  · simp only [Fin.reduceFinMk, vecCurl_apply, curlIndexPair_two]
    rw [h1_eq, h0_eq]
    simp only [fderiv_fun_neg, neg_apply, hxx, hyy, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, hlap2]
    ring

/-- **Planar Lamb–Weber cross-product identity (eq. (11)).**
For any $C^2$ stream function $\psi$,
$\mathbf{w}(x) \times (\nabla \times \mathbf{w})(x) =
  \Delta \psi(x_0, x_1)\,\nabla(\mathrm{planarLift}\,\psi)(x)$. -/
theorem cross_planarStreamVector_curl {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ (WithLp.toLp 2 ![x 0, x 1])) :
    crossProduct3D (planarStreamVector ψ x) (vecCurl (planarStreamVector ψ) x) =
      Δ ψ (WithLp.toLp 2 ![x 0, x 1]) • ∇ (planarLift ψ) x := by
  rw [vecCurl_planarStreamVector hψ]
  ext i
  fin_cases i
  · simp [planarStreamVector_apply]; ring
  · simp [planarStreamVector_apply]; ring
  · simp [planarStreamVector_apply, grad_planarLift_apply_two]

/-! ### 3. 2D Grad–Shafranov equations and linear density reduction (eqs. (12)–(18)) -/

/-- **2D Bernoulli–Euler gradient expansion (eqs. (12)–(13)).**
Substituting $\mathbf{w} = \nabla \psi \times \mathbf{e}_z$, $\rho = \rho(\psi)$,
$\phi = \phi(x, y)$, and $\Pi = \Pi(x, y)$ into the 3D Bernoulli–Euler momentum equation (8)
delivers $\nabla \Pi = \Delta \psi\,\nabla \psi - \rho(\psi)\,\nabla \phi$. -/
theorem planar_bernoulli_grad_expansion {ψ φ PiPot : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ_fn : ℝ → ℝ} {p : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ (WithLp.toLp 2 ![x 0, x 1]))
    (hρ_fn : DifferentiableAt ℝ ρ_fn (ψ (WithLp.toLp 2 ![x 0, x 1])))
    (hρpos : 0 < ρ_fn (ψ (WithLp.toLp 2 ![x 0, x 1])))
    (hv : DifferentiableAt ℝ v x)
    (hp : DifferentiableAt ℝ p x)
    (hw : streamingVector (planarLift (ρ_fn ∘ ψ)) v = planarStreamVector ψ)
    (hPi : bernoulliPressure (planarLift (ρ_fn ∘ ψ)) p v = planarLift PiPot)
    (heuler : planarLift (ρ_fn ∘ ψ) x • directionalConvection v v x =
      -(∇ p x + planarLift (ρ_fn ∘ ψ) x • ∇ (planarLift φ) x)) :
    ∇ (planarLift PiPot) x =
      Δ ψ (WithLp.toLp 2 ![x 0, x 1]) • ∇ (planarLift ψ) x -
        ρ_fn (ψ (WithLp.toLp 2 ![x 0, x 1])) • ∇ (planarLift φ) x := by
  have hψ_diff : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![x 0, x 1]) :=
    hψ.differentiableAt (by norm_num)
  have hρ_diff : DifferentiableAt ℝ (planarLift (ρ_fn ∘ ψ)) x :=
    differentiableAt_planarLift (hρ_fn.comp (WithLp.toLp 2 ![x 0, x 1]) hψ_diff)
  have horth : ⟪streamingVector (planarLift (ρ_fn ∘ ψ)) v x,
      ∇ (planarLift (ρ_fn ∘ ψ)) x⟫_ℝ = 0 := by
    rw [hw]
    exact inner_planarStreamVector_grad_comp hψ_diff hρ_fn
  have hbe := stationary_incompressible_bernoulli_euler hρpos hρ_diff hv hp horth heuler
  rw [hPi, hw, cross_planarStreamVector_curl hψ] at hbe
  exact hbe

/-- **Grad–Shafranov partial differential equations (eq. (14)).**
When $\Pi(y) = \widehat{\Pi}(\psi(y), \phi(y))$ with $\nabla \psi(q)$ and $\nabla \phi(q)$
linearly independent in $\mathbb{R}^2$, comparing coefficients in
$\nabla \Pi = \Delta \psi\,\nabla \psi - \rho(\psi)\,\nabla \phi$ yields
$\partial_\psi \widehat{\Pi} = \Delta \psi$ and $\partial_\phi \widehat{\Pi} = -\rho(\psi)$. -/
theorem gradShafranov_pdes_of_nonparallel {ψ φ PiPot : EuclideanSpace ℝ (Fin 2) → ℝ}
    {PiHat : ℝ × ℝ → ℝ} {ρ_fn : ℝ → ℝ} {x : Vec3}
    (hψ : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![x 0, x 1]))
    (hφ : DifferentiableAt ℝ φ (WithLp.toLp 2 ![x 0, x 1]))
    (hPiHat : DifferentiableAt ℝ PiHat
      (ψ (WithLp.toLp 2 ![x 0, x 1]), φ (WithLp.toLp 2 ![x 0, x 1])))
    (hPi_eq : PiPot = fun y ↦ PiHat (ψ y, φ y))
    (hgrad : ∇ (planarLift PiPot) x =
      Δ ψ (WithLp.toLp 2 ![x 0, x 1]) • ∇ (planarLift ψ) x -
        ρ_fn (ψ (WithLp.toLp 2 ![x 0, x 1])) • ∇ (planarLift φ) x)
    (hli : LinearIndependent ℝ
      ![∇ ψ (WithLp.toLp 2 ![x 0, x 1]), ∇ φ (WithLp.toLp 2 ![x 0, x 1])]) :
    deriv (fun s ↦ PiHat (s, φ (WithLp.toLp 2 ![x 0, x 1])))
        (ψ (WithLp.toLp 2 ![x 0, x 1])) = Δ ψ (WithLp.toLp 2 ![x 0, x 1]) ∧
      deriv (fun r ↦ PiHat (ψ (WithLp.toLp 2 ![x 0, x 1]), r))
        (φ (WithLp.toLp 2 ![x 0, x 1])) = -ρ_fn (ψ (WithLp.toLp 2 ![x 0, x 1])) := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]
  change deriv (fun s ↦ PiHat (s, φ q)) (ψ q) = Δ ψ q ∧
    deriv (fun r ↦ PiHat (ψ q, r)) (φ q) = -ρ_fn (ψ q)
  have hPi_diff : DifferentiableAt ℝ PiPot q := by
    rw [hPi_eq]
    exact hPiHat.comp q (hψ.prodMk hφ)
  have hd1 : HasDerivAt (fun s ↦ PiHat (s, φ q)) (fderiv ℝ PiHat (ψ q, φ q) (1, 0)) (ψ q) := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, φ q)) ((1 : ℝ), (0 : ℝ)) (ψ q) :=
      (hasDerivAt_id (ψ q)).prodMk (hasDerivAt_const (ψ q) (φ q))
    exact hPiHat.hasFDerivAt.comp_hasDerivAt (ψ q) hcurve
  have hd2 : HasDerivAt (fun r ↦ PiHat (ψ q, r)) (fderiv ℝ PiHat (ψ q, φ q) (0, 1)) (φ q) := by
    have hcurve : HasDerivAt (fun r : ℝ ↦ (ψ q, r)) ((0 : ℝ), (1 : ℝ)) (φ q) :=
      (hasDerivAt_const (φ q) (ψ q)).prodMk (hasDerivAt_id (φ q))
    exact hPiHat.hasFDerivAt.comp_hasDerivAt (φ q) hcurve
  have hchain : ∇ PiPot q =
      deriv (fun s ↦ PiHat (s, φ q)) (ψ q) • ∇ ψ q +
        deriv (fun r ↦ PiHat (ψ q, r)) (φ q) • ∇ φ q := by
    ext i
    rw [grad2_apply_eq_fderiv_single_aux, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      grad2_apply_eq_fderiv_single_aux, grad2_apply_eq_fderiv_single_aux, hPi_eq,
      show (fun y ↦ PiHat (ψ y, φ y)) = PiHat ∘ fun y ↦ (ψ y, φ y) from rfl,
      (hPiHat.hasFDerivAt.comp q (hψ.hasFDerivAt.prodMk hφ.hasFDerivAt)).fderiv,
      hd1.deriv, hd2.deriv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul]
    have hsplit : ((fderiv ℝ ψ q (single i 1), fderiv ℝ φ q (single i 1)) : ℝ × ℝ) =
        fderiv ℝ ψ q (single i 1) • ((1 : ℝ), (0 : ℝ)) +
          fderiv ℝ φ q (single i 1) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hgrad2 : ∇ PiPot q = Δ ψ q • ∇ ψ q - ρ_fn (ψ q) • ∇ φ q := by
    ext i
    have hi := congr_arg (fun u : Vec3 ↦ u i.castSucc) hgrad
    fin_cases i
    · simp only [Fin.zero_eta, Fin.castSucc_zero, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at hi ⊢
      rwa [grad_planarLift_apply_zero hPi_diff, grad_planarLift_apply_zero hψ,
        grad_planarLift_apply_zero hφ] at hi
    · simp only [Fin.mk_one, Fin.castSucc_one, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at hi ⊢
      rwa [grad_planarLift_apply_one hPi_diff, grad_planarLift_apply_one hψ,
        grad_planarLift_apply_one hφ] at hi
  have hcomb : (deriv (fun s ↦ PiHat (s, φ q)) (ψ q) - Δ ψ q) • ∇ ψ q +
      (deriv (fun r ↦ PiHat (ψ q, r)) (φ q) + ρ_fn (ψ q)) • ∇ φ q = 0 := by
    calc (deriv (fun s ↦ PiHat (s, φ q)) (ψ q) - Δ ψ q) • ∇ ψ q +
          (deriv (fun r ↦ PiHat (ψ q, r)) (φ q) + ρ_fn (ψ q)) • ∇ φ q
        = (deriv (fun s ↦ PiHat (s, φ q)) (ψ q) • ∇ ψ q +
            deriv (fun r ↦ PiHat (ψ q, r)) (φ q) • ∇ φ q) -
          (Δ ψ q • ∇ ψ q - ρ_fn (ψ q) • ∇ φ q) := by module
      _ = ∇ PiPot q - ∇ PiPot q := by rw [← hchain, ← hgrad2]
      _ = 0 := sub_self _
  have hcoeffs := Fintype.linearIndependent_iff.mp hli
    ![deriv (fun s ↦ PiHat (s, φ q)) (ψ q) - Δ ψ q,
      deriv (fun r ↦ PiHat (ψ q, r)) (φ q) + ρ_fn (ψ q)]
    (by simpa [Fin.sum_univ_two] using hcomb)
  have hc0 : deriv (fun s ↦ PiHat (s, φ q)) (ψ q) - Δ ψ q = 0 := hcoeffs 0
  have hc1 : deriv (fun r ↦ PiHat (ψ q, r)) (φ q) + ρ_fn (ψ q) = 0 := hcoeffs 1
  exact ⟨sub_eq_zero.mp hc0, eq_neg_of_add_eq_zero_left hc1⟩

/-- **Integrated Bernoulli ansatz and Grad–Shafranov equation (eqs. (15)–(16)).**
For $\widehat{\Pi}(s, r) = -\rho(s)\,r + \Pi_0(s)$, $\partial_r \widehat{\Pi}(s, r) = -\rho(s)$
and $\partial_s \widehat{\Pi}(s, r) = \Delta \psi(q) \iff
\Delta \psi(q) = -\rho'(s)\,r + \Pi_0'(s)$. -/
theorem gradShafranov_bernoulli_and_pde {ρ_fn Pi₀ : ℝ → ℝ} {PiHat : ℝ × ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {q : EuclideanSpace ℝ (Fin 2)} {s r : ℝ}
    (hPiHat : PiHat = fun p : ℝ × ℝ ↦ -ρ_fn p.1 * p.2 + Pi₀ p.1)
    (hρ : DifferentiableAt ℝ ρ_fn s) (hPi₀ : DifferentiableAt ℝ Pi₀ s) :
    deriv (fun r' ↦ PiHat (s, r')) r = -ρ_fn s ∧
      (deriv (fun s' ↦ PiHat (s', r)) s = Δ ψ q ↔
        Δ ψ q = -deriv ρ_fn s * r + deriv Pi₀ s) := by
  have hd_r : HasDerivAt (fun r' ↦ PiHat (s, r')) (-ρ_fn s) r := by
    rw [hPiHat]
    simpa using ((hasDerivAt_id r).const_mul (-ρ_fn s)).add_const (Pi₀ s)
  have hd_s : HasDerivAt (fun s' ↦ PiHat (s', r)) (-deriv ρ_fn s * r + deriv Pi₀ s) s := by
    rw [hPiHat]
    have hadd : (fun s' ↦ -ρ_fn s' * r + Pi₀ s') = ((fun s' ↦ -(ρ_fn s' * r)) + Pi₀) :=
      funext fun s' ↦ by simp [neg_mul]
    rw [hadd]
    simpa [neg_mul] using (hρ.hasDerivAt.neg.mul_const r).add hPi₀.hasDerivAt
  refine ⟨hd_r.deriv, ?_⟩
  rw [hd_s.deriv]
  exact eq_comm

/-- **Linear density reduction to the Poisson equation (eqs. (17)–(18)).**
When $\rho'(s) = -\lambda$ (i.e. $\rho(s) = -\lambda s + \rho_0$) and $\Pi_0(s) = \Pi_{00}$ is
constant, the Grad–Shafranov equation (16) reduces to $\Delta \psi(q) = \lambda\,\phi(q)$. -/
theorem gradShafranov_linear_density_poisson {ρ_fn Pi₀ : ℝ → ℝ}
    {ψ φ : EuclideanSpace ℝ (Fin 2) → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    {lam ρ₀ Pi₀₀ : ℝ}
    (hρ : ρ_fn = fun s ↦ -lam * s + ρ₀)
    (hPi₀ : Pi₀ = fun _ ↦ Pi₀₀) :
    (Δ ψ q = -deriv ρ_fn (ψ q) * φ q + deriv Pi₀ (ψ q)) ↔
      Δ ψ q = lam * φ q := by
  have hd_ρ : deriv ρ_fn (ψ q) = -lam := by
    rw [hρ]
    have hd : HasDerivAt (fun s ↦ -lam * s + ρ₀) (-lam) (ψ q) := by
      simpa using ((hasDerivAt_id (ψ q)).const_mul (-lam)).add_const ρ₀
    exact hd.deriv
  have hd_Pi₀ : deriv Pi₀ (ψ q) = 0 := by
    rw [hPi₀, deriv_const]
  rw [hd_ρ, hd_Pi₀]
  ring_nf

/-! ### 4. Wirtinger calculus representation and general Poisson solution (eqs. (18)–(20)) -/

/-- **Wirtinger calculus representation of the 2D Laplacian (eqs. (18)–(19)).**
For any $C^2$ scalar field $\psi : \mathbb{C} \to \mathbb{R}$,
$\Delta \psi(z) = 4\,\mathrm{Re}(\partial_u \partial_v \psi(z))$. -/
theorem laplacian_eq_four_wirtinger {ψ : ℂ → ℝ} {z : ℂ} (hψ : ContDiffAt ℝ 2 ψ z) :
    Δ ψ z =
      4 * (TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun ζ ↦ (ψ ζ : ℂ)) w 1) z 1).re :=
  laplacian_ofReal_eq_four_wirtinger_aux hψ

/-- **2D Laplacian of the Euclidean norm on $\mathbb{C} \setminus \{0\}$ (eqs. (19)–(20)).**
For every $z \ne 0$ in $\mathbb{C}$, $\Delta (w \mapsto \|w\|)(z) = \|z\|^{-1}$. -/
theorem laplacian_norm_complex_eq_inv {z : ℂ} (hz : z ≠ 0) :
    Δ (fun w : ℂ ↦ ‖w‖) z = ‖z‖⁻¹ := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have heq : (fun w : ℂ ↦ ‖w‖) = Real.sqrt ∘ (fun w : ℂ ↦ ‖w‖ ^ 2) := funext fun w ↦ by
    simp [Real.sqrt_sq (norm_nonneg w)]
  have hq_cd : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    have hq_inner : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ⟪w, w⟫_ℝ := funext fun w ↦ by
      rw [real_inner_self_eq_norm_sq]
    rw [hq_inner]
    exact contDiff_id.inner ℝ contDiff_id
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (‖z‖ ^ 2) :=
    (Real.contDiffAt_sqrt (n := 2) hsq_pos.ne')
  rw [heq, hsqrt_cd.laplacian_comp (F := Real.sqrt) (q := fun w : ℂ ↦ ‖w‖ ^ 2) hq_cd.contDiffAt]
  have hgrad_q : ∇ (fun w : ℂ ↦ ‖w‖ ^ 2) z = (2 : ℝ) • z := by
    simpa using TauCeti.gradient_mul_norm_sq_add (E := ℂ) 2 0 z
  have hlap_q : Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
    rw [TauCeti.laplacian_norm_sq, Module.finrank_eq_card_basis Complex.basisOneI]
    simp
    norm_num
  have hsqrt_d1 : deriv Real.sqrt =ᶠ[𝓝 (‖z‖ ^ 2)] fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hsq_pos] with t ht
    rw [(Real.hasDerivAt_sqrt ht.ne').deriv, one_div]
  have hsqrt_d2 : deriv (deriv Real.sqrt) (‖z‖ ^ 2) =
      deriv (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹) (‖z‖ ^ 2) := hsqrt_d1.deriv_eq
  have hd2_val : HasDerivAt (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹)
      (-(2 * (2 * Real.sqrt (‖z‖ ^ 2))⁻¹) / (2 * Real.sqrt (‖z‖ ^ 2)) ^ 2) (‖z‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) (2 * (2 * Real.sqrt (‖z‖ ^ 2))⁻¹)
        (‖z‖ ^ 2) := by
      simpa only [one_div] using (Real.hasDerivAt_sqrt hsq_pos.ne').const_mul 2
    exact h1.inv (by positivity)
  rw [hgrad_q, hlap_q, hsqrt_d1.self_of_nhds, hsqrt_d2, hd2_val.deriv, norm_smul,
    Real.norm_ofNat]
  dsimp only
  rw [Real.sqrt_sq hnorm_pos.le]
  field_simp [hnorm_pos.ne']
  ring

/-- Characterization of anti-holomorphicity in terms of the Wirtinger derivative
$\partial_u \psi_2 = 0$: $\psi_2$ is anti-holomorphic at $z$ iff $\psi_2$ is
$\mathbb{R}$-differentiable at $z$ and $\partial_u \psi_2(z)(1) = 0$. -/
theorem antiHolomorphicAt_iff_wirtingerDeriv_apply_one_eq_zero {ψ₂ : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ (fun w ↦ starRingEnd ℂ (ψ₂ w)) z ↔
      DifferentiableAt ℝ ψ₂ z ∧ TauCeti.wirtingerDeriv ψ₂ z 1 = 0 := by
  constructor
  · intro hanti
    have hψ₂R : DifferentiableAt ℝ ψ₂ z := by
      have hconj := Complex.conjCLE.differentiableAt.comp z (hanti.restrictScalars ℝ)
      have hcomp : (Complex.conjCLE ∘ fun w ↦ starRingEnd ℂ (ψ₂ w)) = ψ₂ := funext fun w ↦ by
        simp
      rwa [hcomp] at hconj
    refine ⟨hψ₂R, ?_⟩
    have hcw : TauCeti.conjWirtingerDeriv (fun w ↦ starRingEnd ℂ (ψ₂ w)) z 1 = 0 := by
      rw [hanti.conjWirtingerDeriv_eq_zero]; simp
    have hfderiv_conj : fderiv ℝ (fun w ↦ starRingEnd ℂ (ψ₂ w)) z =
        (Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ ψ₂ z) :=
      (Complex.conjCLE.hasFDerivAt.comp z hψ₂R.hasFDerivAt).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hfderiv_conj] at hcw
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul, mul_one] at hcw
    rw [TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one]
    have hconj_eq := congr_arg (starRingEnd ℂ) hcw
    simp only [map_mul, map_add, map_zero, Complex.conj_I, starRingEnd_self_apply,
      map_inv₀, map_ofNat] at hconj_eq
    linear_combination hconj_eq
  · rintro ⟨hψ₂R, hwd⟩
    have hantiR : DifferentiableAt ℝ (fun w ↦ starRingEnd ℂ (ψ₂ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hψ₂R
    rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hantiR]
    have hfderiv_conj : fderiv ℝ (fun w ↦ starRingEnd ℂ (ψ₂ w)) z =
        (Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ ψ₂ z) :=
      (Complex.conjCLE.hasFDerivAt.comp z hψ₂R.hasFDerivAt).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hfderiv_conj]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul, mul_one]
    rw [TauCeti.wirtingerDeriv_apply] at hwd
    simp only [smul_eq_mul, mul_one] at hwd
    have hconj_eq := congr_arg (starRingEnd ℂ) hwd
    simp only [map_mul, map_sub, map_zero, Complex.conj_I, map_inv₀, map_ofNat] at hconj_eq
    linear_combination hconj_eq

/-- **General Wirtinger solution of the Keplerian Poisson equation (eqs. (19)–(20)).**
For any $z \ne 0$, any holomorphic $\psi_1$ near $z$ ($\partial_{\bar u}\psi_1 = 0$), and any
anti-holomorphic $\psi_2$ near $z$ ($\partial_u \psi_2 = 0$), the stream function
$\psi(w) = -\lambda G M_* \|w\| + \mathrm{Re}(\psi_1(w) + \psi_2(w))$ satisfies
$\Delta \psi(z) = \lambda (-G M_* / \|z\|)$. -/
theorem wirtinger_general_solution_poisson {ψ₁ ψ₂ : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (lam G M_star : ℝ)
    (hψ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ ψ₁ w)
    (hψ₂ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun ζ ↦ starRingEnd ℂ (ψ₂ ζ)) w) :
    Δ (fun w : ℂ ↦ -lam * G * M_star * ‖w‖ + (ψ₁ w + ψ₂ w).re) z =
      lam * (-G * M_star / ‖z‖) := by
  have ⟨hre1_cd, hre1_lap⟩ := harmonic_re_of_holomorphic_aux hψ₁
  have ⟨hre2_cd, hre2_lap⟩ := harmonic_re_of_holomorphic_aux hψ₂
  have hre2_eq : (fun w : ℂ ↦ (starRingEnd ℂ (ψ₂ w)).re) = fun w ↦ (ψ₂ w).re :=
    funext fun w ↦ Complex.conj_re (ψ₂ w)
  rw [hre2_eq] at hre2_cd hre2_lap
  have hnorm_cd : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖) z := by
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have heq : (fun w : ℂ ↦ ‖w‖) = Real.sqrt ∘ (fun w : ℂ ↦ ‖w‖ ^ 2) := funext fun w ↦ by
      simp [Real.sqrt_sq (norm_nonneg w)]
    have hq_cd : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) := by
      have hq_inner : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ⟪w, w⟫_ℝ := funext fun w ↦ by
        rw [real_inner_self_eq_norm_sq]
      rw [hq_inner]
      exact contDiff_id.inner ℝ contDiff_id
    rw [heq]
    exact (Real.contDiffAt_sqrt (n := 2) hsq_pos.ne').comp z hq_cd.contDiffAt
  let f₀ : ℂ → ℝ := fun w ↦ -lam * G * M_star * ‖w‖
  let f₁ : ℂ → ℝ := fun w ↦ (ψ₁ w).re + (ψ₂ w).re
  have hf₀_cd : ContDiffAt ℝ 2 f₀ z := contDiffAt_const.mul hnorm_cd
  have hf₁_cd : ContDiffAt ℝ 2 f₁ z := hre1_cd.add hre2_cd
  have hfn_eq : (fun w : ℂ ↦ -lam * G * M_star * ‖w‖ + (ψ₁ w + ψ₂ w).re) = f₀ + f₁ :=
    funext fun w ↦ by simp [f₀, f₁, Complex.add_re]
  have hlap_add : Δ (f₀ + f₁) z = Δ f₀ z + Δ f₁ z := by
    have hf₀_d1 : DifferentiableAt ℝ (fderiv ℝ f₀) z :=
      (hf₀_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hf₁_d1 : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
      (hf₁_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd_add : fderiv ℝ (f₀ + f₁) =ᶠ[𝓝 z] fderiv ℝ f₀ + fderiv ℝ f₁ := by
      filter_upwards [(hf₀_cd.eventually (by simp)).and (hf₁_cd.eventually (by simp))] with w hw
      exact fderiv_add (hw.1.differentiableAt (by norm_num)) (hw.2.differentiableAt (by norm_num))
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      hfd_add.fderiv_eq, fderiv_add hf₀_d1 hf₁_d1, map_add]
  have hlap_f₀ : Δ f₀ z = (-lam * G * M_star) * Δ (fun w : ℂ ↦ ‖w‖) z := by
    have hfn : f₀ = (-lam * G * M_star) • fun w : ℂ ↦ ‖w‖ := rfl
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun w : ℂ ↦ ‖w‖)) z :=
      (hnorm_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd_smul : fderiv ℝ ((-lam * G * M_star) • fun w : ℂ ↦ ‖w‖) =ᶠ[𝓝 z]
        (-lam * G * M_star) • fderiv ℝ (fun w : ℂ ↦ ‖w‖) := by
      filter_upwards [hnorm_cd.eventually (by simp)] with w hw
      exact fderiv_const_smul (hw.differentiableAt (by norm_num)) _
    rw [hfn, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      hfd_smul.fderiv_eq, fderiv_const_smul hd1, map_smul, smul_eq_mul]
  have hlap_f₁ : Δ f₁ z = Δ (fun w ↦ (ψ₁ w).re) z + Δ (fun w ↦ (ψ₂ w).re) z := by
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ (ψ₁ w).re)) z :=
      (hre1_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ (ψ₂ w).re)) z :=
      (hre2_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd_add : fderiv ℝ f₁ =ᶠ[𝓝 z]
        fderiv ℝ (fun w ↦ (ψ₁ w).re) + fderiv ℝ (fun w ↦ (ψ₂ w).re) := by
      filter_upwards [(hre1_cd.eventually (by simp)).and (hre2_cd.eventually (by simp))] with w hw
      exact fderiv_add (hw.1.differentiableAt (by norm_num)) (hw.2.differentiableAt (by norm_num))
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      hfd_add.fderiv_eq, fderiv_add hd1 hd2, map_add]
  rw [hfn_eq, hlap_add, hlap_f₀, laplacian_norm_complex_eq_inv hz, hlap_f₁,
    hre1_lap, hre2_lap, add_zero, add_zero]
  ring

/-! ### 5. Keplerian and quasi-Keplerian disk/ring solutions (eqs. (20)–(22)) -/

/-- Axisymmetric Keplerian stream function $\psi(q) = -\lambda G M_* \|q\|$ (eq. (20) with
$\psi_1 = \psi_2 = 0$). -/
def keplerianStreamFun (lam G M_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -lam * G * M_star * ‖q‖

/-- Definitional formula for `keplerianStreamFun`. -/
theorem keplerianStreamFun_def (lam G M_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    keplerianStreamFun lam G M_star q = -lam * G * M_star * ‖q‖ := by
  unfold keplerianStreamFun; rfl

/-- Evaluation formula for `keplerianStreamFun`. -/
@[simp, grind =]
theorem keplerianStreamFun_apply (lam G M_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    keplerianStreamFun lam G M_star q = -lam * G * M_star * ‖q‖ := by
  unfold keplerianStreamFun; rfl

/-- Central-star Newtonian gravitational potential $\phi(q) = -G M_* / \|q\|$. -/
def keplerianGravPotential (G M_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -G * M_star / ‖q‖

/-- Definitional formula for `keplerianGravPotential`. -/
theorem keplerianGravPotential_def (G M_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    keplerianGravPotential G M_star q = -G * M_star / ‖q‖ := by
  unfold keplerianGravPotential; rfl

/-- Evaluation formula for `keplerianGravPotential`. -/
@[simp, grind =]
theorem keplerianGravPotential_apply (G M_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    keplerianGravPotential G M_star q = -G * M_star / ‖q‖ := by
  unfold keplerianGravPotential; rfl

/-- The axisymmetric Keplerian stream function solves $\Delta \psi = \lambda \phi$ on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem laplacian_keplerianStreamFun (lam G M_star : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ≠ 0) :
    Δ (keplerianStreamFun lam G M_star) q = lam * keplerianGravPotential G M_star q := by
  have hz : euclideanFinTwoEquivComplex q ≠ 0 := by
    intro h0
    exact hq (euclideanFinTwoEquivComplex.injective (by simpa using h0))
  have hnorm_comp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
      (fun w : ℂ ↦ ‖w‖) ∘ euclideanFinTwoEquivComplex := funext fun y ↦ by
    simp [euclideanFinTwoEquivComplex.norm_map]
  have hlap_norm : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) q = ‖q‖⁻¹ := by
    rw [hnorm_comp, TauCeti.laplacian_comp_linearIsometryEquiv_right]
    simp [laplacian_norm_complex_eq_inv hz, euclideanFinTwoEquivComplex.norm_map]
  have hnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hsq_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) q := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
        Real.sqrt ∘ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := funext fun y ↦ by
      simp [Real.sqrt_sq (norm_nonneg y)]
    have hq_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := by
      have hq_inner : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ := funext fun y ↦ by
        rw [real_inner_self_eq_norm_sq]
      rw [hq_inner]
      exact contDiff_id.inner ℝ contDiff_id
    rw [heq]
    exact (Real.contDiffAt_sqrt (n := 2) hsq_pos.ne').comp q hq_cd.contDiffAt
  have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)) q :=
    (hnorm_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_smul : fderiv ℝ ((-lam * G * M_star) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =ᶠ[𝓝 q]
      (-lam * G * M_star) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) := by
    filter_upwards [hnorm_cd.eventually (by simp)] with y hy
    exact fderiv_const_smul (hy.differentiableAt (by norm_num)) _
  have hfn : keplerianStreamFun lam G M_star =
      (-lam * G * M_star) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ := funext fun y ↦ by
    simp [keplerianStreamFun_apply]
  rw [hfn, TauCeti.laplacian_eq_traceL, hfd_smul.fderiv_eq, fderiv_const_smul hd1,
    map_smul, smul_eq_mul, ← TauCeti.laplacian_eq_traceL, hlap_norm,
    keplerianGravPotential_apply]
  ring

/-- **Quasi-Keplerian rotation velocity and thermal pressure (eqs. (20)–(22)).**
For $q = (x_0, x_1) \ne 0$, $R = \|q\| > 0$, $\lambda \ne 0$, $G > 0$, $M_* > 0$,
and $\rho_0 \ge 0$:
1. $\Delta \psi(q) = \lambda \phi(q)$,
2. $\mathbf{w}(x) = -\lambda G M_* (q_1 / R, -q_0 / R, 0)$,
3. $\rho(q) = -\lambda \psi(q) + \rho_0 = \lambda^2 G M_* R + \rho_0 > 0$,
4. $\|\mathbf{v}\|^2 = \frac{G M_*}{R + \rho_0 / (\lambda^2 G M_*)} =
   \frac{G M_* / R}{1 + \rho_0 / (\lambda^2 G M_* R)}$,
5. $p = \frac{G M_*}{R} \rho_0 + \frac{1}{2} \lambda^2 G^2 M_*^2 + \Pi_{00}$. -/
theorem keplerian_quasi_keplerian_flow {lam G M_star ρ₀ Pi₀₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {x : Vec3}
    (hq : q ≠ 0) (hx : WithLp.toLp 2 ![x 0, x 1] = q)
    (hlam : lam ≠ 0) (hG : 0 < G) (hM : 0 < M_star) (hρ₀ : 0 ≤ ρ₀) :
    let R : ℝ := ‖q‖
    let w_vec : Vec3 := planarStreamVector (keplerianStreamFun lam G M_star) x
    let ρ_val : ℝ := (-lam) * keplerianStreamFun lam G M_star q + ρ₀
    let v : Vec3 := (Real.sqrt ρ_val)⁻¹ • w_vec
    let p : ℝ := (-ρ_val * keplerianGravPotential G M_star q + Pi₀₀) -
      (1 / 2 : ℝ) * ‖w_vec‖ ^ 2
    Δ (keplerianStreamFun lam G M_star) q = lam * keplerianGravPotential G M_star q ∧
      w_vec = (-lam * G * M_star) • WithLp.toLp 2 ![q 1 / R, -q 0 / R, 0] ∧
      (0 < ρ_val ∧ ρ_val = lam ^ 2 * G * M_star * R + ρ₀) ∧
      (‖v‖ ^ 2 = (G * M_star) / (R + ρ₀ / (lam ^ 2 * G * M_star)) ∧
        ‖v‖ ^ 2 = (G * M_star / R) / (1 + ρ₀ / (lam ^ 2 * G * M_star * R))) ∧
      p = (G * M_star / R) * ρ₀ + (1 / 2 : ℝ) * lam ^ 2 * G ^ 2 * M_star ^ 2 + Pi₀₀ := by
  intro R w_vec ρ_val v p
  have hR : 0 < R := norm_pos_iff.mpr hq
  have hlap := laplacian_keplerianStreamFun lam G M_star hq
  have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
      Real.sqrt ∘ fun y ↦ ‖y‖ ^ 2 := funext fun y ↦ by
    simp [Real.sqrt_sq (norm_nonneg y)]
  have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) q := by
    rw [hnorm_eq]
    exact (differentiableAt_id.norm_sq ℝ).sqrt (sq_pos_of_pos hR).ne'
  have hnorm_grad : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) q = R⁻¹ • q := by
    rw [gradient, hnorm_eq]
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ q)) q :=
      ((hasFDerivAt_id q).norm_sq).congr_fderiv (by ext v; simp [two_smul])
    have hsqrt_d : HasDerivAt Real.sqrt (2 * R)⁻¹ (‖q‖ ^ 2) := by
      simpa only [one_div, Real.sqrt_sq hR.le] using
        Real.hasDerivAt_sqrt (sq_pos_of_pos hR).ne'
    rw [(hsqrt_d.comp_hasFDerivAt q hsq).fderiv]
    have hdual : (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (innerSL ℝ q) = q :=
      (toDual ℝ _).symm_apply_eq.mpr rfl
    rw [map_smul, map_smul, hdual, ← smul_assoc, smul_eq_mul]
    congr 1
    field_simp [hR.ne']
  have hstream_diff : DifferentiableAt ℝ (keplerianStreamFun lam G M_star) q := by
    have hfn : keplerianStreamFun lam G M_star =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (-lam * G * M_star) * ‖y‖ := funext fun y ↦ by
      simp [keplerianStreamFun_apply]
    rw [hfn]
    exact (differentiableAt_const (-lam * G * M_star)).mul hnorm_diff
  have hstream_grad : ∇ (keplerianStreamFun lam G M_star) q =
      (-lam * G * M_star) • (R⁻¹ • q) := by
    have hfn : keplerianStreamFun lam G M_star =
        (-lam * G * M_star) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ := funext fun y ↦ by
      simp [keplerianStreamFun_apply]
    rw [hfn, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, hnorm_grad]
  have hw_eq : w_vec = (-lam * G * M_star) • WithLp.toLp 2 ![q 1 / R, -q 0 / R, 0] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, w_vec, planarStreamVector_apply_zero (hx ▸ hstream_diff), hx,
        hstream_grad, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, div_eq_mul_inv]
      ring
    · simp only [Fin.mk_one, w_vec, planarStreamVector_apply_one (hx ▸ hstream_diff), hx,
        hstream_grad, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, div_eq_mul_inv]
      ring
    · simp [w_vec]
  have hρ_formula : ρ_val = lam ^ 2 * G * M_star * R + ρ₀ := by
    simp only [ρ_val, keplerianStreamFun_apply, R]
    ring
  have hρ_pos : 0 < ρ_val := by
    rw [hρ_formula]
    have h1 : 0 < lam ^ 2 * G * M_star * R := by positivity
    linarith
  have hunit_norm : ‖(WithLp.toLp 2 ![q 1 / R, -q 0 / R, 0] : Vec3)‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have hq_sq : q 0 ^ 2 + q 1 ^ 2 = R ^ 2 := by
      have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) q
      rw [Fin.sum_univ_two] at h2
      simp only [R, h2, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    field_simp [hR.ne']
    linarith
  have hw_norm_sq : ‖w_vec‖ ^ 2 = lam ^ 2 * G ^ 2 * M_star ^ 2 := by
    rw [hw_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hunit_norm, mul_one]
    ring
  have hv_norm_sq : ‖v‖ ^ 2 = (lam ^ 2 * G ^ 2 * M_star ^ 2) / ρ_val := by
    simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt hρ_pos.le, hw_norm_sq, div_eq_mul_inv, mul_comm]
  have hlamGM_ne : lam ^ 2 * G * M_star ≠ 0 := by positivity
  have hdenom1_ne : R + ρ₀ / (lam ^ 2 * G * M_star) ≠ 0 := by positivity
  have hdenom2_ne : 1 + ρ₀ / (lam ^ 2 * G * M_star * R) ≠ 0 := by positivity
  have hv1 : ‖v‖ ^ 2 = (G * M_star) / (R + ρ₀ / (lam ^ 2 * G * M_star)) := by
    rw [hv_norm_sq, hρ_formula]
    field_simp [hlamGM_ne, hdenom1_ne, hρ_pos.ne']
  have hv2 : ‖v‖ ^ 2 = (G * M_star / R) / (1 + ρ₀ / (lam ^ 2 * G * M_star * R)) := by
    rw [hv1]
    field_simp [hR.ne', hlamGM_ne, hdenom1_ne, hdenom2_ne]
  have hp_eq : p = (G * M_star / R) * ρ₀ + (1 / 2 : ℝ) * lam ^ 2 * G ^ 2 * M_star ^ 2 + Pi₀₀ := by
    simp only [p, keplerianGravPotential_apply, hρ_formula, hw_norm_sq, R]
    field_simp [hR.ne']
    ring
  exact ⟨hlap, hw_eq, ⟨hρ_pos, hρ_formula⟩, ⟨hv1, hv2⟩, hp_eq⟩

/-- **Exact Keplerian limit when $\rho_0 = 0$.**
When $\rho_0 = 0$, the rotational speed satisfies the exact Keplerian law
$\|\mathbf{v}\|^2 = G M_* / \|q\|$ and the thermal pressure
$p = \frac{1}{2} \lambda^2 G^2 M_*^2 + \Pi_{00}$ is spatially constant with vanishing gradient. -/
theorem keplerian_limit_rho0_zero {lam G M_star Pi₀₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {x : Vec3}
    (hq : q ≠ 0) (hx : WithLp.toLp 2 ![x 0, x 1] = q)
    (hlam : lam ≠ 0) (hG : 0 < G) (hM : 0 < M_star) :
    let w_vec : Vec3 := planarStreamVector (keplerianStreamFun lam G M_star) x
    let ρ_val : ℝ := (-lam) * keplerianStreamFun lam G M_star q + 0
    let v : Vec3 := (Real.sqrt ρ_val)⁻¹ • w_vec
    let p_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      (-((-lam) * keplerianStreamFun lam G M_star y + 0) *
        keplerianGravPotential G M_star y + Pi₀₀) -
        (1 / 2 : ℝ) * ‖planarStreamVector (keplerianStreamFun lam G M_star)
          (WithLp.toLp 2 ![y 0, y 1, 0])‖ ^ 2
    ‖v‖ ^ 2 = G * M_star / ‖q‖ ∧
      p_fn q = (1 / 2 : ℝ) * lam ^ 2 * G ^ 2 * M_star ^ 2 + Pi₀₀ ∧
      ∇ p_fn q = 0 := by
  intro w_vec ρ_val v p_fn
  obtain ⟨_, _, _, ⟨hv1, _⟩, _⟩ :=
    keplerian_quasi_keplerian_flow (ρ₀ := 0) (Pi₀₀ := Pi₀₀) hq hx hlam hG hM le_rfl
  have hv_kep : ‖v‖ ^ 2 = G * M_star / ‖q‖ := by
    simpa [w_vec, v, ρ_val, zero_div, add_zero] using hv1
  have hp_all : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
      p_fn y = (1 / 2 : ℝ) * lam ^ 2 * G ^ 2 * M_star ^ 2 + Pi₀₀ := fun y hy ↦ by
    have hyq : WithLp.toLp 2 ![(WithLp.toLp 2 ![y 0, y 1, (0 : ℝ)] : Vec3) 0,
        (WithLp.toLp 2 ![y 0, y 1, (0 : ℝ)] : Vec3) 1] = y := by
      ext i; fin_cases i <;> rfl
    obtain ⟨_, _, _, _, hp_y⟩ :=
      keplerian_quasi_keplerian_flow (ρ₀ := 0) (Pi₀₀ := Pi₀₀) hy hyq hlam hG hM le_rfl
    simpa [p_fn] using hp_y
  have hp_ev : p_fn =ᶠ[𝓝 q]
      fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * lam ^ 2 * G ^ 2 * M_star ^ 2 + Pi₀₀ := by
    filter_upwards [isOpen_ne.mem_nhds hq] with y hy
    exact hp_all y hy
  have hgrad_zero : ∇ p_fn q = 0 := by
    simp only [gradient, hp_ev.fderiv_eq]
    simp
  exact ⟨hv_kep, hp_all q hq, hgrad_zero⟩

/-- **Non-vacuity witness for the 2D Grad–Shafranov system (Section 2.2.1, eqs. (9)–(16)).**
There exist smooth planar fields $\psi, \phi, \Pi : \mathbb{R}^2 \to \mathbb{R}$,
$\widehat{\Pi} : \mathbb{R}^2 \to \mathbb{R}$, a density profile $\rho : \mathbb{R} \to \mathbb{R}$,
and a point $x_0 \in \mathbb{R}^3$ ($q_0 = (x_{0,0}, x_{0,1})$) such that
$\nabla \psi(q_0)$ and $\nabla \phi(q_0)$ are linearly independent, $\rho(\psi(q_0)) > 0$,
$\nabla \cdot \mathbf{w}(x_0) = 0$, $\langle \mathbf{w}(x_0), \nabla \rho(\psi)(x_0) \rangle = 0$,
$\nabla \Pi(x_0) = \Delta \psi(q_0)\,\nabla \psi(x_0) - \rho(\psi(q_0))\,\nabla \phi(x_0)$, and
$\partial_\psi \widehat{\Pi} = \Delta \psi(q_0)$,
$\partial_\phi \widehat{\Pi} = -\rho(\psi(q_0))$. -/
theorem exists_nontrivial_gradShafranov_witness :
    ∃ (ψ φ PiPot : EuclideanSpace ℝ (Fin 2) → ℝ) (PiHat : ℝ × ℝ → ℝ)
      (ρ_fn : ℝ → ℝ) (x₀ : Vec3),
      let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀ 0, x₀ 1]
      0 < ρ_fn (ψ q₀) ∧
      LinearIndependent ℝ ![∇ ψ q₀, ∇ φ q₀] ∧
      pointwiseDiv (planarStreamVector ψ) x₀ = 0 ∧
      ⟪planarStreamVector ψ x₀, ∇ (planarLift (ρ_fn ∘ ψ)) x₀⟫_ℝ = 0 ∧
      ∇ (planarLift PiPot) x₀ =
        Δ ψ q₀ • ∇ (planarLift ψ) x₀ - ρ_fn (ψ q₀) • ∇ (planarLift φ) x₀ ∧
      deriv (fun s ↦ PiHat (s, φ q₀)) (ψ q₀) = Δ ψ q₀ ∧
      deriv (fun r ↦ PiHat (ψ q₀, r)) (φ q₀) = -ρ_fn (ψ q₀) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ q 0
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ q 1
  let PiHat : ℝ × ℝ → ℝ := fun p ↦ -p.1 * p.2
  let PiPot : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ PiHat (ψ q, φ q)
  let ρ_fn : ℝ → ℝ := id
  let x₀ : Vec3 := single 0 1
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀ 0, x₀ 1]
  have hψ_clm : ψ = (proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
  have hφ_clm : φ = (proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
  have hψ_cd : ContDiffAt ℝ 2 ψ q₀ := by
    rw [hψ_clm]; exact (proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt
  have hψ_diff : DifferentiableAt ℝ ψ q₀ := hψ_cd.differentiableAt (by norm_num)
  have hφ_diff : DifferentiableAt ℝ φ q₀ := by
    rw [hφ_clm]; exact (proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  have hgrad_ψ : ∇ ψ q₀ = single (0 : Fin 2) (1 : ℝ) := by
    ext i; rw [grad2_apply_eq_fderiv_single_aux, hψ_clm,
      (proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv]
    fin_cases i <;> simp
  have hgrad_φ : ∇ φ q₀ = single (1 : Fin 2) (1 : ℝ) := by
    ext i; rw [grad2_apply_eq_fderiv_single_aux, hφ_clm,
      (proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv]
    fin_cases i <;> simp
  have hlap_ψ : Δ ψ q₀ = 0 := by
    have hf1 : fderiv ℝ ψ = fun _ ↦ (proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      funext fun _ ↦ by
        rw [hψ_clm, (proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv]
    rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_fun_const, Pi.zero_apply, map_zero]
  have hli : LinearIndependent ℝ ![∇ ψ q₀, ∇ φ q₀] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two, hgrad_ψ, hgrad_φ] at hg
    intro i; fin_cases i
    · have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
      simpa using h0
    · have h1 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
      simpa using h1
  have hPiHat_diff : DifferentiableAt ℝ PiHat (ψ q₀, φ q₀) :=
    (differentiableAt_fst.neg.mul differentiableAt_snd)
  have hgrad_Pi : ∇ (planarLift PiPot) x₀ =
      Δ ψ q₀ • ∇ (planarLift ψ) x₀ - ρ_fn (ψ q₀) • ∇ (planarLift φ) x₀ := by
    have hPi_eq : planarLift PiPot = fun y : Vec3 ↦ -(y 0) * (y 1) := funext fun y ↦ by
      simp [PiPot, PiHat, ψ, φ, planarLift_apply]
    have hdPi : HasFDerivAt (planarLift PiPot)
        ((-(x₀ 1)) • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) +
          (-(x₀ 0)) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) x₀ := by
      rw [hPi_eq]
      exact (((proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.neg.mul
        (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt)).congr_fderiv
          (by ext v; simp; ring)
    ext i
    rw [hlap_ψ, zero_smul, zero_sub, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      grad3_apply_eq_fderiv_single_aux, hdPi.fderiv]
    fin_cases i
    · have hq0 : q₀ = !₂[x₀ 0, x₀ 1] := rfl
      simp only [Fin.zero_eta, Fin.isValue]
      rw [grad_planarLift_apply_zero hφ_diff, ← hq0, hgrad_φ]
      simp [x₀, ψ, q₀, ρ_fn]
    · have hq0 : q₀ = !₂[x₀ 0, x₀ 1] := rfl
      simp only [Fin.mk_one, Fin.isValue]
      rw [grad_planarLift_apply_one hφ_diff, ← hq0, hgrad_φ]
      simp [x₀, ψ, q₀, ρ_fn]
    · simp [grad_planarLift_apply_two]
  have hpdes := gradShafranov_pdes_of_nonparallel hψ_diff hφ_diff hPiHat_diff rfl hgrad_Pi hli
  refine ⟨ψ, φ, PiPot, PiHat, ρ_fn, x₀, by simp [ρ_fn, ψ, x₀], hli,
    pointwiseDiv_planarStreamVector hψ_cd,
    inner_planarStreamVector_grad_comp hψ_diff differentiableAt_id, hgrad_Pi, hpdes.1, hpdes.2⟩

end Papers.arxiv_2401_08416
