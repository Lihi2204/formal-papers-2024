module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_09941.RotatingFrame

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Gyration and Constant-Field Benchmarks (`arXiv:2406.09941`)

Formalizes the Section 4.1 pure $\mathbf{v} \times \mathbf{B}_0$ gyration analytical solution,
rotating-frame stationarity, and $\pi$/$2\pi$ symmetry properties, together with the Section 4.2
constant-background-field disproof (`erratum_paperConstFieldAnsatz_not_vlasov`) and repaired exact
$\mathbf{E} \times \mathbf{B}$-drift solutions (`repairedConstBgPhysSol`, `repairedConstBgRotSol`).

## Main declarations

- `shiftedGaussianVel`, `vxBPhysicalSol`, `toRotatingVelDist_vxBPhysicalSol`,
  `isRotationalVlasovOn_vxBPhysicalSol`, `vxBPhysicalSol_one_two_mul_pi`,
  `vxBPhysicalSol_one_shiftedGaussianVel_halfPeriod`.
- `planeWaveSpatial`, `constBgInitialDist`, `paperConstFieldAnsatz`,
  `not_isMagnetizedVlasovOn_paperConstFieldAnsatz`, `erratum_paperConstFieldAnsatz_not_vlasov`.
- `exbDriftVel`, `repairedConstBgPhysSol`, `isMagnetizedVlasovOn_repairedConstBgPhysSol`,
  `isMagnetizedVlasovOn_repairedConstBgPhysSol_constBgInitialDist`, `repairedConstBgRotSol`,
  `isRotatingFrameVlasovOn_repairedConstBgRotSol`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 4.1
  (`\label{subsec:NumericalExampleVlasovEquationVxB}`,
  `\label{num:equ:NumericalAnalysisInitialConditionVelocity}`,
  `\label{num:equ:VlasovEquationRotationPartAnalyticalSolutionStrang}`,
  `\label{num:equ:VlasovEquationRotationPartAnalyticalSolutionRotatingGrid}`, lines 995–1063) and
  Section 4.2 (`\label{subsec:NumericalExampleVlasovEquationConstBgFields}`,
  `\label{num:equ:NumericalAnalysisInitialConditionSpatial}`, lines 1065–1126).

## Formalization notes

- Section 4.2, lines 1094–1097 write `v + E₀` and `-E₀ t` in place of the guiding-center
  $\mathbf{E} \times \mathbf{B}$ drift velocity `v_E = (E₀ × B₀) / ω_c^2`
  (`erratum_paperConstFieldAnsatz_not_vlasov`); repaired in `repairedConstBgPhysSol` and
  `repairedConstBgRotSol`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09941

private noncomputable def benchCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i

private lemma euclidVec3_eq_sum_basis (x y z : ℝ) :
    euclidVec3 x y z = x • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
      y • PiLp.single 2 (1 : Fin 3) (1 : ℝ) + z • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma contDiff_euclidVec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g h : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hh : ContDiff ℝ n h) : ContDiff ℝ n (fun u ↦ euclidVec3 (f u) (g u) (h u)) := by
  simp_rw [euclidVec3_eq_sum_basis]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

private lemma hasDerivAt_comp3_bench {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ × E₂ × ℝ → ℝ} {X : ℝ → E₁} {V : ℝ → E₂} {T : ℝ → ℝ} {dx : E₁} {dv : E₂} {dt s : ℝ}
    (hH : DifferentiableAt ℝ H (X s, V s, T s))
    (hX : HasDerivAt X dx s) (hV : HasDerivAt V dv s) (hT : HasDerivAt T dt s) :
    HasDerivAt (fun r ↦ H (X r, V r, T r))
      (fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) dx +
        fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) dv +
        dt * deriv (fun r ↦ H (X s, V s, r)) (T s)) s := by
  have hcomp := hH.hasFDerivAt.comp_hasDerivAt s (hX.prodMk (hV.prodMk hT))
  have hx_hd := hH.hasFDerivAt.comp (X s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X s) (V s, T s))
  have hvt := hH.hasFDerivAt.comp (V s, T s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (X s) (V s, T s))
  have hv_hd := hvt.comp (V s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (V s) (T s))
  have ht_hd := hvt.comp_hasDerivAt (T s)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (V s) (T s)).hasDerivAt
  have hx : fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) =
      fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inl ℝ E₁ (E₂ × ℝ) := hx_hd.fderiv
  have hv : fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)).comp
        (ContinuousLinearMap.inl ℝ E₂ ℝ) := hv_hd.fderiv
  have ht : deriv (fun r ↦ H (X s, V s, r)) (T s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)) (0, 1) := ht_hd.deriv
  refine hcomp.congr_deriv ?_
  have hsplit : (dx, dv, dt) =
      (dx, (0 : E₂), (0 : ℝ)) + ((0 : E₁), dv, (0 : ℝ)) + dt • ((0 : E₁), (0 : E₂), (1 : ℝ)) := by
    ext <;> simp
  rw [hx, hv, ht, hsplit, map_add, map_add, map_smul, smul_eq_mul]; rfl

/-! ### 1. Section 4.1: Pure $\mathbf{v} \times \mathbf{B}_0$ Gyration Benchmark -/

section PureGyration

/-- Shifted Gaussian initial velocity distribution
`f₀(v) = (1 / √(2π)) exp(-‖v - (1, 0, 0)‖² / 2)`. -/
noncomputable def shiftedGaussianVel (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-‖v - euclidVec3 1 0 0‖ ^ 2 / 2)

theorem shiftedGaussianVel_def : shiftedGaussianVel = fun v ↦
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-‖v - euclidVec3 1 0 0‖ ^ 2 / 2) := rfl

@[simp, grind =] theorem shiftedGaussianVel_apply (v : EuclideanSpace ℝ (Fin 3)) :
    shiftedGaussianVel v =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-‖v - euclidVec3 1 0 0‖ ^ 2 / 2) := rfl

/-- Strict positivity of `shiftedGaussianVel` across `EuclideanSpace ℝ (Fin 3)`. -/
theorem shiftedGaussianVel_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < shiftedGaussianVel v :=
  mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))) (Real.exp_pos _)

/-- `C^n` smoothness of `shiftedGaussianVel` for every smoothness order `n`. -/
theorem contDiff_shiftedGaussianVel {n : WithTop ℕ∞} : ContDiff ℝ n shiftedGaussianVel := by
  rw [shiftedGaussianVel_def]
  exact contDiff_const.mul (Real.contDiff_exp.comp
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const 2))

/-- Global Fréchet differentiability of `shiftedGaussianVel`. -/
theorem differentiable_shiftedGaussianVel : Differentiable ℝ shiftedGaussianVel :=
  (contDiff_shiftedGaussianVel (n := 1)).differentiable one_ne_zero

/-- Explicit Fréchet derivative of `shiftedGaussianVel` at `v`. -/
theorem hasFDerivAt_shiftedGaussianVel (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt shiftedGaussianVel
      (-shiftedGaussianVel v • innerSL ℝ (v - euclidVec3 1 0 0)) v := by
  have hnsq_eq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ -‖w - euclidVec3 1 0 0‖ ^ 2 / 2) =
      fun w ↦ (-1 / 2 : ℝ) * ((w 0 - 1) ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    ext w; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp; ring
  have hc (i : Fin 3) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) (benchCoord i) v :=
    (benchCoord i).hasFDerivAt
  have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -‖w - euclidVec3 1 0 0‖ ^ 2 / 2)
      (-innerSL ℝ (v - euclidVec3 1 0 0)) v := by
    rw [hnsq_eq]
    refine ((((((hc 0).sub_const 1).pow 2).add ((hc 1).pow 2)).add
      ((hc 2).pow 2)).const_mul (-1 / 2 : ℝ)).congr_fderiv ?_
    ext d; rw [neg_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp [benchCoord]; ring
  have hexp := (Real.hasDerivAt_exp (-‖v - euclidVec3 1 0 0‖ ^ 2 / 2)).comp_hasFDerivAt v hquad
  refine (hexp.const_mul (1 / Real.sqrt (2 * Real.pi))).congr_fderiv ?_
  ext d
  simp only [shiftedGaussianVel_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply,
    innerSL_apply_apply, smul_eq_mul, inner_sub_left, neg_mul]
  ring

/-- Explicit velocity gradient `∇_v f₀(v) = -f₀(v) • (v - (1, 0, 0))` of `shiftedGaussianVel`. -/
theorem gradient_shiftedGaussianVel (v : EuclideanSpace ℝ (Fin 3)) :
    gradient shiftedGaussianVel v = -shiftedGaussianVel v • (v - euclidVec3 1 0 0) := by
  apply ext_inner_right ℝ; intro u
  rw [inner_gradient_left, (hasFDerivAt_shiftedGaussianVel v).fderiv, real_inner_smul_left,
    smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- Reflection symmetry of `shiftedGaussianVel` in the $v_y$-coordinate. -/
theorem shiftedGaussianVel_neg_vy (vx vy vz : ℝ) :
    shiftedGaussianVel (euclidVec3 vx (-vy) vz) = shiftedGaussianVel (euclidVec3 vx vy vz) := by
  have h1 : euclidVec3 vx (-vy) vz - euclidVec3 1 0 0 = euclidVec3 (vx - 1) (-vy) vz := by
    rw [← euclidVec3_sub]; simp
  have h2 : euclidVec3 vx vy vz - euclidVec3 1 0 0 = euclidVec3 (vx - 1) vy vz := by
    rw [← euclidVec3_sub]; simp
  simp only [shiftedGaussianVel_apply, h1, h2, norm_sq_euclidVec3, neg_sq]

/-- Analytical physical-frame solution `f(v, t) = f₀(D_ω(t) v)` of the pure $\mathbf{v} \times
\mathbf{B}_0$ rotational Vlasov equation. -/
noncomputable def vxBPhysicalSol (ω : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f₀ (cyclotronRotEquiv ω t v)

theorem vxBPhysicalSol_def (ω : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    vxBPhysicalSol ω f₀ v t = f₀ (cyclotronRotEquiv ω t v) := rfl

@[simp, grind =] theorem vxBPhysicalSol_zero (ω : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : vxBPhysicalSol ω f₀ v 0 = f₀ v := by simp [vxBPhysicalSol_def]

@[simp, grind =] theorem vxBPhysicalSol_zero_freq (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : vxBPhysicalSol 0 f₀ v t = f₀ v := by
  simp [vxBPhysicalSol_def]

/-- `vxBPhysicalSol` is the inverse rotating-frame pullback of the stationary distribution `f₀`. -/
theorem vxBPhysicalSol_eq_fromRotatingVelDist (ω : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    vxBPhysicalSol ω f₀ = fromRotatingVelDist ω (fun vTilde _ ↦ f₀ vTilde) := by
  ext v t; rw [vxBPhysicalSol_def, fromRotatingVelDist_def]

/-- Transforming `vxBPhysicalSol ω f₀` to the rotating velocity frame yields the stationary initial
condition `f₀(vTilde)` identically at all times `t`. -/
@[simp, grind =] theorem toRotatingVelDist_vxBPhysicalSol (ω : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    toRotatingVelDist ω (vxBPhysicalSol ω f₀) vTilde t = f₀ vTilde := by
  rw [vxBPhysicalSol_eq_fromRotatingVelDist, toRotatingVelDist_fromRotatingVelDist]

/-- Exact stationarity in the rotating velocity frame: the time derivative of
`toRotatingVelDist ω (vxBPhysicalSol ω f₀) vTilde` vanishes identically for all `t`. -/
theorem deriv_toRotatingVelDist_vxBPhysicalSol (ω : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (toRotatingVelDist ω (vxBPhysicalSol ω f₀) vTilde) t = 0 := by
  have heq : toRotatingVelDist ω (vxBPhysicalSol ω f₀) vTilde = fun _ ↦ f₀ vTilde :=
    funext (toRotatingVelDist_vxBPhysicalSol ω f₀ vTilde)
  rw [heq, deriv_const]

/-- For every differentiable initial velocity profile `f₀`, `vxBPhysicalSol ω f₀` solves the
rotational Vlasov equation `IsRotationalVlasovOn (zAxisVec ω) Set.univ` globally in time. -/
theorem isRotationalVlasovOn_vxBPhysicalSol (ω : ℝ) {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₀ : Differentiable ℝ f₀) :
    IsRotationalVlasovOn (zAxisVec ω) univ (vxBPhysicalSol ω f₀) := by
  rw [isRotationalVlasovOn_zAxis_iff]
  intro vTilde t _
  have hfun : Function.uncurry (toRotatingVelDist ω (vxBPhysicalSol ω f₀)) = f₀ ∘ Prod.fst :=
    funext fun vt ↦ toRotatingVelDist_vxBPhysicalSol ω f₀ vt.1 vt.2
  exact ⟨hfun ▸ (hf₀ vTilde).comp (vTilde, t) differentiableAt_fst,
    deriv_toRotatingVelDist_vxBPhysicalSol ω f₀ vTilde t⟩

/-- Global rotational Vlasov solution property for `shiftedGaussianVel`. -/
theorem isRotationalVlasovOn_vxBPhysicalSol_shiftedGaussianVel (ω : ℝ) :
    IsRotationalVlasovOn (zAxisVec ω) univ (vxBPhysicalSol ω shiftedGaussianVel) :=
  isRotationalVlasovOn_vxBPhysicalSol ω differentiable_shiftedGaussianVel

private lemma cyclotronRotEquiv_eq_self_of_angle (ω t : ℝ) (n : ℤ)
    (hθ : ω * t = 2 * (n : ℝ) * Real.pi) (v : EuclideanSpace ℝ (Fin 3)) :
    cyclotronRotEquiv ω t v = v := by
  have hcos : Real.cos (ω * t) = 1 := by
    rw [hθ, show 2 * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi]
  have hsin : Real.sin (ω * t) = 0 := by
    rw [hθ, show 2 * (n : ℝ) * Real.pi = 0 + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  rw [cyclotronRotEquiv_apply, hcos, hsin]; simp

private lemma cyclotronRotEquiv_eq_neg_xy_of_angle (ω t : ℝ) (n : ℤ)
    (hθ : ω * t = (2 * (n : ℝ) - 1) * Real.pi) (vx vy vz : ℝ) :
    cyclotronRotEquiv ω t (euclidVec3 vx vy vz) = euclidVec3 (-vx) (-vy) vz := by
  have hcos : Real.cos (ω * t) = -1 := by
    rw [hθ, show (2 * (n : ℝ) - 1) * Real.pi = -Real.pi + (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi]
  have hsin : Real.sin (ω * t) = 0 := by
    rw [hθ, show (2 * (n : ℝ) - 1) * Real.pi = -Real.pi + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [cyclotronRotEquiv_apply, hcos, hsin]; ext i; fin_cases i <;> simp

/-- Exact full-period return `f(v, 2 n π / ω) = f₀(v)` at integer cyclotron periods (`ω ≠ 0`). -/
theorem vxBPhysicalSol_period_div {ω : ℝ} (hω : ω ≠ 0) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (n : ℤ) :
    vxBPhysicalSol ω f₀ v (2 * (n : ℝ) * Real.pi / ω) = f₀ v := by
  rw [vxBPhysicalSol_def, cyclotronRotEquiv_eq_self_of_angle ω _ n (mul_div_cancel₀ _ hω) v]

/-- Exact full-period return `f(v, 2 n π) = f₀(v)` for normalized unit magnetic field `ω = 1`. -/
theorem vxBPhysicalSol_one_two_mul_pi (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (n : ℤ) :
    vxBPhysicalSol 1 f₀ v (2 * (n : ℝ) * Real.pi) = f₀ v := by
  simpa using vxBPhysicalSol_period_div one_ne_zero f₀ v n

/-- At odd half-periods `t = (2 n - 1) π / ω` (`ω ≠ 0`), `vxBPhysicalSol ω shiftedGaussianVel`
is mirrored across the $v_y$-axis: `(vx, vy, vz) ↦ f₀(-vx, vy, vz)`. -/
theorem vxBPhysicalSol_shiftedGaussianVel_halfPeriod_div {ω : ℝ} (hω : ω ≠ 0)
    (vx vy vz : ℝ) (n : ℤ) :
    vxBPhysicalSol ω shiftedGaussianVel (euclidVec3 vx vy vz) ((2 * (n : ℝ) - 1) * Real.pi / ω) =
      shiftedGaussianVel (euclidVec3 (-vx) vy vz) := by
  rw [vxBPhysicalSol_def,
    cyclotronRotEquiv_eq_neg_xy_of_angle ω _ n (mul_div_cancel₀ _ hω) vx vy vz,
    shiftedGaussianVel_neg_vy]

/-- At `t = (2 n - 1) π` for normalized unit magnetic field `ω = 1`, the physical gyration
benchmark solution `vxBPhysicalSol 1 shiftedGaussianVel` is mirrored across the $v_y$-axis. -/
theorem vxBPhysicalSol_one_shiftedGaussianVel_halfPeriod (vx vy vz : ℝ) (n : ℤ) :
    vxBPhysicalSol 1 shiftedGaussianVel (euclidVec3 vx vy vz) ((2 * (n : ℝ) - 1) * Real.pi) =
      shiftedGaussianVel (euclidVec3 (-vx) vy vz) := by
  simpa using vxBPhysicalSol_shiftedGaussianVel_halfPeriod_div one_ne_zero vx vy vz n

end PureGyration

/-! ### 2. Section 4.2: Constant Background $\mathbf{E}_0, \mathbf{B}_0$ Benchmark and Erratum 3 -/

section ConstantBackgroundFields

/-- Plane-wave spatial perturbation profile `1 + ε sin(k_x x + k_y y)` (`line 1080`). -/
noncomputable def planeWaveSpatial (ε kx ky : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + ε * Real.sin (kx * x 0 + ky * x 1)

theorem planeWaveSpatial_def (ε kx ky : ℝ) :
    planeWaveSpatial ε kx ky = fun x ↦ 1 + ε * Real.sin (kx * x 0 + ky * x 1) := rfl

@[simp, grind =] theorem planeWaveSpatial_apply (ε kx ky : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeWaveSpatial ε kx ky x = 1 + ε * Real.sin (kx * x 0 + ky * x 1) := rfl

/-- Strict positivity of `planeWaveSpatial ε kx ky` whenever `|ε| < 1`. -/
theorem planeWaveSpatial_pos {ε : ℝ} (hε : |ε| < 1) (kx ky : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 < planeWaveSpatial ε kx ky x := by
  rw [planeWaveSpatial_apply]
  have hbd : |ε * Real.sin (kx * x 0 + ky * x 1)| ≤ |ε| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
  linarith [(abs_le.mp hbd).1]

/-- `C^n` smoothness of `planeWaveSpatial ε kx ky`. -/
theorem contDiff_planeWaveSpatial {n : WithTop ℕ∞} (ε kx ky : ℝ) :
    ContDiff ℝ n (planeWaveSpatial ε kx ky) := by
  rw [planeWaveSpatial_def]
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_const.mul (benchCoord 0).contDiff).add
      (contDiff_const.mul (benchCoord 1).contDiff))))

/-- Separable plane-wave times shifted-Gaussian initial distribution
`f₀(x, v) = planeWaveSpatial ε kx ky x * shiftedGaussianVel v`. -/
noncomputable def constBgInitialDist (ε kx ky : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  planeWaveSpatial ε kx ky x * shiftedGaussianVel v

theorem constBgInitialDist_def (ε kx ky : ℝ) :
    constBgInitialDist ε kx ky = fun x v ↦ planeWaveSpatial ε kx ky x * shiftedGaussianVel v := rfl

@[simp, grind =] theorem constBgInitialDist_apply (ε kx ky : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    constBgInitialDist ε kx ky x v = planeWaveSpatial ε kx ky x * shiftedGaussianVel v := rfl

/-- Strict positivity of `constBgInitialDist ε kx ky` across phase space when `|ε| < 1`. -/
theorem constBgInitialDist_pos {ε : ℝ} (hε : |ε| < 1) (kx ky : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : 0 < constBgInitialDist ε kx ky x v :=
  mul_pos (planeWaveSpatial_pos hε kx ky x) (shiftedGaussianVel_pos v)

/-- Joint `C^n` smoothness of `Function.uncurry (constBgInitialDist ε kx ky)`. -/
theorem contDiff_constBgInitialDist {n : WithTop ℕ∞} (ε kx ky : ℝ) :
    ContDiff ℝ n (Function.uncurry (constBgInitialDist ε kx ky)) :=
  ((contDiff_planeWaveSpatial ε kx ky).comp contDiff_fst).mul
    (contDiff_shiftedGaussianVel.comp contDiff_snd)

/-- Candidate constant-field distribution ansatz using `v + E₀` and `-t • E₀` in place of the
guiding-center drift velocity `exbDriftVel ω E₀`. -/
noncomputable def paperConstFieldAnsatz (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f₀ (x + (∫ t' in t..0, cyclotronRotEquiv ω t' (v + E₀)) - t • E₀)
    (cyclotronRotEquiv ω t (v + E₀) - E₀)

theorem paperConstFieldAnsatz_def (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    paperConstFieldAnsatz ω E₀ f₀ x v t =
      f₀ (x + (∫ t' in t..0, cyclotronRotEquiv ω t' (v + E₀)) - t • E₀)
        (cyclotronRotEquiv ω t (v + E₀) - E₀) := rfl

@[simp, grind =] theorem paperConstFieldAnsatz_zero (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : paperConstFieldAnsatz ω E₀ f₀ x v 0 = f₀ x v := by
  simp [paperConstFieldAnsatz_def]

private lemma continuous_rotOrbit (ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ cyclotronRotEquiv ω s u) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_cyclotronRotEquiv ω s u).continuousAt

private lemma hasDerivAt_integral_rot_to_zero (ω t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t' in s..0, cyclotronRotEquiv ω t' u)
      (-cyclotronRotEquiv ω t u) t := by
  have hc := continuous_rotOrbit ω u
  have hsym : (fun s : ℝ ↦ ∫ t' in s..0, cyclotronRotEquiv ω t' u) =
      fun s ↦ -∫ t' in (0 : ℝ)..s, cyclotronRotEquiv ω t' u :=
    funext fun s ↦ intervalIntegral.integral_symm 0 s
  rw [hsym]
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt.neg

private lemma deriv_paperConstFieldAnsatz_at_zero (ω Ex ε kx ky : ℝ)
    (xStar : EuclideanSpace ℝ (Fin 3))
    (hcos : kx * Real.cos (kx * xStar 0 + ky * xStar 1) = 0) :
    deriv (paperConstFieldAnsatz ω (euclidVec3 Ex 0 0)
      (constBgInitialDist ε kx ky) xStar 0) 0 = 0 := by
  have hX_d : HasDerivAt
      (fun s : ℝ ↦ xStar + (∫ t' in s..0, cyclotronRotEquiv ω t' (euclidVec3 Ex 0 0)) -
        s • euclidVec3 Ex 0 0) (-euclidVec3 Ex 0 0 - euclidVec3 Ex 0 0) 0 := by
    have h1 := hasDerivAt_integral_rot_to_zero ω 0 (euclidVec3 Ex 0 0)
    rw [cyclotronRotEquiv_zero, LinearIsometryEquiv.coe_refl, id_eq] at h1
    have h2 : HasDerivAt (fun s : ℝ ↦ s • euclidVec3 Ex 0 0) (euclidVec3 Ex 0 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (euclidVec3 Ex 0 0)).congr_deriv (one_smul ℝ _)
    exact (h1.const_add xStar).sub h2
  have hV_d : HasDerivAt (fun s : ℝ ↦ cyclotronRotEquiv ω s (euclidVec3 Ex 0 0) -
      euclidVec3 Ex 0 0) (-euclidCross (euclidVec3 Ex 0 0) (zAxisVec ω)) 0 := by
    have h1 := hasDerivAt_cyclotronRotEquiv ω 0 (euclidVec3 Ex 0 0)
    rw [cyclotronRotEquiv_zero, LinearIsometryEquiv.coe_refl, id_eq] at h1
    exact h1.sub_const (euclidVec3 Ex 0 0)
  have hpw_d : HasDerivAt (fun s : ℝ ↦ planeWaveSpatial ε kx ky
      (xStar + (∫ t' in s..0, cyclotronRotEquiv ω t' (euclidVec3 Ex 0 0)) -
        s • euclidVec3 Ex 0 0)) 0 0 := by
    have hc0 := (benchCoord 0).hasFDerivAt.comp_hasDerivAt 0 hX_d
    have hc1 := (benchCoord 1).hasFDerivAt.comp_hasDerivAt 0 hX_d
    have hph := (hc0.const_mul kx).add (hc1.const_mul ky)
    have hsin := (Real.hasDerivAt_sin (kx * xStar 0 + ky * xStar 1)).comp_of_eq 0 hph
      (by simp [benchCoord])
    refine ((hsin.const_mul ε).const_add 1).congr_deriv ?_
    simp only [benchCoord, PiLp.proj_apply, PiLp.sub_apply, PiLp.neg_apply,
      euclidVec3_apply_zero, euclidVec3_apply_one, neg_zero, sub_zero, mul_zero, add_zero]
    linear_combination (-2 * ε * Ex) * hcos
  have hsg_d : HasDerivAt (fun s : ℝ ↦ shiftedGaussianVel
      (cyclotronRotEquiv ω s (euclidVec3 Ex 0 0) - euclidVec3 Ex 0 0)) 0 0 := by
    have hd := (hasFDerivAt_shiftedGaussianVel 0).comp_hasDerivAt_of_eq 0 hV_d (by simp)
    refine hd.congr_deriv ?_
    rw [smul_apply, innerSL_apply_apply, zero_sub, euclidCross_zAxisVec, inner_neg_left,
      inner_neg_right, inner_euclidVec3]
    simp
  have heq : paperConstFieldAnsatz ω (euclidVec3 Ex 0 0) (constBgInitialDist ε kx ky) xStar 0 =
      fun s ↦ planeWaveSpatial ε kx ky
        (xStar + (∫ t' in s..0, cyclotronRotEquiv ω t' (euclidVec3 Ex 0 0)) -
          s • euclidVec3 Ex 0 0) *
        shiftedGaussianVel (cyclotronRotEquiv ω s (euclidVec3 Ex 0 0) - euclidVec3 Ex 0 0) := by
    ext s; simp [paperConstFieldAnsatz_def]
  rw [heq]
  exact ((hpw_d.mul hsg_d).congr_deriv (by simp)).deriv

/-- For every axial frequency `ω`, nonzero electric field amplitude `Ex ≠ 0`, perturbation
amplitude `|ε| < 1`, and wave numbers `kx, ky : ℝ`, `paperConstFieldAnsatz` with initial datum
`constBgInitialDist ε kx ky` fails to satisfy `IsMagnetizedVlasovOn`. -/
theorem not_isMagnetizedVlasovOn_paperConstFieldAnsatz (ω : ℝ) {Ex ε : ℝ}
    (hEx : Ex ≠ 0) (hε : |ε| < 1) (kx ky : ℝ) :
    ¬ IsMagnetizedVlasovOn (zAxisVec ω) (fun _ _ ↦ euclidVec3 Ex 0 0) univ
        (paperConstFieldAnsatz ω (euclidVec3 Ex 0 0) (constBgInitialDist ε kx ky)) := by
  intro hg
  rw [isMagnetizedVlasovOn_iff, isSpeciesVlasovOn_def] at hg
  obtain ⟨xStar, hcos⟩ : ∃ xStar : EuclideanSpace ℝ (Fin 3),
      kx * Real.cos (kx * xStar 0 + ky * xStar 1) = 0 := by
    by_cases hkx : kx = 0
    · exact ⟨0, by simp [hkx]⟩
    · refine ⟨euclidVec3 (Real.pi / (2 * kx)) 0 0, ?_⟩
      simp only [euclidVec3_apply_zero, euclidVec3_apply_one, mul_zero, add_zero]
      rw [show kx * (Real.pi / (2 * kx)) = Real.pi / 2 by field_simp [hkx],
        Real.cos_pi_div_two, mul_zero]
  obtain ⟨_, hpde⟩ := hg xStar 0 0 (mem_univ 0)
  have htime := deriv_paperConstFieldAnsatz_at_zero ω Ex ε kx ky xStar hcos
  have hvel : fderiv ℝ
      (fun w ↦ paperConstFieldAnsatz ω (euclidVec3 Ex 0 0)
        (constBgInitialDist ε kx ky) xStar w 0) 0
        ((1 : ℝ) • (euclidVec3 Ex 0 0 + euclidCross 0 (zAxisVec ω))) =
      planeWaveSpatial ε kx ky xStar * shiftedGaussianVel 0 * Ex := by
    have heq : (fun w ↦ paperConstFieldAnsatz ω (euclidVec3 Ex 0 0)
        (constBgInitialDist ε kx ky) xStar w 0) =
        fun w ↦ planeWaveSpatial ε kx ky xStar * shiftedGaussianVel w :=
      funext (paperConstFieldAnsatz_zero ω (euclidVec3 Ex 0 0)
        (constBgInitialDist ε kx ky) xStar)
    rw [heq, ((hasFDerivAt_shiftedGaussianVel 0).const_mul
      (planeWaveSpatial ε kx ky xStar)).fderiv]
    simp only [euclidCross_zero_left, add_zero, one_smul, smul_apply, innerSL_apply_apply,
      zero_sub, inner_neg_left, inner_euclidVec3]
    ring
  rw [htime, ContinuousLinearMap.map_zero, hvel, zero_add, zero_add] at hpde
  exact (mul_ne_zero (mul_pos (planeWaveSpatial_pos hε kx ky xStar)
    (shiftedGaussianVel_pos 0)).ne' hEx) hpde

/-- For `B₀ = (0, 0, 1)`, `E₀ = (1 / 10, 0, 0)`, `ε = 1 / 10`, and arbitrary wave numbers
`kx, ky : ℝ`, `paperConstFieldAnsatz` does not satisfy `IsMagnetizedVlasovOn`. -/
theorem erratum_paperConstFieldAnsatz_not_vlasov (kx ky : ℝ) :
    ¬ IsMagnetizedVlasovOn (zAxisVec 1) (fun _ _ ↦ euclidVec3 (1 / 10) 0 0) univ
        (paperConstFieldAnsatz 1 (euclidVec3 (1 / 10) 0 0)
          (constBgInitialDist (1 / 10) kx ky)) :=
  not_isMagnetizedVlasovOn_paperConstFieldAnsatz 1 (by norm_num) (by norm_num) kx ky

/-- Guiding-center $\mathbf{E} \times \mathbf{B}$ drift velocity
`v_E = (1 / ω²) • (E₀ × (0, 0, ω))` in an axial magnetic field `B₀ = (0, 0, ω)`. -/
noncomputable def exbDriftVel (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / ω ^ 2) • euclidCross E₀ (zAxisVec ω)

theorem exbDriftVel_def (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)) :
    exbDriftVel ω E₀ = (1 / ω ^ 2) • euclidCross E₀ (zAxisVec ω) := rfl

/-- Explicit Cartesian coordinates `(E_{0,y} / ω, -E_{0,x} / ω, 0)` of `exbDriftVel ω E₀`
for `ω ≠ 0`. -/
theorem exbDriftVel_eq_euclidVec3 {ω : ℝ} (hω : ω ≠ 0) (E₀ : EuclideanSpace ℝ (Fin 3)) :
    exbDriftVel ω E₀ = euclidVec3 (E₀ 1 / ω) (-E₀ 0 / ω) 0 := by
  ext i; fin_cases i <;> simp [exbDriftVel_def] <;> field_simp [hω]

@[simp, grind =] theorem exbDriftVel_apply_two (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)) :
    exbDriftVel ω E₀ 2 = 0 := by simp [exbDriftVel_def]

/-- Crossing `exbDriftVel ω E₀` with `zAxisVec ω` (`ω ≠ 0`) cancels the perpendicular components
of `E₀`: `v_E × B₀ = (-E_{0,x}, -E_{0,y}, 0)`. -/
theorem euclidCross_exbDriftVel_zAxisVec {ω : ℝ} (hω : ω ≠ 0) (E₀ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (exbDriftVel ω E₀) (zAxisVec ω) = euclidVec3 (-E₀ 0) (-E₀ 1) 0 := by
  rw [exbDriftVel_eq_euclidVec3 hω, euclidCross_zAxisVec]
  ext i; fin_cases i <;> simp <;> field_simp [hω]

/-- For a perpendicular electric field (`E₀ 2 = 0`) and `ω ≠ 0`,
`euclidCross (exbDriftVel ω E₀) (zAxisVec ω) = -E₀`. -/
theorem euclidCross_exbDriftVel_zAxisVec_of_z_eq_zero {ω : ℝ} (hω : ω ≠ 0)
    {E₀ : EuclideanSpace ℝ (Fin 3)} (hE : E₀ 2 = 0) :
    euclidCross (exbDriftVel ω E₀) (zAxisVec ω) = -E₀ := by
  rw [euclidCross_exbDriftVel_zAxisVec hω]; ext i; fin_cases i <;> simp [hE]

/-- Exact closed-form evaluation of the cyclotron rotation integral `∫ t' in t..0, D_ω(t') u`
for `ω ≠ 0`. -/
theorem integral_cyclotronRotEquiv_eq_exbDriftVel {ω : ℝ} (hω : ω ≠ 0) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ t' in t..0, cyclotronRotEquiv ω t' u) =
      exbDriftVel ω u - cyclotronRotEquiv ω t (exbDriftVel ω u) - t • euclidVec3 0 0 (u 2) := by
  have hu_decomp : -euclidCross (exbDriftVel ω u) (zAxisVec ω) + zAxisVec (u 2) = u := by
    rw [euclidCross_exbDriftVel_zAxisVec hω, zAxisVec_def]; ext i; fin_cases i <;> simp
  have hF_deriv : ∀ s ∈ uIcc t 0,
      HasDerivAt (fun s ↦ cyclotronRotEquiv ω s (exbDriftVel ω u) + s • euclidVec3 0 0 (u 2))
        (cyclotronRotEquiv ω s u) s := fun s _ ↦ by
    have h1 := hasDerivAt_cyclotronRotEquiv ω s (exbDriftVel ω u)
    have h2 : HasDerivAt (fun r : ℝ ↦ r • euclidVec3 0 0 (u 2)) (euclidVec3 0 0 (u 2)) s := by
      simpa using (hasDerivAt_id s).smul_const (euclidVec3 0 0 (u 2))
    refine (h1.add h2).congr_deriv ?_
    have hz : euclidVec3 0 0 (u 2) = cyclotronRotEquiv ω s (zAxisVec (u 2)) := by
      rw [cyclotronRotEquiv_zAxisVec, zAxisVec_def]
    rw [hz, ← map_neg, ← map_add, hu_decomp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (continuous_rotOrbit ω u).continuousOn.intervalIntegrable]
  rw [cyclotronRotEquiv_zero, LinearIsometryEquiv.coe_refl, id_eq, zero_smul, add_zero]
  abel

/-- Repaired exact physical-frame distribution solving the constant-field magnetized Vlasov
equation in axial field `B₀ = (0, 0, ω)` (`ω ≠ 0`) and arbitrary constant electric field `E₀`. -/
noncomputable def repairedConstBgPhysSol (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f₀ (x + (∫ t' in t..0, cyclotronRotEquiv ω t' (v - exbDriftVel ω E₀)) -
      t • exbDriftVel ω E₀ + (t ^ 2 / 2) • euclidVec3 0 0 (E₀ 2))
    (cyclotronRotEquiv ω t (v - exbDriftVel ω E₀) + exbDriftVel ω E₀ -
      t • euclidVec3 0 0 (E₀ 2))

theorem repairedConstBgPhysSol_def (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    repairedConstBgPhysSol ω E₀ f₀ x v t =
      f₀ (x + (∫ t' in t..0, cyclotronRotEquiv ω t' (v - exbDriftVel ω E₀)) -
          t • exbDriftVel ω E₀ + (t ^ 2 / 2) • euclidVec3 0 0 (E₀ 2))
        (cyclotronRotEquiv ω t (v - exbDriftVel ω E₀) + exbDriftVel ω E₀ -
          t • euclidVec3 0 0 (E₀ 2)) := rfl

@[simp, grind =] theorem repairedConstBgPhysSol_zero (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    repairedConstBgPhysSol ω E₀ f₀ x v 0 = f₀ x v := by simp [repairedConstBgPhysSol_def]

/-- When `E₀` is perpendicular to `B₀` (`E₀ 2 = 0`), the parallel acceleration terms in
`repairedConstBgPhysSol` vanish identically, giving the exact $\mathbf{E} \times \mathbf{B}$-drift
repair of line 1094. -/
theorem repairedConstBgPhysSol_of_z_eq_zero (ω : ℝ) {E₀ : EuclideanSpace ℝ (Fin 3)}
    (hE : E₀ 2 = 0) (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    repairedConstBgPhysSol ω E₀ f₀ x v t =
      f₀ (x + (∫ t' in t..0, cyclotronRotEquiv ω t' (v - exbDriftVel ω E₀)) -
          t • exbDriftVel ω E₀)
        (cyclotronRotEquiv ω t (v - exbDriftVel ω E₀) + exbDriftVel ω E₀) := by
  simp [repairedConstBgPhysSol_def, hE]

private noncomputable def repairedFootX (ω : ℝ) (E₀ x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  x + (exbDriftVel ω (v - exbDriftVel ω E₀) -
    cyclotronRotEquiv ω t (exbDriftVel ω (v - exbDriftVel ω E₀)) -
    t • euclidVec3 0 0 ((v - exbDriftVel ω E₀) 2)) -
    t • exbDriftVel ω E₀ + (t ^ 2 / 2) • euclidVec3 0 0 (E₀ 2)

private noncomputable def repairedFootV (ω : ℝ) (E₀ v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cyclotronRotEquiv ω t (v - exbDriftVel ω E₀) + exbDriftVel ω E₀ - t • euclidVec3 0 0 (E₀ 2)

private lemma repairedConstBgPhysSol_eq_feet {ω : ℝ} (hω : ω ≠ 0)
    (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    repairedConstBgPhysSol ω E₀ f₀ x v t =
      f₀ (repairedFootX ω E₀ x v t) (repairedFootV ω E₀ v t) := by
  rw [repairedConstBgPhysSol_def, integral_cyclotronRotEquiv_eq_exbDriftVel hω]; rfl

private lemma differentiable_repairedFeet {ω : ℝ} (hω : ω ≠ 0) (E₀ : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (repairedFootX ω E₀ xvt.1 xvt.2.1 xvt.2.2, repairedFootV ω E₀ xvt.2.1 xvt.2.2)) := by
  have hexb : Differentiable ℝ (exbDriftVel ω) := by
    have heq : exbDriftVel ω = fun u ↦ euclidVec3 (u 1 / ω) (-u 0 / ω) 0 :=
      funext (exbDriftVel_eq_euclidVec3 hω)
    rw [heq]
    exact (contDiff_euclidVec3 ((benchCoord 1).contDiff.div_const ω)
      ((benchCoord 0).contDiff.neg.div_const ω) contDiff_const (n := 1)).differentiable one_ne_zero
  have hrot : Differentiable ℝ
      (fun tw : ℝ × EuclideanSpace ℝ (Fin 3) ↦ cyclotronRotEquiv ω tw.1 tw.2) :=
    (contDiff_cyclotronRotEquiv (n := 1) ω).differentiable one_ne_zero
  have hx : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ xvt.1) :=
    differentiable_fst
  have hv : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ xvt.2.1) :=
    differentiable_fst.comp differentiable_snd
  have ht : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ xvt.2.2) :=
    differentiable_snd.comp differentiable_snd
  have hvd := hv.sub_const (exbDriftVel ω E₀)
  have hexbd := hexb.comp hvd
  have hz : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        euclidVec3 0 0 ((xvt.2.1 - exbDriftVel ω E₀) 2)) :=
    ((contDiff_euclidVec3 contDiff_const contDiff_const (benchCoord 2).contDiff
      (n := 1)).differentiable one_ne_zero).comp hvd
  have htsq : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ xvt.2.2 ^ 2 / 2) :=
    (((contDiff_id.pow 2).div_const 2 (n := 1)).differentiable one_ne_zero).comp ht
  have hX : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        repairedFootX ω E₀ xvt.1 xvt.2.1 xvt.2.2) :=
    (((hx.add ((hexbd.sub (hrot.comp (ht.prodMk hexbd))).sub (ht.smul hz))).sub
      (ht.smul_const (exbDriftVel ω E₀))).add (htsq.smul_const (euclidVec3 0 0 (E₀ 2))))
  have hV : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        repairedFootV ω E₀ xvt.2.1 xvt.2.2) :=
    ((hrot.comp (ht.prodMk hvd)).add_const (exbDriftVel ω E₀)).sub
      (ht.smul_const (euclidVec3 0 0 (E₀ 2)))
  exact hX.prodMk hV

private lemma hasDerivAt_repairedFeet_ray {ω : ℝ} (hω : ω ≠ 0)
    (E₀ x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦
      (repairedFootX ω E₀ (x + r • v) (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r),
       repairedFootV ω E₀ (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r))) (0, 0) 0 := by
  have hFL : E₀ + euclidCross v (zAxisVec ω) =
      zAxisVec (E₀ 2) + euclidCross (v - exbDriftVel ω E₀) (zAxisVec ω) := by
    rw [euclidCross_sub_left, euclidCross_exbDriftVel_zAxisVec hω, zAxisVec_def]
    ext i; fin_cases i <;> simp <;> ring
  have hTray : HasDerivAt (fun r : ℝ ↦ t + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
  have hint_d (u : EuclideanSpace ℝ (Fin 3)) :
      HasDerivAt (fun r : ℝ ↦ ∫ t' in (t + r)..0, cyclotronRotEquiv ω t' u)
        (-cyclotronRotEquiv ω t u) 0 :=
    ((hasDerivAt_integral_rot_to_zero ω t u).scomp_of_eq 0 hTray (add_zero t).symm).congr_deriv
      (one_smul ℝ _)
  have hint_FL : (∫ t' in t..0, cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω))) =
      -t • euclidVec3 0 0 (E₀ 2) +
        cyclotronRotEquiv ω t (v - exbDriftVel ω E₀) - (v - exbDriftVel ω E₀) := by
    have hant : ∀ s ∈ uIcc t 0,
        HasDerivAt (fun s ↦ s • euclidVec3 0 0 (E₀ 2) -
          cyclotronRotEquiv ω s (v - exbDriftVel ω E₀))
          (cyclotronRotEquiv ω s (E₀ + euclidCross v (zAxisVec ω))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ r • euclidVec3 0 0 (E₀ 2)) (euclidVec3 0 0 (E₀ 2)) s :=
        ((hasDerivAt_id s).smul_const (euclidVec3 0 0 (E₀ 2))).congr_deriv (one_smul ℝ _)
      refine (h1.add (hasDerivAt_cyclotronRotEquiv ω s (v - exbDriftVel ω E₀)).neg).congr_deriv ?_
      rw [neg_neg, hFL, map_add, cyclotronRotEquiv_zAxisVec, ← zAxisVec_def]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant
      (continuous_rotOrbit ω _).continuousOn.intervalIntegrable]
    rw [zero_smul, cyclotronRotEquiv_zero, LinearIsometryEquiv.coe_refl, id_eq, zero_sub]
    module
  have hX_eq : (fun r : ℝ ↦
      repairedFootX ω E₀ (x + r • v) (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r)) =
      fun r ↦ (x + r • v) +
        (∫ t' in (t + r)..0, cyclotronRotEquiv ω t' (v - exbDriftVel ω E₀)) +
        r • (∫ t' in (t + r)..0, cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω))) -
        (t + r) • exbDriftVel ω E₀ + ((t + r) ^ 2 / 2) • euclidVec3 0 0 (E₀ 2) := by
    funext r
    have hlin : ∀ t', cyclotronRotEquiv ω t'
        (v + r • (E₀ + euclidCross v (zAxisVec ω)) - exbDriftVel ω E₀) =
        cyclotronRotEquiv ω t' (v - exbDriftVel ω E₀) +
          r • cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω)) := fun t' ↦ by
      rw [show v + r • (E₀ + euclidCross v (zAxisVec ω)) - exbDriftVel ω E₀ =
        (v - exbDriftVel ω E₀) + r • (E₀ + euclidCross v (zAxisVec ω)) by module, map_add, map_smul]
    have hint_lin : (∫ t' in (t + r)..0, cyclotronRotEquiv ω t'
        (v + r • (E₀ + euclidCross v (zAxisVec ω)) - exbDriftVel ω E₀)) =
        (∫ t' in (t + r)..0, cyclotronRotEquiv ω t' (v - exbDriftVel ω E₀)) +
          r • (∫ t' in (t + r)..0, cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω))) := by
      have hadd := intervalIntegral.integral_add
        (f := fun t' ↦ cyclotronRotEquiv ω t' (v - exbDriftVel ω E₀))
        (g := fun t' ↦ r • cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω)))
        (a := t + r) (b := 0) (μ := volume)
        ((continuous_rotOrbit ω _).intervalIntegrable _ _)
        (((continuous_rotOrbit ω _).const_smul r).intervalIntegrable _ _)
      have hsm : (∫ t' in (t + r)..0,
          r • cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω))) =
          r • (∫ t' in (t + r)..0,
            cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω))) :=
        intervalIntegral.integral_smul r _
      simpa only [hlin, hsm] using hadd
    rw [repairedFootX, ← integral_cyclotronRotEquiv_eq_exbDriftVel hω, hint_lin]
    module
  have hX_d : HasDerivAt (fun r : ℝ ↦
      repairedFootX ω E₀ (x + r • v) (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r)) 0 0 := by
    rw [hX_eq]
    have hd1 : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ _)).const_add x
    have hd3 : HasDerivAt
        (fun r : ℝ ↦ r • ∫ t' in (t + r)..0,
          cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω)))
        (∫ t' in t..0, cyclotronRotEquiv ω t' (E₀ + euclidCross v (zAxisVec ω))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul (hint_d (E₀ + euclidCross v (zAxisVec ω)))).congr_deriv
        (by simp [add_zero])
    have hd4 : HasDerivAt (fun r : ℝ ↦ (t + r) • exbDriftVel ω E₀) (exbDriftVel ω E₀) 0 :=
      (hTray.smul_const (exbDriftVel ω E₀)).congr_deriv (one_smul ℝ _)
    have hd5 : HasDerivAt (fun r : ℝ ↦ ((t + r) ^ 2 / 2) • euclidVec3 0 0 (E₀ 2))
        (t • euclidVec3 0 0 (E₀ 2)) 0 := by
      have hsq : HasDerivAt (fun r : ℝ ↦ (t + r) ^ 2 / 2) t 0 := by
        simpa using (hTray.pow 2).div_const 2
      exact hsq.smul_const (euclidVec3 0 0 (E₀ 2))
    refine ((((hd1.add (hint_d (v - exbDriftVel ω E₀))).add hd3).sub hd4).add hd5).congr_deriv ?_
    rw [hint_FL]; module
  have hV_eq : (fun r : ℝ ↦
      repairedFootV ω E₀ (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r)) =
      fun r ↦ cyclotronRotEquiv ω (t + r) (v - exbDriftVel ω E₀) +
        r • cyclotronRotEquiv ω (t + r) (E₀ + euclidCross v (zAxisVec ω)) +
        exbDriftVel ω E₀ - (t + r) • euclidVec3 0 0 (E₀ 2) := by
    funext r; dsimp [repairedFootV]
    rw [show v + r • (E₀ + euclidCross v (zAxisVec ω)) - exbDriftVel ω E₀ =
      (v - exbDriftVel ω E₀) + r • (E₀ + euclidCross v (zAxisVec ω)) by module, map_add, map_smul]
  have hV_d : HasDerivAt (fun r : ℝ ↦
      repairedFootV ω E₀ (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r)) 0 0 := by
    rw [hV_eq]
    have hd1 : HasDerivAt (fun r : ℝ ↦ cyclotronRotEquiv ω (t + r) (v - exbDriftVel ω E₀))
        (-cyclotronRotEquiv ω t (euclidCross (v - exbDriftVel ω E₀) (zAxisVec ω))) 0 :=
      ((hasDerivAt_cyclotronRotEquiv ω t (v - exbDriftVel ω E₀)).scomp_of_eq 0 hTray
        (add_zero t).symm).congr_deriv (one_smul ℝ _)
    have hd2 : HasDerivAt
        (fun r : ℝ ↦ r • cyclotronRotEquiv ω (t + r) (E₀ + euclidCross v (zAxisVec ω)))
        (cyclotronRotEquiv ω t (E₀ + euclidCross v (zAxisVec ω))) 0 := by
      have hr0 := ((hasDerivAt_cyclotronRotEquiv ω t
        (E₀ + euclidCross v (zAxisVec ω))).scomp_of_eq 0 hTray (add_zero t).symm).congr_deriv
        (one_smul ℝ _)
      exact ((hasDerivAt_id (0 : ℝ)).smul hr0).congr_deriv (by simp)
    have hd3 : HasDerivAt (fun r : ℝ ↦ (t + r) • euclidVec3 0 0 (E₀ 2))
        (euclidVec3 0 0 (E₀ 2)) 0 :=
      (hTray.smul_const (euclidVec3 0 0 (E₀ 2))).congr_deriv (one_smul ℝ _)
    refine (((hd1.add hd2).add_const (exbDriftVel ω E₀)).sub hd3).congr_deriv ?_
    rw [hFL, map_add, cyclotronRotEquiv_zAxisVec, ← zAxisVec_def]; module
  exact hX_d.prodMk hV_d

/-- For every `ω ≠ 0`, every constant 3D electric field `E₀`, and every jointly differentiable
initial profile `f₀`, `repairedConstBgPhysSol` satisfies `IsMagnetizedVlasovOn` globally in time. -/
theorem isMagnetizedVlasovOn_repairedConstBgPhysSol {ω : ℝ} (hω : ω ≠ 0)
    (E₀ : EuclideanSpace ℝ (Fin 3))
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₀ : Differentiable ℝ (Function.uncurry f₀)) :
    IsMagnetizedVlasovOn (zAxisVec ω) (fun _ _ ↦ E₀) univ
      (repairedConstBgPhysSol ω E₀ f₀) := by
  rw [isMagnetizedVlasovOn_iff, isSpeciesVlasovOn_def]
  have hF_diff : Differentiable ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        repairedConstBgPhysSol ω E₀ f₀ xvt.1 xvt.2.1 xvt.2.2) := by
    have heq : (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        repairedConstBgPhysSol ω E₀ f₀ xvt.1 xvt.2.1 xvt.2.2) =
        (Function.uncurry f₀) ∘ fun xvt ↦
          (repairedFootX ω E₀ xvt.1 xvt.2.1 xvt.2.2, repairedFootV ω E₀ xvt.2.1 xvt.2.2) :=
      funext fun xvt ↦ repairedConstBgPhysSol_eq_feet hω E₀ f₀ xvt.1 xvt.2.1 xvt.2.2
    rw [heq]; exact hf₀.comp (differentiable_repairedFeet hω E₀)
  intro x v t _
  refine ⟨hF_diff (x, v, t), ?_⟩
  have hXray : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ _)).const_add x
  have hVray : HasDerivAt (fun r : ℝ ↦ v + r • (E₀ + euclidCross v (zAxisVec ω)))
      (E₀ + euclidCross v (zAxisVec ω)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (E₀ + euclidCross v (zAxisVec ω))).congr_deriv
      (one_smul ℝ _)).const_add v
  have hTray : HasDerivAt (fun r : ℝ ↦ t + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
  have hchain := hasDerivAt_comp3_bench
    (H := fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      repairedConstBgPhysSol ω E₀ f₀ xvt.1 xvt.2.1 xvt.2.2)
    (by simpa using hF_diff (x, v, t)) hXray hVray hTray
  have hzero : HasDerivAt (fun r : ℝ ↦ repairedConstBgPhysSol ω E₀ f₀
      (x + r • v) (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r)) 0 0 := by
    have heq : (fun r : ℝ ↦ repairedConstBgPhysSol ω E₀ f₀
        (x + r • v) (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r)) =
        (Function.uncurry f₀) ∘ fun r ↦
          (repairedFootX ω E₀ (x + r • v) (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r),
           repairedFootV ω E₀ (v + r • (E₀ + euclidCross v (zAxisVec ω))) (t + r)) :=
      funext fun r ↦ repairedConstBgPhysSol_eq_feet hω E₀ f₀ _ _ _
    rw [heq]
    refine ((hf₀ _).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_repairedFeet_ray hω E₀ x v t)).congr_deriv ?_
    rw [Prod.mk_zero_zero, map_zero]
  have heq_zero := hchain.unique hzero
  simp only [zero_smul, add_zero, one_mul, one_smul] at heq_zero ⊢
  linarith

/-- Specialization of `isMagnetizedVlasovOn_repairedConstBgPhysSol` to the separable initial
profile `constBgInitialDist ε kx ky`. -/
theorem isMagnetizedVlasovOn_repairedConstBgPhysSol_constBgInitialDist {ω : ℝ} (hω : ω ≠ 0)
    (E₀ : EuclideanSpace ℝ (Fin 3)) (ε kx ky : ℝ) :
    IsMagnetizedVlasovOn (zAxisVec ω) (fun _ _ ↦ E₀) univ
      (repairedConstBgPhysSol ω E₀ (constBgInitialDist ε kx ky)) :=
  isMagnetizedVlasovOn_repairedConstBgPhysSol hω E₀
    ((contDiff_constBgInitialDist (n := 1) ε kx ky).differentiable one_ne_zero)

/-- Repaired exact rotating-frame distribution solving the constant-field rotating-frame Vlasov
equation (`line 1096` repaired with `exbDriftVel`). -/
noncomputable def repairedConstBgRotSol (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f₀ (x + (∫ t' in t..0, cyclotronRotEquiv ω t'
        ((cyclotronRotEquiv ω t).symm vTilde - exbDriftVel ω E₀)) -
      t • exbDriftVel ω E₀ + (t ^ 2 / 2) • euclidVec3 0 0 (E₀ 2))
    (vTilde - cyclotronRotEquiv ω t (exbDriftVel ω E₀) + exbDriftVel ω E₀ -
      t • euclidVec3 0 0 (E₀ 2))

theorem repairedConstBgRotSol_def (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    repairedConstBgRotSol ω E₀ f₀ x vTilde t =
      f₀ (x + (∫ t' in t..0, cyclotronRotEquiv ω t'
            ((cyclotronRotEquiv ω t).symm vTilde - exbDriftVel ω E₀)) -
          t • exbDriftVel ω E₀ + (t ^ 2 / 2) • euclidVec3 0 0 (E₀ 2))
        (vTilde - cyclotronRotEquiv ω t (exbDriftVel ω E₀) + exbDriftVel ω E₀ -
          t • euclidVec3 0 0 (E₀ 2)) := rfl

@[simp, grind =] theorem repairedConstBgRotSol_zero (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x vTilde : EuclideanSpace ℝ (Fin 3)) :
    repairedConstBgRotSol ω E₀ f₀ x vTilde 0 = f₀ x vTilde := by simp [repairedConstBgRotSol_def]

/-- Exact frame correspondence `repairedConstBgRotSol = toRotatingDist ω repairedConstBgPhysSol`. -/
theorem repairedConstBgRotSol_eq_toRotatingDist (ω : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    repairedConstBgRotSol ω E₀ f₀ = toRotatingDist ω (repairedConstBgPhysSol ω E₀ f₀) := by
  ext x vTilde t
  rw [repairedConstBgRotSol_def, toRotatingDist_def, repairedConstBgPhysSol_def, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

/-- For every `ω ≠ 0`, 3D constant electric field `E₀`, and jointly differentiable `f₀`,
`repairedConstBgRotSol ω E₀ f₀` solves `IsRotatingFrameVlasovOn 1 ω (fun _ _ ↦ E₀) Set.univ`. -/
theorem isRotatingFrameVlasovOn_repairedConstBgRotSol {ω : ℝ} (hω : ω ≠ 0)
    (E₀ : EuclideanSpace ℝ (Fin 3))
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₀ : Differentiable ℝ (Function.uncurry f₀)) :
    IsRotatingFrameVlasovOn 1 ω (fun _ _ ↦ E₀) univ (repairedConstBgRotSol ω E₀ f₀) := by
  rw [repairedConstBgRotSol_eq_toRotatingDist,
    ← isMagnetizedVlasovOn_zAxis_iff_isRotatingFrameVlasovOn]
  exact isMagnetizedVlasovOn_repairedConstBgPhysSol hω E₀ hf₀

end ConstantBackgroundFields

end Papers.arxiv_2406_09941
