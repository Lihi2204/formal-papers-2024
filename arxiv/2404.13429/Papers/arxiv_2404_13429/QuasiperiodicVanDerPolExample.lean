module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.QuasiperiodicDefs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Coupled Van der Pol Quasiperiodic 2-Torus Example

Second quasiperiodic-torus example from Section 3.2 of Ahsan, Dankowicz, and Kuehn
(`arXiv:2404.13429v1`, lines 1068–1086 of `AhsanDankowiczKuehn.tex`) under standard Lean axioms:

- Four-dimensional drift vector field `coupledVanDerPolDrift` and $4 \times 2$ diffusion matrix
  `coupledVanDerPolNoise` (`(1070–1076)`, `\label{eq:tori_sde}`).
- In the analytically tractable small-damping uncoupled limit $\epsilon = 0, \beta = 0$ with
  $1 + \delta > 0$, the exact `QuasiperiodicTorus 4 1` witness `coupledVanDerPolLimitTorus`
  (`(1082–1084)`) with period $T = 2\pi$ and rotation number $\rho = \sqrt{1 + \delta}$, satisfying
  `UnitAddTorus.IsNonResonantModZ` whenever $\sqrt{1 + \delta}$ is irrational.

## Main declarations

* `Papers.«arxiv-2404.13429».coupledVanDerPolDrift`,
  `Papers.«arxiv-2404.13429».coupledVanDerPolNoise`,
  `Papers.«arxiv-2404.13429».coupledVanDerPolLimitGamma`,
  `Papers.«arxiv-2404.13429».coupledVanDerPolLimitTorus`,
  `Papers.«arxiv-2404.13429».isNonResonantModZ_coupledVanDerPolLimitTorus`.

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.2 Example 2 (lines 1068–1086 of `AhsanDankowiczKuehn.tex`):
  `\label{eq:tori_sde}`, `(1082)–(1086)`.

## Formalization notes

None in Section 3.2 Example 2 (`arXiv:2404.13429v1`).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2404_13429

section Helpers

/-- Standard basis vector `i` of `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] noncomputable def qpE4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Pi.single i 1)

/-- Coordinate `i` continuous linear projection on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] def qpP4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i

private theorem hasDerivAt_cos_vdp (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a + b * s)) (-b * Real.sin (a + b * t)) t := by
  have hlin : HasDerivAt (fun s ↦ a + b * s) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  refine ((Real.hasDerivAt_cos (a + b * t)).comp t hlin).congr_deriv ?_
  ring

private theorem hasDerivAt_sin_vdp (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a + b * s)) (b * Real.cos (a + b * t)) t := by
  have hlin : HasDerivAt (fun s ↦ a + b * s) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  refine ((Real.hasDerivAt_sin (a + b * t)).comp t hlin).congr_deriv ?_
  ring

end Helpers

section CoupledVanDerPolExample

/-- Drift vector field `(1070–1075)` (`\label{eq:tori_sde}`) of two coupled Van der Pol
oscillators:
$f(y) = (y_2,\, -\epsilon(y_1^2 - 1)y_2 - y_1 + \beta(y_3 - y_1),\, y_4,\,
-\epsilon(y_3^2 - 1)y_4 - (1 + \delta)y_3 + \beta(y_1 - y_3))^{\mathsf{T}}$. -/
noncomputable def coupledVanDerPolDrift (ε δ β : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  qpP4 1 y • qpE4 0 +
    (-ε * (qpP4 0 y * qpP4 0 y - 1) * qpP4 1 y - qpP4 0 y + β * (qpP4 2 y - qpP4 0 y)) • qpE4 1 +
    qpP4 3 y • qpE4 2 +
    (-ε * (qpP4 2 y * qpP4 2 y - 1) * qpP4 3 y - (1 + δ) * qpP4 2 y +
      β * (qpP4 0 y - qpP4 2 y)) • qpE4 3

/-- Explicit definition of `coupledVanDerPolDrift`. -/
theorem coupledVanDerPolDrift_def (ε δ β : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    coupledVanDerPolDrift ε δ β y =
      qpP4 1 y • qpE4 0 +
        (-ε * (qpP4 0 y * qpP4 0 y - 1) * qpP4 1 y - qpP4 0 y +
          β * (qpP4 2 y - qpP4 0 y)) • qpE4 1 +
        qpP4 3 y • qpE4 2 +
        (-ε * (qpP4 2 y * qpP4 2 y - 1) * qpP4 3 y - (1 + δ) * qpP4 2 y +
          β * (qpP4 0 y - qpP4 2 y)) • qpE4 3 := by rfl

/-- Constant $4 \times 2$ diffusion matrix `(1075–1076)` (`\label{eq:tori_sde}`) of two coupled
Van der Pol oscillators driven by two independent standard Brownian motions. -/
def coupledVanDerPolNoise : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![1, 0], ![0, 0], ![0, 1]]

/-- Explicit definition of `coupledVanDerPolNoise`. -/
theorem coupledVanDerPolNoise_def :
    coupledVanDerPolNoise = Matrix.of ![![0, 0], ![1, 0], ![0, 0], ![0, 1]] := by rfl

/-- Exact quasiperiodic 2-torus parametrization `(1082–1084)` in the uncoupled small-damping limit
$\epsilon = 0, \beta = 0$ with $\rho = \sqrt{1 + \delta}$:
$\gamma(\phi, t) = (2\sin 2\pi t,\, 2\cos 2\pi t,\, 2\sin 2\pi(\phi_0 + \rho t),\,
2\rho\cos 2\pi(\phi_0 + \rho t))^{\mathsf{T}}$. -/
noncomputable def coupledVanDerPolLimitGamma (δ : ℝ) (φ : Fin 1 → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  let ρ := Real.sqrt (1 + δ)
  (2 * Real.sin (2 * Real.pi * t)) • qpE4 0 +
    (2 * Real.cos (2 * Real.pi * t)) • qpE4 1 +
    (2 * Real.sin (2 * Real.pi * (φ 0 + ρ * t))) • qpE4 2 +
    (2 * ρ * Real.cos (2 * Real.pi * (φ 0 + ρ * t))) • qpE4 3

/-- Explicit definition of `coupledVanDerPolLimitGamma`. -/
theorem coupledVanDerPolLimitGamma_def (δ : ℝ) (φ : Fin 1 → ℝ) (t : ℝ) :
    coupledVanDerPolLimitGamma δ φ t =
      let ρ := Real.sqrt (1 + δ)
      (2 * Real.sin (2 * Real.pi * t)) • qpE4 0 +
        (2 * Real.cos (2 * Real.pi * t)) • qpE4 1 +
        (2 * Real.sin (2 * Real.pi * (φ 0 + ρ * t))) • qpE4 2 +
        (2 * ρ * Real.cos (2 * Real.pi * (φ 0 + ρ * t))) • qpE4 3 := by rfl

/-- Exact `QuasiperiodicTorus 4 1` witness `(1080–1086)` for the coupled Van der Pol system at
$\epsilon = 0, \beta = 0$ with $1 + \delta > 0$, period $T = 2\pi$, and rotation vector
$\rho = (\sqrt{1 + \delta})$. -/
noncomputable def coupledVanDerPolLimitTorus (δ : ℝ) (hδ : -1 < δ) : QuasiperiodicTorus 4 1 where
  f := coupledVanDerPolDrift 0 δ 0
  T := 2 * Real.pi
  ρ := ![Real.sqrt (1 + δ)]
  γ := coupledVanDerPolLimitGamma δ
  hT := by positivity
  hf := by unfold coupledVanDerPolDrift; fun_prop
  hγ_smooth := by
    have hφ0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).contDiff
    have ht : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × ℝ ↦ p.2) := contDiff_snd
    have hang1 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × ℝ ↦ 2 * Real.pi * p.2) :=
      contDiff_const.mul ht
    have hang2 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × ℝ ↦
        2 * Real.pi * (p.1 0 + Real.sqrt (1 + δ) * p.2)) :=
      contDiff_const.mul (hφ0.add (contDiff_const.mul ht))
    change ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × ℝ ↦
      (2 * Real.sin (2 * Real.pi * p.2)) • qpE4 0 +
      (2 * Real.cos (2 * Real.pi * p.2)) • qpE4 1 +
      (2 * Real.sin (2 * Real.pi * (p.1 0 + Real.sqrt (1 + δ) * p.2))) • qpE4 2 +
      (2 * Real.sqrt (1 + δ) *
        Real.cos (2 * Real.pi * (p.1 0 + Real.sqrt (1 + δ) * p.2))) • qpE4 3)
    exact ((((contDiff_const.mul hang1.sin).smul contDiff_const).add
      ((contDiff_const.mul hang1.cos).smul contDiff_const)).add
      ((contDiff_const.mul hang2.sin).smul contDiff_const)).add
      ((contDiff_const.mul hang2.cos).smul contDiff_const)
  hγ_per t z φ := by
    simp only [coupledVanDerPolLimitGamma_def, Pi.add_apply]
    have hsh : 2 * Real.pi * (φ 0 + (z 0 : ℝ) + Real.sqrt (1 + δ) * t) =
        2 * Real.pi * (φ 0 + Real.sqrt (1 + δ) * t) + (z 0 : ℤ) * (2 * Real.pi) := by ring
    rw [hsh, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  hγ_qper φ t := by
    simp only [coupledVanDerPolLimitGamma_def, Pi.add_apply, Matrix.cons_val_zero]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi,
      show φ 0 + Real.sqrt (1 + δ) * (t + 1) =
        φ 0 + Real.sqrt (1 + δ) + Real.sqrt (1 + δ) * t by ring]
  hγ_ode φ t := by
    set ρ := Real.sqrt (1 + δ)
    have hρ2 : ρ ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
    have hs1 := (hasDerivAt_sin_vdp 0 (2 * Real.pi) t).const_mul 2
    have hc1 := (hasDerivAt_cos_vdp 0 (2 * Real.pi) t).const_mul 2
    have hs2 := (hasDerivAt_sin_vdp (2 * Real.pi * φ 0) (2 * Real.pi * ρ) t).const_mul 2
    have hc2 := (hasDerivAt_cos_vdp (2 * Real.pi * φ 0) (2 * Real.pi * ρ) t).const_mul (2 * ρ)
    rw [show coupledVanDerPolLimitGamma δ φ = fun s ↦
        (2 * Real.sin (0 + 2 * Real.pi * s)) • qpE4 0 +
        (2 * Real.cos (0 + 2 * Real.pi * s)) • qpE4 1 +
        (2 * Real.sin (2 * Real.pi * φ 0 + 2 * Real.pi * ρ * s)) • qpE4 2 +
        (2 * ρ * Real.cos (2 * Real.pi * φ 0 + 2 * Real.pi * ρ * s)) • qpE4 3 from
      funext fun s ↦ by
        simp only [coupledVanDerPolLimitGamma_def, zero_add, ρ,
          show 2 * Real.pi * φ 0 + 2 * Real.pi * Real.sqrt (1 + δ) * s =
            2 * Real.pi * (φ 0 + Real.sqrt (1 + δ) * s) by ring]]
    refine ((((hs1.smul_const (qpE4 0)).add (hc1.smul_const (qpE4 1))).add
      (hs2.smul_const (qpE4 2))).add (hc2.smul_const (qpE4 3))).congr_deriv ?_
    rw [coupledVanDerPolDrift_def]
    ext i; fin_cases i <;>
      simp [qpE4, qpP4, zero_add,
        show 2 * Real.pi * φ 0 + 2 * Real.pi * ρ * t =
          2 * Real.pi * (φ 0 + Real.sqrt (1 + δ) * t) by dsimp [ρ]; ring]
    · ring
    · ring
    · dsimp [ρ]; ring
    · linear_combination (4 * Real.pi *
        Real.sin (2 * Real.pi * (φ 0 + Real.sqrt (1 + δ) * t))) * hρ2
  hγ_indep φ := by
    set ρ := Real.sqrt (1 + δ)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
    have hdt : deriv (coupledVanDerPolLimitGamma δ φ) 0 =
        (4 * Real.pi) • qpE4 0 + (4 * Real.pi * ρ * Real.cos (2 * Real.pi * φ 0)) • qpE4 2 +
          (-4 * Real.pi * ρ ^ 2 * Real.sin (2 * Real.pi * φ 0)) • qpE4 3 := by
      have hs1 := (hasDerivAt_sin_vdp 0 (2 * Real.pi) 0).const_mul 2
      have hc1 := (hasDerivAt_cos_vdp 0 (2 * Real.pi) 0).const_mul 2
      have hs2 := (hasDerivAt_sin_vdp (2 * Real.pi * φ 0) (2 * Real.pi * ρ) 0).const_mul 2
      have hc2 := (hasDerivAt_cos_vdp (2 * Real.pi * φ 0) (2 * Real.pi * ρ) 0).const_mul (2 * ρ)
      have hd : HasDerivAt (coupledVanDerPolLimitGamma δ φ)
          ((4 * Real.pi) • qpE4 0 + (4 * Real.pi * ρ * Real.cos (2 * Real.pi * φ 0)) • qpE4 2 +
            (-4 * Real.pi * ρ ^ 2 * Real.sin (2 * Real.pi * φ 0)) • qpE4 3) 0 := by
        rw [show coupledVanDerPolLimitGamma δ φ = fun s ↦
            (2 * Real.sin (0 + 2 * Real.pi * s)) • qpE4 0 +
            (2 * Real.cos (0 + 2 * Real.pi * s)) • qpE4 1 +
            (2 * Real.sin (2 * Real.pi * φ 0 + 2 * Real.pi * ρ * s)) • qpE4 2 +
            (2 * ρ * Real.cos (2 * Real.pi * φ 0 + 2 * Real.pi * ρ * s)) • qpE4 3 from
          funext fun s ↦ by
            simp only [coupledVanDerPolLimitGamma_def, zero_add, ρ,
              show 2 * Real.pi * φ 0 + 2 * Real.pi * Real.sqrt (1 + δ) * s =
                2 * Real.pi * (φ 0 + Real.sqrt (1 + δ) * s) by ring]]
        refine ((((hs1.smul_const (qpE4 0)).add (hc1.smul_const (qpE4 1))).add
          (hs2.smul_const (qpE4 2))).add (hc2.smul_const (qpE4 3))).congr_deriv ?_
        ext i; fin_cases i <;> simp [qpE4, Real.cos_zero, Real.sin_zero] <;> ring
      exact hd.deriv
    have hdφ : fderiv ℝ (fun ψ : Fin 1 → ℝ ↦ coupledVanDerPolLimitGamma δ ψ 0) φ
        (Pi.single 0 (1 : ℝ)) =
        (4 * Real.pi * Real.cos (2 * Real.pi * φ 0)) • qpE4 2 +
          (-4 * Real.pi * ρ * Real.sin (2 * Real.pi * φ 0)) • qpE4 3 := by
      let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
      have hang : HasFDerivAt (fun ψ : Fin 1 → ℝ ↦ 2 * Real.pi * p0 ψ)
          ((2 * Real.pi) • p0) φ := p0.hasFDerivAt.const_mul (2 * Real.pi)
      have hs : HasFDerivAt (fun ψ : Fin 1 → ℝ ↦ 2 * Real.sin (2 * Real.pi * p0 ψ))
          ((4 * Real.pi * Real.cos (2 * Real.pi * φ 0)) • p0) φ := by
        refine (((Real.hasDerivAt_sin (2 * Real.pi * p0 φ)).comp_hasFDerivAt φ hang).const_mul
          2).congr_fderiv ?_
        ext h; simp [p0, smul_eq_mul]; ring
      have hc : HasFDerivAt (fun ψ : Fin 1 → ℝ ↦ 2 * ρ * Real.cos (2 * Real.pi * p0 ψ))
          ((-4 * Real.pi * ρ * Real.sin (2 * Real.pi * φ 0)) • p0) φ := by
        refine (((Real.hasDerivAt_cos (2 * Real.pi * p0 φ)).comp_hasFDerivAt φ hang).const_mul
          (2 * ρ)).congr_fderiv ?_
        ext h; simp [p0, smul_eq_mul]; ring
      have hfd : HasFDerivAt (fun ψ : Fin 1 → ℝ ↦ coupledVanDerPolLimitGamma δ ψ 0)
          (((4 * Real.pi * Real.cos (2 * Real.pi * φ 0)) • p0).smulRight (qpE4 2) +
            ((-4 * Real.pi * ρ * Real.sin (2 * Real.pi * φ 0)) • p0).smulRight (qpE4 3)) φ := by
        rw [show (fun ψ : Fin 1 → ℝ ↦ coupledVanDerPolLimitGamma δ ψ 0) = fun ψ ↦
            ((2 * Real.sin 0) • qpE4 0 + (2 * Real.cos 0) • qpE4 1) +
            ((2 * Real.sin (2 * Real.pi * p0 ψ)) • qpE4 2 +
              (2 * ρ * Real.cos (2 * Real.pi * p0 ψ)) • qpE4 3) from funext fun ψ ↦ by
          simp only [coupledVanDerPolLimitGamma_def, mul_zero, add_zero, ρ, p0,
            ContinuousLinearMap.proj_apply]; abel]
        exact ((hasFDerivAt_const _ φ).add
          ((hs.smul_const (qpE4 2)).add (hc.smul_const (qpE4 3)))).congr_fderiv (zero_add _)
      rw [hfd.fderiv]
      simp [p0]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (∑ i : Fin 2, c i •
        Fin.cases (deriv (coupledVanDerPolLimitGamma δ φ) 0)
          (fun j : Fin 1 ↦ fderiv ℝ (fun ψ ↦ coupledVanDerPolLimitGamma δ ψ 0) φ
            (Pi.single j (1 : ℝ))) i) =
        c 0 • deriv (coupledVanDerPolLimitGamma δ φ) 0 +
          c 1 • fderiv ℝ (fun ψ ↦ coupledVanDerPolLimitGamma δ ψ 0) φ (Pi.single 0 (1 : ℝ)) :=
      Fin.sum_univ_two _
    rw [hsum, hdt, hdφ] at hc
    have hc0 : c 0 = 0 := by
      have hc0_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) hc
      simpa [qpE4, Real.pi_ne_zero] using hc0_eq
    rw [hc0, zero_smul, zero_add] at hc
    have hc2_or : c 1 = 0 ∨ Real.cos (2 * Real.pi * φ 0) = 0 := by
      simpa [qpE4, Real.pi_ne_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 2) hc
    have hc3_or : c 1 = 0 ∨ Real.sin (2 * Real.pi * φ 0) = 0 := by
      simpa [qpE4, Real.pi_ne_zero, hρ_pos.ne'] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 3) hc
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * φ 0)
    have hc1_zero : c 1 = 0 := by
      rcases hc2_or with hc1 | hcos0
      · exact hc1
      · rcases hc3_or with hc1 | hsin0
        · exact hc1
        · rw [hcos0, hsin0] at hcs; norm_num at hcs
    intro j; fin_cases j
    · exact hc0
    · exact hc1_zero

/-- Modulo-$\mathbb{Z}$ non-resonance of `coupledVanDerPolLimitTorus` whenever
$\rho = \sqrt{1 + \delta}$ is irrational (line 1086). -/
theorem isNonResonantModZ_coupledVanDerPolLimitTorus {δ : ℝ} (hδ : -1 < δ)
    (hirr : Irrational (Real.sqrt (1 + δ))) :
    UnitAddTorus.IsNonResonantModZ (coupledVanDerPolLimitTorus δ hδ).ρ := by
  rw [UnitAddTorus.isNonResonantModZ_iff]
  intro γ hγ m heq
  rw [Fin.sum_univ_one] at heq
  simp only [coupledVanDerPolLimitTorus, Matrix.cons_val_zero] at heq
  have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (by ext i; fin_cases i; exact h0)
  have hγ0_real : (γ 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hγ0
  have hrat : Real.sqrt (1 + δ) = ((m : ℚ) / (γ 0 : ℚ) : ℚ) := by
    push_cast
    exact eq_div_of_mul_eq hγ0_real (by linarith)
  exact hirr.ne_rat ((m : ℚ) / (γ 0 : ℚ)) hrat

end CoupledVanDerPolExample

end Papers.arxiv_2404_13429
