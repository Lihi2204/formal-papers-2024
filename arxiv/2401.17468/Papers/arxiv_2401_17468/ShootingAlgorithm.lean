module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Qiyao Peng, Cordula
   Reisch, "Studying wildfire fronts using advection-diffusion-reaction models",
   arXiv:2401.17468, https://arxiv.org/abs/2401.17468, DOI:
   https://doi.org/10.1007/978-3-031-86169-7_19. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17468.WaveDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4, Algorithm 1: Shooting Objective Functional and Ahead-of-Front Trajectory

This module formalizes the shooting ODE formulation in Section 4 (Algorithm 1) of *Studying
wildfire fronts using advection-diffusion-reaction models*
(`arXiv:2401.17468`):

1. Squared equilibrium residual $\delta_{\mathrm{eq}}(u, v, z)$ and the shooting objective
   functional $d_c = \inf_{\xi < 0} (u_c(\xi)^2 + (h z_c(\xi) - \gamma^{-1}(1 - v_c(\xi)))^2)$,
   its non-negativity, equilibrium characterization, and vanishing on heteroclinic trajectories.
2. Existence, boundary properties, and uniqueness of the closed-form ahead-of-front trajectory
   $(U_c(\xi), 1, z_c(\xi))$ on $[0, \infty)$ for constant diffusivity $K \equiv 1$.
-/

public section

namespace Papers.arxiv_2401_17468

open Filter Set Topology

/-! ### Section 4, Algorithm 1: Shooting ODE objective functional -/

/-- Non-negativity of the squared equilibrium residual $\delta_{\mathrm{eq}}(u, v, z) \ge 0$. -/
theorem equilibriumSqDist_nonneg (h γ u v z : ℝ) :
    0 ≤ equilibriumSqDist h γ u v z := by
  rw [equilibriumSqDist_def]
  positivity

/-- The squared distance $\delta_{\mathrm{eq}}(u, v, z)$ vanishes if and only if $(u, v, z)$ is
an equilibrium point of System (15) (`draft.tex:507–508`). -/
theorem equilibriumSqDist_eq_zero_iff {w c h γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (u v z : ℝ) :
    equilibriumSqDist h γ u v z = 0 ↔ IsODEEquilibrium w c h γ u v z := by
  rw [isODEEquilibrium_iff_def, equilibriumSqDist_def]
  constructor
  · intro h0
    have hu2 : u ^ 2 ≤ 0 := by linarith [sq_nonneg (h * z - γ⁻¹ * (1 - v))]
    have hu : u = 0 := sq_eq_zero_iff.mp (le_antisymm hu2 (sq_nonneg u))
    have hz2 : (h * z - γ⁻¹ * (1 - v)) ^ 2 = 0 := by
      rw [hu] at h0
      linarith
    have hrel : h * z = γ⁻¹ * (1 - v) := sub_eq_zero.mp (sq_eq_zero_iff.mp hz2)
    refine ⟨?_, by rw [hu]; ring, by rw [hu]; ring⟩
    rw [hu]
    calc (w - c) * 0 - c * h * z + c / γ * (1 - v)
        = -c * (h * z) + c / γ * (1 - v) := by ring
      _ = -c * (γ⁻¹ * (1 - v)) + c / γ * (1 - v) := by rw [hrel]
      _ = 0 := by field_simp [hγ]; ring
  · rintro ⟨h1, _, h3⟩
    have hu : u = 0 := neg_eq_zero.mp h3
    rw [hu] at h1 ⊢
    have hch : c * (h * z - γ⁻¹ * (1 - v)) = 0 := by
      calc c * (h * z - γ⁻¹ * (1 - v))
          = -((w - c) * 0 - c * h * z + c / γ * (1 - v)) := by field_simp [hγ]; ring
        _ = 0 := by rw [h1, neg_zero]
    have hrel : h * z - γ⁻¹ * (1 - v) = 0 := (mul_eq_zero.mp hch).resolve_left hc
    rw [hrel]
    ring

/-- The set of squared equilibrium residuals along $\xi < 0$ is bounded below by $0$. -/
theorem shootingDistance_bddBelow (h γ : ℝ) (U V z : ℝ → ℝ) :
    BddBelow ((fun ξ ↦ equilibriumSqDist h γ (U ξ) (V ξ) (z ξ)) '' Iio (0 : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ξ, _, rfl⟩
  exact equilibriumSqDist_nonneg h γ (U ξ) (V ξ) (z ξ)

/-- Non-negativity of the shooting objective functional: $d_c \ge 0$. -/
theorem shootingDistance_nonneg (h γ : ℝ) (U V z : ℝ → ℝ) :
    0 ≤ shootingDistance h γ U V z := by
  rw [shootingDistance_def]
  have hne : ((fun ξ ↦ equilibriumSqDist h γ (U ξ) (V ξ) (z ξ)) '' Iio (0 : ℝ)).Nonempty :=
    (nonempty_Iio (a := (0 : ℝ))).image _
  apply le_csInf hne
  rintro _ ⟨ξ, _, rfl⟩
  exact equilibriumSqDist_nonneg h γ (U ξ) (V ξ) (z ξ)

/-- For every $\xi < 0$, the shooting objective $d_c$ is bounded above by the squared
equilibrium distance at $\xi$. -/
theorem shootingDistance_le (h γ : ℝ) (U V z : ℝ → ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    shootingDistance h γ U V z ≤ equilibriumSqDist h γ (U ξ) (V ξ) (z ξ) := by
  rw [shootingDistance_def]
  exact csInf_le (shootingDistance_bddBelow h γ U V z)
    (Set.mem_image_of_mem (fun η ↦ equilibriumSqDist h γ (U η) (V η) (z η)) hξ)

/-- Exact heteroclinic solutions achieve $d_c = 0$ in Algorithm 1 (`draft.tex:506–509`):
if $(U, V, z)$ satisfies the downstream boundary condition
$(U(\xi), V(\xi), z(\xi)) \to (0, r, \frac{1}{\gamma h}(1 - r))$ as $\xi \to -\infty$ with
$h \ne 0$ and $\gamma \ne 0$, then $d_c = 0$. -/
theorem shootingDistance_eq_zero_of_boundary {h γ r : ℝ} (hh : h ≠ 0) (hγ : γ ≠ 0)
    {U V z : ℝ → ℝ}
    (hU_bot : Tendsto U atBot (𝓝 0))
    (hV_bot : Tendsto V atBot (𝓝 r))
    (hz_bot : Tendsto z atBot (𝓝 (1 / (γ * h) * (1 - r)))) :
    shootingDistance h γ U V z = 0 := by
  apply le_antisymm _ (shootingDistance_nonneg h γ U V z)
  have htend : Tendsto (fun ξ ↦ equilibriumSqDist h γ (U ξ) (V ξ) (z ξ)) atBot (𝓝 0) := by
    simp_rw [equilibriumSqDist_def]
    have h1 : Tendsto (fun ξ ↦ (U ξ) ^ 2) atBot (𝓝 (0 ^ 2)) := hU_bot.pow 2
    have h2 : Tendsto (fun ξ ↦ (h * z ξ - γ⁻¹ * (1 - V ξ)) ^ 2) atBot
        (𝓝 ((h * (1 / (γ * h) * (1 - r)) - γ⁻¹ * (1 - r)) ^ 2)) :=
      ((hz_bot.const_mul h).sub ((tendsto_const_nhds.sub hV_bot).const_mul γ⁻¹)).pow 2
    have hsum := h1.add h2
    have hzero : (0 : ℝ) ^ 2 + (h * (1 / (γ * h) * (1 - r)) - γ⁻¹ * (1 - r)) ^ 2 = 0 := by
      field_simp [hh, hγ]
      ring
    rwa [hzero] at hsum
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  have hev : ∀ᶠ ξ in atBot, equilibriumSqDist h γ (U ξ) (V ξ) (z ξ) < ε :=
    htend.eventually (gt_mem_nhds hε)
  have hneg : ∀ᶠ ξ : ℝ in atBot, ξ < 0 := eventually_lt_atBot (0 : ℝ)
  rcases (hev.and hneg).exists with ⟨ξ, hlt, hξ⟩
  exact (shootingDistance_le h γ U V z hξ).trans hlt.le

/-! ### Closed-form ahead-of-front shooting trajectory on $[0, \infty)$ for $K \equiv 1$ -/

/-- For any wind speed $w$, wave speed $c$, and positive convection coefficient $h > 0$, the
ahead-of-front decaying eigenvalue satisfies $\lambda_-(w, c, h) < 0$. -/
theorem aheadEigenvalue_neg (w c : ℝ) {h : ℝ} (hh : 0 < h) :
    aheadEigenvalue w c h < 0 := by
  rw [aheadEigenvalue_def]
  have hlt : (w - c) ^ 2 < (w - c) ^ 2 + 4 * h := by linarith
  have hsqrt : w - c < Real.sqrt ((w - c) ^ 2 + 4 * h) := by
    calc w - c ≤ |w - c| := le_abs_self (w - c)
      _ = Real.sqrt ((w - c) ^ 2) := (Real.sqrt_sq_eq_abs (w - c)).symm
      _ < Real.sqrt ((w - c) ^ 2 + 4 * h) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

/-- Characteristic quadratic equation satisfied by $\lambda_-(w, c, h)$ for $h > 0$:
$$\lambda_-(w, c, h)^2 - (w - c) \lambda_-(w, c, h) - h = 0.$$ -/
theorem aheadEigenvalue_char_eq (w c : ℝ) {h : ℝ} (hh : 0 < h) :
    (aheadEigenvalue w c h) ^ 2 - (w - c) * aheadEigenvalue w c h - h = 0 := by
  rw [aheadEigenvalue_def]
  have hnonneg : 0 ≤ (w - c) ^ 2 + 4 * h := by positivity
  have hsq : (Real.sqrt ((w - c) ^ 2 + 4 * h)) ^ 2 = (w - c) ^ 2 + 4 * h :=
    Real.sq_sqrt hnonneg
  calc (((w - c) - Real.sqrt ((w - c) ^ 2 + 4 * h)) / 2) ^ 2 -
        (w - c) * (((w - c) - Real.sqrt ((w - c) ^ 2 + 4 * h)) / 2) - h
      = ((Real.sqrt ((w - c) ^ 2 + 4 * h)) ^ 2 - ((w - c) ^ 2 + 4 * h)) / 4 := by ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- Intended-domain verification on $(0, \infty)$: for constant dimensionless diffusivity
$K \equiv 1$, $c \ne 0$, and $h > 0$, the closed-form trajectory
$(U_c(\xi), 1, z_c(\xi))$ is an exact smooth solution of the 3-component dynamical system
(Equation (15)) on the unburned half-line $\xi > 0$. -/
theorem aheadShootingProfile_solves_ODE_on_Ioi (w : ℝ) {c h : ℝ} (hc : c ≠ 0) (hh : 0 < h)
    (γ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    TravellingWaveODESystem w c h γ (fun _ ↦ 1)
      (aheadShootingU w c h) (fun _ ↦ 1) (aheadShootingZ w c h) ξ := by
  let lam := aheadEigenvalue w c h
  have hlam_neg : lam < 0 := aheadEigenvalue_neg w c hh
  have hlam_ne : lam ≠ 0 := hlam_neg.ne
  have hchar : lam ^ 2 - (w - c) * lam - h = 0 := aheadEigenvalue_char_eq w c hh
  have hU_deriv : HasDerivAt (aheadShootingU w c h) (lam * Real.exp (lam * ξ)) ξ := by
    have hfun : aheadShootingU w c h = fun η ↦ Real.exp (lam * η) :=
      funext fun η ↦ aheadShootingU_def w c h η
    rw [hfun]
    have h1 : HasDerivAt (fun η : ℝ ↦ lam * η) (lam * 1) ξ := (hasDerivAt_id ξ).const_mul lam
    convert h1.exp using 1
    ring
  have hz_deriv : HasDerivAt (aheadShootingZ w c h)
      ((-c * lam)⁻¹ * (lam * Real.exp (lam * ξ))) ξ := by
    have hfun : aheadShootingZ w c h = fun η ↦ (-c * lam)⁻¹ * aheadShootingU w c h η := by
      ext η
      rw [aheadShootingZ_def, aheadShootingU_def]
    rw [hfun]
    exact hU_deriv.const_mul (-c * lam)⁻¹
  rw [travellingWaveODESystem_iff, hU_deriv.deriv, hz_deriv.deriv, deriv_const,
    waveBurningIndicator_of_pos hξ, aheadShootingU_def, aheadShootingZ_def]
  refine ⟨?_, by ring, ?_⟩
  · have hrel : 1 * lam = (w - c) - c * h * (-c * lam)⁻¹ := by
      have h1 : lam * (-c * lam) = ((w - c) * lam + h) * (-c) := by
        calc lam * (-c * lam) =
              -c * (lam ^ 2 - (w - c) * lam - h) + ((w - c) * lam + h) * (-c) := by ring
          _ = ((w - c) * lam + h) * (-c) := by rw [hchar]; ring
      calc 1 * lam = (lam * (-c * lam)) * (-c * lam)⁻¹ := by field_simp [hc, hlam_ne]
        _ = (((w - c) * lam + h) * (-c)) * (-c * lam)⁻¹ := by rw [h1]
        _ = (w - c) - c * h * (-c * lam)⁻¹ := by field_simp [hc, hlam_ne]; ring
    calc 1 * (lam * Real.exp (lam * ξ))
        = (1 * lam) * Real.exp (lam * ξ) := by ring
      _ = ((w - c) - c * h * (-c * lam)⁻¹) * Real.exp (lam * ξ) := by rw [hrel]
      _ = (w - c) * Real.exp (lam * ξ) -
            c * h * ((-c * lam)⁻¹ * Real.exp (lam * ξ)) + c / γ * (1 - 1) := by ring
  · dsimp [lam] at hlam_ne ⊢
    field_simp [hc, hlam_ne]

/-- The closed-form ahead-of-front shooting trajectory $(U_c, 1, z_c)$ satisfies all boundary
and phase conditions of Equations (11) and (16) on $[0, \infty)$, as well as $z_c(0) > 0$ when
$c > 0$. -/
theorem aheadShootingProfile_boundary_props (w : ℝ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    aheadShootingU w c h 0 = 1 ∧
    (∀ ξ > 0, 0 < aheadShootingU w c h ξ ∧ aheadShootingU w c h ξ < 1) ∧
    0 < aheadShootingZ w c h 0 ∧
    Tendsto (aheadShootingU w c h) atTop (𝓝 0) ∧
    Tendsto (aheadShootingZ w c h) atTop (𝓝 0) := by
  have hlam : aheadEigenvalue w c h < 0 := aheadEigenvalue_neg w c hh
  have hU_fun : aheadShootingU w c h = fun ξ ↦ Real.exp (aheadEigenvalue w c h * ξ) :=
    funext fun ξ ↦ aheadShootingU_def w c h ξ
  have hU_top : Tendsto (aheadShootingU w c h) atTop (𝓝 0) := by
    rw [hU_fun]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam)
  refine ⟨by simp [aheadShootingU_def], fun ξ hξ ↦ ⟨?_, ?_⟩, ?_, hU_top, ?_⟩
  · rw [aheadShootingU_def]
    exact Real.exp_pos _
  · rw [aheadShootingU_def, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos hlam hξ
  · rw [aheadShootingZ_def]
    simp only [mul_zero, Real.exp_zero, mul_one, inv_pos]
    have : 0 < -aheadEigenvalue w c h := neg_pos.mpr hlam
    linarith [mul_pos hc this]
  · have hz_eq : aheadShootingZ w c h =
        fun ξ ↦ (-c * aheadEigenvalue w c h)⁻¹ * aheadShootingU w c h ξ := by
      ext ξ
      rw [aheadShootingZ_def, aheadShootingU_def]
    rw [hz_eq]
    simpa using hU_top.const_mul (-c * aheadEigenvalue w c h)⁻¹

/-- Uniqueness of the Algorithm 1 ahead-of-front trajectory on $[0, \infty)$ for $K \equiv 1$
(`draft.tex:506–507`): any continuous solution $(U, z)$ on $[0, \infty)$ of the ahead-of-front
linear ODE system $U' = (w - c)U - c h z$, $z' = -U / c$ on $(0, \infty)$ with $U(0) = 1$
and $(U(\xi), z(\xi)) \to (0, 0)$ as $\xi \to +\infty$ coincides identically with
$(U_c(\xi), z_c(\xi))$ for all $\xi \ge 0$. -/
theorem aheadShootingProfile_unique_on_Ici {w c h : ℝ} (hc : c ≠ 0) (hh : 0 < h)
    {U z : ℝ → ℝ}
    (hU0 : U 0 = 1)
    (hU_cont : ContinuousOn U (Ici 0))
    (hz_cont : ContinuousOn z (Ici 0))
    (hU_deriv : ∀ ξ > 0, HasDerivAt U ((w - c) * U ξ - c * h * z ξ) ξ)
    (hz_deriv : ∀ ξ > 0, HasDerivAt z (-U ξ / c) ξ)
    (hU_top : Tendsto U atTop (𝓝 0))
    (hz_top : Tendsto z atTop (𝓝 0)) :
    ∀ ξ ≥ 0, U ξ = aheadShootingU w c h ξ ∧ z ξ = aheadShootingZ w c h ξ := by
  let lam := aheadEigenvalue w c h
  let lamPos := ((w - c) + Real.sqrt ((w - c) ^ 2 + 4 * h)) / 2
  have hlam_char : lam ^ 2 - (w - c) * lam - h = 0 := aheadEigenvalue_char_eq w c hh
  have hsum : lam + lamPos = w - c := by
    dsimp [lam, lamPos]
    rw [aheadEigenvalue_def]
    ring
  have hprod : lam * lamPos = -h := by
    calc lam * lamPos = lam * ((w - c) - lam) := by
          have : lamPos = (w - c) - lam := by linarith
          rw [this]
      _ = -(lam ^ 2 - (w - c) * lam - h) - h := by ring
      _ = -h := by rw [hlam_char]; ring
  have hlamPos_pos : 0 < lamPos := by
    dsimp [lamPos]
    have hlt : (w - c) ^ 2 < (w - c) ^ 2 + 4 * h := by linarith
    have hsqrt : -(w - c) < Real.sqrt ((w - c) ^ 2 + 4 * h) := by
      calc -(w - c) ≤ |-(w - c)| := le_abs_self _
        _ = Real.sqrt ((w - c) ^ 2) := by
            rw [Real.sqrt_sq_eq_abs, abs_neg]
        _ < Real.sqrt ((w - c) ^ 2 + 4 * h) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    linarith
  let y : ℝ → ℝ := fun ξ ↦ (w - c - lam) * U ξ - c * h * z ξ
  have hy_cont : ContinuousOn y (Ici 0) :=
    (continuousOn_const.mul hU_cont).sub (continuousOn_const.mul hz_cont)
  have hy_deriv : ∀ ξ > 0, HasDerivAt y (lamPos * y ξ) ξ := by
    intro ξ hξ
    have h1 := ((hU_deriv ξ hξ).const_mul (w - c - lam)).sub ((hz_deriv ξ hξ).const_mul (c * h))
    convert h1 using 1
    dsimp [y]
    have hcoeff1 : (w - c - lam) * (w - c) - c * h * (-1 / c) = lamPos * (w - c - lam) := by
      have hwc : w - c - lam = lamPos := by linarith
      rw [hwc]
      calc lamPos * (w - c) - c * h * (-1 / c) = lamPos * (lam + lamPos) + h := by
            rw [hsum]
            field_simp [hc]
            ring
        _ = lamPos * lamPos + (lam * lamPos + h) := by ring
        _ = lamPos * lamPos := by rw [hprod]; ring
    have hcoeff2 : (w - c - lam) * (-(c * h)) = lamPos * (-(c * h)) := by
      have hwc : w - c - lam = lamPos := by linarith
      rw [hwc]
    calc lamPos * ((w - c - lam) * U ξ - c * h * z ξ)
        = (lamPos * (w - c - lam)) * U ξ + (lamPos * (-(c * h))) * z ξ := by ring
      _ = ((w - c - lam) * (w - c) - c * h * (-1 / c)) * U ξ +
            ((w - c - lam) * (-(c * h))) * z ξ := by rw [hcoeff1, hcoeff2]
      _ = (w - c - lam) * ((w - c) * U ξ - c * h * z ξ) - c * h * (-U ξ / c) := by
            field_simp [hc]
            ring
  have hy_top : Tendsto y atTop (𝓝 0) := by
    have h0 : (w - c - lam) * 0 - c * h * 0 = 0 := by ring
    rw [← h0]
    exact (hU_top.const_mul (w - c - lam)).sub (hz_top.const_mul (c * h))
  let g : ℝ → ℝ := fun ξ ↦ Real.exp (-lamPos * ξ) * y ξ
  have hg_const : ∀ a b : ℝ, 0 < a → a ≤ b → g b = g a := by
    intro a b ha hab
    have hg_cont : ContinuousOn g (Icc a b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha.le)))
    have hg_right : ∀ ξ ∈ Ico a b, HasDerivWithinAt g 0 (Ici ξ) ξ := by
      intro ξ hξ
      have hξ_pos : 0 < ξ := lt_of_lt_of_le ha hξ.1
      have hexp : HasDerivAt (fun η : ℝ ↦ Real.exp (-lamPos * η))
          (-lamPos * Real.exp (-lamPos * ξ)) ξ := by
        have hlin : HasDerivAt (fun η : ℝ ↦ -lamPos * η) (-lamPos * 1) ξ :=
          (hasDerivAt_id ξ).const_mul (-lamPos)
        convert hlin.exp using 1
        ring
      have hprod' := hexp.mul (hy_deriv ξ hξ_pos)
      have hzero : (-lamPos * Real.exp (-lamPos * ξ)) * y ξ +
          Real.exp (-lamPos * ξ) * (lamPos * y ξ) = 0 := by ring
      rw [hzero] at hprod'
      exact hprod'.hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hg_cont hg_right b (right_mem_Icc.mpr hab)
  have hy_zero_pos : ∀ ξ > 0, y ξ = 0 := by
    intro ξ hξ
    by_contra hy_ne
    have hgξ_ne : g ξ ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' hy_ne
    have hy_eq : ∀ η ≥ ξ, y η = g ξ * Real.exp (lamPos * η) := by
      intro η hη
      have hgb : g η = g ξ := hg_const ξ η hξ hη
      dsimp [g] at hgb ⊢
      calc y η = y η * (Real.exp (-lamPos * η) * Real.exp (lamPos * η)) := by
            rw [← Real.exp_add, show -lamPos * η + lamPos * η = 0 by ring, Real.exp_zero, mul_one]
        _ = (Real.exp (-lamPos * η) * y η) * Real.exp (lamPos * η) := by ring
        _ = (Real.exp (-lamPos * ξ) * y ξ) * Real.exp (lamPos * η) := by rw [hgb]
    have habs_top : Tendsto (fun η ↦ |y η|) atTop atTop := by
      have hev : (fun η ↦ |y η|) =ᶠ[atTop] fun η ↦ |g ξ| * Real.exp (lamPos * η) := by
        filter_upwards [eventually_ge_atTop ξ] with η hη
        rw [hy_eq η hη, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine Tendsto.congr' hev.symm ?_
      exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlamPos_pos)).const_mul_atTop
        (abs_pos.mpr hgξ_ne)
    have habs_zero : Tendsto (fun η ↦ |y η|) atTop (𝓝 0) := by
      simpa using hy_top.abs
    exact not_tendsto_atTop_of_tendsto_nhds habs_zero habs_top
  have hy_zero : ∀ ξ ≥ 0, y ξ = 0 := by
    intro ξ hξ
    rcases lt_or_eq_of_le hξ with hpos | rfl
    · exact hy_zero_pos ξ hpos
    · have ht1 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 (y 0)) :=
        (hy_cont.continuousWithinAt self_mem_Ici).mono_left
          (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
      have ht2 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun η hη ↦ (hy_zero_pos η hη).symm)
      exact tendsto_nhds_unique ht1 ht2
  let wU : ℝ → ℝ := fun ξ ↦ Real.exp (-lam * ξ) * U ξ
  have hwU_cont : ContinuousOn wU (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hU_cont
  have hwU_eq_of_pos : ∀ ε ξ : ℝ, 0 < ε → ε ≤ ξ → wU ξ = wU ε := by
    intro ε ξ hε hεξ
    have hwU_right : ∀ η ∈ Ico ε ξ, HasDerivWithinAt wU 0 (Ici η) η := by
      intro η hη
      have hη_pos : 0 < η := lt_of_lt_of_le hε hη.1
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * η)) η := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam * 1) η :=
          (hasDerivAt_id η).const_mul (-lam)
        convert hlin.exp using 1
        ring
      have hU' : HasDerivAt U (lam * U η) η := by
        have hyη := hy_zero η hη_pos.le
        dsimp [y] at hyη
        have hode : (w - c) * U η - c * h * z η = lam * U η := by linarith
        simpa [hode] using hU_deriv η hη_pos
      have hprod' := hexp.mul hU'
      have hzero : (-lam * Real.exp (-lam * η)) * U η +
          Real.exp (-lam * η) * (lam * U η) = 0 := by ring
      rw [hzero] at hprod'
      exact hprod'.hasDerivWithinAt
    exact constant_of_has_deriv_right_zero
      (hwU_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hε.le)))
      hwU_right ξ (right_mem_Icc.mpr hεξ)
  have hwU0 : wU 0 = 1 := by
    dsimp [wU]
    rw [mul_zero, Real.exp_zero, one_mul, hU0]
  have hwU_const : ∀ ξ ≥ 0, wU ξ = 1 := by
    intro ξ hξ
    rcases lt_or_eq_of_le hξ with hpos | rfl
    · have ht1 : Tendsto wU (𝓝[>] (0 : ℝ)) (𝓝 (wU 0)) :=
        (hwU_cont.continuousWithinAt self_mem_Ici).mono_left
          (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
      have hev : (fun _ ↦ wU ξ) =ᶠ[𝓝[>] (0 : ℝ)] wU := by
        filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
        exact hwU_eq_of_pos ε ξ hε.1 hε.2.le
      have ht2 : Tendsto wU (𝓝[>] (0 : ℝ)) (𝓝 (wU ξ)) :=
        tendsto_const_nhds.congr' hev
      exact (tendsto_nhds_unique ht2 ht1).trans hwU0
    · exact hwU0
  intro ξ hξ
  have hUξ : U ξ = aheadShootingU w c h ξ := by
    rw [aheadShootingU_def]
    have hw := hwU_const ξ hξ
    dsimp [wU] at hw
    calc U ξ = U ξ * (Real.exp (-lam * ξ) * Real.exp (lam * ξ)) := by
          rw [← Real.exp_add, show -lam * ξ + lam * ξ = 0 by ring, Real.exp_zero, mul_one]
      _ = (Real.exp (-lam * ξ) * U ξ) * Real.exp (lam * ξ) := by ring
      _ = 1 * Real.exp (lam * ξ) := by rw [hw]
      _ = Real.exp (lam * ξ) := one_mul _
  refine ⟨hUξ, ?_⟩
  have hyξ := hy_zero ξ hξ
  dsimp [y] at hyξ
  have hlam_ne : lam ≠ 0 := (aheadEigenvalue_neg w c hh).ne
  have hwc_lam : w - c - lam = -h / lam := by
    calc w - c - lam = -(lam ^ 2 - (w - c) * lam - h) / lam - h / lam := by
          field_simp [hlam_ne]
          ring
      _ = -h / lam := by rw [hlam_char]; ring
  rw [hwc_lam, hUξ, aheadShootingU_def] at hyξ
  rw [aheadShootingZ_def]
  have hcz : c * h * z ξ = (-h / lam) * Real.exp (lam * ξ) := by linarith
  calc z ξ = (c * h * z ξ) / (c * h) := by field_simp [hc, hh.ne']
    _ = ((-h / lam) * Real.exp (lam * ξ)) / (c * h) := by rw [hcz]
    _ = (-c * lam)⁻¹ * Real.exp (lam * ξ) := by field_simp [hc, hh.ne', hlam_ne]

end Papers.arxiv_2401_17468
