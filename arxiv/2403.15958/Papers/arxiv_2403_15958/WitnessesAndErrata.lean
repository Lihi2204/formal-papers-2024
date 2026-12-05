module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Emmanuel Witrant, "Convection-Enabled Boundary Control of a 2D Channel Flow",
   arXiv:2403.15958 (v1), https://arxiv.org/abs/2403.15958. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15958.MainTheorem

/-!
# Section IV Parameters, Channel Error Witnesses, Strong Solutions, and Errata

This module formalizes the concrete parameter instantiations, smooth 2D divergence-free channel
error witnesses, time-dependent strong channel solution witness, closed-loop Theorem 1
non-vacuity, and source discrepancy analyses for Mohamed Camil Belhadjoudja, Miroslav Krstic,
and Emmanuel Witrant, *"Convection-Enabled Boundary Control of a 2D Channel Flow"*
(`arXiv:2403.15958v1`), under standard Lean axioms:

1. **Section IV numerical example instantiation**: Reynolds number $R = 5 \times 10^4 > 5772$,
   channel dimensions $L_x = L_y = 1$, equilibrium pressure gradient $a = 4 / R$ and offset
   $b = 0$, decay gain $\alpha = 1$, and Example 1 spatial profile parameters $\theta = 1$,
   $\epsilon = 1 / 3$, with verification of `IsAdmissibleSpatialProfile`, exact cubic mean $1 / 4$,
   and stationary Poiseuille Navier-Stokes equilibrium.
2. **Smooth polynomial spatial actuation profile and 2D divergence-free error state witness**:
   a smooth polynomial profile $F(x) = 1 - 30 x^2 (1 - x)^2$ (`polyProfileF`) on $[0, 1]$
   satisfying `IsAdmissibleSpatialProfile 1 polyProfileF` with $\int_0^1 F(x)\,dx = 0$ and
   $\int_0^1 F(x)^3\,dx = 38 / 1001$, paired with a smooth 2D divergence-free velocity and
   pressure deviation state `(polyErrorU, polyErrorV, polyErrorP)` satisfying
   `IsErrorSpatialState` for every control amplitude $\psi \in \mathbb{R}$ and having strictly
   positive $L^2$ kinetic energy $E = (701 / 5390)\,\psi^2 > 0$ whenever $\psi \neq 0$.
3. **Closed-loop witness and Errata Item 1 (`\eqref{pPsi}` / `\eqref{edot_ineq2}`)**: on the full
   2D energy derivative `energyRateRHS2D` with `polyProfileF`, $a = 0$, $p = 0$, and $R \ge 50000$
   (including the Section IV value $R = 50000$), an explicit viscous dissipation bound $\le 1143$
   shows that the sign-consistent law `feedbackPsiState2D` ($\psi = -1$) satisfies
   `energyRateRHS2D ≤ -α E < 0`, whereas the printed law `feedbackPsiPrintedState2D` ($\psi = +1$)
   yields `0 < energyRateRHS2D`, violating both `\eqref{edot_ineq2}` and `≤ -α E`.
4. **Time-dependent strong channel solution and joint Theorem 1 non-vacuity**: the exact decaying
   Navier-Stokes shear mode `(decayModeU, decayModeV, decayModeP)` around Poiseuille flow
   inhabits `IsStrongChannelSolution` with strictly positive decaying energy $E(t) > 0$, and the
   stationary Poiseuille equilibrium jointly inhabits `IsStrongChannelSolution`, the closed-loop
   feedback law `feedbackPsiState2D`, and `IsExponentiallyStabilized`.
5. **Errata Item 2 (`\eqref{f_def}`)**: for $L_x = 1$, $\theta = 1$, and
   $\epsilon = 3 / 4 \in (0, L_x) \setminus \{L_x / 2, L_x / 4\}$, the middle interval
   $[\epsilon, L_x - \epsilon)$ is empty and $\int_0^1 F(x)\,dx = 1 / 3 \neq 0$, showing that
   admissibility of Example 1 requires the sharp range $\epsilon \in (0, L_x / 2) \setminus
   \{L_x / 4\}$.
-/

public section

namespace Papers.arxiv_2403_15958

open MeasureTheory Set Filter intervalIntegral
open scoped ContDiff Gradient Laplacian InnerProductSpace Topology

/-! ### Section IV: Numerical Example Parameters and Admissibility Verification -/

/-- Supercritical Reynolds number $R = 5 \times 10^4$ from the Section IV numerical simulation. -/
def simReynolds : ℝ := 50000

/-- Streamwise channel length $L_x = 1$ from Section IV. -/
def simLx : ℝ := 1

/-- Wall-normal channel height $L_y = 1$ from Section IV. -/
def simLy : ℝ := 1

/-- Equilibrium streamwise pressure gradient $a = 4 / R = 4 / 50000$ from Section IV. -/
noncomputable def simPressureGrad : ℝ := 4 / 50000

/-- Equilibrium pressure offset $b = 0$ from Section IV. -/
def simPressureOffset : ℝ := 0

/-- Desired exponential decay rate $\alpha = 1$ from Section IV. -/
def simAlpha : ℝ := 1

/-- Spatial profile amplitude parameter $\theta = 1$ from Section IV. -/
def simTheta : ℝ := 1

/-- Spatial profile step width $\epsilon = 1 / 3$ from Section IV. -/
noncomputable def simEpsilon : ℝ := 1 / 3

/-- The Section IV simulation Reynolds number $R = 50000$ exceeds the linear instability threshold
$R_{\mathrm{crit}} = 5772$. -/
theorem simReynolds_gt_critical : (5772 : ℝ) < simReynolds := by
  norm_num [simReynolds]

/-- The Example 1 spatial actuation profile instantiated with the Section IV parameters
$(L_x, \theta, \epsilon) = (1, 1, 1 / 3)$ satisfies `IsAdmissibleSpatialProfile`. -/
theorem isAdmissibleSpatialProfile_sim :
    IsAdmissibleSpatialProfile simLx (exampleProfileF simLx simTheta simEpsilon) := by
  apply isAdmissibleSpatialProfile_exampleProfileF
  · norm_num [simTheta]
  · norm_num [simEpsilon]
  · norm_num [simEpsilon, simLx]
  · norm_num [simEpsilon, simLx]

/-- For the Section IV simulation parameters $(L_x, \theta, \epsilon) = (1, 1, 1 / 3)$, the spatial
cubic mean $\int_0^{L_x} F(x)^3\,dx$ of `exampleProfileF` equals $1 / 4$. -/
theorem integral_exampleProfileF_sim_cube :
    (∫ x in (0 : ℝ)..simLx, exampleProfileF simLx simTheta simEpsilon x ^ 3) = 1 / 4 := by
  rw [integral_exampleProfileF_cube (by norm_num [simEpsilon]) (by norm_num [simEpsilon, simLx])]
  norm_num [simLx, simTheta, simEpsilon]

/-- The Poiseuille equilibrium with Section IV parameters satisfies the physical channel boundary
conditions for zero boundary actuation $\psi = 0$. -/
theorem isChannelBoundaryState_sim_poiseuille :
    IsChannelBoundaryState simLx simLy simPressureGrad
      (exampleProfileF simLx simTheta simEpsilon) 0
      (fun _ y ↦ poiseuilleU simReynolds simPressureGrad simLy y)
      (fun _ _ ↦ poiseuilleV)
      (fun x _ ↦ poiseuilleP simPressureGrad simPressureOffset x) :=
  isChannelBoundaryState_poiseuille
    simLx simLy simReynolds simPressureGrad simPressureOffset _

/-- The Poiseuille equilibrium with Section IV parameters satisfies the 2D incompressible
Navier-Stokes equations at every point $(x, y, t)$. -/
theorem isNavierStokesAt_sim_poiseuille (x y t : ℝ) :
    IsNavierStokesAt simReynolds
      (fun _ y' _ ↦ poiseuilleU simReynolds simPressureGrad simLy y')
      (fun _ _ _ ↦ poiseuilleV)
      (fun x' _ _ ↦ poiseuilleP simPressureGrad simPressureOffset x') x y t :=
  isNavierStokesAt_poiseuille (by norm_num [simReynolds])
    simPressureGrad simPressureOffset simLy x y t

/-! ### Smooth Polynomial Admissible Spatial Actuation Profile on $[0, 1]$ -/

private lemma hasDerivAt_const_mul_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ c * x' ^ n) (c * ((n : ℝ) * x ^ (n - 1))) x :=
  (hasDerivAt_pow n x).const_mul c

private lemma hasDerivAt_poly_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : ∀ t, f t = g t) (hf' : g' = f') :
    HasDerivAt f f' x := by
  rw [show f = g from funext hf, ← hf']
  exact hg

/-- Polynomial antiderivative $\Phi_F(x) = x - 10 x^3 + 15 x^4 - 6 x^5$ of `polyProfileF`, vanishing
at both endpoints $x = 0$ and $x = 1$. -/
def polyProfileAntideriv (x : ℝ) : ℝ :=
  x - 10 * x ^ 3 + 15 * x ^ 4 - 6 * x ^ 5

/-- Smooth polynomial spatial actuation profile $F(x) = 1 - 30 x^2 (1 - x)^2$ on $[0, 1]$. -/
def polyProfileF (x : ℝ) : ℝ :=
  1 - 30 * x ^ 2 * (1 - x) ^ 2

@[simp]
theorem polyProfileAntideriv_zero : polyProfileAntideriv 0 = 0 := by
  norm_num [polyProfileAntideriv]

@[simp]
theorem polyProfileAntideriv_one : polyProfileAntideriv 1 = 0 := by
  norm_num [polyProfileAntideriv]

/-- The derivative of `polyProfileAntideriv` is `polyProfileF`. -/
theorem hasDerivAt_polyProfileAntideriv (x : ℝ) :
    HasDerivAt polyProfileAntideriv (polyProfileF x) x := by
  unfold polyProfileAntideriv polyProfileF
  let d := fun c n ↦ hasDerivAt_const_mul_pow c n x
  exact hasDerivAt_poly_eq
    ((((hasDerivAt_id x).sub (d 10 3)).add (d 15 4)).sub (d 6 5))
    (fun _ ↦ rfl) (by norm_num; ring)

@[simp]
theorem deriv_polyProfileAntideriv (x : ℝ) :
    deriv polyProfileAntideriv x = polyProfileF x :=
  (hasDerivAt_polyProfileAntideriv x).deriv

theorem differentiable_polyProfileAntideriv : Differentiable ℝ polyProfileAntideriv :=
  fun x ↦ (hasDerivAt_polyProfileAntideriv x).differentiableAt

theorem continuous_polyProfileAntideriv : Continuous polyProfileAntideriv :=
  differentiable_polyProfileAntideriv.continuous

theorem continuous_polyProfileF : Continuous polyProfileF := by
  unfold polyProfileF; fun_prop

theorem polyProfileF_zero_eq_one : polyProfileF 0 = polyProfileF 1 := by
  norm_num [polyProfileF]

/-- Exact first derivative $F'(x) = -60 x + 180 x^2 - 120 x^3$ of `polyProfileF`. -/
theorem hasDerivAt_polyProfileF (x : ℝ) :
    HasDerivAt polyProfileF (-60 * x + 180 * x ^ 2 - 120 * x ^ 3) x := by
  unfold polyProfileF
  let d := fun c n ↦ hasDerivAt_const_mul_pow c n x
  exact hasDerivAt_poly_eq
    ((((hasDerivAt_const x (1 : ℝ)).sub (d 30 2)).add (d 60 3)).sub (d 30 4))
    (fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring) (by norm_num; ring)

@[simp]
theorem deriv_polyProfileF (x : ℝ) :
    deriv polyProfileF x = -60 * x + 180 * x ^ 2 - 120 * x ^ 3 :=
  (hasDerivAt_polyProfileF x).deriv

theorem differentiable_polyProfileF : Differentiable ℝ polyProfileF :=
  fun x ↦ (hasDerivAt_polyProfileF x).differentiableAt

theorem deriv_polyProfileF_zero_eq_one : deriv polyProfileF 0 = deriv polyProfileF 1 := by
  simp [deriv_polyProfileF]; norm_num

/-- Exact second derivative $F''(x) = -60 + 360 x - 360 x^2$ of `polyProfileF`. -/
theorem hasDerivAt_deriv_polyProfileF (x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ -60 * x' + 180 * x' ^ 2 - 120 * x' ^ 3)
      (-60 + 360 * x - 360 * x ^ 2) x := by
  let d := fun c n ↦ hasDerivAt_const_mul_pow c n x
  exact hasDerivAt_poly_eq
    ((((hasDerivAt_id x).const_mul (-60)).add (d 180 2)).sub (d 120 3))
    (fun _ ↦ rfl) (by norm_num; ring)

/-- The smooth polynomial profile `polyProfileF` has zero spatial mean on $[0, 1]$. -/
theorem integral_polyProfileF_eq_zero :
    (∫ x in (0 : ℝ)..1, polyProfileF x) = 0 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt polyProfileAntideriv (polyProfileF x) x :=
    fun x _ ↦ hasDerivAt_polyProfileAntideriv x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_polyProfileF.intervalIntegrable 0 1),
    polyProfileAntideriv_one, polyProfileAntideriv_zero, sub_self]

/-- Polynomial antiderivative of `(polyProfileF x) ^ 3` on $\mathbb{R}$. -/
noncomputable def polyProfileFCubeAntideriv (x : ℝ) : ℝ :=
  x - 30 * x ^ 3 + 45 * x ^ 4 + 522 * x ^ 5 - 1800 * x ^ 6 - (10800 / 7) * x ^ 7 +
    18900 * x ^ 8 - 44700 * x ^ 9 + 54000 * x ^ 10 - (405000 / 11) * x ^ 11 +
    13500 * x ^ 12 - (27000 / 13) * x ^ 13

theorem hasDerivAt_polyProfileFCubeAntideriv (x : ℝ) :
    HasDerivAt polyProfileFCubeAntideriv (polyProfileF x ^ 3) x := by
  unfold polyProfileFCubeAntideriv polyProfileF
  let d := fun c n ↦ hasDerivAt_const_mul_pow c n x
  exact hasDerivAt_poly_eq
    ((((((((((((hasDerivAt_id x).sub (d 30 3)).add (d 45 4)).add (d 522 5)).sub
      (d 1800 6)).sub (d (10800 / 7) 7)).add (d 18900 8)).sub (d 44700 9)).add
      (d 54000 10)).sub (d (405000 / 11) 11)).add (d 13500 12)).sub (d (27000 / 13) 13))
    (fun _ ↦ rfl) (by norm_num; ring)

/-- The spatial cubic mean of `polyProfileF` on $[0, 1]$ equals $38 / 1001$. -/
theorem integral_polyProfileF_cube :
    (∫ x in (0 : ℝ)..1, polyProfileF x ^ 3) = 38 / 1001 := by
  have hderiv :
      ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt polyProfileFCubeAntideriv (polyProfileF x ^ 3) x :=
    fun x _ ↦ hasDerivAt_polyProfileFCubeAntideriv x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_polyProfileF.pow 3).intervalIntegrable 0 1)]
  norm_num [polyProfileFCubeAntideriv]

/-- The smooth polynomial profile `polyProfileF` satisfies `IsAdmissibleSpatialProfile 1`. -/
theorem isAdmissibleSpatialProfile_polyProfileF :
    IsAdmissibleSpatialProfile 1 polyProfileF where
  periodic_val := polyProfileF_zero_eq_one
  periodic_deriv := deriv_polyProfileF_zero_eq_one
  integrable_F := continuous_polyProfileF.intervalIntegrable 0 1
  mean_zero := integral_polyProfileF_eq_zero
  cubic_mean_ne_zero := by
    rw [integral_polyProfileF_cube]
    norm_num

/-! ### Smooth 2D Polynomial Divergence-Free Channel Error State Witness -/

/-- Wall-normal Hermite cubic profile $G(y) = 1 - 6 y^2 + 4 y^3$ satisfying $G(0) = 1$,
$G(1) = -1$, and $G'(0) = G'(1) = 0$. -/
def wallProfileG (y : ℝ) : ℝ :=
  1 - 6 * y ^ 2 + 4 * y ^ 3

/-- First derivative $G'(y) = -12 y + 12 y^2$ of the wall-normal profile `wallProfileG`. -/
def wallProfileGDeriv (y : ℝ) : ℝ :=
  -12 * y + 12 * y ^ 2

@[simp]
theorem wallProfileG_zero : wallProfileG 0 = 1 := by
  norm_num [wallProfileG]

@[simp]
theorem wallProfileG_one : wallProfileG 1 = -1 := by
  norm_num [wallProfileG]

@[simp]
theorem wallProfileGDeriv_zero : wallProfileGDeriv 0 = 0 := by
  norm_num [wallProfileGDeriv]

@[simp]
theorem wallProfileGDeriv_one : wallProfileGDeriv 1 = 0 := by
  norm_num [wallProfileGDeriv]

theorem hasDerivAt_wallProfileG (y : ℝ) :
    HasDerivAt wallProfileG (wallProfileGDeriv y) y := by
  unfold wallProfileG wallProfileGDeriv
  let d := fun c n ↦ hasDerivAt_const_mul_pow c n y
  exact hasDerivAt_poly_eq (((hasDerivAt_const y (1 : ℝ)).sub (d 6 2)).add (d 4 3))
    (fun _ ↦ rfl) (by norm_num; ring)

@[simp]
theorem deriv_wallProfileG (y : ℝ) :
    deriv wallProfileG y = wallProfileGDeriv y :=
  (hasDerivAt_wallProfileG y).deriv

theorem differentiable_wallProfileG : Differentiable ℝ wallProfileG :=
  fun y ↦ (hasDerivAt_wallProfileG y).differentiableAt

theorem continuous_wallProfileG : Continuous wallProfileG :=
  differentiable_wallProfileG.continuous

theorem hasDerivAt_wallProfileGDeriv (y : ℝ) :
    HasDerivAt wallProfileGDeriv (-12 + 24 * y) y := by
  unfold wallProfileGDeriv
  exact hasDerivAt_poly_eq
    (((hasDerivAt_id y).const_mul (-12)).add (hasDerivAt_const_mul_pow 12 2 y))
    (fun _ ↦ rfl) (by norm_num; ring)

@[simp]
theorem deriv_wallProfileGDeriv (y : ℝ) :
    deriv wallProfileGDeriv y = -12 + 24 * y :=
  (hasDerivAt_wallProfileGDeriv y).deriv

theorem differentiable_wallProfileGDeriv : Differentiable ℝ wallProfileGDeriv :=
  fun y ↦ (hasDerivAt_wallProfileGDeriv y).differentiableAt

theorem continuous_wallProfileGDeriv : Continuous wallProfileGDeriv :=
  differentiable_wallProfileGDeriv.continuous

theorem hasDerivAt_deriv_wallProfileGDeriv (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ -12 + 24 * y') 24 y :=
  hasDerivAt_poly_eq
    ((hasDerivAt_const y (-12 : ℝ)).add ((hasDerivAt_id y).const_mul 24))
    (fun _ ↦ rfl) (by ring)

/-- Streamwise velocity error field $u(x, y) = -\Phi_F(x)\,\psi\,G'(y)$ associated with the stream
function $\Phi_F(x)\,\psi\,G(y)$. -/
def polyErrorU (psiVal x y : ℝ) : ℝ :=
  -polyProfileAntideriv x * psiVal * wallProfileGDeriv y

/-- Wall-normal velocity error field $v(x, y) = F(x)\,\psi\,G(y)$ satisfying the boundary actuation
conditions $v(x, 0) = F(x)\psi$ and $v(x, 1) = -F(x)\psi$. -/
def polyErrorV (psiVal x y : ℝ) : ℝ :=
  polyProfileF x * psiVal * wallProfileG y

/-- Zero pressure error field $p(x, y) = 0$. -/
def polyErrorP (_x _y : ℝ) : ℝ := 0

@[simp]
theorem partialX2D_polyErrorU (psiVal x y : ℝ) :
    partialX2D (polyErrorU psiVal) x y = -polyProfileF x * psiVal * wallProfileGDeriv y := by
  rw [partialX2D_def]
  exact (((hasDerivAt_polyProfileAntideriv x).neg.mul_const psiVal).mul_const
    (wallProfileGDeriv y)).deriv

@[simp]
theorem partialXX2D_polyErrorU (psiVal x y : ℝ) :
    partialXX2D (polyErrorU psiVal) x y =
      -(-60 * x + 180 * x ^ 2 - 120 * x ^ 3) * psiVal * wallProfileGDeriv y := by
  rw [partialXX2D_def]
  simp_rw [partialX2D_polyErrorU]
  exact (((hasDerivAt_polyProfileF x).neg.mul_const psiVal).mul_const
    (wallProfileGDeriv y)).deriv

@[simp]
theorem partialY2D_polyErrorU (psiVal x y : ℝ) :
    partialY2D (polyErrorU psiVal) x y = -polyProfileAntideriv x * psiVal * (-12 + 24 * y) := by
  rw [partialY2D_def]
  exact ((hasDerivAt_wallProfileGDeriv y).const_mul (-polyProfileAntideriv x * psiVal)).deriv

@[simp]
theorem partialYY2D_polyErrorU (psiVal x y : ℝ) :
    partialYY2D (polyErrorU psiVal) x y = -polyProfileAntideriv x * psiVal * 24 := by
  rw [partialYY2D_def]
  simp_rw [partialY2D_polyErrorU]
  exact ((hasDerivAt_deriv_wallProfileGDeriv y).const_mul (-polyProfileAntideriv x * psiVal)).deriv

@[simp]
theorem partialX2D_polyErrorV (psiVal x y : ℝ) :
    partialX2D (polyErrorV psiVal) x y =
      (-60 * x + 180 * x ^ 2 - 120 * x ^ 3) * psiVal * wallProfileG y := by
  rw [partialX2D_def]
  exact (((hasDerivAt_polyProfileF x).mul_const psiVal).mul_const (wallProfileG y)).deriv

@[simp]
theorem partialXX2D_polyErrorV (psiVal x y : ℝ) :
    partialXX2D (polyErrorV psiVal) x y =
      (-60 + 360 * x - 360 * x ^ 2) * psiVal * wallProfileG y := by
  rw [partialXX2D_def]
  simp_rw [partialX2D_polyErrorV]
  exact (((hasDerivAt_deriv_polyProfileF x).mul_const psiVal).mul_const (wallProfileG y)).deriv

@[simp]
theorem partialY2D_polyErrorV (psiVal x y : ℝ) :
    partialY2D (polyErrorV psiVal) x y = polyProfileF x * psiVal * wallProfileGDeriv y := by
  rw [partialY2D_def]
  exact ((hasDerivAt_wallProfileG y).const_mul (polyProfileF x * psiVal)).deriv

@[simp]
theorem partialYY2D_polyErrorV (psiVal x y : ℝ) :
    partialYY2D (polyErrorV psiVal) x y = polyProfileF x * psiVal * (-12 + 24 * y) := by
  rw [partialYY2D_def]
  simp_rw [partialY2D_polyErrorV]
  exact ((hasDerivAt_wallProfileGDeriv y).const_mul (polyProfileF x * psiVal)).deriv

/-- For every control amplitude $\psi \in \mathbb{R}$, the smooth polynomial velocity and pressure
fields `(polyErrorU psiVal, polyErrorV psiVal, polyErrorP)` satisfy `IsErrorSpatialState 1 1`. -/
theorem isErrorSpatialState_polyError (psiVal : ℝ) :
    IsErrorSpatialState 1 1 polyProfileF psiVal
      (polyErrorU psiVal) (polyErrorV psiVal) polyErrorP where
  u_bot x _ := by simp [polyErrorU]
  u_top x _ := by simp [polyErrorU]
  u_per y _ := by simp [polyErrorU]
  v_per y _ := by simp [polyErrorV, polyProfileF_zero_eq_one]
  vx_per y _ := by rw [partialX2D_polyErrorV, partialX2D_polyErrorV]; norm_num
  p_per _ _ := rfl
  v_bot x _ := by simp [polyErrorV]
  v_top x _ := by simp [polyErrorV]
  incompressible x _ y _ := by rw [partialX2D_polyErrorU, partialY2D_polyErrorV]; ring
  exists_open_reg := by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_, ?_, contDiffOn_const⟩
    · have hu : ContDiff ℝ 2 (Function.uncurry (polyErrorU psiVal)) := by
        unfold Function.uncurry polyErrorU polyProfileAntideriv wallProfileGDeriv
        fun_prop
      exact hu.contDiffOn
    · have hv : ContDiff ℝ 2 (Function.uncurry (polyErrorV psiVal)) := by
        unfold Function.uncurry polyErrorV polyProfileF wallProfileG
        fun_prop
      exact hv.contDiffOn
  integrable_F := continuous_polyProfileF.intervalIntegrable 0 1

/-- The smooth polynomial error velocity field `(polyErrorU psiVal, polyErrorV psiVal)` is
globally divergence-free on $\mathbb{R}^2$. -/
theorem isDivergenceFree2D_polyError (psiVal : ℝ) :
    IsDivergenceFree2D (polyErrorU psiVal) (polyErrorV psiVal) := by
  rw [isDivergenceFree2D_iff]
  intro x y
  rw [divergence2D_def, partialX2D_polyErrorU, partialY2D_polyErrorV]
  ring

/-! ### Exact 2D $L^2$ Energy of the Smooth Polynomial Error State -/

private noncomputable def wallEnergyAntiderivY (psiVal x y : ℝ) : ℝ :=
  (polyProfileAntideriv x * psiVal) ^ 2 * (48 * y ^ 3 - 72 * y ^ 4 + (144 / 5) * y ^ 5) +
    (polyProfileF x * psiVal) ^ 2 *
      (y - 4 * y ^ 3 + 2 * y ^ 4 + (36 / 5) * y ^ 5 - 8 * y ^ 6 + (16 / 7) * y ^ 7)

private lemma hasDerivAt_wallEnergyAntiderivY (psiVal x y : ℝ) :
    HasDerivAt (wallEnergyAntiderivY psiVal x)
      (polyErrorU psiVal x y ^ 2 + polyErrorV psiVal x y ^ 2) y := by
  unfold wallEnergyAntiderivY polyErrorU polyErrorV wallProfileGDeriv wallProfileG
  let d := fun c n ↦ hasDerivAt_const_mul_pow c n y
  have hA := (((d 48 3).sub (d 72 4)).add (d (144 / 5) 5)).const_mul
    ((polyProfileAntideriv x * psiVal) ^ 2)
  have hB := (((((hasDerivAt_id y |>.sub (d 4 3)).add (d 2 4)).add (d (36 / 5) 5)).sub
    (d 8 6)).add (d (16 / 7) 7)).const_mul ((polyProfileF x * psiVal) ^ 2)
  exact hasDerivAt_poly_eq (hA.add hB) (fun _ ↦ rfl) (by norm_num; ring)

/-- Inner wall-normal energy integral $\int_0^1 (u(x, y)^2 + v(x, y)^2)\,dy$ for the polynomial
error state `(polyErrorU psiVal, polyErrorV psiVal)`. -/
theorem integral_polyError_sq_y (psiVal x : ℝ) :
    (∫ y in (0 : ℝ)..1, (polyErrorU psiVal x y ^ 2 + polyErrorV psiVal x y ^ 2)) =
      psiVal ^ 2 * ((24 / 5) * polyProfileAntideriv x ^ 2 + (17 / 35) * polyProfileF x ^ 2) := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (wallEnergyAntiderivY psiVal x)
        (polyErrorU psiVal x y ^ 2 + polyErrorV psiVal x y ^ 2) y :=
    fun y _ ↦ hasDerivAt_wallEnergyAntiderivY psiVal x y
  have hint : IntervalIntegrable
      (fun y ↦ polyErrorU psiVal x y ^ 2 + polyErrorV psiVal x y ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold polyErrorU polyErrorV wallProfileGDeriv wallProfileG
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold wallEnergyAntiderivY
  ring

private noncomputable def streamEnergyAntiderivX (psiVal x : ℝ) : ℝ :=
  psiVal ^ 2 *
    ((24 / 5) *
        ((1 / 3) * x ^ 3 - 4 * x ^ 5 + 5 * x ^ 6 + (88 / 7) * x ^ 7 - (75 / 2) * x ^ 8 +
          (115 / 3) * x ^ 9 - 18 * x ^ 10 + (36 / 11) * x ^ 11) +
      (17 / 35) *
        (x - 20 * x ^ 3 + 30 * x ^ 4 + 168 * x ^ 5 - 600 * x ^ 6 + (5400 / 7) * x ^ 7 -
          450 * x ^ 8 + 100 * x ^ 9))

private lemma hasDerivAt_streamEnergyAntiderivX (psiVal x : ℝ) :
    HasDerivAt (streamEnergyAntiderivX psiVal)
      (psiVal ^ 2 *
        ((24 / 5) * polyProfileAntideriv x ^ 2 + (17 / 35) * polyProfileF x ^ 2)) x := by
  unfold streamEnergyAntiderivX polyProfileAntideriv polyProfileF
  let d := fun c n ↦ hasDerivAt_const_mul_pow c n x
  have hA := (((((((d (1 / 3) 3 |>.sub (d 4 5)).add (d 5 6)).add (d (88 / 7) 7)).sub
    (d (75 / 2) 8)).add (d (115 / 3) 9)).sub (d 18 10)).add (d (36 / 11) 11)).const_mul (24 / 5)
  have hB := (((((((hasDerivAt_id x |>.sub (d 20 3)).add (d 30 4)).add (d 168 5)).sub
    (d 600 6)).add (d (5400 / 7) 7)).sub (d 450 8)).add (d 100 9)).const_mul (17 / 35)
  exact hasDerivAt_poly_eq ((hA.add hB).const_mul (psiVal ^ 2))
    (fun _ ↦ rfl) (by congr 1; norm_num; ring)

/-- Exact 2D $L^2$ kinetic energy $E = (701 / 5390)\,\psi^2$ of the smooth polynomial error state
`(polyErrorU psiVal, polyErrorV psiVal)` on $[0, 1] \times [0, 1]$. -/
theorem energyE2D_polyError (psiVal : ℝ) :
    energyE2D 1 1 (polyErrorU psiVal) (polyErrorV psiVal) = (701 / 5390) * psiVal ^ 2 := by
  rw [energyE2D_def]
  simp_rw [integral_polyError_sq_y]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (streamEnergyAntiderivX psiVal)
        (psiVal ^ 2 *
          ((24 / 5) * polyProfileAntideriv x ^ 2 + (17 / 35) * polyProfileF x ^ 2)) x :=
    fun x _ ↦ hasDerivAt_streamEnergyAntiderivX psiVal x
  have hint : IntervalIntegrable
      (fun x ↦ psiVal ^ 2 *
        ((24 / 5) * polyProfileAntideriv x ^ 2 + (17 / 35) * polyProfileF x ^ 2))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold polyProfileAntideriv polyProfileF
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold streamEnergyAntiderivX
  ring

/-- The 2D $L^2$ regulation error energy of `(polyErrorU psiVal, polyErrorV psiVal)` is strictly
positive whenever the control amplitude $\psi \neq 0$. -/
theorem energyE2D_polyError_pos {psiVal : ℝ} (hpsi : psiVal ≠ 0) :
    0 < energyE2D 1 1 (polyErrorU psiVal) (polyErrorV psiVal) := by
  rw [energyE2D_polyError]
  have : 0 < psiVal ^ 2 := sq_pos_of_ne_zero hpsi
  positivity

/-! ### Closed-Loop Non-Vacuity and Errata Item 1 Counterexample (`\eqref{pPsi}` Sign Convention) -/

/-- Exact $L^2$ kinetic energy $E = 701 / 5390$ of the unit-amplitude polynomial error state
`(polyErrorU (±1), polyErrorV (±1))`. -/
noncomputable def witnessEnergy : ℝ := 701 / 5390

/-- Exact spatial cubic mean $\int_0^1 F(x)^3\,dx = 38 / 1001$ of `polyProfileF`. -/
noncomputable def witnessCubicMean : ℝ := 38 / 1001

/-- Positive decay gain $\alpha = \left(\int_0^1 F(x)^3\,dx\right) / E$ normalizing
$\Gamma = \alpha E = \int_0^1 F(x)^3\,dx$. -/
noncomputable def witnessAlpha : ℝ := witnessCubicMean / witnessEnergy

theorem witnessEnergy_pos : 0 < witnessEnergy := by
  norm_num [witnessEnergy]

theorem witnessCubicMean_pos : 0 < witnessCubicMean := by
  norm_num [witnessCubicMean]

theorem witnessAlpha_pos : 0 < witnessAlpha := by
  norm_num [witnessAlpha, witnessCubicMean, witnessEnergy]

theorem witnessEnergy_eq_neg_one :
    energyE2D 1 1 (polyErrorU (-1)) (polyErrorV (-1)) = witnessEnergy := by
  rw [energyE2D_polyError]
  norm_num [witnessEnergy]

theorem witnessEnergy_eq_one :
    energyE2D 1 1 (polyErrorU 1) (polyErrorV 1) = witnessEnergy := by
  rw [energyE2D_polyError]
  norm_num [witnessEnergy]

theorem gammaVal_witness :
    gammaVal witnessAlpha witnessEnergy 0 = witnessCubicMean := by
  rw [gammaVal_def]
  norm_num [witnessAlpha, witnessCubicMean, witnessEnergy]

theorem betaVal_witness :
    betaVal 0 witnessCubicMean = 0 := by
  rw [betaVal_def]
  simp

theorem qVal_witness :
    qVal (gammaVal witnessAlpha witnessEnergy 0) (betaVal 0 witnessCubicMean) =
      witnessCubicMean := by
  rw [gammaVal_witness, betaVal_witness, qVal_def]
  simp

/-- At $(\alpha, E, \text{shearInt}, \text{pressureBoundaryInt}, \text{cubicMeanF}) =
(\text{witnessAlpha}, \text{witnessEnergy}, 0, 0, \text{witnessCubicMean})$, the auxiliary Cardano
root $\Psi$ equals $-\sqrt[3]{\text{witnessCubicMean}}$. -/
theorem cardanoPsiVal_witness :
    cardanoPsiVal witnessAlpha witnessEnergy 0 0 witnessCubicMean =
      -Real.signedCbrt witnessCubicMean := by
  rw [cardanoPsiVal_def, gammaVal_witness, betaVal_witness]
  symm
  apply cardanoRoot_qVal_unique witnessCubicMean_pos 0
  rw [qVal_def]
  simp only [abs_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), mul_zero, add_zero]
  calc
    (-Real.signedCbrt witnessCubicMean) ^ 3 + 0 * (-Real.signedCbrt witnessCubicMean) +
        witnessCubicMean
      = -(Real.signedCbrt witnessCubicMean ^ 3) + witnessCubicMean := by ring
    _ = -witnessCubicMean + witnessCubicMean := by rw [Real.signedCbrt_pow_three]
    _ = 0 := by ring

/-- The sign-consistent feedback law `feedbackPsiVal` evaluates to $\psi = -1$ on the closed-loop
witness state. -/
theorem feedbackPsiVal_witness :
    feedbackPsiVal (cardanoPsiVal witnessAlpha witnessEnergy 0 0 witnessCubicMean)
      witnessCubicMean = -1 := by
  rw [feedbackPsiVal_def, cardanoPsiVal_witness]
  have hne : Real.signedCbrt witnessCubicMean ≠ 0 :=
    Real.signedCbrt_eq_zero_iff.not.mpr witnessCubicMean_pos.ne'
  exact neg_div_self hne

/-- The printed feedback formula `feedbackPsiPrintedVal` evaluates to $\psi_{\mathrm{printed}} = 1$
on the closed-loop witness state. -/
theorem feedbackPsiPrintedVal_witness :
    feedbackPsiPrintedVal (cardanoPsiVal witnessAlpha witnessEnergy 0 0 witnessCubicMean)
      witnessCubicMean = 1 := by
  rw [feedbackPsiPrintedVal_def, cardanoPsiVal_witness]
  have hne : Real.signedCbrt witnessCubicMean ≠ 0 :=
    Real.signedCbrt_eq_zero_iff.not.mpr witnessCubicMean_pos.ne'
  rw [neg_neg, div_self hne]

/-- At zero equilibrium pressure gradient $a = 0$, the Poiseuille shear integral vanishes for every
velocity error state $(u, v)$. -/
theorem shearIntegral2D_zero_a (Lx Ly R : ℝ) (u v : ℝ → ℝ → ℝ) :
    shearIntegral2D Lx Ly R 0 u v = 0 := by
  rw [shearIntegral2D_def]
  simp [poiseuilleUDeriv_def]

/-- For the zero pressure error witness `polyErrorP = 0`, the pressure-boundary integral
vanishes. -/
theorem pressureBoundaryIntegral2D_polyErrorP (Lx Ly : ℝ) (F : ℝ → ℝ) :
    pressureBoundaryIntegral2D Lx Ly F polyErrorP = 0 := by
  rw [pressureBoundaryIntegral2D_def]
  simp [polyErrorP]

/-- The 2D cubic-mean functional `cubicMeanProfile 1 polyProfileF` equals `witnessCubicMean`. -/
theorem cubicMeanProfile_polyProfileF :
    cubicMeanProfile 1 polyProfileF = witnessCubicMean := by
  rw [cubicMeanProfile_def, integral_polyProfileF_cube]
  rfl

/-- Evaluated directly on the 2D state `(polyErrorU (-1), polyErrorV (-1), polyErrorP)`, the
sign-consistent feedback functional `feedbackPsiState2D` equals $-1$. -/
theorem feedbackPsiState2D_polyError_neg_one (R : ℝ) :
    feedbackPsiState2D 1 1 R 0 witnessAlpha polyProfileF
      (polyErrorU (-1)) (polyErrorV (-1)) polyErrorP = -1 := by
  rw [feedbackPsiState2D_eq_feedbackPsiVal, cardanoPsiState2D_eq_cardanoPsiVal,
    witnessEnergy_eq_neg_one, shearIntegral2D_zero_a, pressureBoundaryIntegral2D_polyErrorP,
    cubicMeanProfile_polyProfileF]
  exact feedbackPsiVal_witness

/-- Evaluated directly on the 2D state `(polyErrorU 1, polyErrorV 1, polyErrorP)`, the printed
feedback functional `feedbackPsiPrintedState2D` equals $+1$. -/
theorem feedbackPsiPrintedState2D_polyError_one (R : ℝ) :
    feedbackPsiPrintedState2D 1 1 R 0 witnessAlpha polyProfileF
      (polyErrorU 1) (polyErrorV 1) polyErrorP = 1 := by
  rw [feedbackPsiPrintedState2D_eq_feedbackPsiPrintedVal, cardanoPsiState2D_eq_cardanoPsiVal,
    witnessEnergy_eq_one, shearIntegral2D_zero_a, pressureBoundaryIntegral2D_polyErrorP,
    cubicMeanProfile_polyProfileF]
  exact feedbackPsiPrintedVal_witness

/-- Under the sign-consistent feedback law $\psi = -1 = \text{feedbackPsiState2D}$, the full 2D
energy derivative right-hand side `energyRateRHS2D` on `(polyErrorU (-1), polyErrorV (-1), 0)` is
strictly negative and bounded above by $-\alpha E = -38 / 1001 < 0$ for every $R > 0$. -/
theorem energyRateRHS2D_polyError_neg_one_le {R : ℝ} (hR : 0 < R) :
    energyRateRHS2D 1 1 R 0 (polyErrorU (-1)) (polyErrorV (-1)) polyErrorP ≤
      -witnessAlpha * energyE2D 1 1 (polyErrorU (-1)) (polyErrorV (-1)) :=
  energyRateRHS2D_le_neg_alpha_mul_energy
    (isErrorSpatialState_polyError (-1))
    isAdmissibleSpatialProfile_polyProfileF
    (by norm_num) (by norm_num) hR witnessAlpha_pos.le
    (feedbackPsiState2D_polyError_neg_one R).symm

private lemma prod_one_sub_bounds {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
  ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2), by nlinarith [sq_nonneg (t - 1 / 2)]⟩

private lemma abs_polyProfileF_le_one {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |polyProfileF x| ≤ 1 := by
  obtain ⟨hq0, hq⟩ := prod_one_sub_bounds hx
  have hsq : x ^ 2 * (1 - x) ^ 2 ≤ 1 / 16 := by
    have hdiff : (1 / 4 : ℝ) ^ 2 - (x * (1 - x)) ^ 2 =
        (1 / 4 - x * (1 - x)) * (1 / 4 + x * (1 - x)) := by ring
    have hge : 0 ≤ (1 / 4 : ℝ) ^ 2 - (x * (1 - x)) ^ 2 := by
      rw [hdiff]; exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [abs_le]; unfold polyProfileF; constructor <;> nlinarith

private lemma abs_polyProfileAntideriv_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |polyProfileAntideriv x| ≤ 5 / 2 := by
  have h0 : 0 ≤ x := hx.1
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hs0 : 0 ≤ 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 := by
    have hfac : 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 =
        x ^ 3 * (6 * (1 - x) ^ 2 + (4 - 3 * x)) := by ring
    rw [hfac]
    exact mul_nonneg (pow_nonneg h0 3) (add_nonneg (by positivity) (by linarith [hx.2]))
  have hs1 : 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 ≤ 1 := by
    have hfac : 1 - (10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5) =
        (1 - x) ^ 3 * (1 + 3 * x + 6 * x ^ 2) := by ring
    have hnn : 0 ≤ 1 - (10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5) := by rw [hfac]; positivity
    linarith
  rw [abs_le]; unfold polyProfileAntideriv; constructor <;> linarith [hx.2]

private lemma abs_wallProfileG_le_one {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |wallProfileG y| ≤ 1 := by
  have h0 : 0 ≤ y := hy.1
  have h1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hlo : 0 ≤ wallProfileG y + 1 := by
    have hfac : wallProfileG y + 1 = 2 * (1 - y) ^ 2 * (1 + 2 * y) := by
      unfold wallProfileG; ring
    rw [hfac]; positivity
  have hhi : 0 ≤ 1 - wallProfileG y := by
    have hfac : 1 - wallProfileG y = 2 * y ^ 2 * (3 - 2 * y) := by
      unfold wallProfileG; ring
    have h3 : 0 ≤ 3 - 2 * y := by linarith [hy.2]
    rw [hfac]; positivity
  rw [abs_le]; constructor <;> linarith

private lemma abs_wallProfileGDeriv_le {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |wallProfileGDeriv y| ≤ 3 := by
  have hfac : wallProfileGDeriv y = -12 * (y * (1 - y)) := by unfold wallProfileGDeriv; ring
  obtain ⟨hq0, hq⟩ := prod_one_sub_bounds hy
  rw [abs_le, hfac]; constructor <;> linarith

private lemma abs_polyProfileFDeriv_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |-60 * x + 180 * x ^ 2 - 120 * x ^ 3| ≤ 15 := by
  have hfac : -60 * x + 180 * x ^ 2 - 120 * x ^ 3 = -60 * (x * (1 - x)) * (1 - 2 * x) := by
    ring
  obtain ⟨hq0, hq⟩ := prod_one_sub_bounds hx
  have hlin : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have habs60 : |(-60 : ℝ)| = 60 := by norm_num
  rw [hfac, abs_mul, abs_mul, habs60, abs_of_nonneg hq0]
  calc
    60 * (x * (1 - x)) * |1 - 2 * x| ≤ 60 * (1 / 4) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hlin (abs_nonneg _) (by norm_num)
    _ = 15 := by norm_num

private lemma grad_sq_polyError_one_le {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2 +
      (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2) ≤ 1143 := by
  have hux : |partialX2D (polyErrorU 1) x y| ≤ 3 := by
    rw [partialX2D_polyErrorU, mul_one, neg_mul, abs_neg, abs_mul]
    exact (mul_le_mul (abs_polyProfileF_le_one hx) (abs_wallProfileGDeriv_le hy)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have huy : |partialY2D (polyErrorU 1) x y| ≤ 30 := by
    rw [partialY2D_polyErrorU, mul_one, neg_mul, abs_neg, abs_mul]
    have hy2 : |-12 + 24 * y| ≤ 12 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    exact (mul_le_mul (abs_polyProfileAntideriv_le hx) hy2
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hvx : |partialX2D (polyErrorV 1) x y| ≤ 15 := by
    rw [partialX2D_polyErrorV, mul_one, abs_mul]
    exact (mul_le_mul (abs_polyProfileFDeriv_le hx) (abs_wallProfileG_le_one hy)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hvy : |partialY2D (polyErrorV 1) x y| ≤ 3 := by
    rw [partialY2D_polyErrorV, mul_one, abs_mul]
    exact (mul_le_mul (abs_polyProfileF_le_one hx) (abs_wallProfileGDeriv_le hy)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h1 : partialX2D (polyErrorU 1) x y ^ 2 ≤ 9 := by nlinarith [abs_le.mp hux]
  have h2 : partialY2D (polyErrorU 1) x y ^ 2 ≤ 900 := by nlinarith [abs_le.mp huy]
  have h3 : partialX2D (polyErrorV 1) x y ^ 2 ≤ 225 := by nlinarith [abs_le.mp hvx]
  have h4 : partialY2D (polyErrorV 1) x y ^ 2 ≤ 9 := by nlinarith [abs_le.mp hvy]
  linarith

/-- Explicit uniform upper bound $\le 1143$ on the 2D viscous dissipation integral
$\int_0^1 \int_0^1 (u_x^2 + u_y^2 + v_x^2 + v_y^2)\,dy\,dx$ of `(polyErrorU 1, polyErrorV 1)` on
$[0, 1] \times [0, 1]$. -/
theorem integral_dissipation_polyError_one_le :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2 +
          (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2))) ≤ 1143 := by
  have hState := isErrorSpatialState_polyError 1
  have hc : ContinuousOn
      (Function.uncurry fun x y ↦
        partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2 +
          (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    ((hState.contOn_ux.pow 2).add (hState.contOn_uy.pow 2)).add
      ((hState.contOn_vx.pow 2).add (hState.contOn_vy.pow 2))
  have houter :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2 +
            (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2))) ≤
        ∫ _ in (0 : ℝ)..1, (1143 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_intervalIntegral_y_of_uncurry (by norm_num) (by norm_num) hc)
      intervalIntegrable_const fun x hx ↦ ?_
    have hinner :
        (∫ y in (0 : ℝ)..1,
            (partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2 +
              (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2))) ≤
          ∫ _ in (0 : ℝ)..1, (1143 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_y_of_uncurry (by norm_num) hc hx)
        intervalIntegrable_const fun y hy ↦ grad_sq_polyError_one_le hx hy
    simpa using hinner
  simpa using houter

/-- Under the printed feedback law $\psi_{\mathrm{printed}} = +1 =
\text{feedbackPsiPrintedState2D}$, the full 2D energy derivative right-hand side `energyRateRHS2D`
on `(polyErrorU 1, polyErrorV 1, 0)` is strictly positive whenever $R \ge 50000$ (including the
Section IV Reynolds number $R = 50000$). -/
theorem energyRateRHS2D_polyError_one_pos {R : ℝ} (hR : 50000 ≤ R) :
    0 < energyRateRHS2D 1 1 R 0 (polyErrorU 1) (polyErrorV 1) polyErrorP := by
  have hRpos : 0 < R := by linarith
  have hState := isErrorSpatialState_polyError 1
  have hcu : ContinuousOn (Function.uncurry fun x y ↦
      partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := (hState.contOn_ux.pow 2).add (hState.contOn_uy.pow 2)
  have hcv : ContinuousOn (Function.uncurry fun x y ↦
      partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := (hState.contOn_vx.pow 2).add (hState.contOn_vy.pow 2)
  let D : ℝ :=
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2)) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2))
  have hsum_eq :
      D = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2 +
          (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2)) := by
    dsimp only [D]
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_intervalIntegral_y_of_uncurry (by norm_num) (by norm_num) hcu)
      (intervalIntegrable_intervalIntegral_y_of_uncurry (by norm_num) (by norm_num) hcv)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact (intervalIntegral.integral_add
      (intervalIntegrable_y_of_uncurry (by norm_num) hcu hx)
      (intervalIntegrable_y_of_uncurry (by norm_num) hcv hx)).symm
  have hD_nonneg : 0 ≤ D := by
    rw [hsum_eq]
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  have hD_le : D ≤ 1143 := hsum_eq ▸ integral_dissipation_polyError_one_le
  have hvisc : (1 / R) * D ≤ (1 / 50000) * 1143 :=
    mul_le_mul (one_div_le_one_div_of_le (by norm_num) hR) hD_le hD_nonneg (by norm_num)
  rw [energyRateRHS2D_eq hState (by norm_num) (by norm_num),
    integral_u_laplacian hState (by norm_num) (by norm_num),
    integral_v_laplacian hState (by norm_num) (by norm_num),
    shearIntegral2D_zero_a, pressureBoundaryIntegral2D_polyErrorP,
    cubicMeanProfile_polyProfileF]
  have hcub : witnessCubicMean = 38 / 1001 := rfl
  have hrew : (1 / R) * -(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (partialX2D (polyErrorU 1) x y ^ 2 + partialY2D (polyErrorU 1) x y ^ 2)) +
      (1 / R) * -(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (partialX2D (polyErrorV 1) x y ^ 2 + partialY2D (polyErrorV 1) x y ^ 2)) -
      0 + 0 * 1 + witnessCubicMean * 1 ^ 3 =
      -((1 / R) * D) + witnessCubicMean := by
    dsimp only [D]; ring
  rw [hrew]
  linarith

/-- **Closed-loop non-vacuity and Errata Item 1 sign counterexample**:
On the unit square channel $[0, 1] \times [0, 1]$ with smooth polynomial profile `polyProfileF`,
positive decay rate `witnessAlpha > 0`, equilibrium pressure gradient $a = 0$, zero pressure error
`polyErrorP = 0`, and any Reynolds number $R \ge 50000$:
1. `polyProfileF` satisfies `IsAdmissibleSpatialProfile 1 polyProfileF`,
2. Both `witnessAlpha > 0` and the 2D error energy
   `energyE2D 1 1 (polyErrorU ψ) (polyErrorV ψ)` are strictly positive,
3. Under the sign-consistent law $\psi = \text{feedbackPsiState2D} = -1$, the state
   `(polyErrorU ψ, polyErrorV ψ, polyErrorP)` satisfies `IsErrorSpatialState` and the full 2D
   energy rate `energyRateRHS2D` satisfies `≤ -witnessAlpha * energyE2D ... < 0`,
4. Under the printed law $\psi_{\mathrm{printed}} = \text{feedbackPsiPrintedState2D} = +1$, the
   state `(polyErrorU ψ_printed, polyErrorV ψ_printed, polyErrorP)` satisfies `IsErrorSpatialState`,
   yet `0 < energyRateRHS2D ...`, violating both `\eqref{edot_ineq2}` (whose RHS is $-38 / 1001 <
   0$) and the target stabilization inequality `≤ -α E`. -/
theorem errata_item1_closed_loop_sign_counterexample {R : ℝ} (hR : 50000 ≤ R) :
    let Ψ := cardanoPsiVal witnessAlpha witnessEnergy 0 0 witnessCubicMean
    let ψ := feedbackPsiVal Ψ witnessCubicMean
    let ψ_printed := feedbackPsiPrintedVal Ψ witnessCubicMean
    IsAdmissibleSpatialProfile 1 polyProfileF ∧
      0 < witnessAlpha ∧
      0 < energyE2D 1 1 (polyErrorU ψ) (polyErrorV ψ) ∧
      IsErrorSpatialState 1 1 polyProfileF ψ
        (polyErrorU ψ) (polyErrorV ψ) polyErrorP ∧
      ψ = feedbackPsiState2D 1 1 R 0 witnessAlpha polyProfileF
        (polyErrorU ψ) (polyErrorV ψ) polyErrorP ∧
      energyRateRHS2D 1 1 R 0 (polyErrorU ψ) (polyErrorV ψ) polyErrorP ≤
        -witnessAlpha * energyE2D 1 1 (polyErrorU ψ) (polyErrorV ψ) ∧
      energyRateRHS2D 1 1 R 0 (polyErrorU ψ) (polyErrorV ψ) polyErrorP < 0 ∧
      IsErrorSpatialState 1 1 polyProfileF ψ_printed
        (polyErrorU ψ_printed) (polyErrorV ψ_printed) polyErrorP ∧
      ψ_printed = feedbackPsiPrintedState2D 1 1 R 0 witnessAlpha polyProfileF
        (polyErrorU ψ_printed) (polyErrorV ψ_printed) polyErrorP ∧
      0 < energyRateRHS2D 1 1 R 0 (polyErrorU ψ_printed) (polyErrorV ψ_printed) polyErrorP := by
  dsimp only
  rw [feedbackPsiVal_witness, feedbackPsiPrintedVal_witness]
  have hRpos : 0 < R := by linarith
  have hle := energyRateRHS2D_polyError_neg_one_le hRpos
  have hneg : -witnessAlpha * energyE2D 1 1 (polyErrorU (-1)) (polyErrorV (-1)) < 0 := by
    rw [witnessEnergy_eq_neg_one]
    norm_num [witnessAlpha, witnessCubicMean, witnessEnergy]
  refine ⟨isAdmissibleSpatialProfile_polyProfileF, witnessAlpha_pos, ?_,
    isErrorSpatialState_polyError (-1), (feedbackPsiState2D_polyError_neg_one R).symm, hle,
    lt_of_le_of_lt hle hneg, isErrorSpatialState_polyError 1,
    (feedbackPsiPrintedState2D_polyError_one R).symm, energyRateRHS2D_polyError_one_pos hR⟩
  rw [witnessEnergy_eq_neg_one]
  exact witnessEnergy_pos

/-- Corollary of `errata_item1_closed_loop_sign_counterexample` at the exact Section IV simulation
Reynolds number `simReynolds = 50000`. -/
theorem errata_item1_closed_loop_sign_counterexample_sim :
    let Ψ := cardanoPsiVal witnessAlpha witnessEnergy 0 0 witnessCubicMean
    let ψ := feedbackPsiVal Ψ witnessCubicMean
    let ψ_printed := feedbackPsiPrintedVal Ψ witnessCubicMean
    IsAdmissibleSpatialProfile 1 polyProfileF ∧
      0 < witnessAlpha ∧
      0 < energyE2D 1 1 (polyErrorU ψ) (polyErrorV ψ) ∧
      IsErrorSpatialState 1 1 polyProfileF ψ
        (polyErrorU ψ) (polyErrorV ψ) polyErrorP ∧
      ψ = feedbackPsiState2D 1 1 simReynolds 0 witnessAlpha polyProfileF
        (polyErrorU ψ) (polyErrorV ψ) polyErrorP ∧
      energyRateRHS2D 1 1 simReynolds 0 (polyErrorU ψ) (polyErrorV ψ) polyErrorP ≤
        -witnessAlpha * energyE2D 1 1 (polyErrorU ψ) (polyErrorV ψ) ∧
      energyRateRHS2D 1 1 simReynolds 0 (polyErrorU ψ) (polyErrorV ψ) polyErrorP < 0 ∧
      IsErrorSpatialState 1 1 polyProfileF ψ_printed
        (polyErrorU ψ_printed) (polyErrorV ψ_printed) polyErrorP ∧
      ψ_printed = feedbackPsiPrintedState2D 1 1 simReynolds 0 witnessAlpha polyProfileF
        (polyErrorU ψ_printed) (polyErrorV ψ_printed) polyErrorP ∧
      0 < energyRateRHS2D 1 1 simReynolds 0
        (polyErrorU ψ_printed) (polyErrorV ψ_printed) polyErrorP :=
  errata_item1_closed_loop_sign_counterexample (by norm_num [simReynolds])

/-! ### Time-Dependent Strong Channel Solution Witness and Joint Theorem 1 Non-Vacuity -/

/-- Exact decaying streamwise shear mode around Poiseuille equilibrium:
$U(x, y, t) = \bar{U}(y) + e^{-\pi^2 t / (R L_y^2)} \sin(\pi y / L_y)$. -/
noncomputable def decayModeU (R a Ly _x y t : ℝ) : ℝ :=
  poiseuilleU R a Ly y +
    Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * y / Ly)

/-- Zero wall-normal velocity $V(x, y, t) = 0$ of the decaying shear mode. -/
def decayModeV (_ _ _ : ℝ) : ℝ := 0

/-- Equilibrium Poiseuille pressure $P(x, y, t) = \bar{P}(x)$ of the decaying shear mode. -/
def decayModeP (a b x _ _ : ℝ) : ℝ :=
  poiseuilleP a b x

theorem decayModeU_def (R a Ly x y t : ℝ) :
    decayModeU R a Ly x y t =
      poiseuilleU R a Ly y +
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * y / Ly) := by rfl

@[simp]
theorem decayModeV_apply (x y t : ℝ) : decayModeV x y t = 0 := by rfl

theorem decayModeP_def (a b x y t : ℝ) :
    decayModeP a b x y t = poiseuilleP a b x := by rfl

private lemma hasDerivAt_const_mul_div (c Ly y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ c * y' / Ly) (c / Ly) y := by
  have hmul : (fun y' : ℝ ↦ c * y' / Ly) = fun y' ↦ (c / Ly) * y' := by ext y'; ring
  rw [hmul]
  simpa using (hasDerivAt_id y).const_mul (c / Ly)

private lemma hasDerivAt_decayModeU_t (R a Ly x y t : ℝ) :
    HasDerivAt (fun s ↦ decayModeU R a Ly x y s)
      (-(Real.pi ^ 2 / (R * Ly ^ 2)) *
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * y / Ly)) t := by
  have hEq : (fun s ↦ decayModeU R a Ly x y s) = fun s ↦
      poiseuilleU R a Ly y +
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * s) * Real.sin (Real.pi * y / Ly) := by
    ext s; rw [decayModeU_def]
  rw [hEq]
  have hlin : HasDerivAt (fun s : ℝ ↦ -(Real.pi ^ 2 / (R * Ly ^ 2)) * s)
      (-(Real.pi ^ 2 / (R * Ly ^ 2)) * 1) t :=
    (hasDerivAt_id t).const_mul (-(Real.pi ^ 2 / (R * Ly ^ 2)))
  convert ((hlin.exp.mul_const (Real.sin (Real.pi * y / Ly))).const_add
    (poiseuilleU R a Ly y)) using 1
  ring

private lemma hasDerivAt_decayModeU_y (R a Ly x y t : ℝ) :
    HasDerivAt (fun y' ↦ decayModeU R a Ly x y' t)
      (poiseuilleUDeriv R a Ly y +
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) *
          (Real.cos (Real.pi * y / Ly) * (Real.pi / Ly))) y := by
  have hEq : (fun y' ↦ decayModeU R a Ly x y' t) = fun y' ↦
      poiseuilleU R a Ly y' +
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * y' / Ly) := by
    ext y'; rw [decayModeU_def]
  rw [hEq]
  exact (hasDerivAt_poiseuilleU R a Ly y).add
    ((hasDerivAt_const_mul_div Real.pi Ly y).sin.const_mul _)

private lemma partialY2D_decayModeU (R a Ly t x y : ℝ) :
    partialY2D (sliceAt (decayModeU R a Ly) t) x y =
      poiseuilleUDeriv R a Ly y +
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) *
          (Real.cos (Real.pi * y / Ly) * (Real.pi / Ly)) := by
  rw [partialY2D_def]
  have hEq : (fun y' ↦ sliceAt (decayModeU R a Ly) t x y') =
      fun y' ↦ decayModeU R a Ly x y' t := by
    ext y'; rw [sliceAt_def]
  rw [hEq]
  exact (hasDerivAt_decayModeU_y R a Ly x y t).deriv

private lemma partialYY2D_decayModeU (R a Ly t x y : ℝ) :
    partialYY2D (sliceAt (decayModeU R a Ly) t) x y =
      -R * a - Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) *
        ((Real.pi / Ly) ^ 2 * Real.sin (Real.pi * y / Ly)) := by
  rw [partialYY2D_def]
  have hfun : (fun y' ↦ partialY2D (sliceAt (decayModeU R a Ly) t) x y') = fun y' ↦
      poiseuilleUDeriv R a Ly y' +
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) *
          (Real.cos (Real.pi * y' / Ly) * (Real.pi / Ly)) := by
    ext y'; exact partialY2D_decayModeU R a Ly t x y'
  rw [hfun]
  have hd : HasDerivAt
      (fun y' ↦ poiseuilleUDeriv R a Ly y' +
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) *
          (Real.cos (Real.pi * y' / Ly) * (Real.pi / Ly)))
      (-R * a - Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) *
        ((Real.pi / Ly) ^ 2 * Real.sin (Real.pi * y / Ly))) y := by
    convert (hasDerivAt_poiseuilleUDeriv R a Ly y).add
      (((hasDerivAt_const_mul_div Real.pi Ly y).cos.mul_const (Real.pi / Ly)).const_mul
        (Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t))) using 1
    ring
  exact hd.deriv

private lemma isClassicalNavierStokesOn_decayMode
    {Ly R : ℝ} (hLy : Ly ≠ 0) (hR : R ≠ 0) (a b : ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn (1 / R) 0 (Set.Ioi 0) Set.univ
      (toVecField (decayModeU R a Ly) decayModeV) (toScalarField (decayModeP a b)) := by
  let U := decayModeU R a Ly
  let V := decayModeV
  let P := decayModeP a b
  have hP_c2 : ContDiff ℝ 2 (toScalarField2D (fun x _ ↦ poiseuilleP a b x)) := by
    have hEq : toScalarField2D (fun x _ ↦ poiseuilleP a b x) = fun q ↦ poiseuilleP a b (q 0) := by
      ext q; exact toScalarField2D_apply _ q
    rw [hEq]
    exact ((contDiff_poiseuilleP a b).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  intro t _
  have hsliceW : (fun q ↦ toVecField U V (t, q)) =
      toVecField2D (sliceAt U t) (sliceAt V t) := by
    ext q i; fin_cases i <;> simp [toVecField_def, toVecField2D_def, sliceAt_def]
  have hsliceP : (fun q ↦ toScalarField P (t, q)) =
      toScalarField2D (fun x _ ↦ poiseuilleP a b x) := by
    ext q; simp [toScalarField_apply, toScalarField2D_apply, P, decayModeP_def]
  have hW_c2 : ContDiff ℝ 2 (toVecField2D (sliceAt U t) (sliceAt V t)) := by
    have hEq : toVecField2D (sliceAt U t) (sliceAt V t) = fun q ↦
        (poiseuilleU R a Ly (q 1) +
          Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * q 1 / Ly)) •
          EuclideanSpace.single (0 : Fin 2) 1 := by
      ext q i
      fin_cases i <;> simp [toVecField2D_def, EuclideanSpace.single, sliceAt_def, U, V,
        decayModeU_def, decayModeV_apply]
    rw [hEq]
    have hproj1 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hpois : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ poiseuilleU R a Ly (q 1)) :=
      ((contDiff_poiseuilleU R a Ly).of_le (by simp)).comp hproj1
    have hsin : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * q 1 / Ly)) :=
      contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul hproj1).div_const Ly))
    exact (hpois.add hsin).smul contDiff_const
  have hU_slice : sliceAt U t = fun _ y' ↦ U 0 y' t := by
    ext x' y'; simp [sliceAt_def, U, decayModeU_def]
  have hV_slice : sliceAt V t = fun _ _ ↦ (0 : ℝ) := by
    ext x' y'; simp [sliceAt_def, V, decayModeV_apply]
  rw [hsliceW, hsliceP]
  refine ⟨hW_c2.contDiffOn, ?_, hP_c2.differentiable (by norm_num) |>.differentiableOn, ?_⟩
  · refine ⟨hW_c2.differentiable (by norm_num) |>.differentiableOn, fun q _ ↦ ?_⟩
    rw [← mkVec2_eta q, pointwiseDiv_toVecField2D_eq (hW_c2.differentiable (by norm_num) _),
      divergence2D_def, hU_slice, hV_slice, partialX2D_const_x, partialY2D_zero, add_zero]
  · intro q _
    set x := q 0
    set y := q 1
    have hW_diff : DifferentiableAt ℝ (toVecField2D (sliceAt U t) (sliceAt V t)) (mkVec2 x y) :=
      hW_c2.differentiable (by norm_num) _
    have hP_diff : DifferentiableAt ℝ (toScalarField2D (fun x _ ↦ poiseuilleP a b x))
        (mkVec2 x y) := hP_c2.differentiable (by norm_num) _
    have hvec_t : (fun s ↦ toVecField U V (s, q)) =
        fun s ↦ (U x y s) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext s i; fin_cases i <;> simp [toVecField_def, V, decayModeV_apply, x, y]
    let dUt : ℝ := -(Real.pi ^ 2 / (R * Ly ^ 2)) *
      Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * y / Ly)
    have ht_has : HasDerivAt (fun s ↦ toVecField U V (s, q))
        (dUt • EuclideanSpace.single (0 : Fin 2) 1) t := by
      rw [hvec_t]
      exact (hasDerivAt_decayModeU_t R a Ly x y t).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
    refine ⟨ht_has.differentiableAt, ?_⟩
    rw [ht_has.deriv]
    have hlap := laplacian_toVecField2D_apply isOpen_univ hW_c2.contDiffOn
      (Set.mem_univ (mkVec2 x y))
    have hgrad := gradient_toScalarField2D_apply hP_diff
    have hconv0 := directionalConvection_toVecField2D_zero hW_diff
    have hconv1 := directionalConvection_toVecField2D_one hW_diff
    have hux : partialX2D (sliceAt U t) x y = 0 := by rw [hU_slice, partialX2D_const_x]
    have huxx : partialXX2D (sliceAt U t) x y = 0 := by rw [hU_slice, partialXX2D_const_x]
    have hv : sliceAt V t x y = 0 := by rw [hV_slice]
    have hvx : partialX2D (sliceAt V t) x y = 0 := by rw [hV_slice, partialX2D_zero]
    have hvy : partialY2D (sliceAt V t) x y = 0 := by rw [hV_slice, partialY2D_zero]
    have hlap_u : laplacian2D (sliceAt U t) x y =
        -R * a - Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * t) *
          ((Real.pi / Ly) ^ 2 * Real.sin (Real.pi * y / Ly)) := by
      rw [laplacian2D_def, huxx, zero_add, partialYY2D_decayModeU]
    have hlap_v : laplacian2D (sliceAt V t) x y = 0 := by rw [hV_slice, laplacian2D_zero]
    have hpx : partialX2D (fun x' _ ↦ poiseuilleP a b x') x y = -a := by
      rw [partialX2D_def]; exact deriv_poiseuilleP a b x
    have hpy : partialY2D (fun x' _ ↦ poiseuilleP a b x') x y = 0 := partialY2D_const_y _ x y
    ext i
    rw [← mkVec2_eta q]
    fin_cases i
    · change (dUt • EuclideanSpace.single (0 : Fin 2) 1) 0 +
          TauCeti.PDE.directionalConvection
            (toVecField2D (sliceAt U t) (sliceAt V t))
            (toVecField2D (sliceAt U t) (sliceAt V t)) (mkVec2 x y) 0 -
          (1 / R) * Δ (toVecField2D (sliceAt U t) (sliceAt V t)) (mkVec2 x y) 0 +
          ∇ (toScalarField2D (fun x' _ ↦ poiseuilleP a b x')) (mkVec2 x y) 0 = 0
      rw [PiLp.smul_apply, smul_eq_mul,
        show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 by simp [EuclideanSpace.single],
        mul_one, hconv0, convectionX2D_def, hux, hv, mul_zero, zero_mul, add_zero, hlap.1, hlap_u,
        hgrad.1, hpx]
      dsimp only [dUt]; field_simp [hR, hLy]; ring
    · change (dUt • EuclideanSpace.single (0 : Fin 2) 1) 1 +
          TauCeti.PDE.directionalConvection
            (toVecField2D (sliceAt U t) (sliceAt V t))
            (toVecField2D (sliceAt U t) (sliceAt V t)) (mkVec2 x y) 1 -
          (1 / R) * Δ (toVecField2D (sliceAt U t) (sliceAt V t)) (mkVec2 x y) 1 +
          ∇ (toScalarField2D (fun x' _ ↦ poiseuilleP a b x')) (mkVec2 x y) 1 = 0
      rw [PiLp.smul_apply, smul_eq_mul,
        show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 by simp [EuclideanSpace.single],
        mul_zero, hconv1, convectionY2D_def, hvx, hvy, hv, mul_zero, zero_mul, add_zero,
        zero_add, hlap.2, hlap_v, hgrad.2, hpy]
      ring

/-- The exact decaying Navier-Stokes shear mode `(decayModeU R a Ly, decayModeV, decayModeP a b)`
inhabits `IsStrongChannelSolution Lx Ly R a F (fun _ ↦ 0)` for any $L_x \in \mathbb{R}$,
$L_y, R > 0$, $a, b \in \mathbb{R}$, and spatial profile $F$. -/
theorem isStrongChannelSolution_decayMode
    (Lx : ℝ) {Ly R : ℝ} (hLy : 0 < Ly) (hR : 0 < R) (a b : ℝ) (F : ℝ → ℝ) :
    IsStrongChannelSolution Lx Ly R a F (fun _ ↦ 0)
      (decayModeU R a Ly) decayModeV (decayModeP a b) where
  exists_open_ns := by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      isClassicalNavierStokesOn_decayMode hLy.ne' hR.ne' a b, fun t _ ↦ ?_⟩
    have hEq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ toScalarField (decayModeP a b) (t, q)) =
        fun q ↦ poiseuilleP a b (q 0) := by
      ext q; simp [toScalarField_apply, decayModeP_def]
    rw [hEq]
    exact ((contDiff_poiseuilleP a b).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff |>.contDiffOn
  boundary := fun t _ ↦
    { u_bot := fun x _ ↦ by simp [sliceAt_def, decayModeU_def]
      u_top := fun x _ ↦ by
        simp [sliceAt_def, decayModeU_def, mul_div_cancel_right₀ Real.pi hLy.ne']
      u_per := fun y _ ↦ by simp [sliceAt_def, decayModeU_def]
      v_per := fun y _ ↦ by simp [sliceAt_def]
      vx_per := fun y _ ↦ by
        have h0 : sliceAt decayModeV t = fun _ _ ↦ (0 : ℝ) := by
          ext x' y'; simp [sliceAt_def]
        rw [h0, partialX2D_zero, partialX2D_zero]
      p_drop := fun y _ ↦ by
        simp [sliceAt_def, decayModeP_def, poiseuilleP_zero_eq a b Lx]
      v_bot := fun x _ ↦ by simp [sliceAt_def]
      v_top := fun x _ ↦ by simp [sliceAt_def] }
  cont_U := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦ decayModeU R a Ly q.2.1 q.2.2 q.1) = fun q ↦
        poiseuilleU R a Ly q.2.2 +
          Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * q.1) * Real.sin (Real.pi * q.2.2 / Ly) := by
      ext q; rw [decayModeU_def]
    rw [hEq]
    have hcont : Continuous fun q : ℝ × ℝ × ℝ ↦
        poiseuilleU R a Ly q.2.2 +
          Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * q.1) * Real.sin (Real.pi * q.2.2 / Ly) :=
      ((continuous_poiseuilleU R a Ly).comp (continuous_snd.comp continuous_snd)).add
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          (Real.continuous_sin.comp
            ((continuous_const.mul (continuous_snd.comp continuous_snd)).div_const Ly)))
    exact hcont.continuousOn
  cont_V := continuousOn_const
  cont_Ut := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦ partialT (decayModeU R a Ly) q.2.1 q.2.2 q.1) =
        fun q ↦ -(Real.pi ^ 2 / (R * Ly ^ 2)) *
          Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * q.1) * Real.sin (Real.pi * q.2.2 / Ly) := by
      ext q; rw [partialT_def]; exact (hasDerivAt_decayModeU_t R a Ly q.2.1 q.2.2 q.1).deriv
    rw [hEq]
    have hcont : Continuous fun q : ℝ × ℝ × ℝ ↦
        -(Real.pi ^ 2 / (R * Ly ^ 2)) *
          Real.exp (-(Real.pi ^ 2 / (R * Ly ^ 2)) * q.1) * Real.sin (Real.pi * q.2.2 / Ly) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
        (Real.continuous_sin.comp
          ((continuous_const.mul (continuous_snd.comp continuous_snd)).div_const Ly))
    exact hcont.continuousOn
  cont_Vt := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦ partialT decayModeV q.2.1 q.2.2 q.1) = fun _ ↦ 0 := by
      ext q; rw [partialT_def]; exact deriv_const q.1 (0 : ℝ)
    rw [hEq]; exact continuousOn_const

/-- Concrete parameterless non-stationary strong channel solution witness at Section IV parameters
with strictly positive exponentially decaying $L^2$ error energy. -/
theorem isStrongChannelSolution_decayMode_sim :
    IsStrongChannelSolution simLx simLy simReynolds simPressureGrad
      (exampleProfileF simLx simTheta simEpsilon) (fun _ ↦ 0)
      (decayModeU simReynolds simPressureGrad simLy) decayModeV
      (decayModeP simPressureGrad simPressureOffset) :=
  isStrongChannelSolution_decayMode simLx (by norm_num [simLy]) (by norm_num [simReynolds])
    simPressureGrad simPressureOffset (exampleProfileF simLx simTheta simEpsilon)

private lemma integral_sin_sq_pi_div {Ly : ℝ} (hLy : Ly ≠ 0) :
    (∫ y in (0 : ℝ)..Ly, Real.sin (Real.pi * y / Ly) ^ 2) = Ly / 2 := by
  let G : ℝ → ℝ := fun y ↦ y / 2 - (Ly / (4 * Real.pi)) * Real.sin (2 * Real.pi * y / Ly)
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) Ly, HasDerivAt G (Real.sin (Real.pi * y / Ly) ^ 2) y := by
    intro y _
    have h1 : HasDerivAt (fun y' : ℝ ↦ y' / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
    have h2 : HasDerivAt (fun y' : ℝ ↦ (Ly / (4 * Real.pi)) * Real.sin (2 * Real.pi * y' / Ly))
        ((Ly / (4 * Real.pi)) * (Real.cos (2 * Real.pi * y / Ly) * (2 * Real.pi / Ly))) y :=
      (hasDerivAt_const_mul_div (2 * Real.pi) Ly y).sin.const_mul _
    convert h1.sub h2 using 1
    have htrig : 1 - Real.cos (2 * Real.pi * y / Ly) = 2 * Real.sin (Real.pi * y / Ly) ^ 2 := by
      have harg : 2 * Real.pi * y / Ly = 2 * (Real.pi * y / Ly) := by ring
      rw [harg]
      linarith [Real.cos_two_mul (Real.pi * y / Ly), Real.sin_sq_add_cos_sq (Real.pi * y / Ly)]
    have harg' : Real.pi * y * 2 / Ly = 2 * Real.pi * y / Ly := by ring
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hLy, hpi]
    rw [harg']
    linarith [htrig]
  have hint : IntervalIntegrable (fun y ↦ Real.sin (Real.pi * y / Ly) ^ 2) volume 0 Ly :=
    ((Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const Ly)).pow 2).intervalIntegrable 0 Ly
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have harg : 2 * Real.pi * Ly / Ly = 2 * Real.pi := by field_simp [hLy]
  simp [G, harg, Real.sin_two_pi]

/-- Exact exponentially decaying $L^2$ error energy
$E(t) = \frac{L_x L_y}{4} \exp\left(-2 \frac{\pi^2}{R L_y^2} t\right)$ of the Navier-Stokes
decaying shear mode `(decayModeU R a Ly, decayModeV)`. -/
theorem energyE_decayMode (Lx Ly R a t : ℝ) :
    energyE Lx Ly (errorU R a Ly (decayModeU R a Ly)) (errorV decayModeV) t =
      (Lx * Ly / 4) * Real.exp (-2 * (Real.pi ^ 2 / (R * Ly ^ 2)) * t) := by
  rw [energyE_def, energyE2D_def]
  by_cases hLy : Ly = 0
  · subst hLy; simp
  · have herr : ∀ x y : ℝ,
        sliceAt (errorU R a Ly (decayModeU R a Ly)) t x y ^ 2 +
          sliceAt (errorV decayModeV) t x y ^ 2 =
        Real.exp (-2 * (Real.pi ^ 2 / (R * Ly ^ 2)) * t) * Real.sin (Real.pi * y / Ly) ^ 2 := by
      intro x y
      rw [sliceAt_def, sliceAt_def, errorU_def, decayModeU_def, add_sub_cancel_left,
        errorV_apply, decayModeV_apply, zero_pow (by norm_num), add_zero, mul_pow,
        sq, ← Real.exp_add]
      congr 1; congr 1; ring
    simp_rw [herr, intervalIntegral.integral_const_mul, integral_sin_sq_pi_div hLy,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring

/-- The $L^2$ error energy of the decaying Navier-Stokes shear mode is strictly positive for every
$t \in \mathbb{R}$ whenever $0 < L_x$ and $0 < L_y$. -/
theorem energyE_decayMode_pos {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (R a t : ℝ) :
    0 < energyE Lx Ly (errorU R a Ly (decayModeU R a Ly)) (errorV decayModeV) t := by
  rw [energyE_decayMode]; positivity

/-- The stationary parabolic Poiseuille equilibrium $(\bar{U}, \bar{V}, \bar{P})$ satisfies
`IsStrongChannelSolution Lx Ly R a F (fun _ ↦ 0)` whenever $R \neq 0$. -/
theorem isStrongChannelSolution_poiseuille (Lx Ly : ℝ) {R : ℝ} (hR : R ≠ 0) (a b : ℝ)
    (F : ℝ → ℝ) :
    IsStrongChannelSolution Lx Ly R a F (fun _ ↦ 0)
      (fun _ y _ ↦ poiseuilleU R a Ly y) (fun _ _ _ ↦ poiseuilleV)
      (fun x _ _ ↦ poiseuilleP a b x) where
  exists_open_ns := by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      isClassicalNavierStokesOn_poiseuille hR a b Ly (Set.Ioi 0) isOpen_univ, fun t _ ↦ ?_⟩
    have hEq : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        toScalarField (fun x _ _ ↦ poiseuilleP a b x) (t, q)) =
        fun q ↦ poiseuilleP a b (q 0) := by
      ext q; simp [toScalarField_apply]
    rw [hEq]
    exact ((contDiff_poiseuilleP a b).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff |>.contDiffOn
  boundary := fun t _ ↦ by
    have hsu : sliceAt (fun _ y _ ↦ poiseuilleU R a Ly y) t =
        fun _ y ↦ poiseuilleU R a Ly y := by ext x y; rw [sliceAt_def]
    have hsv : sliceAt (fun _ _ _ ↦ poiseuilleV) t = fun _ _ ↦ poiseuilleV := by
      ext x y; rw [sliceAt_def]
    have hsp : sliceAt (fun x _ _ ↦ poiseuilleP a b x) t =
        fun x _ ↦ poiseuilleP a b x := by ext x y; rw [sliceAt_def]
    rw [hsu, hsv, hsp]
    exact isChannelBoundaryState_poiseuille Lx Ly R a b F
  cont_U := ((continuous_poiseuilleU R a Ly).comp
    (continuous_snd.comp continuous_snd)).continuousOn
  cont_V := continuousOn_const
  cont_Ut := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦
        partialT (fun _ y _ ↦ poiseuilleU R a Ly y) q.2.1 q.2.2 q.1) = fun _ ↦ 0 := by
      ext q; rw [partialT_def]; exact deriv_const q.1 _
    rw [hEq]; exact continuousOn_const
  cont_Vt := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦
        partialT (fun _ _ _ ↦ poiseuilleV) q.2.1 q.2.2 q.1) = fun _ ↦ 0 := by
      ext q; rw [partialT_def]; exact deriv_const q.1 _
    rw [hEq]; exact continuousOn_const

/-- Joint closed-loop Theorem 1 non-vacuity on the stationary Poiseuille equilibrium: for any
$L_x, L_y, R, \alpha > 0$, $a, b \in \mathbb{R}$, and admissible profile $F$, the Poiseuille
equilibrium with $\psi = 0$ jointly satisfies `IsStrongChannelSolution`, the closed-loop feedback
equation `ψ t = feedbackPsiState2D ...`, and `IsExponentiallyStabilized`. -/
theorem thm1_closed_loop_nonvacuity_poiseuille
    {Lx Ly R α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hR : 0 < R) (hα : 0 < α)
    (a b : ℝ) {F : ℝ → ℝ} (hF : IsAdmissibleSpatialProfile Lx F) :
    let U := fun (_ y _ : ℝ) ↦ poiseuilleU R a Ly y
    let V := fun (_ _ _ : ℝ) ↦ poiseuilleV
    let P := fun (x _ _ : ℝ) ↦ poiseuilleP a b x
    let ψ := fun (_ : ℝ) ↦ (0 : ℝ)
    IsStrongChannelSolution Lx Ly R a F ψ U V P ∧
      (∀ t > 0, ψ t = feedbackPsiState2D Lx Ly R a α F
        (sliceAt (errorU R a Ly U) t)
        (sliceAt (errorV V) t)
        (sliceAt (errorP a b P) t)) ∧
      IsExponentiallyStabilized Lx Ly α (errorU R a Ly U) (errorV V) := by
  dsimp only
  have hsol : IsStrongChannelSolution Lx Ly R a F (fun _ ↦ 0)
      (fun _ y _ ↦ poiseuilleU R a Ly y) (fun _ _ _ ↦ poiseuilleV)
      (fun x _ _ ↦ poiseuilleP a b x) :=
    isStrongChannelSolution_poiseuille Lx Ly hR.ne' a b F
  have hfb : ∀ t > 0, (0 : ℝ) = feedbackPsiState2D Lx Ly R a α F
      (sliceAt (errorU R a Ly (fun _ y _ ↦ poiseuilleU R a Ly y)) t)
      (sliceAt (errorV (fun _ _ _ ↦ poiseuilleV)) t)
      (sliceAt (errorP a b (fun x _ _ ↦ poiseuilleP a b x)) t) := by
    intro t _
    have hu : sliceAt (errorU R a Ly (fun _ y _ ↦ poiseuilleU R a Ly y)) t = fun _ _ ↦ 0 := by
      ext x y
      rw [sliceAt_def, errorU_def, sub_self]
    have hv : sliceAt (errorV (fun _ _ _ ↦ poiseuilleV)) t = fun _ _ ↦ 0 := by
      ext x y
      rw [sliceAt_def, errorV_apply, poiseuilleV_def]
    have hp : sliceAt (errorP a b (fun x _ _ ↦ poiseuilleP a b x)) t = fun _ _ ↦ 0 := by
      ext x y
      rw [sliceAt_def, errorP_def, sub_self]
    rw [hu, hv, hp]
    exact (feedbackPsiState2D_zero hLx.le hF (c := 0) fun _ _ ↦ by simp).symm
  exact ⟨hsol, hfb, thm1_exponential_stabilization hLx hLy hR hα hF hsol hfb⟩

/-- **Unconditional (zero-hypothesis) joint Theorem 1 non-vacuity at Section IV parameters**:
the concrete Section IV parameter tuple `(simLx, simLy, simReynolds, simAlpha) = (1, 1, 50000, 1)`
with Example 1 actuation `exampleProfileF simLx simTheta simEpsilon` and the Poiseuille equilibrium
jointly satisfies all standing positivity hypotheses, `IsAdmissibleSpatialProfile`,
`IsStrongChannelSolution`, the closed-loop feedback equation, and `IsExponentiallyStabilized`. -/
theorem thm1_closed_loop_nonvacuity_sim :
    let F := exampleProfileF simLx simTheta simEpsilon
    let U := fun (_ y _ : ℝ) ↦ poiseuilleU simReynolds simPressureGrad simLy y
    let V := fun (_ _ _ : ℝ) ↦ poiseuilleV
    let P := fun (x _ _ : ℝ) ↦ poiseuilleP simPressureGrad simPressureOffset x
    let ψ := fun (_ : ℝ) ↦ (0 : ℝ)
    0 < simLx ∧ 0 < simLy ∧ 0 < simReynolds ∧ 0 < simAlpha ∧
      0 ≤ simPressureGrad ∧ 0 ≤ simPressureOffset ∧
      IsAdmissibleSpatialProfile simLx F ∧
      IsStrongChannelSolution simLx simLy simReynolds simPressureGrad F ψ U V P ∧
      (∀ t > 0, ψ t = feedbackPsiState2D simLx simLy simReynolds simPressureGrad simAlpha F
        (sliceAt (errorU simReynolds simPressureGrad simLy U) t)
        (sliceAt (errorV V) t)
        (sliceAt (errorP simPressureGrad simPressureOffset P) t)) ∧
      IsExponentiallyStabilized simLx simLy simAlpha
        (errorU simReynolds simPressureGrad simLy U) (errorV V) := by
  dsimp only
  have hLx : 0 < simLx := by norm_num [simLx]
  have hLy : 0 < simLy := by norm_num [simLy]
  have hR : 0 < simReynolds := by norm_num [simReynolds]
  have hα : 0 < simAlpha := by norm_num [simAlpha]
  have ha : 0 ≤ simPressureGrad := by norm_num [simPressureGrad]
  have hb : 0 ≤ simPressureOffset := by norm_num [simPressureOffset]
  obtain ⟨hsol, hfb, hstab⟩ := thm1_closed_loop_nonvacuity_poiseuille
    hLx hLy hR hα simPressureGrad simPressureOffset isAdmissibleSpatialProfile_sim
  exact ⟨hLx, hLy, hR, hα, ha, hb, isAdmissibleSpatialProfile_sim, hsol, hfb, hstab⟩

/-- **Unconditional (zero-hypothesis) nonzero-energy spatial closed-loop witness**:
the smooth polynomial profile `polyProfileF` and smooth divergence-free state
`(polyErrorU (-1), polyErrorV (-1), polyErrorP)` with `ψ = -1` jointly inhabit all spatial
closed-loop hypotheses with strictly positive energy `E = 701 / 5390 > 0` and
`energyRateRHS2D ≤ -witnessAlpha * E < 0`. -/
theorem energyRateRHS2D_closed_loop_nonvacuity :
    0 < (1 : ℝ) ∧ 0 < simReynolds ∧ 0 < witnessAlpha ∧
      IsAdmissibleSpatialProfile 1 polyProfileF ∧
      IsErrorSpatialState 1 1 polyProfileF (-1) (polyErrorU (-1)) (polyErrorV (-1)) polyErrorP ∧
      0 < energyE2D 1 1 (polyErrorU (-1)) (polyErrorV (-1)) ∧
      (-1 : ℝ) = feedbackPsiState2D 1 1 simReynolds 0 witnessAlpha polyProfileF
        (polyErrorU (-1)) (polyErrorV (-1)) polyErrorP ∧
      energyRateRHS2D 1 1 simReynolds 0 (polyErrorU (-1)) (polyErrorV (-1)) polyErrorP ≤
        -witnessAlpha * energyE2D 1 1 (polyErrorU (-1)) (polyErrorV (-1)) := by
  have hR : 0 < simReynolds := by norm_num [simReynolds]
  refine ⟨by norm_num, hR, witnessAlpha_pos, isAdmissibleSpatialProfile_polyProfileF,
    isErrorSpatialState_polyError (-1), ?_, (feedbackPsiState2D_polyError_neg_one simReynolds).symm,
    energyRateRHS2D_polyError_neg_one_le hR⟩
  rw [witnessEnergy_eq_neg_one]
  exact witnessEnergy_pos

/-- Universal negation of the printed combined energy inequality `\eqref{edot_ineq2}`
(`Final.tex`, lines 425–427): even under all standing and spatial regularity hypotheses,
the printed minus signs on the boundary pressure and cubic convection terms fail. -/
theorem not_printed_edot_ineq2 :
    ¬ (∀ {Lx Ly R a : ℝ} {F : ℝ → ℝ} {psiVal : ℝ} {u v p : ℝ → ℝ → ℝ},
        0 < Lx → 0 < Ly → 0 < R → 0 ≤ a →
        IsAdmissibleSpatialProfile Lx F →
        IsErrorSpatialState Lx Ly F psiVal u v p →
        energyRateRHS2D Lx Ly R a u v p ≤
          -shearIntegral2D Lx Ly R a u v -
            pressureBoundaryIntegral2D Lx Ly F p * psiVal -
            cubicMeanProfile Lx F * psiVal ^ 3) := by
  intro hfor
  have hle := hfor (Lx := 1) (Ly := 1) (R := simReynolds) (a := 0)
    (F := polyProfileF) (psiVal := 1)
    (u := polyErrorU 1) (v := polyErrorV 1) (p := polyErrorP)
    (by norm_num) (by norm_num) (by norm_num [simReynolds]) le_rfl
    isAdmissibleSpatialProfile_polyProfileF (isErrorSpatialState_polyError 1)
  have hpos := energyRateRHS2D_polyError_one_pos (R := simReynolds) (by norm_num [simReynolds])
  rw [shearIntegral2D_zero_a, pressureBoundaryIntegral2D_polyErrorP,
    cubicMeanProfile_polyProfileF] at hle
  have hcub : witnessCubicMean = 38 / 1001 := rfl
  linarith

/-- Universal negation of the closed-loop energy-rate decay inequality `\dot{E} \le -\alpha E`
under the printed Cardano feedback formula `\eqref{pPsi}` (`feedbackPsiPrintedState2D`). -/
theorem not_printed_closed_loop_energy_rate_bound :
    ¬ (∀ {Lx Ly R a α : ℝ} {F : ℝ → ℝ} {u v p : ℝ → ℝ → ℝ},
        0 < Lx → 0 < Ly → 0 < R → 0 ≤ a → 0 < α →
        IsAdmissibleSpatialProfile Lx F →
        IsErrorSpatialState Lx Ly F
          (feedbackPsiPrintedState2D Lx Ly R a α F u v p) u v p →
        energyRateRHS2D Lx Ly R a u v p ≤ -α * energyE2D Lx Ly u v) := by
  intro hfor
  have hfb : feedbackPsiPrintedState2D 1 1 simReynolds 0 witnessAlpha polyProfileF
      (polyErrorU 1) (polyErrorV 1) polyErrorP = 1 :=
    feedbackPsiPrintedState2D_polyError_one simReynolds
  have hstate : IsErrorSpatialState 1 1 polyProfileF
      (feedbackPsiPrintedState2D 1 1 simReynolds 0 witnessAlpha polyProfileF
        (polyErrorU 1) (polyErrorV 1) polyErrorP)
      (polyErrorU 1) (polyErrorV 1) polyErrorP := by
    rw [hfb]
    exact isErrorSpatialState_polyError 1
  have hle := hfor (Lx := 1) (Ly := 1) (R := simReynolds) (a := 0) (α := witnessAlpha)
    (F := polyProfileF) (u := polyErrorU 1) (v := polyErrorV 1) (p := polyErrorP)
    (by norm_num) (by norm_num) (by norm_num [simReynolds]) le_rfl witnessAlpha_pos
    isAdmissibleSpatialProfile_polyProfileF hstate
  have hpos := energyRateRHS2D_polyError_one_pos (R := simReynolds) (by norm_num [simReynolds])
  have hE : 0 ≤ energyE2D 1 1 (polyErrorU 1) (polyErrorV 1) :=
    energyE2D_nonneg (by norm_num) (by norm_num) _ _
  have hnonpos : -witnessAlpha * energyE2D 1 1 (polyErrorU 1) (polyErrorV 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr witnessAlpha_pos.le) hE
  linarith

/-! ### Errata Item 2 Counterexample (Example 1 Parameter Condition $\epsilon \in (0, L_x / 2)$) -/

/-- For $L_x = 1$, $\theta = 1$, and $\epsilon = 3 / 4$, the spatial mean of `exampleProfileF` on
$[0, 1]$ equals $1 / 3 \neq 0$. -/
theorem integral_exampleProfileF_three_quarters :
    (∫ x in (0 : ℝ)..1, exampleProfileF 1 1 (3 / 4) x) = 1 / 3 := by
  have hlt : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  simp_rw [exampleProfileF_of_half_lt hlt]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **Errata Item 2 counterexample**:
For $L_x = 1$, $\theta = 1 \neq 0$, and $\epsilon = 3 / 4$, the parameter $\epsilon$ satisfies all
conditions printed in Example 1 ($\epsilon \in (0, L_x)$, $\epsilon \neq L_x / 2$, and
$\epsilon \neq L_x / 4$), yet $\int_0^{L_x} F(x)\,dx = 1 / 3 \neq 0$ and `exampleProfileF` fails
`IsAdmissibleSpatialProfile`. -/
theorem errata_item2_exampleProfileF_counterexample :
    (0 : ℝ) < 3 / 4 ∧
      (3 / 4 : ℝ) < 1 ∧
      (3 / 4 : ℝ) ≠ 1 / 2 ∧
      (3 / 4 : ℝ) ≠ 1 / 4 ∧
      (∫ x in (0 : ℝ)..1, exampleProfileF 1 1 (3 / 4) x) = 1 / 3 ∧
      ¬ IsAdmissibleSpatialProfile 1 (exampleProfileF 1 1 (3 / 4)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    integral_exampleProfileF_three_quarters, ?_⟩
  intro hadm
  have h0 := hadm.mean_zero
  rw [integral_exampleProfileF_three_quarters] at h0
  norm_num at h0

/-- Universal negation of Example 1's claim on the printed parameter interval
$\epsilon \in (0, L_x) \setminus \{L_x / 2, L_x / 4\}$ (`Final.tex`, line 250). -/
theorem not_exampleProfileF_admissible_on_Ioo :
    ¬ (∀ {Lx θ ε : ℝ}, 0 < Lx → θ ≠ 0 → 0 < ε → ε < Lx →
        ε ≠ Lx / 2 → ε ≠ Lx / 4 →
        IsAdmissibleSpatialProfile Lx (exampleProfileF Lx θ ε)) := by
  intro hfor
  have hadm := hfor (Lx := 1) (θ := 1) (ε := 3 / 4)
    (by norm_num) one_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact errata_item2_exampleProfileF_counterexample.2.2.2.2.2 hadm

end Papers.arxiv_2403_15958
