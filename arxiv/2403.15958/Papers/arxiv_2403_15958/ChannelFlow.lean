module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Emmanuel Witrant, "Convection-Enabled Boundary Control of a 2D Channel Flow",
   arXiv:2403.15958 (v2), https://arxiv.org/abs/2403.15958. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2403_15958.Defs
public import Papers.arxiv_2403_15958.EuclideanBridge

/-!
# Poiseuille Equilibrium, Error Dynamics, and Admissible Boundary Profiles

This module proves the foundational properties of Sections II.A, II.B (Example 1 and Remark 1),
and III.A (regulation error dynamics) of Mohamed Camil Belhadjoudja, Miroslav Krstic, and Emmanuel
Witrant, *"Convection-Enabled Boundary Control of a 2D Channel Flow"* (`arXiv:2403.15958v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15958.hasDerivAt_poiseuilleU`,
  `Papers.arxiv_2403_15958.hasDerivAt_poiseuilleUDeriv`,
  `Papers.arxiv_2403_15958.hasDerivAt_poiseuilleP`,
  `Papers.arxiv_2403_15958.poiseuille_momentum_balance`,
  `Papers.arxiv_2403_15958.energyE2D_nonneg`:
  exact derivatives of the parabolic Poiseuille equilibrium and nonnegativity of the $L^2$ energy.
- `Papers.arxiv_2403_15958.isChannelBoundaryState_iff_isErrorBoundaryState`,
  `Papers.arxiv_2403_15958.isChannelBoundaryState_poiseuille`,
  `Papers.arxiv_2403_15958.isNavierStokesAt_poiseuille`,
  `Papers.arxiv_2403_15958.isClassicalNavierStokesOn_poiseuille`,
  `Papers.arxiv_2403_15958.isNavierStokesAt_iff_isErrorNavierStokesAt`,
  `Papers.arxiv_2403_15958.isErrorSpatialState_zero`:
  boundary condition equivalence, Poiseuille Navier-Stokes equilibrium verification (both
  coordinatewise and via canonical `TauCeti.PDE.IsClassicalNavierStokesOn`), error PDE equivalence,
  and spatial regularity extraction helpers.
- `Papers.arxiv_2403_15958.isAdmissibleSpatialProfile_exampleProfileF`,
  `Papers.arxiv_2403_15958.integral_exampleProfileF_cube`,
  `Papers.arxiv_2403_15958.exampleProfileF_of_half_lt`,
  `Papers.arxiv_2403_15958.integral_exampleProfileF_ne_zero_of_half_lt`:
  Example 1 piecewise-constant spatial profile verification and sharp domain analysis.
- `Papers.arxiv_2403_15958.integral_sinusoidalControlProfile_eq_zero`,
  `Papers.arxiv_2403_15958.integral_sinusoidalControlProfile_cube_eq_zero`:
  vanishing spatial mean and cubic mean of the open-loop sinusoidal actuation of Remark 1.
-/

public section

namespace Papers.arxiv_2403_15958

open MeasureTheory Set Filter
open scoped Topology Laplacian Gradient

/-! ### Section II.A: Parabolic Poiseuille Equilibrium Profile -/

/-- The Poiseuille pressure profile satisfies the constant pressure-drop relation
$\bar{P}(0) = \bar{P}(L_x) + a L_x$ across the channel of length $L_x$. -/
lemma poiseuilleP_zero_eq (a b Lx : ℝ) :
    poiseuilleP a b 0 = poiseuilleP a b Lx + a * Lx := by
  simp only [poiseuilleP_def]
  ring

/-- Exact derivative of the parabolic Poiseuille velocity profile $\bar{U}(y)$. -/
theorem hasDerivAt_poiseuilleU (R a Ly y : ℝ) :
    HasDerivAt (poiseuilleU R a Ly) (poiseuilleUDeriv R a Ly y) y := by
  have hfn : poiseuilleU R a Ly = fun y' : ℝ ↦ ((R / 2) * a * y') * (Ly - y') := by
    ext y'; exact poiseuilleU_def R a Ly y'
  rw [hfn, poiseuilleUDeriv_def]
  have h1 : HasDerivAt (fun y' : ℝ ↦ (R / 2) * a * y') ((R / 2) * a * 1) y :=
    (hasDerivAt_id y).const_mul ((R / 2) * a)
  have h2 : HasDerivAt (fun y' : ℝ ↦ Ly - y') (0 - 1) y :=
    (hasDerivAt_const y Ly).sub (hasDerivAt_id y)
  convert h1.mul h2 using 1
  ring

@[simp]
theorem deriv_poiseuilleU (R a Ly y : ℝ) :
    deriv (poiseuilleU R a Ly) y = poiseuilleUDeriv R a Ly y :=
  (hasDerivAt_poiseuilleU R a Ly y).deriv

theorem differentiable_poiseuilleU (R a Ly : ℝ) :
    Differentiable ℝ (poiseuilleU R a Ly) :=
  fun y ↦ (hasDerivAt_poiseuilleU R a Ly y).differentiableAt

theorem continuous_poiseuilleU (R a Ly : ℝ) :
    Continuous (poiseuilleU R a Ly) :=
  (differentiable_poiseuilleU R a Ly).continuous

theorem contDiff_poiseuilleU (R a Ly : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poiseuilleU R a Ly) := by
  have hfn : poiseuilleU R a Ly = fun y' : ℝ ↦ ((R / 2) * a * y') * (Ly - y') := by
    ext y'; exact poiseuilleU_def R a Ly y'
  rw [hfn]
  fun_prop

/-- Exact derivative of $\bar{U}'(y)$, showing $\bar{U}''(y) = -R a$. -/
theorem hasDerivAt_poiseuilleUDeriv (R a Ly y : ℝ) :
    HasDerivAt (poiseuilleUDeriv R a Ly) (-R * a) y := by
  have hfn : poiseuilleUDeriv R a Ly = fun y' : ℝ ↦ (R / 2) * a * (Ly - 2 * y') := by
    ext y'; exact poiseuilleUDeriv_def R a Ly y'
  rw [hfn]
  have h1 : HasDerivAt (fun y' : ℝ ↦ Ly - 2 * y') (0 - 2 * 1) y :=
    (hasDerivAt_const y Ly).sub ((hasDerivAt_id y).const_mul 2)
  convert h1.const_mul ((R / 2) * a) using 1
  ring

@[simp]
theorem deriv_poiseuilleUDeriv (R a Ly y : ℝ) :
    deriv (poiseuilleUDeriv R a Ly) y = -R * a :=
  (hasDerivAt_poiseuilleUDeriv R a Ly y).deriv

theorem differentiable_poiseuilleUDeriv (R a Ly : ℝ) :
    Differentiable ℝ (poiseuilleUDeriv R a Ly) :=
  fun y ↦ (hasDerivAt_poiseuilleUDeriv R a Ly y).differentiableAt

theorem continuous_poiseuilleUDeriv (R a Ly : ℝ) :
    Continuous (poiseuilleUDeriv R a Ly) :=
  (differentiable_poiseuilleUDeriv R a Ly).continuous

/-- Exact derivative of the Poiseuille pressure profile $\bar{P}(x) = -a x + b$. -/
theorem hasDerivAt_poiseuilleP (a b x : ℝ) :
    HasDerivAt (poiseuilleP a b) (-a) x := by
  have hfn : poiseuilleP a b = fun x' : ℝ ↦ -a * x' + b := by
    ext x'; exact poiseuilleP_def a b x'
  rw [hfn]
  have h1 : HasDerivAt (fun x' : ℝ ↦ -a * x') (-a * 1) x :=
    (hasDerivAt_id x).const_mul (-a)
  have h2 : HasDerivAt (fun _ : ℝ ↦ b) 0 x := hasDerivAt_const x b
  convert h1.add h2 using 1
  ring

@[simp]
theorem deriv_poiseuilleP (a b x : ℝ) :
    deriv (poiseuilleP a b) x = -a :=
  (hasDerivAt_poiseuilleP a b x).deriv

theorem differentiable_poiseuilleP (a b : ℝ) :
    Differentiable ℝ (poiseuilleP a b) :=
  fun x ↦ (hasDerivAt_poiseuilleP a b x).differentiableAt

theorem contDiff_poiseuilleP (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poiseuilleP a b) := by
  have hfn : poiseuilleP a b = fun x' : ℝ ↦ -a * x' + b := by
    ext x'; exact poiseuilleP_def a b x'
  rw [hfn]
  fun_prop

/-- Stationary streamwise momentum balance $-\frac{1}{R}\bar{U}''(y) + \bar{P}'(x) = 0$
of the Poiseuille equilibrium for nonzero Reynolds number $R$. -/
theorem poiseuille_momentum_balance {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    -(1 / R) * (-R * a) + (-a) = 0 := by
  field_simp
  ring

/-- The 2D $L^2$ regulation error energy is nonnegative on any channel with
$0 \le L_x$ and $0 \le L_y$. -/
theorem energyE2D_nonneg {Lx Ly : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (u v : ℝ → ℝ → ℝ) :
    0 ≤ energyE2D Lx Ly u v := by
  rw [energyE2D_def]
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg hLx
  intro x _
  apply intervalIntegral.integral_nonneg hLy
  intro y _
  positivity

/-! ### Section II.A & III.A: Boundary Conditions, Navier-Stokes PDEs, and Error Dynamics -/

/-- Equivalence between the physical channel boundary conditions for $(U, V, P)$ and the
regulation error boundary conditions for $(U - \bar{U}, V - \bar{V}, P - \bar{P})$. -/
theorem isChannelBoundaryState_iff_isErrorBoundaryState
    (Lx Ly R a b : ℝ) (F : ℝ → ℝ) (psiVal : ℝ) (U V P : ℝ → ℝ → ℝ) :
    IsChannelBoundaryState Lx Ly a F psiVal U V P ↔
      IsErrorBoundaryState Lx Ly F psiVal
        (fun x y ↦ U x y - poiseuilleU R a Ly y)
        (fun x y ↦ V x y - poiseuilleV)
        (fun x y ↦ P x y - poiseuilleP a b x) := by
  have hv : (fun x y ↦ V x y - poiseuilleV) = V := by
    ext x y
    rw [poiseuilleV_def]
    exact sub_zero (V x y)
  rw [hv]
  constructor
  · intro h
    refine
      { u_bot := fun x hx ↦ by simp [h.u_bot x hx]
        u_top := fun x hx ↦ by simp [h.u_top x hx]
        u_per := fun y hy ↦ by simp [h.u_per y hy]
        v_per := h.v_per
        vx_per := h.vx_per
        p_per := fun y hy ↦ by
          rw [h.p_drop y hy, poiseuilleP_zero_eq a b Lx]
          ring
        v_bot := h.v_bot
        v_top := h.v_top }
  · intro h
    refine
      { u_bot := fun x hx ↦ by simpa using h.u_bot x hx
        u_top := fun x hx ↦ by simpa using h.u_top x hx
        u_per := fun y hy ↦ by simpa using h.u_per y hy
        v_per := h.v_per
        vx_per := h.vx_per
        p_drop := fun y hy ↦ by
          have hp := h.p_per y hy
          have hP0 := poiseuilleP_zero_eq a b Lx
          linarith
        v_bot := h.v_bot
        v_top := h.v_top }

/-- The parabolic Poiseuille equilibrium $(\bar{U}, \bar{V}, \bar{P})$ satisfies the physical
channel boundary conditions for zero boundary control input $\psi = 0$. -/
theorem isChannelBoundaryState_poiseuille (Lx Ly R a b : ℝ) (F : ℝ → ℝ) :
    IsChannelBoundaryState Lx Ly a F 0
      (fun _ y ↦ poiseuilleU R a Ly y)
      (fun _ _ ↦ poiseuilleV)
      (fun x _ ↦ poiseuilleP a b x) where
  u_bot _ _ := poiseuilleU_zero R a Ly
  u_top _ _ := poiseuilleU_Ly R a Ly
  u_per _ _ := rfl
  v_per _ _ := rfl
  vx_per _ _ := by simp [poiseuilleV_def, partialX2D_const_x]
  p_drop _ _ := poiseuilleP_zero_eq a b Lx
  v_bot _ _ := by simp [poiseuilleV_def]
  v_top _ _ := by simp [poiseuilleV_def]

/-- The stationary parabolic Poiseuille equilibrium profile $(\bar{U}, \bar{V}, \bar{P})$ satisfies
the coordinatewise 2D incompressible Navier-Stokes equations at every point $(x, y, t)$ when
$R \neq 0$. -/
theorem isNavierStokesAt_poiseuille {R : ℝ} (hR : R ≠ 0) (a b Ly x y t : ℝ) :
    IsNavierStokesAt R
      (fun _ y' _ ↦ poiseuilleU R a Ly y')
      (fun _ _ _ ↦ poiseuilleV)
      (fun x' _ _ ↦ poiseuilleP a b x') x y t := by
  have hsliceU : sliceAt (fun _ y' _ ↦ poiseuilleU R a Ly y') t =
      fun _ y' ↦ poiseuilleU R a Ly y' := by
    ext x' y'; exact sliceAt_def _ t x' y'
  have hsliceV : sliceAt (fun _ _ _ ↦ poiseuilleV) t = fun _ _ ↦ (0 : ℝ) := by
    ext x' y'; rw [sliceAt_def, poiseuilleV_def]
  have hsliceP : sliceAt (fun x' _ _ ↦ poiseuilleP a b x') t =
      fun x' _ ↦ poiseuilleP a b x' := by
    ext x' y'; exact sliceAt_def _ t x' y'
  have hUt : partialT (fun _ y' _ ↦ poiseuilleU R a Ly y') x y t = 0 := by
    rw [partialT_def]; exact deriv_const t _
  have hVt : partialT (fun _ _ _ ↦ poiseuilleV) x y t = 0 := by
    rw [partialT_def]; exact deriv_const t _
  have hUx : partialX2D (fun _ y' ↦ poiseuilleU R a Ly y') x y = 0 :=
    partialX2D_const_x _ x y
  have hUxx : partialXX2D (fun _ y' ↦ poiseuilleU R a Ly y') x y = 0 :=
    partialXX2D_const_x _ x y
  have hUy : ∀ y', partialY2D (fun _ y'' ↦ poiseuilleU R a Ly y'') x y' =
      poiseuilleUDeriv R a Ly y' := by
    intro y'
    rw [partialY2D_def]
    exact deriv_poiseuilleU R a Ly y'
  have hUyy : partialYY2D (fun _ y' ↦ poiseuilleU R a Ly y') x y = -R * a := by
    rw [partialYY2D_def]
    simp_rw [hUy]
    exact deriv_poiseuilleUDeriv R a Ly y
  have hPx : partialX (fun x' _ _ ↦ poiseuilleP a b x') x y t = -a := by
    rw [partialX_def, hsliceP, partialX2D_def]
    exact deriv_poiseuilleP a b x
  have hPy : partialY (fun x' _ _ ↦ poiseuilleP a b x') x y t = 0 := by
    rw [partialY_def, hsliceP]
    exact partialY2D_const_y _ x y
  refine ⟨?_, ?_, ?_⟩
  · rw [hUt, laplacian_def, hsliceU, laplacian2D_def, hUxx, hUyy, zero_add,
      convectionX_def, hsliceU, hsliceV, convectionX2D_def, hUx, mul_zero, zero_mul,
      add_zero, hPx, zero_sub, add_zero]
    field_simp
    ring
  · rw [hVt, laplacian_def, hsliceV, laplacian2D_zero, mul_zero, sub_zero,
      convectionY_def, hsliceU, hsliceV, convectionY2D_def, partialX2D_zero,
      partialY2D_zero, mul_zero, hPy]
    ring
  · rw [divergence_def, hsliceU, hsliceV, divergence2D_def, hUx, partialY2D_zero, add_zero]

/-- The stationary parabolic Poiseuille equilibrium profile $(\bar{U}, \bar{V}, \bar{P})$ satisfies
canonical `TauCeti.PDE.IsClassicalNavierStokesOn (1 / R) 0 I Ω` on any open set `Ω ⊆ ℝ²` and time
set `I ⊆ ℝ` whenever $R \neq 0$. -/
theorem isClassicalNavierStokesOn_poiseuille {R : ℝ} (hR : R ≠ 0) (a b Ly : ℝ)
    (I : Set ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) :
    TauCeti.PDE.IsClassicalNavierStokesOn (1 / R) 0 I Ω
      (toVecField (fun _ y _ ↦ poiseuilleU R a Ly y) (fun _ _ _ ↦ poiseuilleV))
      (toScalarField (fun x _ _ ↦ poiseuilleP a b x)) := by
  let U := fun (_ : ℝ) (y : ℝ) (_ : ℝ) ↦ poiseuilleU R a Ly y
  let V := fun (_ : ℝ) (_ : ℝ) (_ : ℝ) ↦ poiseuilleV
  let P := fun (x : ℝ) (_ : ℝ) (_ : ℝ) ↦ poiseuilleP a b x
  have hW_c2 : ContDiff ℝ 2
      (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV)) := by
    have hEq : toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV) =
        fun q ↦ (poiseuilleU R a Ly (q 1)) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext q i
      fin_cases i <;> simp [toVecField2D_def, EuclideanSpace.single, poiseuilleV_def]
    rw [hEq]
    have hproj1 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hu : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ poiseuilleU R a Ly (q 1)) :=
      ((contDiff_poiseuilleU R a Ly).of_le (by simp)).comp hproj1
    exact hu.smul contDiff_const
  have hP_c2 : ContDiff ℝ 2 (toScalarField2D (fun x _ ↦ poiseuilleP a b x)) := by
    have hEq : toScalarField2D (fun x _ ↦ poiseuilleP a b x) =
        fun q ↦ poiseuilleP a b (q 0) := by
      ext q; exact toScalarField2D_apply _ q
    rw [hEq]
    have hproj0 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    exact ((contDiff_poiseuilleP a b).of_le (by simp)).comp hproj0
  intro t _
  have hsliceW : (fun q ↦ toVecField U V (t, q)) =
      toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV) := by
    ext q i; fin_cases i <;> simp [U, V]
  have hsliceP : (fun q ↦ toScalarField P (t, q)) =
      toScalarField2D (fun x _ ↦ poiseuilleP a b x) := by
    ext q; simp [P]
  rw [hsliceW, hsliceP]
  refine ⟨hW_c2.contDiffOn, ?_, hP_c2.differentiable (by norm_num) |>.differentiableOn, ?_⟩
  · refine ⟨hW_c2.differentiable (by norm_num) |>.differentiableOn, fun q _ ↦ ?_⟩
    have hq : mkVec2 (q 0) (q 1) = q := mkVec2_eta q
    rw [← hq, pointwiseDiv_toVecField2D_eq (hW_c2.differentiable (by norm_num) _)]
    rw [divergence2D_def, partialX2D_const_x, partialY2D_const_y, add_zero]
  · intro q hq
    have hW_diff : DifferentiableAt ℝ
        (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV))
        (mkVec2 (q 0) (q 1)) :=
      hW_c2.differentiable (by norm_num) _
    have hP_diff : DifferentiableAt ℝ (toScalarField2D (fun x _ ↦ poiseuilleP a b x))
        (mkVec2 (q 0) (q 1)) :=
      hP_c2.differentiable (by norm_num) _
    have hq_eta : mkVec2 (q 0) (q 1) = q := mkVec2_eta q
    have hconst : (fun s ↦ toVecField U V (s, q)) =
        fun _ ↦ toVecField U V (t, q) := by
      ext s i; fin_cases i <;> simp [U, V]
    refine ⟨by rw [hconst]; exact differentiableAt_const (c := toVecField U V (t, q)), ?_⟩
    rw [hconst, deriv_const]
    have hlap := laplacian_toVecField2D_apply hΩ hW_c2.contDiffOn (by rwa [hq_eta])
    have hgrad := gradient_toScalarField2D_apply hP_diff
    have hconv0 := directionalConvection_toVecField2D_zero hW_diff
    have hconv1 := directionalConvection_toVecField2D_one hW_diff
    have hns := isNavierStokesAt_poiseuille hR a b Ly (q 0) (q 1) t
    have ht0 : partialT U (q 0) (q 1) t = 0 := by
      rw [partialT_def]; exact deriv_const t _
    have ht1 : partialT V (q 0) (q 1) t = 0 := by
      rw [partialT_def]; exact deriv_const t _
    have hsu : sliceAt U t = fun _ y ↦ poiseuilleU R a Ly y := by
      ext x' y'; exact sliceAt_def U t x' y'
    have hsv : sliceAt V t = fun _ _ ↦ poiseuilleV := by
      ext x' y'; exact sliceAt_def V t x' y'
    have hsp : sliceAt P t = fun x' _ ↦ poiseuilleP a b x' := by
      ext x' y'; exact sliceAt_def P t x' y'
    ext i
    rw [← hq_eta]
    fin_cases i
    · change (0 : EuclideanSpace ℝ (Fin 2)) 0 +
          TauCeti.PDE.directionalConvection
            (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV))
            (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV))
            (mkVec2 (q 0) (q 1)) 0 -
          (1 / R) * Δ (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV))
            (mkVec2 (q 0) (q 1)) 0 +
          ∇ (toScalarField2D (fun x _ ↦ poiseuilleP a b x)) (mkVec2 (q 0) (q 1)) 0 = 0
      rw [PiLp.zero_apply, zero_add, hconv0, hlap.1, hgrad.1]
      have hm := hns.mom_x
      change partialT U (q 0) (q 1) t - (1 / R) * laplacian U (q 0) (q 1) t +
        convectionX U V (q 0) (q 1) t + partialX P (q 0) (q 1) t = 0 at hm
      rw [ht0, laplacian_def, convectionX_def, partialX_def, hsu, hsv, hsp] at hm
      linarith
    · change (0 : EuclideanSpace ℝ (Fin 2)) 1 +
          TauCeti.PDE.directionalConvection
            (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV))
            (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV))
            (mkVec2 (q 0) (q 1)) 1 -
          (1 / R) * Δ (toVecField2D (fun _ y ↦ poiseuilleU R a Ly y) (fun _ _ ↦ poiseuilleV))
            (mkVec2 (q 0) (q 1)) 1 +
          ∇ (toScalarField2D (fun x _ ↦ poiseuilleP a b x)) (mkVec2 (q 0) (q 1)) 1 = 0
      rw [PiLp.zero_apply, zero_add, hconv1, hlap.2, hgrad.2]
      have hm := hns.mom_y
      change partialT V (q 0) (q 1) t - (1 / R) * laplacian V (q 0) (q 1) t +
        convectionY U V (q 0) (q 1) t + partialY P (q 0) (q 1) t = 0 at hm
      rw [ht1, laplacian_def, convectionY_def, partialY_def, hsu, hsv, hsp] at hm
      linarith

/-- Pointwise equivalence between the physical Navier-Stokes PDEs for $(U, V, P)$ and the
regulation error PDEs for $(u, v, p) = (U - \bar{U}, V - \bar{V}, P - \bar{P})$ when $R \neq 0$,
requiring only local differentiability in a neighborhood of $(x, y)$. -/
theorem isNavierStokesAt_iff_isErrorNavierStokesAt
    {R : ℝ} (hR : R ≠ 0) (a b Ly : ℝ) (U V P : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hUy : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ (fun y'' ↦ U x y'' t) y')
    (hUyy : DifferentiableAt ℝ (fun y' ↦ partialY U x y' t) y)
    (hPx : DifferentiableAt ℝ (fun x' ↦ P x' y t) x) :
    IsNavierStokesAt R U V P x y t ↔
      IsErrorNavierStokesAt R a Ly (errorU R a Ly U) (errorV V) (errorP a b P) x y t := by
  have hut : partialT (errorU R a Ly U) x y t = partialT U x y t := by
    rw [partialT_def, partialT_def]
    have hEq : (fun t' ↦ errorU R a Ly U x y t') =
        fun t' ↦ U x y t' - poiseuilleU R a Ly y := by
      ext t'; exact errorU_def R a Ly U x y t'
    rw [hEq, deriv_sub_const]
  have hux : ∀ x', partialX2D (sliceAt (errorU R a Ly U) t) x' y = partialX U x' y t := by
    intro x'
    rw [partialX2D_def, partialX_def, partialX2D_def]
    have hEq : (fun x'' ↦ sliceAt (errorU R a Ly U) t x'' y) =
        fun x'' ↦ sliceAt U t x'' y - poiseuilleU R a Ly y := by
      ext x''; rw [sliceAt_def, sliceAt_def, errorU_def]
    rw [hEq, deriv_sub_const]
  have huxx : partialXX (errorU R a Ly U) x y t = partialXX U x y t := by
    rw [partialXX_def, partialXX2D_def, partialXX_def, partialXX2D_def]
    simp_rw [hux, partialX_def]
  have huy_ev : ∀ᶠ y' in 𝓝 y, partialY2D (sliceAt (errorU R a Ly U) t) x y' =
      partialY U x y' t - poiseuilleUDeriv R a Ly y' := by
    filter_upwards [hUy] with y' hy'
    rw [partialY2D_def, partialY_def, partialY2D_def]
    have hEq1 : (fun y'' ↦ sliceAt (errorU R a Ly U) t x y'') =
        (fun y'' ↦ U x y'' t) - poiseuilleU R a Ly := by
      ext y''; rw [sliceAt_def, errorU_def]; rfl
    have hEq2 : (fun y'' ↦ sliceAt U t x y'') = fun y'' ↦ U x y'' t := by
      ext y''; exact sliceAt_def U t x y''
    rw [hEq1, hEq2, deriv_sub hy' (differentiable_poiseuilleU R a Ly y'), deriv_poiseuilleU]
  have huy : partialY2D (sliceAt (errorU R a Ly U) t) x y =
      partialY U x y t - poiseuilleUDeriv R a Ly y :=
    huy_ev.self_of_nhds
  have huyy : partialYY (errorU R a Ly U) x y t = partialYY U x y t + R * a := by
    rw [partialYY_def, partialYY2D_def, partialYY_def, partialYY2D_def]
    rw [Filter.EventuallyEq.deriv_eq huy_ev]
    have hEq1 : (fun y' ↦ partialY U x y' t - poiseuilleUDeriv R a Ly y') =
        (fun y' ↦ partialY U x y' t) - poiseuilleUDeriv R a Ly := rfl
    have hEq2 : (fun y' ↦ partialY U x y' t) = fun y' ↦ partialY2D (sliceAt U t) x y' := by
      ext y'; exact partialY_def U x y' t
    rw [hEq1, deriv_sub hUyy (differentiable_poiseuilleUDeriv R a Ly y), deriv_poiseuilleUDeriv,
      hEq2]
    ring
  have hlap : laplacian (errorU R a Ly U) x y t = laplacian U x y t + R * a := by
    rw [laplacian_def, laplacian2D_def, ← partialXX_def, ← partialYY_def, huxx, huyy,
      laplacian_def, laplacian2D_def, ← partialXX_def, ← partialYY_def]
    ring
  have hpx : partialX (errorP a b P) x y t = partialX P x y t + a := by
    rw [partialX_def, partialX2D_def, partialX_def, partialX2D_def]
    have hEq1 : (fun x' ↦ sliceAt (errorP a b P) t x' y) =
        (fun x' ↦ P x' y t) - poiseuilleP a b := by
      ext x'; rw [sliceAt_def, errorP_def]; rfl
    have hEq2 : (fun x' ↦ sliceAt P t x' y) = fun x' ↦ P x' y t := by
      ext x'; exact sliceAt_def P t x' y
    rw [hEq1, hEq2, deriv_sub hPx (differentiable_poiseuilleP a b x), deriv_poiseuilleP]
    ring
  have hpy : partialY (errorP a b P) x y t = partialY P x y t := by
    rw [partialY_def, partialY2D_def, partialY_def, partialY2D_def]
    have hEq : (fun y' ↦ sliceAt (errorP a b P) t x y') =
        fun y' ↦ sliceAt P t x y' - poiseuilleP a b x := by
      ext y'; rw [sliceAt_def, sliceAt_def, errorP_def]
    rw [hEq, deriv_sub_const]
  have hdiv : divergence (errorU R a Ly U) (errorV V) x y t = divergence U V x y t := by
    rw [divergence_def, divergence2D_def, divergence_def, divergence2D_def, hux x, partialX_def,
      errorV_eq]
  have hconvx :
      convectionX (errorU R a Ly U) (errorV V) x y t =
        convectionX U V x y t - poiseuilleU R a Ly y * partialX U x y t -
          poiseuilleUDeriv R a Ly y * V x y t := by
    rw [convectionX_def, convectionX2D_def, convectionX_def, convectionX2D_def,
      errorV_eq, hux x, huy, ← partialX_def, ← partialY_def]
    simp only [sliceAt_def, errorU_def]
    ring
  have hconvy :
      convectionY (errorU R a Ly U) (errorV V) x y t =
        convectionY U V x y t - poiseuilleU R a Ly y * partialX V x y t := by
    rw [convectionY_def, convectionY2D_def, convectionY_def, convectionY2D_def,
      errorV_eq, ← partialX_def, ← partialY_def]
    simp only [sliceAt_def, errorU_def]
    ring
  have hux_pt : partialX (errorU R a Ly U) x y t = partialX U x y t := by
    rw [partialX_def]; exact hux x
  have hmomx :
      partialT (errorU R a Ly U) x y t - (1 / R) * laplacian (errorU R a Ly U) x y t +
        convectionX (errorU R a Ly U) (errorV V) x y t +
        poiseuilleU R a Ly y * partialX (errorU R a Ly U) x y t +
        poiseuilleUDeriv R a Ly y * errorV V x y t +
        partialX (errorP a b P) x y t =
      partialT U x y t - (1 / R) * laplacian U x y t +
        convectionX U V x y t + partialX P x y t := by
    rw [hut, hlap, hconvx, hux_pt, errorV_apply, hpx]
    field_simp
    ring
  have hmomy :
      partialT (errorV V) x y t - (1 / R) * laplacian (errorV V) x y t +
        convectionY (errorU R a Ly U) (errorV V) x y t +
        poiseuilleU R a Ly y * partialX (errorV V) x y t +
        partialY (errorP a b P) x y t =
      partialT V x y t - (1 / R) * laplacian V x y t +
        convectionY U V x y t + partialY P x y t := by
    rw [hconvy, errorV_eq, hpy]
    ring
  constructor
  · intro h
    exact ⟨hmomx.trans h.mom_x, hmomy.trans h.mom_y, hdiv.trans h.incomp⟩
  · intro h
    exact ⟨hmomx.symm.trans h.mom_x, hmomy.symm.trans h.mom_y, hdiv.symm.trans h.incomp⟩

/-! ### `IsErrorSpatialState` Regularity Extraction API -/

namespace IsErrorSpatialState

variable {Lx Ly : ℝ} {F : ℝ → ℝ} {psiVal : ℝ} {u v p : ℝ → ℝ → ℝ}

theorem diff_u_x (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun x' ↦ u x' y) x := by
  obtain ⟨U, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact differentiableAt_x_of_contDiffOn hU (hu.of_le (by norm_num)) (hsub ⟨hx, hy⟩)

theorem diff_ux_x (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun x' ↦ partialX2D u x' y) x := by
  obtain ⟨U, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact differentiableAt_ux_x_of_contDiffOn hU hu (hsub ⟨hx, hy⟩)

theorem diff_u_y (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun y' ↦ u x y') y := by
  obtain ⟨U, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact differentiableAt_y_of_contDiffOn hU (hu.of_le (by norm_num)) (hsub ⟨hx, hy⟩)

theorem diff_uy_y (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun y' ↦ partialY2D u x y') y := by
  obtain ⟨U, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact differentiableAt_uy_y_of_contDiffOn hU hu (hsub ⟨hx, hy⟩)

theorem diff_v_x (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun x' ↦ v x' y) x := by
  obtain ⟨U, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact differentiableAt_x_of_contDiffOn hU (hv.of_le (by norm_num)) (hsub ⟨hx, hy⟩)

theorem diff_vx_x (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun x' ↦ partialX2D v x' y) x := by
  obtain ⟨U, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact differentiableAt_ux_x_of_contDiffOn hU hv (hsub ⟨hx, hy⟩)

theorem diff_v_y (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun y' ↦ v x y') y := by
  obtain ⟨U, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact differentiableAt_y_of_contDiffOn hU (hv.of_le (by norm_num)) (hsub ⟨hx, hy⟩)

theorem diff_vy_y (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun y' ↦ partialY2D v x y') y := by
  obtain ⟨U, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact differentiableAt_uy_y_of_contDiffOn hU hv (hsub ⟨hx, hy⟩)

theorem diff_p_x (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun x' ↦ p x' y) x := by
  obtain ⟨U, hU, hsub, _, _, hp⟩ := h.exists_open_reg
  exact differentiableAt_x_of_contDiffOn hU hp (hsub ⟨hx, hy⟩)

theorem diff_p_y (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    DifferentiableAt ℝ (fun y' ↦ p x y') y := by
  obtain ⟨U, hU, hsub, _, _, hp⟩ := h.exists_open_reg
  exact differentiableAt_y_of_contDiffOn hU hp (hsub ⟨hx, hy⟩)

theorem contOn_u (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry u) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, _, hsub, hu, _, _⟩ := h.exists_open_reg
  exact hu.continuousOn.mono hsub

theorem contOn_v (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry v) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, _, hsub, _, hv, _⟩ := h.exists_open_reg
  exact hv.continuousOn.mono hsub

theorem contOn_p (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry p) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, _, hsub, _, _, hp⟩ := h.exists_open_reg
  exact hp.continuousOn.mono hsub

theorem contOn_ux (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialX2D u)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact (continuousOn_partialX2D_of_contDiffOn hU (hu.of_le (by norm_num))).mono hsub

theorem contOn_uy (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialY2D u)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact (continuousOn_partialY2D_of_contDiffOn hU (hu.of_le (by norm_num))).mono hsub

theorem contOn_uxx (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialXX2D u)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact (continuousOn_partialXX2D_of_contDiffOn hU hu).mono hsub

theorem contOn_uyy (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialYY2D u)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, hu, _, _⟩ := h.exists_open_reg
  exact (continuousOn_partialYY2D_of_contDiffOn hU hu).mono hsub

theorem contOn_vx (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialX2D v)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact (continuousOn_partialX2D_of_contDiffOn hU (hv.of_le (by norm_num))).mono hsub

theorem contOn_vy (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialY2D v)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact (continuousOn_partialY2D_of_contDiffOn hU (hv.of_le (by norm_num))).mono hsub

theorem contOn_vxx (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialXX2D v)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact (continuousOn_partialXX2D_of_contDiffOn hU hv).mono hsub

theorem contOn_vyy (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialYY2D v)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, _, hv, _⟩ := h.exists_open_reg
  exact (continuousOn_partialYY2D_of_contDiffOn hU hv).mono hsub

theorem contOn_px (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialX2D p)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, _, _, hp⟩ := h.exists_open_reg
  exact (continuousOn_partialX2D_of_contDiffOn hU hp).mono hsub

theorem contOn_py (h : IsErrorSpatialState Lx Ly F psiVal u v p) :
    ContinuousOn (Function.uncurry (partialY2D p)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
  obtain ⟨_, hU, hsub, _, _, hp⟩ := h.exists_open_reg
  exact (continuousOn_partialY2D_of_contDiffOn hU hp).mono hsub

end IsErrorSpatialState

/-- The equilibrium zero error state $(u, v, p) = (0, 0, 0)$ with $\psi = 0$ satisfies
`IsErrorSpatialState` for every interval-integrable spatial profile $F$ (including discontinuous
profiles such as Example 1). -/
theorem isErrorSpatialState_zero (Lx Ly : ℝ) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 Lx) :
    IsErrorSpatialState Lx Ly F 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) where
  u_bot _ _ := rfl
  u_top _ _ := rfl
  u_per _ _ := rfl
  v_per _ _ := rfl
  vx_per _ _ := by simp [partialX2D_const_x]
  p_per _ _ := rfl
  v_bot _ _ := by simp
  v_top _ _ := by simp
  incompressible _ _ _ _ := by simp [partialX2D_const_x, partialY2D_const_y]
  exists_open_reg := ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  integrable_F := hF

/-! ### Section II.B: Example 1 Piecewise-Constant Profile and Remark 1 Sinusoidal Profile -/

/-- Value of `exampleProfileF` at $x = 0$ for $\epsilon > 0$. -/
theorem exampleProfileF_zero {Lx θ ε : ℝ} (hε : 0 < ε) :
    exampleProfileF Lx θ ε 0 = θ * (2 * ε - Lx) / (2 * ε) := by
  have hnot : (0 : ℝ) ∉ Set.Ico ε (Lx - ε) := fun h ↦ by linarith [h.1]
  rw [exampleProfileF_def, ite_eq_right hnot]

/-- Value of `exampleProfileF` at $x = L_x$ for $\epsilon > 0$. -/
theorem exampleProfileF_Lx {Lx θ ε : ℝ} (hε : 0 < ε) :
    exampleProfileF Lx θ ε Lx = θ * (2 * ε - Lx) / (2 * ε) := by
  have hnot : Lx ∉ Set.Ico ε (Lx - ε) := fun h ↦ by linarith [h.2]
  rw [exampleProfileF_def, ite_eq_right hnot]

/-- Periodicity $F(0) = F(L_x)$ of `exampleProfileF` for $\epsilon > 0$. -/
theorem exampleProfileF_zero_eq_Lx {Lx θ ε : ℝ} (hε : 0 < ε) :
    exampleProfileF Lx θ ε 0 = exampleProfileF Lx θ ε Lx := by
  rw [exampleProfileF_zero hε, exampleProfileF_Lx hε]

/-- The derivative of `exampleProfileF` at $x = 0$ vanishes for $\epsilon > 0$. -/
theorem deriv_exampleProfileF_zero {Lx θ ε : ℝ} (hε : 0 < ε) :
    deriv (exampleProfileF Lx θ ε) 0 = 0 := by
  have hEq : exampleProfileF Lx θ ε =ᶠ[nhds 0] fun _ ↦ θ * (2 * ε - Lx) / (2 * ε) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε] with x hx
    have hnot : x ∉ Set.Ico ε (Lx - ε) := fun hmem ↦ by linarith [hx.2, hmem.1]
    rw [exampleProfileF_def, ite_eq_right hnot]
  rw [hEq.deriv_eq, deriv_const]

/-- The derivative of `exampleProfileF` at $x = L_x$ vanishes for $\epsilon > 0$. -/
theorem deriv_exampleProfileF_Lx {Lx θ ε : ℝ} (hε : 0 < ε) :
    deriv (exampleProfileF Lx θ ε) Lx = 0 := by
  have hEq : exampleProfileF Lx θ ε =ᶠ[nhds Lx] fun _ ↦ θ * (2 * ε - Lx) / (2 * ε) := by
    filter_upwards [Ioo_mem_nhds (by linarith : Lx - ε < Lx) (by linarith : Lx < Lx + ε)] with x hx
    have hnot : x ∉ Set.Ico ε (Lx - ε) := fun hmem ↦ by linarith [hx.1, hmem.2]
    rw [exampleProfileF_def, ite_eq_right hnot]
  rw [hEq.deriv_eq, deriv_const]

/-- Helper lemma: interval integrability and exact integral over $0..L_x$ of a three-piece step
function equal to $c_2$ on $[\epsilon, L_x - \epsilon)$ and $c_1$ outside, when
$0 < \epsilon < L_x / 2$. -/
private lemma intervalIntegrable_and_integral_stepIco
    {Lx ε : ℝ} (hε : 0 < ε) (hε2 : ε < Lx / 2) (c₁ c₂ : ℝ) :
    IntervalIntegrable (fun x ↦ if x ∈ Set.Ico ε (Lx - ε) then c₂ else c₁) volume 0 Lx ∧
      (∫ x in (0 : ℝ)..Lx, (if x ∈ Set.Ico ε (Lx - ε) then c₂ else c₁)) =
        (Lx - 2 * ε) * c₂ + 2 * ε * c₁ := by
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Ico ε (Lx - ε) then c₂ else c₁
  have hEq1 : EqOn (fun _ ↦ c₁) g (uIoo 0 ε) := by
    intro x hx
    rw [uIoo_of_le hε.le] at hx
    have hnot : x ∉ Set.Ico ε (Lx - ε) := fun hmem ↦ by linarith [hx.2, hmem.1]
    dsimp [g]
    rw [ite_eq_right hnot]
  have hEq2 : EqOn (fun _ ↦ c₂) g (uIoo ε (Lx - ε)) := by
    intro x hx
    rw [uIoo_of_le (by linarith)] at hx
    have hmem : x ∈ Set.Ico ε (Lx - ε) := ⟨hx.1.le, hx.2⟩
    dsimp [g]
    rw [ite_eq_left hmem]
  have hEq3 : EqOn (fun _ ↦ c₁) g (uIoo (Lx - ε) Lx) := by
    intro x hx
    rw [uIoo_of_le (by linarith)] at hx
    have hnot : x ∉ Set.Ico ε (Lx - ε) := fun hmem ↦ by linarith [hx.1, hmem.2]
    dsimp [g]
    rw [ite_eq_right hnot]
  have hint1 : IntervalIntegrable g volume 0 ε :=
    (intervalIntegrable_const (c := c₁)).congr_uIoo hEq1
  have hint2 : IntervalIntegrable g volume ε (Lx - ε) :=
    (intervalIntegrable_const (c := c₂)).congr_uIoo hEq2
  have hint3 : IntervalIntegrable g volume (Lx - ε) Lx :=
    (intervalIntegrable_const (c := c₁)).congr_uIoo hEq3
  have hint : IntervalIntegrable g volume 0 Lx := (hint1.trans hint2).trans hint3
  refine ⟨hint, ?_⟩
  have hI1 : (∫ x in (0 : ℝ)..ε, g x) = ε * c₁ := by
    rw [← intervalIntegral.integral_congr_uIoo hEq1]
    simp
  have hI2 : (∫ x in ε..(Lx - ε), g x) = (Lx - 2 * ε) * c₂ := by
    rw [← intervalIntegral.integral_congr_uIoo hEq2, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hI3 : (∫ x in (Lx - ε)..Lx, g x) = ε * c₁ := by
    rw [← intervalIntegral.integral_congr_uIoo hEq3, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2, hI3]
  ring

/-- Interval integrability of `exampleProfileF` on $0..L_x$ for $0 < \epsilon < L_x / 2$. -/
theorem intervalIntegrable_exampleProfileF {Lx θ ε : ℝ} (hε : 0 < ε) (hε2 : ε < Lx / 2) :
    IntervalIntegrable (exampleProfileF Lx θ ε) volume 0 Lx := by
  have h := (intervalIntegrable_and_integral_stepIco hε hε2 (θ * (2 * ε - Lx) / (2 * ε)) θ).1
  have hEq : exampleProfileF Lx θ ε =
      fun x ↦ if x ∈ Set.Ico ε (Lx - ε) then θ else θ * (2 * ε - Lx) / (2 * ε) := by
    ext x; exact exampleProfileF_def Lx θ ε x
  rwa [hEq]

/-- Zero spatial mean $\int_0^{L_x} F(x)\,dx = 0$ of `exampleProfileF` for
$0 < \epsilon < L_x / 2$. -/
theorem integral_exampleProfileF_eq_zero {Lx θ ε : ℝ} (hε : 0 < ε) (hε2 : ε < Lx / 2) :
    (∫ x in (0 : ℝ)..Lx, exampleProfileF Lx θ ε x) = 0 := by
  have h := (intervalIntegrable_and_integral_stepIco hε hε2 (θ * (2 * ε - Lx) / (2 * ε)) θ).2
  have hEq : (fun x ↦ exampleProfileF Lx θ ε x) =
      fun x ↦ if x ∈ Set.Ico ε (Lx - ε) then θ else θ * (2 * ε - Lx) / (2 * ε) := by
    ext x; exact exampleProfileF_def Lx θ ε x
  rw [hEq, h]
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp
  ring

/-- Interval integrability of $(F(x))^3$ on $0..L_x$ for `exampleProfileF` when
$0 < \epsilon < L_x / 2$. -/
theorem intervalIntegrable_exampleProfileF_cube {Lx θ ε : ℝ} (hε : 0 < ε) (hε2 : ε < Lx / 2) :
    IntervalIntegrable (fun x ↦ exampleProfileF Lx θ ε x ^ 3) volume 0 Lx := by
  have h :=
    (intervalIntegrable_and_integral_stepIco hε hε2
      ((θ * (2 * ε - Lx) / (2 * ε)) ^ 3) (θ ^ 3)).1
  refine h.congr_uIoo ?_
  intro x _
  dsimp only
  rw [exampleProfileF_def]
  split_ifs <;> rfl

/-- Exact spatial cubic mean formula `\eqref{cubic_mean_value}` for `exampleProfileF` when
$0 < \epsilon < L_x / 2$. -/
theorem integral_exampleProfileF_cube {Lx θ ε : ℝ} (hε : 0 < ε) (hε2 : ε < Lx / 2) :
    (∫ x in (0 : ℝ)..Lx, exampleProfileF Lx θ ε x ^ 3) =
      θ ^ 3 * ((Lx - 2 * ε) + (2 * ε - Lx) ^ 3 / (4 * ε ^ 2)) := by
  have h :=
    (intervalIntegrable_and_integral_stepIco hε hε2
      ((θ * (2 * ε - Lx) / (2 * ε)) ^ 3) (θ ^ 3)).2
  have hcongr :
      (∫ x in (0 : ℝ)..Lx, exampleProfileF Lx θ ε x ^ 3) =
        ∫ x in (0 : ℝ)..Lx,
          (if x ∈ Set.Ico ε (Lx - ε) then θ ^ 3 else (θ * (2 * ε - Lx) / (2 * ε)) ^ 3) := by
    apply intervalIntegral.integral_congr_uIoo
    intro x _
    dsimp only
    rw [exampleProfileF_def]
    split_ifs <;> rfl
  rw [hcongr, h]
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp
  ring

/-- The spatial cubic mean of `exampleProfileF` is nonzero whenever $\theta \neq 0$,
$0 < \epsilon < L_x / 2$, and $\epsilon \neq L_x / 4$. -/
theorem integral_exampleProfileF_cube_ne_zero {Lx θ ε : ℝ}
    (hθ : θ ≠ 0) (hε : 0 < ε) (hε2 : ε < Lx / 2) (hε4 : ε ≠ Lx / 4) :
    (∫ x in (0 : ℝ)..Lx, exampleProfileF Lx θ ε x ^ 3) ≠ 0 := by
  rw [integral_exampleProfileF_cube hε hε2]
  have hε0 : ε ≠ 0 := hε.ne'
  have hfac :
      (Lx - 2 * ε) + (2 * ε - Lx) ^ 3 / (4 * ε ^ 2) =
        (Lx - 2 * ε) * Lx * (4 * ε - Lx) / (4 * ε ^ 2) := by
    field_simp
    ring
  rw [hfac]
  have h1 : θ ^ 3 ≠ 0 := pow_ne_zero 3 hθ
  have h2 : Lx - 2 * ε ≠ 0 := by linarith
  have h3 : Lx ≠ 0 := by linarith
  have h4 : 4 * ε - Lx ≠ 0 := by
    intro h0
    apply hε4
    linarith
  have h5 : 4 * ε ^ 2 ≠ 0 := by positivity
  exact mul_ne_zero h1 (div_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h4) h5)

/-- The piecewise-constant profile `exampleProfileF` from Example 1 satisfies all conditions of
`IsAdmissibleSpatialProfile` for $\theta \neq 0$, $0 < \epsilon < L_x / 2$, and
$\epsilon \neq L_x / 4$. -/
theorem isAdmissibleSpatialProfile_exampleProfileF {Lx θ ε : ℝ}
    (hθ : θ ≠ 0) (hε : 0 < ε) (hε2 : ε < Lx / 2) (hε4 : ε ≠ Lx / 4) :
    IsAdmissibleSpatialProfile Lx (exampleProfileF Lx θ ε) where
  periodic_val := exampleProfileF_zero_eq_Lx hε
  periodic_deriv := by
    rw [deriv_exampleProfileF_zero hε, deriv_exampleProfileF_Lx hε]
  integrable_F := intervalIntegrable_exampleProfileF hε hε2
  mean_zero := integral_exampleProfileF_eq_zero hε hε2
  cubic_mean_ne_zero := integral_exampleProfileF_cube_ne_zero hθ hε hε2 hε4

/-- When $\epsilon > L_x / 2$, the middle interval $[\epsilon, L_x - \epsilon)$ is empty and
`exampleProfileF` collapses everywhere to the constant $\theta (2\epsilon - L_x) / (2\epsilon)$. -/
theorem exampleProfileF_of_half_lt {Lx θ ε : ℝ} (h : Lx / 2 < ε) (x : ℝ) :
    exampleProfileF Lx θ ε x = θ * (2 * ε - Lx) / (2 * ε) := by
  have hnot : x ∉ Set.Ico ε (Lx - ε) := fun hmem ↦ by linarith [hmem.1, hmem.2]
  rw [exampleProfileF_def, ite_eq_right hnot]

/-- When $L_x > 0$, $\theta \neq 0$, and $\epsilon > L_x / 2$, the spatial integral
$\int_0^{L_x} F(x)\,dx$ of `exampleProfileF` is nonzero, confirming that the zero-mean
property requires $\epsilon < L_x / 2$. -/
theorem integral_exampleProfileF_ne_zero_of_half_lt {Lx θ ε : ℝ}
    (hLx : 0 < Lx) (hθ : θ ≠ 0) (h : Lx / 2 < ε) :
    (∫ x in (0 : ℝ)..Lx, exampleProfileF Lx θ ε x) ≠ 0 := by
  simp_rw [exampleProfileF_of_half_lt h]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hε : 0 < ε := by linarith
  have h1 : Lx ≠ 0 := hLx.ne'
  have h2 : 2 * ε - Lx ≠ 0 := by linarith
  have h3 : 2 * ε ≠ 0 := by positivity
  exact mul_ne_zero h1 (div_ne_zero (mul_ne_zero hθ h2) h3)

/-- The open-loop sinusoidal boundary control profile of Remark 1 has zero spatial mean over one
wavelength $[0, 2\pi / \omega]$ whenever $\omega \neq 0$. -/
theorem integral_sinusoidalControlProfile_eq_zero (A : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c t : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi / ω), sinusoidalControlProfile A ω c x t) = 0 := by
  let F₁ : ℝ → ℝ := fun x ↦ (-2 * A / ω) * Real.sin (ω * (x - c * t))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt F₁ (sinusoidalControlProfile A ω c x t) x := by
    intro x _
    have hlin : HasDerivAt (fun x' : ℝ ↦ ω * (x' - c * t)) (ω * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).const_mul ω
    have hsin : HasDerivAt (fun x' : ℝ ↦ Real.sin (ω * (x' - c * t)))
        (Real.cos (ω * (x - c * t)) * (ω * (1 - 0))) x := hlin.sin
    convert hsin.const_mul (-2 * A / ω) using 1
    rw [sinusoidalControlProfile_def]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x ↦ sinusoidalControlProfile A ω c x t)
      volume 0 (2 * Real.pi / ω) := by
    have hEq : (fun x ↦ sinusoidalControlProfile A ω c x t) =
        fun x ↦ -2 * A * Real.cos (ω * (x - c * t)) := by
      ext x; exact sinusoidalControlProfile_def A ω c x t
    rw [hEq]
    exact (by fun_prop : Continuous fun x ↦ -2 * A * Real.cos (ω * (x - c * t))).intervalIntegrable
      0 (2 * Real.pi / ω)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F₁]
  have harg : ω * (2 * Real.pi / ω - c * t) = ω * (0 - c * t) + 2 * Real.pi := by
    field_simp
    ring
  rw [harg, Real.sin_add_two_pi, sub_self]

/-- The open-loop sinusoidal boundary control profile of Remark 1 has zero spatial cubic mean
over one wavelength $[0, 2\pi / \omega]$ whenever $\omega \neq 0$, explaining why it does not
activate the cubic convection stabilization mechanism. -/
theorem integral_sinusoidalControlProfile_cube_eq_zero (A : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c t : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi / ω), sinusoidalControlProfile A ω c x t ^ 3) = 0 := by
  let F₃ : ℝ → ℝ := fun x ↦
    (-8 * A ^ 3 / ω) *
      ((3 / 4) * Real.sin (ω * (x - c * t)) + (1 / 12) * Real.sin (3 * (ω * (x - c * t))))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt F₃ (sinusoidalControlProfile A ω c x t ^ 3) x := by
    intro x _
    let u := ω * (x - c * t)
    have hlin1 : HasDerivAt (fun x' : ℝ ↦ ω * (x' - c * t)) (ω * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).const_mul ω
    have hlin3 : HasDerivAt (fun x' : ℝ ↦ 3 * (ω * (x' - c * t))) (3 * (ω * (1 - 0))) x :=
      hlin1.const_mul 3
    have hsin1 : HasDerivAt (fun x' : ℝ ↦ Real.sin (ω * (x' - c * t)))
        (Real.cos u * (ω * (1 - 0))) x := hlin1.sin
    have hsin3 : HasDerivAt (fun x' : ℝ ↦ Real.sin (3 * (ω * (x' - c * t))))
        (Real.cos (3 * u) * (3 * (ω * (1 - 0)))) x := hlin3.sin
    have hcomb := ((hsin1.const_mul (3 / 4)).add (hsin3.const_mul (1 / 12))).const_mul
      (-8 * A ^ 3 / ω)
    convert hcomb using 1
    rw [sinusoidalControlProfile_def]
    change (-2 * A * Real.cos u) ^ 3 = _
    have hcos3 : Real.cos (3 * u) = 4 * Real.cos u ^ 3 - 3 * Real.cos u :=
      Real.cos_three_mul u
    rw [hcos3]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x ↦ sinusoidalControlProfile A ω c x t ^ 3)
      volume 0 (2 * Real.pi / ω) := by
    have hEq : (fun x ↦ sinusoidalControlProfile A ω c x t ^ 3) =
        fun x ↦ (-2 * A * Real.cos (ω * (x - c * t))) ^ 3 := by
      ext x; rw [sinusoidalControlProfile_def]
    rw [hEq]
    have hcont : Continuous fun x ↦ (-2 * A * Real.cos (ω * (x - c * t))) ^ 3 := by fun_prop
    exact hcont.intervalIntegrable 0 (2 * Real.pi / ω)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F₃]
  have harg1 : ω * (2 * Real.pi / ω - c * t) = ω * (0 - c * t) + 2 * Real.pi := by
    field_simp
    ring
  have harg3 :
      3 * (ω * (2 * Real.pi / ω - c * t)) =
        3 * (ω * (0 - c * t)) + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by
    field_simp
    ring
  rw [harg3, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi,
    harg1, Real.sin_add_two_pi, sub_self]

end Papers.arxiv_2403_15958
