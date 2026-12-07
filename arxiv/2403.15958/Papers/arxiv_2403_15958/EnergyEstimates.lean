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

public import Papers.arxiv_2403_15958.ChannelFlow

/-!
# Section III.B: 2D $L^2$ Energy Estimates for Diffusion, Pressure, and Convection

This module formalizes Section III.B.1 (diffusion contribution
`\eqref{laplace1}`–`\eqref{important2}`),
Section III.B.2 (pressure contribution `\eqref{pressure_add1}`–`\eqref{important3}`), and
Section III.B.3 (nonlinear and Poiseuille-transport convection contributions
`\eqref{eq8}`–`\eqref{important7}`) of Mohamed Camil Belhadjoudja, Miroslav Krstic, and Emmanuel
Witrant, *"Convection-Enabled Boundary Control of a 2D Channel Flow"* (`arXiv:2403.15958v2`),
under standard Lean axioms. All estimates hold on the compact channel domain
$[0, L_x] \times [0, L_y]$ with $L_x > 0$, $L_y > 0$ for any interval-integrable spatial boundary
profile $F$ (including the discontinuous piecewise-constant profile of Example 1).

## Main declarations

- `Papers.arxiv_2403_15958.partialX2D_u_bot_eq_zero`,
  `Papers.arxiv_2403_15958.partialX2D_u_top_eq_zero`,
  `Papers.arxiv_2403_15958.partialY2D_v_bot_eq_zero`,
  `Papers.arxiv_2403_15958.partialY2D_v_top_eq_zero`,
  `Papers.arxiv_2403_15958.partialY2D_v_zero_eq_Lx`,
  `Papers.arxiv_2403_15958.partialX2D_u_zero_eq_Lx`:
  boundary derivative and periodicity consequences of incompressibility and no-slip walls.
- `Papers.arxiv_2403_15958.integral_u_laplacian_decomp`,
  `Papers.arxiv_2403_15958.integral_u_laplacian`,
  `Papers.arxiv_2403_15958.integral_v_laplacian`,
  `Papers.arxiv_2403_15958.diffusion_contribution_nonpos`:
  Section III.B.1 diffusion contribution identities `\eqref{laplace1}`, `\eqref{important1}`,
  and `\eqref{important2}`.
- `Papers.arxiv_2403_15958.integral_u_partialX_p_decomp`,
  `Papers.arxiv_2403_15958.integral_u_partialX_p`,
  `Papers.arxiv_2403_15958.integral_v_partialY_p_decomp`,
  `Papers.arxiv_2403_15958.integral_v_partialY_p`,
  `Papers.arxiv_2403_15958.integral_pressure_contribution`:
  Section III.B.2 pressure contribution identities `\eqref{pressure_add1}`–`\eqref{important3}`.
- `Papers.arxiv_2403_15958.integral_u_sq_partialX_u_decomp`,
  `Papers.arxiv_2403_15958.integral_u_sq_partialX_u_eq_zero`,
  `Papers.arxiv_2403_15958.integral_u_convectionX_eq_uvuY`,
  `Papers.arxiv_2403_15958.u_divergence_form_convectionX`,
  `Papers.arxiv_2403_15958.integral_u_convectionX_ibp_decomp`,
  `Papers.arxiv_2403_15958.integral_u_convectionX_eq_neg_uvuY`,
  `Papers.arxiv_2403_15958.integral_u_convectionX_eq_zero`,
  `Papers.arxiv_2403_15958.integral_v_sq_partialY_v_decomp`,
  `Papers.arxiv_2403_15958.integral_v_sq_partialY_v`,
  `Papers.arxiv_2403_15958.integral_v_convectionY_first`,
  `Papers.arxiv_2403_15958.v_divergence_form_convectionY`,
  `Papers.arxiv_2403_15958.integral_v_convectionY_ibp_decomp`,
  `Papers.arxiv_2403_15958.integral_v_convectionY_second`,
  `Papers.arxiv_2403_15958.integral_vx_u_v_eq`,
  `Papers.arxiv_2403_15958.integral_v_convectionY`,
  `Papers.arxiv_2403_15958.integral_u_poiseuilleU_partialX_u_decomp`,
  `Papers.arxiv_2403_15958.integral_u_poiseuilleU_partialX_u_eq_zero`,
  `Papers.arxiv_2403_15958.integral_v_poiseuilleU_partialX_v_eq_zero`:
  Section III.B.3 nonlinear and Poiseuille-transport convection identities
  `\eqref{eq8}`–`\eqref{important7}`.
-/

public section

namespace Papers.arxiv_2403_15958

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

variable {Lx Ly R a : ℝ} {F : ℝ → ℝ} {psiVal : ℝ} {u v p : ℝ → ℝ → ℝ}

/-! ### Compact-Box Continuity, Boundary Derivative, and 1D Integration-by-Parts Helpers -/

private lemma deriv_eq_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ x ∈ Set.Icc a b, f x = 0) (hc : ContinuousOn (deriv f) (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : deriv f x = 0 := by
  have hIoo : ∀ s ∈ Set.Ioo a b, deriv f s = 0 := by
    intro s hs
    have hEv : f =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hf0 t (Ioo_subset_Icc_self ht)
    rw [hEv.deriv_eq, deriv_const]
  have hne : (𝓝[Set.Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact hx)
  have h1 : Tendsto (deriv f) (𝓝[Set.Ioo a b] x) (𝓝 (deriv f x)) :=
    (hc x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have h2 : Tendsto (deriv f) (𝓝[Set.Ioo a b] x) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoo s hs).symm)
  exact tendsto_nhds_unique h1 h2

private lemma deriv_eq_on_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x)
    (hcf : ContinuousOn (deriv f) (Set.Icc a b))
    (hcg : ContinuousOn (deriv g) (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : deriv f x = deriv g x := by
  have hIoo : ∀ s ∈ Set.Ioo a b, deriv f s = deriv g s := by
    intro s hs
    have hEv : f =ᶠ[𝓝 s] g := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hfg t (Ioo_subset_Icc_self ht)
    exact hEv.deriv_eq
  have hne : (𝓝[Set.Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact hx)
  have h1 : Tendsto (deriv f) (𝓝[Set.Ioo a b] x) (𝓝 (deriv f x)) :=
    (hcf x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have h2 : Tendsto (deriv f) (𝓝[Set.Ioo a b] x) (𝓝 (deriv g x)) :=
    ((hcg x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoo s hs).symm)
  exact tendsto_nhds_unique h1 h2

private lemma contOn_deriv_x_of_partialX2D {w : ℝ → ℝ → ℝ} {y : ℝ}
    (h : ContinuousOn (fun x ↦ partialX2D w x y) (Set.Icc 0 Lx)) :
    ContinuousOn (deriv fun x ↦ w x y) (Set.Icc 0 Lx) := by
  have hEq : (deriv fun x ↦ w x y) = fun x ↦ partialX2D w x y := by
    ext x; exact (partialX2D_def w x y).symm
  rwa [hEq]

private lemma contOn_deriv_y_of_partialY2D {w : ℝ → ℝ → ℝ} {x : ℝ}
    (h : ContinuousOn (fun y ↦ partialY2D w x y) (Set.Icc 0 Ly)) :
    ContinuousOn (deriv fun y ↦ w x y) (Set.Icc 0 Ly) := by
  have hEq : (deriv fun y ↦ w x y) = fun y ↦ partialY2D w x y := by
    ext y; exact (partialY2D_def w x y).symm
  rwa [hEq]

private lemma contOn_deriv_x_of_partialXX2D {w : ℝ → ℝ → ℝ} {y : ℝ}
    (h : ContinuousOn (fun x ↦ partialXX2D w x y) (Set.Icc 0 Lx)) :
    ContinuousOn (deriv fun x ↦ partialX2D w x y) (Set.Icc 0 Lx) := by
  have hEq : (deriv fun x ↦ partialX2D w x y) = fun x ↦ partialXX2D w x y := by
    ext x; exact (partialXX2D_def w x y).symm
  rwa [hEq]

private lemma contOn_deriv_y_of_partialYY2D {w : ℝ → ℝ → ℝ} {x : ℝ}
    (h : ContinuousOn (fun y ↦ partialYY2D w x y) (Set.Icc 0 Ly)) :
    ContinuousOn (deriv fun y ↦ partialY2D w x y) (Set.Icc 0 Ly) := by
  have hEq : (deriv fun y ↦ partialY2D w x y) = fun y ↦ partialYY2D w x y := by
    ext y; exact (partialYY2D_def w x y).symm
  rwa [hEq]

private lemma doubleIntegral_add {f g : ℝ → ℝ → ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, (f x y + g x y)) =
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f x y) +
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, g x y) := by
  have h : EqOn (fun x ↦ ∫ y in (0 : ℝ)..Ly, (f x y + g x y))
      (fun x ↦ (∫ y in (0 : ℝ)..Ly, f x y) + (∫ y in (0 : ℝ)..Ly, g x y)) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    exact intervalIntegral.integral_add
      (intervalIntegrable_y_of_uncurry hLy hf hx)
      (intervalIntegrable_y_of_uncurry hLy hg hx)
  rw [intervalIntegral.integral_congr h]
  exact intervalIntegral.integral_add
    (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hf)
    (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hg)

/-- One-dimensional integration by parts on `[a, b]` for functions differentiable on `[a, b]` with
continuous derivatives on `[a, b]`. -/
theorem integral_mul_deriv_eq_sub {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ f s)
    (hg : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ g s)
    (hcf : ContinuousOn f (Set.Icc a b))
    (hcg : ContinuousOn g (Set.Icc a b))
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdg : ContinuousOn (deriv g) (Set.Icc a b)) :
    (∫ s in a..b, f s * deriv g s) =
      (f b * g b - f a * g a) - ∫ s in a..b, deriv f s * g s := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ f t * g t) (deriv f s * g s + f s * deriv g s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact (hf s hs).hasDerivAt.mul (hg s hs).hasDerivAt
  have hint1 : IntervalIntegrable (fun s ↦ deriv f s * g s) volume a b := by
    have hc : ContinuousOn (fun s ↦ deriv f s * g s) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hdf.mul hcg
    exact hc.intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ f s * deriv g s) volume a b := by
    have hc : ContinuousOn (fun s ↦ f s * deriv g s) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hcf.mul hdg
    exact hc.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- One-dimensional integral of $f(s) f'(s)$ on `[a, b]`. -/
theorem integral_mul_deriv_self {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ f s)
    (hcf : ContinuousOn f (Set.Icc a b))
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∫ s in a..b, f s * deriv f s) = f b ^ 2 / 2 - f a ^ 2 / 2 := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ f t ^ 2 / 2) (f s * deriv f s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have h2 : (fun t ↦ f t ^ 2 / 2) = fun t ↦ (f t * f t) / 2 := by ext t; ring
    rw [h2]
    convert (((hf s hs).hasDerivAt.mul (hf s hs).hasDerivAt).div_const 2) using 1
    ring
  have hint : IntervalIntegrable (fun s ↦ f s * deriv f s) volume a b := by
    have hc : ContinuousOn (fun s ↦ f s * deriv f s) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hcf.mul hdf
    exact hc.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- One-dimensional integral of $f(s)^2 f'(s)$ on `[a, b]`. -/
theorem integral_sq_mul_deriv_self {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ f s)
    (hcf : ContinuousOn f (Set.Icc a b))
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∫ s in a..b, f s ^ 2 * deriv f s) = f b ^ 3 / 3 - f a ^ 3 / 3 := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ f t ^ 3 / 3) (f s ^ 2 * deriv f s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have h3 : (fun t ↦ f t ^ 3 / 3) = fun t ↦ (f t * f t * f t) / 3 := by ext t; ring
    rw [h3]
    convert ((((hf s hs).hasDerivAt.mul (hf s hs).hasDerivAt).mul
      (hf s hs).hasDerivAt).div_const 3) using 1
    dsimp; ring
  have hint : IntervalIntegrable (fun s ↦ f s ^ 2 * deriv f s) volume a b := by
    have hc : ContinuousOn (fun s ↦ f s ^ 2 * deriv f s) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact (hcf.pow 2).mul hdf
    exact hc.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- One-dimensional integration by parts for $f_1(s) (f_2(s) g(s))'$ on `[a, b]`. -/
theorem integral_mul_deriv_mul_eq_sub {f₁ f₂ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf₁ : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ f₁ s)
    (hf₂ : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ f₂ s)
    (hg : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ g s)
    (hcf₁ : ContinuousOn f₁ (Set.Icc a b))
    (hcf₂ : ContinuousOn f₂ (Set.Icc a b))
    (hcg : ContinuousOn g (Set.Icc a b))
    (hdf₁ : ContinuousOn (deriv f₁) (Set.Icc a b))
    (hdf₂ : ContinuousOn (deriv f₂) (Set.Icc a b))
    (hdg : ContinuousOn (deriv g) (Set.Icc a b)) :
    (∫ s in a..b, f₁ s * (deriv f₂ s * g s + f₂ s * deriv g s)) =
      (f₁ b * (f₂ b * g b) - f₁ a * (f₂ a * g a)) -
        ∫ s in a..b, deriv f₁ s * (f₂ s * g s) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ f₁ t * (f₂ t * g t))
        (deriv f₁ s * (f₂ s * g s) + f₁ s * (deriv f₂ s * g s + f₂ s * deriv g s)) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact (hf₁ s hs).hasDerivAt.mul ((hf₂ s hs).hasDerivAt.mul (hg s hs).hasDerivAt)
  have hint1 : IntervalIntegrable (fun s ↦ deriv f₁ s * (f₂ s * g s)) volume a b := by
    have hc : ContinuousOn (fun s ↦ deriv f₁ s * (f₂ s * g s)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hdf₁.mul (hcf₂.mul hcg)
    exact hc.intervalIntegrable
  have hint2 :
      IntervalIntegrable (fun s ↦ f₁ s * (deriv f₂ s * g s + f₂ s * deriv g s)) volume a b := by
    have hc : ContinuousOn (fun s ↦ f₁ s * (deriv f₂ s * g s + f₂ s * deriv g s)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hcf₁.mul ((hdf₂.mul hcg).add (hcf₂.mul hdg))
    exact hc.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- Partial $x$-derivative of the pointwise square $w(x, y)^2$. -/
theorem partialX2D_sq {w : ℝ → ℝ → ℝ} {x y : ℝ}
    (hw : DifferentiableAt ℝ (fun x' ↦ w x' y) x) :
    partialX2D (fun x' y' ↦ w x' y' ^ 2) x y = 2 * w x y * partialX2D w x y := by
  rw [partialX2D_def, partialX2D_def]
  have h2 : (fun x' ↦ w x' y ^ 2) = fun x' ↦ w x' y * w x' y := by ext x'; ring
  rw [h2]
  have hd : HasDerivAt (fun x' ↦ w x' y * w x' y)
      (2 * w x y * deriv (fun x' ↦ w x' y) x) x := by
    convert (hw.hasDerivAt.mul hw.hasDerivAt) using 1
    ring
  exact hd.deriv

/-- Partial $y$-derivative of the pointwise square $w(x, y)^2$. -/
theorem partialY2D_sq {w : ℝ → ℝ → ℝ} {x y : ℝ}
    (hw : DifferentiableAt ℝ (fun y' ↦ w x y') y) :
    partialY2D (fun x' y' ↦ w x' y' ^ 2) x y = 2 * w x y * partialY2D w x y := by
  rw [partialY2D_def, partialY2D_def]
  have h2 : (fun y' ↦ w x y' ^ 2) = fun y' ↦ w x y' * w x y' := by ext y'; ring
  rw [h2]
  have hd : HasDerivAt (fun y' ↦ w x y' * w x y')
      (2 * w x y * deriv (fun y' ↦ w x y') y) y := by
    convert (hw.hasDerivAt.mul hw.hasDerivAt) using 1
    ring
  exact hd.deriv

/-- Partial $x$-derivative of the pointwise product $u(x, y) v(x, y)$. -/
theorem partialX2D_mul {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' y) x)
    (hv : DifferentiableAt ℝ (fun x' ↦ v x' y) x) :
    partialX2D (fun x' y' ↦ u x' y' * v x' y') x y =
      partialX2D u x y * v x y + u x y * partialX2D v x y := by
  rw [partialX2D_def, partialX2D_def, partialX2D_def]
  exact (hu.hasDerivAt.mul hv.hasDerivAt).deriv

/-- Partial $y$-derivative of the pointwise product $u(x, y) v(x, y)$. -/
theorem partialY2D_mul {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun y' ↦ u x y') y)
    (hv : DifferentiableAt ℝ (fun y' ↦ v x y') y) :
    partialY2D (fun x' y' ↦ u x' y' * v x' y') x y =
      partialY2D u x y * v x y + u x y * partialY2D v x y := by
  rw [partialY2D_def, partialY2D_def, partialY2D_def]
  exact (hu.hasDerivAt.mul hv.hasDerivAt).deriv

/-! ### Boundary Derivative Consequences of Incompressibility and Wall Conditions -/

/-- No-slip bottom boundary condition $u(x, 0) = 0$ on $[0, L_x]$ implies $u_x(x, 0) = 0$
for all $x \in [0, L_x]$ whenever $L_x > 0$ and $L_y \ge 0$. -/
theorem partialX2D_u_bot_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 < Lx) (hLy : 0 ≤ Ly) {x : ℝ} (hx : x ∈ Set.Icc 0 Lx) :
    partialX2D u x 0 = 0 := by
  rw [partialX2D_def]
  exact deriv_eq_zero_on_Icc hLx h.u_bot
    (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_ux ⟨le_rfl, hLy⟩)) hx

/-- No-slip top boundary condition $u(x, L_y) = 0$ on $[0, L_x]$ implies $u_x(x, L_y) = 0$
for all $x \in [0, L_x]$ whenever $L_x > 0$ and $L_y \ge 0$. -/
theorem partialX2D_u_top_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 < Lx) (hLy : 0 ≤ Ly) {x : ℝ} (hx : x ∈ Set.Icc 0 Lx) :
    partialX2D u x Ly = 0 := by
  rw [partialX2D_def]
  exact deriv_eq_zero_on_Icc hLx h.u_top
    (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_ux ⟨hLy, le_rfl⟩)) hx

/-- Pointwise incompressibility $u_x + v_y = 0$ on $[0, L_x] \times [0, L_y]$ rewritten as
$u_x = -v_y$. -/
theorem partialX2D_u_eq_neg_partialY2D_v
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    partialX2D u x y = -partialY2D v x y := by
  linarith [h.incompressible x hx y hy]

/-- Pointwise incompressibility $u_x + v_y = 0$ on $[0, L_x] \times [0, L_y]$ rewritten as
$v_y = -u_x$. -/
theorem partialY2D_v_eq_neg_partialX2D_u
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    partialY2D v x y = -partialX2D u x y := by
  linarith [h.incompressible x hx y hy]

/-- Incompressibility and $u(x, 0) = 0$ imply $v_y(x, 0) = 0$ along the bottom wall. -/
theorem partialY2D_v_bot_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 < Lx) (hLy : 0 ≤ Ly) {x : ℝ} (hx : x ∈ Set.Icc 0 Lx) :
    partialY2D v x 0 = 0 := by
  rw [partialY2D_v_eq_neg_partialX2D_u h hx ⟨le_rfl, hLy⟩,
    partialX2D_u_bot_eq_zero h hLx hLy hx, neg_zero]

/-- Incompressibility and $u(x, L_y) = 0$ imply $v_y(x, L_y) = 0$ along the top wall. -/
theorem partialY2D_v_top_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 < Lx) (hLy : 0 ≤ Ly) {x : ℝ} (hx : x ∈ Set.Icc 0 Lx) :
    partialY2D v x Ly = 0 := by
  rw [partialY2D_v_eq_neg_partialX2D_u h hx ⟨hLy, le_rfl⟩,
    partialX2D_u_top_eq_zero h hLx hLy hx, neg_zero]

/-- Differentiating the streamwise periodicity condition $v(0, y) = v(L_x, y)$ with respect to $y$
yields $v_y(0, y) = v_y(L_x, y)$ on $[0, L_y]$. -/
theorem partialY2D_v_zero_eq_Lx
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 ≤ Lx) (hLy : 0 < Ly) {y : ℝ} (hy : y ∈ Set.Icc 0 Ly) :
    partialY2D v 0 y = partialY2D v Lx y := by
  rw [partialY2D_def, partialY2D_def]
  exact deriv_eq_on_Icc hLy h.v_per
    (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_vy ⟨le_rfl, hLx⟩))
    (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_vy ⟨hLx, le_rfl⟩)) hy

/-- Combining $u_x = -v_y$ with $v_y(0, y) = v_y(L_x, y)$ yields streamwise periodicity
$u_x(0, y) = u_x(L_x, y)$ on $[0, L_y]$. -/
theorem partialX2D_u_zero_eq_Lx
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 ≤ Lx) (hLy : 0 < Ly) {y : ℝ} (hy : y ∈ Set.Icc 0 Ly) :
    partialX2D u 0 y = partialX2D u Lx y := by
  rw [partialX2D_u_eq_neg_partialY2D_v h ⟨le_rfl, hLx⟩ hy,
    partialX2D_u_eq_neg_partialY2D_v h ⟨hLx, le_rfl⟩ hy,
    partialY2D_v_zero_eq_Lx h hLx hLy hy]

/-! ### Section III.B.1: Contribution of Diffusion -/

/-- General 2D integration-by-parts decomposition for
$\int_0^{L_x} \int_0^{L_y} w \Delta w\,dy\,dx$ on $[0, L_x] \times [0, L_y]$. -/
private theorem integral_mul_laplacian2D_decomp {w : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hdw_x : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, DifferentiableAt ℝ (fun x' ↦ w x' y) x)
    (hdwx_x : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      DifferentiableAt ℝ (fun x' ↦ partialX2D w x' y) x)
    (hdw_y : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, DifferentiableAt ℝ (fun y' ↦ w x y') y)
    (hdwy_y : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      DifferentiableAt ℝ (fun y' ↦ partialY2D w x y') y)
    (hcw : ContinuousOn (Function.uncurry w) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    (hcwx : ContinuousOn (Function.uncurry (partialX2D w)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    (hcwy : ContinuousOn (Function.uncurry (partialY2D w)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    (hcwxx : ContinuousOn (Function.uncurry (partialXX2D w)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    (hcwyy : ContinuousOn (Function.uncurry (partialYY2D w)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, w x y * laplacian2D w x y) =
      -(∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          (partialX2D w x y ^ 2 + partialY2D w x y ^ 2)) +
        (∫ y in (0 : ℝ)..Ly,
          (w Lx y * partialX2D w Lx y - w 0 y * partialX2D w 0 y)) +
        (∫ x in (0 : ℝ)..Lx,
          (w x Ly * partialY2D w x Ly - w x 0 * partialY2D w x 0)) := by
  have hc_w_wxx : ContinuousOn (Function.uncurry fun x y ↦ w x y * partialXX2D w x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hcw.mul hcwxx
  have hc_w_wyy : ContinuousOn (Function.uncurry fun x y ↦ w x y * partialYY2D w x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hcw.mul hcwyy
  have hc_wx_sq : ContinuousOn (Function.uncurry fun x y ↦ partialX2D w x y ^ 2)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hcwx.pow 2
  have hc_wy_sq : ContinuousOn (Function.uncurry fun x y ↦ partialY2D w x y ^ 2)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hcwy.pow 2
  have hsplit :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, w x y * laplacian2D w x y) =
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, w x y * partialXX2D w x y) +
          (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, w x y * partialYY2D w x y) := by
    simp_rw [laplacian2D_def, mul_add]
    exact doubleIntegral_add hLx hLy hc_w_wxx hc_w_wyy
  have hIyy_inner : EqOn
      (fun x ↦ ∫ y in (0 : ℝ)..Ly, w x y * partialYY2D w x y)
      (fun x ↦ (w x Ly * partialY2D w x Ly - w x 0 * partialY2D w x 0) -
        ∫ y in (0 : ℝ)..Ly, partialY2D w x y ^ 2) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    have h := integral_mul_deriv_eq_sub hLy
      (fun y hy ↦ hdw_y x hx y hy) (fun y hy ↦ hdwy_y x hx y hy)
      (continuousOn_y_of_uncurry hcw hx) (continuousOn_y_of_uncurry hcwy hx)
      (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry hcwy hx))
      (contOn_deriv_y_of_partialYY2D (continuousOn_y_of_uncurry hcwyy hx))
    simpa only [partialYY2D_def, ← partialY2D_def, sq] using h
  have hCbnd_y :
      ContinuousOn (fun x ↦ w x Ly * partialY2D w x Ly - w x 0 * partialY2D w x 0)
        (uIcc 0 Lx) := by
    rw [uIcc_of_le hLx]
    exact ((continuousOn_x_of_uncurry hcw ⟨hLy, le_rfl⟩).mul
        (continuousOn_x_of_uncurry hcwy ⟨hLy, le_rfl⟩)).sub
      ((continuousOn_x_of_uncurry hcw ⟨le_rfl, hLy⟩).mul
        (continuousOn_x_of_uncurry hcwy ⟨le_rfl, hLy⟩))
  have hIyy :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, w x y * partialYY2D w x y) =
        (∫ x in (0 : ℝ)..Lx, (w x Ly * partialY2D w x Ly - w x 0 * partialY2D w x 0)) -
          ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialY2D w x y ^ 2 := by
    rw [intervalIntegral.integral_congr hIyy_inner]
    exact intervalIntegral.integral_sub hCbnd_y.intervalIntegrable
      (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hc_wy_sq)
  have hIxx_inner : EqOn
      (fun y ↦ ∫ x in (0 : ℝ)..Lx, w x y * partialXX2D w x y)
      (fun y ↦ (w Lx y * partialX2D w Lx y - w 0 y * partialX2D w 0 y) -
        ∫ x in (0 : ℝ)..Lx, partialX2D w x y ^ 2) (uIcc 0 Ly) := by
    intro y hy
    rw [uIcc_of_le hLy] at hy
    have h := integral_mul_deriv_eq_sub hLx
      (fun x hx ↦ hdw_x x hx y hy) (fun x hx ↦ hdwx_x x hx y hy)
      (continuousOn_x_of_uncurry hcw hy) (continuousOn_x_of_uncurry hcwx hy)
      (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry hcwx hy))
      (contOn_deriv_x_of_partialXX2D (continuousOn_x_of_uncurry hcwxx hy))
    simpa only [partialXX2D_def, ← partialX2D_def, sq] using h
  have hCbnd_x :
      ContinuousOn (fun y ↦ w Lx y * partialX2D w Lx y - w 0 y * partialX2D w 0 y)
        (uIcc 0 Ly) := by
    rw [uIcc_of_le hLy]
    exact ((continuousOn_y_of_uncurry hcw ⟨hLx, le_rfl⟩).mul
        (continuousOn_y_of_uncurry hcwx ⟨hLx, le_rfl⟩)).sub
      ((continuousOn_y_of_uncurry hcw ⟨le_rfl, hLx⟩).mul
        (continuousOn_y_of_uncurry hcwx ⟨le_rfl, hLx⟩))
  have hIxx :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, w x y * partialXX2D w x y) =
        (∫ y in (0 : ℝ)..Ly, (w Lx y * partialX2D w Lx y - w 0 y * partialX2D w 0 y)) -
          ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D w x y ^ 2 := by
    rw [intervalIntegral_swap_of_uncurry hLx hLy hc_w_wxx,
      intervalIntegral.integral_congr hIxx_inner,
      intervalIntegral.integral_sub hCbnd_x.intervalIntegrable
        (intervalIntegrable_intervalIntegral_x_of_uncurry hLx hLy hc_wx_sq),
      ← intervalIntegral_swap_of_uncurry hLx hLy hc_wx_sq]
  have hgrad_sum := doubleIntegral_add hLx hLy hc_wx_sq hc_wy_sq
  linarith [hsplit, hIxx, hIyy, hgrad_sum]

/-- Integration-by-parts decomposition `\eqref{laplace1}` of the streamwise diffusion integral
$\int_0^{L_x} \int_0^{L_y} u \Delta u\,dy\,dx$. -/
theorem integral_u_laplacian_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * laplacian2D u x y) =
      -(∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          (partialX2D u x y ^ 2 + partialY2D u x y ^ 2)) +
        (∫ y in (0 : ℝ)..Ly,
          (u Lx y * partialX2D u Lx y - u 0 y * partialX2D u 0 y)) +
        (∫ x in (0 : ℝ)..Lx,
          (u x Ly * partialY2D u x Ly - u x 0 * partialY2D u x 0)) :=
  integral_mul_laplacian2D_decomp hLx hLy
    (fun _ hx _ hy ↦ h.diff_u_x hx hy) (fun _ hx _ hy ↦ h.diff_ux_x hx hy)
    (fun _ hx _ hy ↦ h.diff_u_y hx hy) (fun _ hx _ hy ↦ h.diff_uy_y hx hy)
    h.contOn_u h.contOn_ux h.contOn_uy h.contOn_uxx h.contOn_uyy

/-- The wall boundary term $\int_0^{L_x} [u u_y]_{y=0}^{y=L_y}\,dx$ vanishes because
$u(x, 0) = u(x, L_y) = 0$ on $[0, L_x]$. -/
theorem integral_u_partialY_boundary_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) :
    (∫ x in (0 : ℝ)..Lx, (u x Ly * partialY2D u x Ly - u x 0 * partialY2D u x 0)) = 0 := by
  have h0 : EqOn (fun x ↦ u x Ly * partialY2D u x Ly - u x 0 * partialY2D u x 0)
      (fun _ ↦ 0) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    simp [h.u_top x hx, h.u_bot x hx]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

/-- The streamwise boundary term $\int_0^{L_y} [u u_x]_{x=0}^{x=L_x}\,dy$ vanishes by periodicity
of $u$ and $u_x$. -/
theorem integral_u_partialX_boundary_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 < Ly) :
    (∫ y in (0 : ℝ)..Ly, (u Lx y * partialX2D u Lx y - u 0 y * partialX2D u 0 y)) = 0 := by
  have h0 : EqOn (fun y ↦ u Lx y * partialX2D u Lx y - u 0 y * partialX2D u 0 y)
      (fun _ ↦ 0) (uIcc 0 Ly) := by
    intro y hy
    rw [uIcc_of_le hLy.le] at hy
    dsimp only
    rw [← h.u_per y hy, ← partialX2D_u_zero_eq_Lx h hLx hLy hy, sub_self]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

/-- Streamwise diffusion identity `\eqref{important1}`:
$\int_0^{L_x} \int_0^{L_y} u \Delta u\,dy\,dx =
  -\int_0^{L_x} \int_0^{L_y} (u_x^2 + u_y^2)\,dy\,dx$. -/
theorem integral_u_laplacian
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 < Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * laplacian2D u x y) =
      -(∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          (partialX2D u x y ^ 2 + partialY2D u x y ^ 2)) := by
  rw [integral_u_laplacian_decomp h hLx hLy.le,
    integral_u_partialX_boundary_eq_zero h hLx hLy,
    integral_u_partialY_boundary_eq_zero h hLx, add_zero, add_zero]

/-- Wall-normal diffusion identity `\eqref{important2}`:
$\int_0^{L_x} \int_0^{L_y} v \Delta v\,dy\,dx =
  -\int_0^{L_x} \int_0^{L_y} (v_x^2 + v_y^2)\,dy\,dx$. -/
theorem integral_v_laplacian
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 < Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * laplacian2D v x y) =
      -(∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          (partialX2D v x y ^ 2 + partialY2D v x y ^ 2)) := by
  rw [integral_mul_laplacian2D_decomp hLx.le hLy
    (fun _ hx _ hy ↦ h.diff_v_x hx hy) (fun _ hx _ hy ↦ h.diff_vx_x hx hy)
    (fun _ hx _ hy ↦ h.diff_v_y hx hy) (fun _ hx _ hy ↦ h.diff_vy_y hx hy)
    h.contOn_v h.contOn_vx h.contOn_vy h.contOn_vxx h.contOn_vyy]
  have hx :
      (∫ y in (0 : ℝ)..Ly, (v Lx y * partialX2D v Lx y - v 0 y * partialX2D v 0 y)) = 0 := by
    have h0 : EqOn (fun y ↦ v Lx y * partialX2D v Lx y - v 0 y * partialX2D v 0 y)
        (fun _ ↦ 0) (uIcc 0 Ly) := by
      intro y hy
      rw [uIcc_of_le hLy] at hy
      dsimp only
      rw [← h.v_per y hy, ← h.vx_per y hy, sub_self]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hy :
      (∫ x in (0 : ℝ)..Lx, (v x Ly * partialY2D v x Ly - v x 0 * partialY2D v x 0)) = 0 := by
    have h0 : EqOn (fun x ↦ v x Ly * partialY2D v x Ly - v x 0 * partialY2D v x 0)
        (fun _ ↦ 0) (uIcc 0 Lx) := by
      intro x hx
      rw [uIcc_of_le hLx.le] at hx
      simp [partialY2D_v_top_eq_zero h hLx hLy hx, partialY2D_v_bot_eq_zero h hLx hLy hx]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  rw [hx, hy, add_zero, add_zero]

/-- Non-positivity of the total viscous diffusion contribution to $\dot{E}$ for $0 < L_x$,
$0 < L_y$, and $0 < R$. -/
theorem diffusion_contribution_nonpos
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hR : 0 < R) :
    (1 / R) * (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * laplacian2D u x y) +
      (1 / R) * (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * laplacian2D v x y) ≤ 0 := by
  rw [integral_u_laplacian h hLx.le hLy, integral_v_laplacian h hLx hLy.le]
  have hu : 0 ≤ ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
      (partialX2D u x y ^ 2 + partialY2D u x y ^ 2) :=
    intervalIntegral.integral_nonneg hLx.le fun _ _ ↦
      intervalIntegral.integral_nonneg hLy.le fun _ _ ↦ by positivity
  have hv : 0 ≤ ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
      (partialX2D v x y ^ 2 + partialY2D v x y ^ 2) :=
    intervalIntegral.integral_nonneg hLx.le fun _ _ ↦
      intervalIntegral.integral_nonneg hLy.le fun _ _ ↦ by positivity
  have h1 : (1 / R) * -(∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
      (partialX2D u x y ^ 2 + partialY2D u x y ^ 2)) ≤ 0 := by nlinarith [one_div_pos.mpr hR]
  have h2 : (1 / R) * -(∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
      (partialX2D v x y ^ 2 + partialY2D v x y ^ 2)) ≤ 0 := by nlinarith [one_div_pos.mpr hR]
  linarith

/-! ### Section III.B.2: Contribution of Pressure -/

/-- Integration-by-parts decomposition of $\int_0^{L_x} \int_0^{L_y} u p_x\,dy\,dx$
(Section III.B.2, lines 314–315). -/
theorem integral_u_partialX_p_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * partialX2D p x y) =
      (∫ y in (0 : ℝ)..Ly, (u Lx y * p Lx y - u 0 y * p 0 y)) -
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D u x y * p x y := by
  have hc_u_px : ContinuousOn (Function.uncurry fun x y ↦ u x y * partialX2D p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := h.contOn_u.mul h.contOn_px
  have hc_ux_p : ContinuousOn (Function.uncurry fun x y ↦ partialX2D u x y * p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := h.contOn_ux.mul h.contOn_p
  rw [intervalIntegral_swap_of_uncurry hLx hLy hc_u_px]
  have hinner : EqOn
      (fun y ↦ ∫ x in (0 : ℝ)..Lx, u x y * partialX2D p x y)
      (fun y ↦ (u Lx y * p Lx y - u 0 y * p 0 y) -
        ∫ x in (0 : ℝ)..Lx, partialX2D u x y * p x y) (uIcc 0 Ly) := by
    intro y hy
    rw [uIcc_of_le hLy] at hy
    simpa only [← partialX2D_def] using
      integral_mul_deriv_eq_sub hLx
        (fun x hx ↦ h.diff_u_x hx hy) (fun x hx ↦ h.diff_p_x hx hy)
        (continuousOn_x_of_uncurry h.contOn_u hy) (continuousOn_x_of_uncurry h.contOn_p hy)
        (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_ux hy))
        (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_px hy))
  rw [intervalIntegral.integral_congr hinner]
  have hCbnd : ContinuousOn (fun y ↦ u Lx y * p Lx y - u 0 y * p 0 y) (uIcc 0 Ly) := by
    rw [uIcc_of_le hLy]
    exact ((continuousOn_y_of_uncurry h.contOn_u ⟨hLx, le_rfl⟩).mul
        (continuousOn_y_of_uncurry h.contOn_p ⟨hLx, le_rfl⟩)).sub
      ((continuousOn_y_of_uncurry h.contOn_u ⟨le_rfl, hLx⟩).mul
        (continuousOn_y_of_uncurry h.contOn_p ⟨le_rfl, hLx⟩))
  rw [intervalIntegral.integral_sub hCbnd.intervalIntegrable
      (intervalIntegrable_intervalIntegral_x_of_uncurry hLx hLy hc_ux_p),
    ← intervalIntegral_swap_of_uncurry hLx hLy hc_ux_p]

/-- Streamwise pressure integral identity `\eqref{pressure_add1}`:
$\int_0^{L_x} \int_0^{L_y} u p_x\,dy\,dx = -\int_0^{L_x} \int_0^{L_y} u_x p\,dy\,dx$. -/
theorem integral_u_partialX_p
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * partialX2D p x y) =
      -∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D u x y * p x y := by
  rw [integral_u_partialX_p_decomp h hLx hLy]
  have hbnd : (∫ y in (0 : ℝ)..Ly, (u Lx y * p Lx y - u 0 y * p 0 y)) = 0 := by
    have h0 : EqOn (fun y ↦ u Lx y * p Lx y - u 0 y * p 0 y) (fun _ ↦ 0) (uIcc 0 Ly) := by
      intro y hy
      rw [uIcc_of_le hLy] at hy
      dsimp only
      rw [← h.u_per y hy, ← h.p_per y hy, sub_self]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  rw [hbnd, zero_sub]

/-- Integration-by-parts decomposition `\eqref{deltap}` of
$\int_0^{L_x} \int_0^{L_y} v p_y\,dy\,dx$. -/
theorem integral_v_partialY_p_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * partialY2D p x y) =
      (∫ x in (0 : ℝ)..Lx, (v x Ly * p x Ly - v x 0 * p x 0)) -
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialY2D v x y * p x y := by
  have hc_vy_p : ContinuousOn (Function.uncurry fun x y ↦ partialY2D v x y * p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := h.contOn_vy.mul h.contOn_p
  have hinner : EqOn
      (fun x ↦ ∫ y in (0 : ℝ)..Ly, v x y * partialY2D p x y)
      (fun x ↦ (v x Ly * p x Ly - v x 0 * p x 0) -
        ∫ y in (0 : ℝ)..Ly, partialY2D v x y * p x y) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    simpa only [← partialY2D_def] using
      integral_mul_deriv_eq_sub hLy
        (fun y hy ↦ h.diff_v_y hx hy) (fun y hy ↦ h.diff_p_y hx hy)
        (continuousOn_y_of_uncurry h.contOn_v hx) (continuousOn_y_of_uncurry h.contOn_p hx)
        (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_vy hx))
        (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_py hx))
  rw [intervalIntegral.integral_congr hinner]
  have hCbnd : ContinuousOn (fun x ↦ v x Ly * p x Ly - v x 0 * p x 0) (uIcc 0 Lx) := by
    rw [uIcc_of_le hLx]
    exact ((continuousOn_x_of_uncurry h.contOn_v ⟨hLy, le_rfl⟩).mul
        (continuousOn_x_of_uncurry h.contOn_p ⟨hLy, le_rfl⟩)).sub
      ((continuousOn_x_of_uncurry h.contOn_v ⟨le_rfl, hLy⟩).mul
        (continuousOn_x_of_uncurry h.contOn_p ⟨le_rfl, hLy⟩))
  exact intervalIntegral.integral_sub hCbnd.intervalIntegrable
    (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hc_vy_p)

/-- Wall-normal pressure integral identity `\eqref{pressure_add2}` after substituting the actuated
boundary conditions $v(x, 0) = -v(x, L_y) = F(x)\psi$. Works for any interval-integrable $F$
(including discontinuous profiles such as Example 1). -/
theorem integral_v_partialY_p
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * partialY2D p x y) =
      -psiVal * (∫ x in (0 : ℝ)..Lx, F x * p x Ly) -
        psiVal * (∫ x in (0 : ℝ)..Lx, F x * p x 0) -
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialY2D v x y * p x y := by
  rw [integral_v_partialY_p_decomp h hLx hLy]
  have hbnd :
      (∫ x in (0 : ℝ)..Lx, (v x Ly * p x Ly - v x 0 * p x 0)) =
        -psiVal * (∫ x in (0 : ℝ)..Lx, F x * p x Ly) -
          psiVal * (∫ x in (0 : ℝ)..Lx, F x * p x 0) := by
    have hpt : EqOn (fun x ↦ v x Ly * p x Ly - v x 0 * p x 0)
        (fun x ↦ (-psiVal) * (F x * p x Ly) - psiVal * (F x * p x 0)) (uIcc 0 Lx) := by
      intro x hx
      rw [uIcc_of_le hLx] at hx
      dsimp only
      rw [h.v_top x hx, h.v_bot x hx]; ring
    rw [intervalIntegral.integral_congr hpt]
    have hcp_top : ContinuousOn (fun x ↦ p x Ly) (uIcc 0 Lx) := by
      rw [uIcc_of_le hLx]; exact continuousOn_x_of_uncurry h.contOn_p ⟨hLy, le_rfl⟩
    have hcp_bot : ContinuousOn (fun x ↦ p x 0) (uIcc 0 Lx) := by
      rw [uIcc_of_le hLx]; exact continuousOn_x_of_uncurry h.contOn_p ⟨le_rfl, hLy⟩
    have hint_top : IntervalIntegrable (fun x ↦ F x * p x Ly) volume 0 Lx :=
      h.integrable_F.mul_continuousOn hcp_top
    have hint_bot : IntervalIntegrable (fun x ↦ F x * p x 0) volume 0 Lx :=
      h.integrable_F.mul_continuousOn hcp_bot
    rw [intervalIntegral.integral_sub (hint_top.const_mul (-psiVal))
      (hint_bot.const_mul psiVal),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hbnd]

/-- Combined pressure contribution identity `\eqref{important3}`:
$\int_0^{L_x} \int_0^{L_y} (u p_x + v p_y)\,dy\,dx =
  -\psi \int_0^{L_x} F(x) (p(x, L_y) + p(x, 0))\,dx$. -/
theorem integral_pressure_contribution
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        (u x y * partialX2D p x y + v x y * partialY2D p x y)) =
      -psiVal * ∫ x in (0 : ℝ)..Lx, F x * (p x Ly + p x 0) := by
  have hc_u_px : ContinuousOn (Function.uncurry fun x y ↦ u x y * partialX2D p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := h.contOn_u.mul h.contOn_px
  have hc_v_py : ContinuousOn (Function.uncurry fun x y ↦ v x y * partialY2D p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := h.contOn_v.mul h.contOn_py
  have hc_ux_p : ContinuousOn (Function.uncurry fun x y ↦ partialX2D u x y * p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := h.contOn_ux.mul h.contOn_p
  have hc_vy_p : ContinuousOn (Function.uncurry fun x y ↦ partialY2D v x y * p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := h.contOn_vy.mul h.contOn_p
  have hsplit := doubleIntegral_add hLx hLy hc_u_px hc_v_py
  have hdiv_zero :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D u x y * p x y) +
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialY2D v x y * p x y) = 0 := by
    rw [← doubleIntegral_add hLx hLy hc_ux_p hc_vy_p]
    have houter : EqOn
        (fun x ↦ ∫ y in (0 : ℝ)..Ly, (partialX2D u x y * p x y + partialY2D v x y * p x y))
        (fun _ ↦ 0) (uIcc 0 Lx) := by
      intro x hx
      rw [uIcc_of_le hLx] at hx
      have hinner : EqOn (fun y ↦ partialX2D u x y * p x y + partialY2D v x y * p x y)
          (fun _ ↦ 0) (uIcc 0 Ly) := by
        intro y hy
        rw [uIcc_of_le hLy] at hy
        calc
          partialX2D u x y * p x y + partialY2D v x y * p x y
            = (partialX2D u x y + partialY2D v x y) * p x y := by ring
          _ = 0 * p x y := by rw [h.incompressible x hx y hy]
          _ = 0 := zero_mul _
      dsimp only
      rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr houter, intervalIntegral.integral_zero]
  have hcp_top : ContinuousOn (fun x ↦ p x Ly) (uIcc 0 Lx) := by
    rw [uIcc_of_le hLx]; exact continuousOn_x_of_uncurry h.contOn_p ⟨hLy, le_rfl⟩
  have hcp_bot : ContinuousOn (fun x ↦ p x 0) (uIcc 0 Lx) := by
    rw [uIcc_of_le hLx]; exact continuousOn_x_of_uncurry h.contOn_p ⟨le_rfl, hLy⟩
  have hbnd_sum :
      (∫ x in (0 : ℝ)..Lx, F x * (p x Ly + p x 0)) =
        (∫ x in (0 : ℝ)..Lx, F x * p x Ly) + (∫ x in (0 : ℝ)..Lx, F x * p x 0) := by
    simp_rw [mul_add]
    exact intervalIntegral.integral_add
      (h.integrable_F.mul_continuousOn hcp_top)
      (h.integrable_F.mul_continuousOn hcp_bot)
  rw [hsplit, integral_u_partialX_p h hLx hLy, integral_v_partialY_p h hLx hLy, hbnd_sum]
  linarith

/-! ### Section III.B.3: Contribution of Convection -/

/-- Integration-by-parts identity `\eqref{eq8}`:
$\int_0^{L_x} \int_0^{L_y} u^2 u_x\,dy\,dx = \int_0^{L_y} [u^3 / 3]_{x=0}^{x=L_x}\,dy$. -/
theorem integral_u_sq_partialX_u_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y ^ 2 * partialX2D u x y) =
      ∫ y in (0 : ℝ)..Ly, (u Lx y ^ 3 / 3 - u 0 y ^ 3 / 3) := by
  have hc : ContinuousOn (Function.uncurry fun x y ↦ u x y ^ 2 * partialX2D u x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_u.pow 2).mul h.contOn_ux
  rw [intervalIntegral_swap_of_uncurry hLx hLy hc]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hLy] at hy
  simpa only [← partialX2D_def] using
    integral_sq_mul_deriv_self hLx (fun x hx ↦ h.diff_u_x hx hy)
      (continuousOn_x_of_uncurry h.contOn_u hy)
      (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_ux hy))

/-- Streamwise periodicity of $u$ implies `\eqref{eq9}`:
$\int_0^{L_x} \int_0^{L_y} u^2 u_x\,dy\,dx = 0$. -/
theorem integral_u_sq_partialX_u_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y ^ 2 * partialX2D u x y) = 0 := by
  rw [integral_u_sq_partialX_u_decomp h hLx hLy]
  have h0 : EqOn (fun y ↦ u Lx y ^ 3 / 3 - u 0 y ^ 3 / 3) (fun _ ↦ 0) (uIcc 0 Ly) := by
    intro y hy
    rw [uIcc_of_le hLy] at hy
    dsimp only
    rw [← h.u_per y hy, sub_self]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

/-- First streamwise convection reduction `\eqref{eq10}`:
$\int_0^{L_x} \int_0^{L_y} u (u u_x + v u_y)\,dy\,dx =
  \int_0^{L_x} \int_0^{L_y} u v u_y\,dy\,dx$. -/
theorem integral_u_convectionX_eq_uvuY
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * convectionX2D u v x y) =
      ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * v x y * partialY2D u x y := by
  have hc1 : ContinuousOn (Function.uncurry fun x y ↦ u x y ^ 2 * partialX2D u x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_u.pow 2).mul h.contOn_ux
  have hc2 : ContinuousOn (Function.uncurry fun x y ↦ u x y * v x y * partialY2D u x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_u.mul h.contOn_v).mul h.contOn_uy
  have hpt : ∀ x y,
      u x y * convectionX2D u v x y =
        u x y ^ 2 * partialX2D u x y + u x y * v x y * partialY2D u x y := by
    intro x y; rw [convectionX2D_def]; ring
  simp_rw [hpt]
  rw [doubleIntegral_add hLx hLy hc1 hc2, integral_u_sq_partialX_u_eq_zero h hLx hLy, zero_add]

/-- Pointwise divergence-form identity `\eqref{eq11}`:
$u [(u^2)_x + (u v)_y] = u (u u_x + v u_y)$ on $[0, L_x] \times [0, L_y]$. -/
theorem u_divergence_form_convectionX
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    u x y *
        (partialX2D (fun x' y' ↦ u x' y' ^ 2) x y +
          partialY2D (fun x' y' ↦ u x' y' * v x' y') x y) =
      u x y * convectionX2D u v x y := by
  rw [partialX2D_sq (h.diff_u_x hx hy), partialY2D_mul (h.diff_u_y hx hy) (h.diff_v_y hx hy),
    convectionX2D_def]
  have hinc := h.incompressible x hx y hy
  calc
    u x y * (2 * u x y * partialX2D u x y + (partialY2D u x y * v x y + u x y * partialY2D v x y))
      = u x y ^ 2 * (partialX2D u x y + partialY2D v x y) +
          u x y * (u x y * partialX2D u x y + v x y * partialY2D u x y) := by ring
    _ = u x y ^ 2 * 0 + u x y * (u x y * partialX2D u x y + v x y * partialY2D u x y) := by
      rw [hinc]
    _ = u x y * (u x y * partialX2D u x y + v x y * partialY2D u x y) := by ring

/-- Integration-by-parts decomposition `\eqref{eq12}` of the streamwise convection integral via
the divergence form `\eqref{eq11}`. -/
theorem integral_u_convectionX_ibp_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * convectionX2D u v x y) =
      (∫ y in (0 : ℝ)..Ly, (2 * u Lx y ^ 3 / 3 - 2 * u 0 y ^ 3 / 3)) +
        (∫ x in (0 : ℝ)..Lx, (u x Ly ^ 2 * v x Ly - u x 0 ^ 2 * v x 0)) -
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * v x y * partialY2D u x y := by
  have hc1 : ContinuousOn (Function.uncurry fun x y ↦ 2 * (u x y ^ 2 * partialX2D u x y))
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := continuousOn_const.mul ((h.contOn_u.pow 2).mul h.contOn_ux)
  have hc2 : ContinuousOn (Function.uncurry fun x y ↦
      u x y * (partialY2D u x y * v x y + u x y * partialY2D v x y))
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    h.contOn_u.mul ((h.contOn_uy.mul h.contOn_v).add (h.contOn_u.mul h.contOn_vy))
  have hc_uv_uy : ContinuousOn (Function.uncurry fun x y ↦ u x y * v x y * partialY2D u x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_u.mul h.contOn_v).mul h.contOn_uy
  have hcongr :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * convectionX2D u v x y) =
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          (2 * (u x y ^ 2 * partialX2D u x y) +
            u x y * (partialY2D u x y * v x y + u x y * partialY2D v x y)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hLx] at hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hLy] at hy
    dsimp only
    rw [← u_divergence_form_convectionX h hx hy,
      partialX2D_sq (h.diff_u_x hx hy),
      partialY2D_mul (h.diff_u_y hx hy) (h.diff_v_y hx hy)]
    ring
  rw [hcongr, doubleIntegral_add hLx hLy hc1 hc2]
  have hterm1 :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, 2 * (u x y ^ 2 * partialX2D u x y)) =
        ∫ y in (0 : ℝ)..Ly, (2 * u Lx y ^ 3 / 3 - 2 * u 0 y ^ 3 / 3) := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_u_sq_partialX_u_decomp h hLx hLy, ← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  have hterm2_inner : EqOn
      (fun x ↦ ∫ y in (0 : ℝ)..Ly,
        u x y * (partialY2D u x y * v x y + u x y * partialY2D v x y))
      (fun x ↦ (u x Ly ^ 2 * v x Ly - u x 0 ^ 2 * v x 0) -
        ∫ y in (0 : ℝ)..Ly, u x y * v x y * partialY2D u x y) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    have h1 := integral_mul_deriv_mul_eq_sub hLy
      (fun y hy ↦ h.diff_u_y hx hy) (fun y hy ↦ h.diff_u_y hx hy) (fun y hy ↦ h.diff_v_y hx hy)
      (continuousOn_y_of_uncurry h.contOn_u hx) (continuousOn_y_of_uncurry h.contOn_u hx)
      (continuousOn_y_of_uncurry h.contOn_v hx)
      (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_uy hx))
      (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_uy hx))
      (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_vy hx))
    simpa only [← partialY2D_def, sq, mul_comm, mul_left_comm, mul_assoc] using h1
  have hCbnd_y : ContinuousOn (fun x ↦ u x Ly ^ 2 * v x Ly - u x 0 ^ 2 * v x 0) (uIcc 0 Lx) := by
    rw [uIcc_of_le hLx]
    exact (((continuousOn_x_of_uncurry h.contOn_u ⟨hLy, le_rfl⟩).pow 2).mul
        (continuousOn_x_of_uncurry h.contOn_v ⟨hLy, le_rfl⟩)).sub
      (((continuousOn_x_of_uncurry h.contOn_u ⟨le_rfl, hLy⟩).pow 2).mul
        (continuousOn_x_of_uncurry h.contOn_v ⟨le_rfl, hLy⟩))
  have hterm2 :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          u x y * (partialY2D u x y * v x y + u x y * partialY2D v x y)) =
        (∫ x in (0 : ℝ)..Lx, (u x Ly ^ 2 * v x Ly - u x 0 ^ 2 * v x 0)) -
          ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * v x y * partialY2D u x y := by
    rw [intervalIntegral.integral_congr hterm2_inner]
    exact intervalIntegral.integral_sub hCbnd_y.intervalIntegrable
      (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hc_uv_uy)
  rw [hterm1, hterm2]; ring

/-- Second streamwise convection reduction `\eqref{convect2}`:
$\int_0^{L_x} \int_0^{L_y} u (u u_x + v u_y)\,dy\,dx =
  -\int_0^{L_x} \int_0^{L_y} u v u_y\,dy\,dx$. -/
theorem integral_u_convectionX_eq_neg_uvuY
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * convectionX2D u v x y) =
      -∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * v x y * partialY2D u x y := by
  rw [integral_u_convectionX_ibp_decomp h hLx hLy]
  have hx : (∫ y in (0 : ℝ)..Ly, (2 * u Lx y ^ 3 / 3 - 2 * u 0 y ^ 3 / 3)) = 0 := by
    have h0 : EqOn (fun y ↦ 2 * u Lx y ^ 3 / 3 - 2 * u 0 y ^ 3 / 3) (fun _ ↦ 0) (uIcc 0 Ly) := by
      intro y hy
      rw [uIcc_of_le hLy] at hy
      dsimp only
      rw [← h.u_per y hy, sub_self]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hy : (∫ x in (0 : ℝ)..Lx, (u x Ly ^ 2 * v x Ly - u x 0 ^ 2 * v x 0)) = 0 := by
    have h0 : EqOn (fun x ↦ u x Ly ^ 2 * v x Ly - u x 0 ^ 2 * v x 0) (fun _ ↦ 0) (uIcc 0 Lx) := by
      intro x hx
      rw [uIcc_of_le hLx] at hx
      simp [h.u_top x hx, h.u_bot x hx]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  rw [hx, hy, add_zero, zero_sub]

/-- Vanishing of the streamwise nonlinear convection energy integral `\eqref{important4}`:
$\int_0^{L_x} \int_0^{L_y} u (u u_x + v u_y)\,dy\,dx = 0$. -/
theorem integral_u_convectionX_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * convectionX2D u v x y) = 0 := by
  linarith [integral_u_convectionX_eq_uvuY h hLx hLy, integral_u_convectionX_eq_neg_uvuY h hLx hLy]

/-- Integration-by-parts decomposition of $\int_0^{L_x} \int_0^{L_y} v^2 v_y\,dy\,dx$
(first equality in `\eqref{eq17}`). -/
theorem integral_v_sq_partialY_v_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y ^ 2 * partialY2D v x y) =
      ∫ x in (0 : ℝ)..Lx, (v x Ly ^ 3 / 3 - v x 0 ^ 3 / 3) := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hLx] at hx
  simpa only [← partialY2D_def] using
    integral_sq_mul_deriv_self hLy (fun y hy ↦ h.diff_v_y hx hy)
      (continuousOn_y_of_uncurry h.contOn_v hx)
      (contOn_deriv_y_of_partialY2D (continuousOn_y_of_uncurry h.contOn_vy hx))

/-- Wall-normal cubic integral identity `\eqref{eq17}`:
$\int_0^{L_x} \int_0^{L_y} v^2 v_y\,dy\,dx = -\frac{2}{3}\psi^3 \int_0^{L_x} F(x)^3\,dx$. -/
theorem integral_v_sq_partialY_v
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y ^ 2 * partialY2D v x y) =
      -(2 / 3) * psiVal ^ 3 * ∫ x in (0 : ℝ)..Lx, F x ^ 3 := by
  rw [integral_v_sq_partialY_v_decomp h hLx hLy]
  have hpt : EqOn (fun x ↦ v x Ly ^ 3 / 3 - v x 0 ^ 3 / 3)
      (fun x ↦ (-(2 / 3) * psiVal ^ 3) * F x ^ 3) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    dsimp only
    rw [h.v_top x hx, h.v_bot x hx]; ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]

/-- First wall-normal convection reduction `\eqref{eq19}`:
$\int_0^{L_x} \int_0^{L_y} v (u v_x + v v_y)\,dy\,dx =
  -\frac{2}{3}\psi^3 \int_0^{L_x} F(x)^3\,dx + \int_0^{L_x} \int_0^{L_y} v u v_x\,dy\,dx$. -/
theorem integral_v_convectionY_first
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * convectionY2D u v x y) =
      -(2 / 3) * psiVal ^ 3 * (∫ x in (0 : ℝ)..Lx, F x ^ 3) +
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * u x y * partialX2D v x y := by
  have hc1 : ContinuousOn (Function.uncurry fun x y ↦ v x y * u x y * partialX2D v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_v.mul h.contOn_u).mul h.contOn_vx
  have hc2 : ContinuousOn (Function.uncurry fun x y ↦ v x y ^ 2 * partialY2D v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_v.pow 2).mul h.contOn_vy
  have hpt : ∀ x y,
      v x y * convectionY2D u v x y =
        v x y * u x y * partialX2D v x y + v x y ^ 2 * partialY2D v x y := by
    intro x y; rw [convectionY2D_def]; ring
  simp_rw [hpt]
  rw [doubleIntegral_add hLx hLy hc1 hc2, integral_v_sq_partialY_v h hLx hLy, add_comm]

/-- Pointwise divergence-form identity `\eqref{eq20}`:
$v [(v^2)_y + (u v)_x] = v (u v_x + v v_y)$ on $[0, L_x] \times [0, L_y]$. -/
theorem v_divergence_form_convectionY
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    v x y *
        (partialY2D (fun x' y' ↦ v x' y' ^ 2) x y +
          partialX2D (fun x' y' ↦ u x' y' * v x' y') x y) =
      v x y * convectionY2D u v x y := by
  rw [partialY2D_sq (h.diff_v_y hx hy), partialX2D_mul (h.diff_u_x hx hy) (h.diff_v_x hx hy),
    convectionY2D_def]
  have hinc := h.incompressible x hx y hy
  calc
    v x y * (2 * v x y * partialY2D v x y + (partialX2D u x y * v x y + u x y * partialX2D v x y))
      = v x y ^ 2 * (partialX2D u x y + partialY2D v x y) +
          v x y * (u x y * partialX2D v x y + v x y * partialY2D v x y) := by ring
    _ = v x y ^ 2 * 0 + v x y * (u x y * partialX2D v x y + v x y * partialY2D v x y) := by
      rw [hinc]
    _ = v x y * (u x y * partialX2D v x y + v x y * partialY2D v x y) := by ring

/-- Integration-by-parts decomposition `\eqref{eq21}` of the wall-normal convection integral via
the divergence form `\eqref{eq20}`. -/
theorem integral_v_convectionY_ibp_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * convectionY2D u v x y) =
      (∫ x in (0 : ℝ)..Lx, (2 * v x Ly ^ 3 / 3 - 2 * v x 0 ^ 3 / 3)) +
        (∫ y in (0 : ℝ)..Ly, (v Lx y ^ 2 * u Lx y - v 0 y ^ 2 * u 0 y)) -
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D v x y * u x y * v x y := by
  have hc1 : ContinuousOn (Function.uncurry fun x y ↦ 2 * (v x y ^ 2 * partialY2D v x y))
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := continuousOn_const.mul ((h.contOn_v.pow 2).mul h.contOn_vy)
  have hc2 : ContinuousOn (Function.uncurry fun x y ↦
      v x y * (partialX2D u x y * v x y + u x y * partialX2D v x y))
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    h.contOn_v.mul ((h.contOn_ux.mul h.contOn_v).add (h.contOn_u.mul h.contOn_vx))
  have hc_vx_u_v : ContinuousOn (Function.uncurry fun x y ↦ partialX2D v x y * u x y * v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_vx.mul h.contOn_u).mul h.contOn_v
  have hcongr :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * convectionY2D u v x y) =
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          (2 * (v x y ^ 2 * partialY2D v x y) +
            v x y * (partialX2D u x y * v x y + u x y * partialX2D v x y)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hLx] at hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hLy] at hy
    dsimp only
    rw [← v_divergence_form_convectionY h hx hy,
      partialY2D_sq (h.diff_v_y hx hy),
      partialX2D_mul (h.diff_u_x hx hy) (h.diff_v_x hx hy)]
    ring
  rw [hcongr, doubleIntegral_add hLx hLy hc1 hc2]
  have hterm1 :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, 2 * (v x y ^ 2 * partialY2D v x y)) =
        ∫ x in (0 : ℝ)..Lx, (2 * v x Ly ^ 3 / 3 - 2 * v x 0 ^ 3 / 3) := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_v_sq_partialY_v_decomp h hLx hLy, ← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  have hterm2_inner : EqOn
      (fun y ↦ ∫ x in (0 : ℝ)..Lx,
        v x y * (partialX2D u x y * v x y + u x y * partialX2D v x y))
      (fun y ↦ (v Lx y ^ 2 * u Lx y - v 0 y ^ 2 * u 0 y) -
        ∫ x in (0 : ℝ)..Lx, partialX2D v x y * u x y * v x y) (uIcc 0 Ly) := by
    intro y hy
    rw [uIcc_of_le hLy] at hy
    have h1 := integral_mul_deriv_mul_eq_sub hLx
      (fun x hx ↦ h.diff_v_x hx hy) (fun x hx ↦ h.diff_u_x hx hy) (fun x hx ↦ h.diff_v_x hx hy)
      (continuousOn_x_of_uncurry h.contOn_v hy) (continuousOn_x_of_uncurry h.contOn_u hy)
      (continuousOn_x_of_uncurry h.contOn_v hy)
      (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_vx hy))
      (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_ux hy))
      (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_vx hy))
    simpa only [← partialX2D_def, sq, mul_comm, mul_left_comm, mul_assoc] using h1
  have hCbnd_x : ContinuousOn (fun y ↦ v Lx y ^ 2 * u Lx y - v 0 y ^ 2 * u 0 y) (uIcc 0 Ly) := by
    rw [uIcc_of_le hLy]
    exact (((continuousOn_y_of_uncurry h.contOn_v ⟨hLx, le_rfl⟩).pow 2).mul
        (continuousOn_y_of_uncurry h.contOn_u ⟨hLx, le_rfl⟩)).sub
      (((continuousOn_y_of_uncurry h.contOn_v ⟨le_rfl, hLx⟩).pow 2).mul
        (continuousOn_y_of_uncurry h.contOn_u ⟨le_rfl, hLx⟩))
  have hterm2 :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          v x y * (partialX2D u x y * v x y + u x y * partialX2D v x y)) =
        (∫ y in (0 : ℝ)..Ly, (v Lx y ^ 2 * u Lx y - v 0 y ^ 2 * u 0 y)) -
          ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D v x y * u x y * v x y := by
    rw [intervalIntegral_swap_of_uncurry hLx hLy hc2,
      intervalIntegral.integral_congr hterm2_inner,
      intervalIntegral.integral_sub hCbnd_x.intervalIntegrable
        (intervalIntegrable_intervalIntegral_x_of_uncurry hLx hLy hc_vx_u_v),
      ← intervalIntegral_swap_of_uncurry hLx hLy hc_vx_u_v]
  rw [hterm1, hterm2]; ring

/-- Second wall-normal convection reduction `\eqref{eq19bis}`:
$\int_0^{L_x} \int_0^{L_y} v (u v_x + v v_y)\,dy\,dx =
  -\frac{4}{3}\psi^3 \int_0^{L_x} F(x)^3\,dx - \int_0^{L_x} \int_0^{L_y} v_x u v\,dy\,dx$. -/
theorem integral_v_convectionY_second
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * convectionY2D u v x y) =
      -(4 / 3) * psiVal ^ 3 * (∫ x in (0 : ℝ)..Lx, F x ^ 3) -
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D v x y * u x y * v x y := by
  rw [integral_v_convectionY_ibp_decomp h hLx hLy]
  have hy :
      (∫ x in (0 : ℝ)..Lx, (2 * v x Ly ^ 3 / 3 - 2 * v x 0 ^ 3 / 3)) =
        -(4 / 3) * psiVal ^ 3 * ∫ x in (0 : ℝ)..Lx, F x ^ 3 := by
    have hpt : EqOn (fun x ↦ 2 * v x Ly ^ 3 / 3 - 2 * v x 0 ^ 3 / 3)
        (fun x ↦ (-(4 / 3) * psiVal ^ 3) * F x ^ 3) (uIcc 0 Lx) := by
      intro x hx
      rw [uIcc_of_le hLx] at hx
      dsimp only
      rw [h.v_top x hx, h.v_bot x hx]; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  have hx : (∫ y in (0 : ℝ)..Ly, (v Lx y ^ 2 * u Lx y - v 0 y ^ 2 * u 0 y)) = 0 := by
    have h0 : EqOn (fun y ↦ v Lx y ^ 2 * u Lx y - v 0 y ^ 2 * u 0 y) (fun _ ↦ 0) (uIcc 0 Ly) := by
      intro y hy
      rw [uIcc_of_le hLy] at hy
      dsimp only
      rw [← h.u_per y hy, ← h.v_per y hy, sub_self]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  rw [hy, hx, add_zero]

/-- Auxiliary convection cross-term identity (Section III.B.3, line 404):
$\int_0^{L_x} \int_0^{L_y} v_x u v\,dy\,dx = -\frac{1}{3}\psi^3 \int_0^{L_x} F(x)^3\,dx$. -/
theorem integral_vx_u_v_eq
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D v x y * u x y * v x y) =
      -(1 / 3) * psiVal ^ 3 * ∫ x in (0 : ℝ)..Lx, F x ^ 3 := by
  have hcomm :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * u x y * partialX2D v x y) =
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialX2D v x y * u x y * v x y := by
    congr 1; ext x; congr 1; ext y; ring
  have h1 := integral_v_convectionY_first h hLx hLy
  have h2 := integral_v_convectionY_second h hLx hLy
  rw [hcomm] at h1; linarith

/-- Boxed cubic convection actuation identity `\eqref{important5}`:
$\int_0^{L_x} \int_0^{L_y} v (u v_x + v v_y)\,dy\,dx = -\psi^3 \int_0^{L_x} F(x)^3\,dx$. -/
theorem integral_v_convectionY
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * convectionY2D u v x y) =
      -psiVal ^ 3 * ∫ x in (0 : ℝ)..Lx, F x ^ 3 := by
  linarith [integral_v_convectionY_second h hLx hLy, integral_vx_u_v_eq h hLx hLy]

/-- Integration-by-parts decomposition `\eqref{uubarux}` of the Poiseuille streamwise transport
term $\int_0^{L_x} \int_0^{L_y} u \bar{U}(y) u_x\,dy\,dx$. -/
theorem integral_u_poiseuilleU_partialX_u_decomp
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (R a : ℝ) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        u x y * poiseuilleU R a Ly y * partialX2D u x y) =
      ∫ y in (0 : ℝ)..Ly, poiseuilleU R a Ly y * (u Lx y ^ 2 / 2 - u 0 y ^ 2 / 2) := by
  have hc : ContinuousOn (Function.uncurry fun x y ↦
      u x y * poiseuilleU R a Ly y * partialX2D u x y) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    (h.contOn_u.mul ((continuous_poiseuilleU R a Ly).comp continuous_snd).continuousOn).mul
      h.contOn_ux
  rw [intervalIntegral_swap_of_uncurry hLx hLy hc]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hLy] at hy
  have hpt : ∀ x,
      u x y * poiseuilleU R a Ly y * partialX2D u x y =
        poiseuilleU R a Ly y * (u x y * partialX2D u x y) := fun _ ↦ by ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  congr 1
  simpa only [← partialX2D_def] using
    integral_mul_deriv_self hLx (fun x hx ↦ h.diff_u_x hx hy)
      (continuousOn_x_of_uncurry h.contOn_u hy)
      (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_ux hy))

/-- Streamwise periodicity of $u$ implies `\eqref{important6}`:
$\int_0^{L_x} \int_0^{L_y} u \bar{U}(y) u_x\,dy\,dx = 0$. -/
theorem integral_u_poiseuilleU_partialX_u_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (R a : ℝ) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        u x y * poiseuilleU R a Ly y * partialX2D u x y) = 0 := by
  rw [integral_u_poiseuilleU_partialX_u_decomp h hLx hLy R a]
  have h0 : EqOn (fun y ↦ poiseuilleU R a Ly y * (u Lx y ^ 2 / 2 - u 0 y ^ 2 / 2))
      (fun _ ↦ 0) (uIcc 0 Ly) := by
    intro y hy
    rw [uIcc_of_le hLy] at hy
    dsimp only
    rw [← h.u_per y hy, sub_self, mul_zero]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

/-- Streamwise periodicity of $v$ implies `\eqref{important7}`:
$\int_0^{L_x} \int_0^{L_y} v \bar{U}(y) v_x\,dy\,dx = 0$. -/
theorem integral_v_poiseuilleU_partialX_v_eq_zero
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (R a : ℝ) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        v x y * poiseuilleU R a Ly y * partialX2D v x y) = 0 := by
  have hc : ContinuousOn (Function.uncurry fun x y ↦
      v x y * poiseuilleU R a Ly y * partialX2D v x y) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    (h.contOn_v.mul ((continuous_poiseuilleU R a Ly).comp continuous_snd).continuousOn).mul
      h.contOn_vx
  rw [intervalIntegral_swap_of_uncurry hLx hLy hc]
  have h0 : EqOn (fun y ↦ ∫ x in (0 : ℝ)..Lx, v x y * poiseuilleU R a Ly y * partialX2D v x y)
      (fun _ ↦ 0) (uIcc 0 Ly) := by
    intro y hy
    rw [uIcc_of_le hLy] at hy
    have hpt : ∀ x,
        v x y * poiseuilleU R a Ly y * partialX2D v x y =
          poiseuilleU R a Ly y * (v x y * partialX2D v x y) := fun _ ↦ by ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    have hint : (∫ x in (0 : ℝ)..Lx, v x y * partialX2D v x y) =
        v Lx y ^ 2 / 2 - v 0 y ^ 2 / 2 := by
      simpa only [← partialX2D_def] using
        integral_mul_deriv_self hLx (fun x hx ↦ h.diff_v_x hx hy)
          (continuousOn_x_of_uncurry h.contOn_v hy)
          (contOn_deriv_x_of_partialX2D (continuousOn_x_of_uncurry h.contOn_vx hy))
    rw [hint, ← h.v_per y hy, sub_self, mul_zero]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

end Papers.arxiv_2403_15958
