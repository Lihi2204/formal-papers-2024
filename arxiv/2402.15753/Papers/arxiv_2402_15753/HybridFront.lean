module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci, Glen
   Wheeler, Valentina-Mira Wheeler, "A simple but effective bushfire model: analysis and
   real-time simulations", arXiv:2402.15753 (v1), https://arxiv.org/abs/2402.15753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15753.LevelSetGeometry
public import Papers.arxiv_2402_15753.Model

/-!
# Hybrid Geometric Evolution Law for the Fire Front

Formalization of the main hybrid geometric front-velocity formula in Section 3 (and Section 4)
of Serena Dipierro, Enrico Valdinoci, Glen Wheeler, and Valentina-Mira Wheeler, *A simple but
effective bushfire model: analysis and real-time simulations* (`arXiv:2402.15753v1`), together
with:
1. the sharp normal-velocity theorem proving the normalized formula deduced on lines 403–407 of
   `paper1b.tex`,
2. a concrete `C^∞` bushfire solution and curved moving front on `ℝ^2 × ℝ` satisfying all
   standing and local hypotheses jointly (non-vacuity witness), and
3. a concrete `C^∞` bushfire solution on `ℝ^2 × ℝ` with `‖∇ u(0, 0)‖ = 2` demonstrating the
   missing `1 / ‖∇ u‖` factor in the displayed formula (3.1) (and Section 4 display)
   when `‖∇ u‖ ≠ 1` (documented in `README.md#formalization-notes`).

## Main declarations
- `Papers.arxiv_2402_15753.extUnitNormal`: exterior unit normal `-‖∇ u‖⁻¹ • ∇ u` to the burning
  region `{u > Θ₀}`.
- `Papers.arxiv_2402_15753.frontNormalVelocity`: outward normal velocity of the moving fire
  front `{u = Θ₀}`, containing the normalized wind/convection term
  `⟪w - pyrogenicWind β α u, (‖∇ u‖)⁻¹ • ∇ u⟫⁻` derived on lines 404–407 of `paper1b.tex`.
- `Papers.arxiv_2402_15753.displayedFrontVelocity`: literal unnormalized expression printed in
  Equation (3.1) and Section 4.
- `Papers.arxiv_2402_15753.neg_partialT_gamma_eq_frontNormalVelocity`: main theorem deriving
  `-∂_t γ(0, 0) = frontNormalVelocity ...` from `IsBushfireSolutionAt` and the local level-set
  parameterization.
- `Papers.arxiv_2402_15753.neg_partialT_gamma_eq_displayedFrontVelocity_of_norm_eq_one`:
  agreement with Equation (3.1) whenever `‖∇ u(0, 0)‖ = 1`.
- `Papers.arxiv_2402_15753.exists_bushfire_front_witness`: concrete non-degenerate `ℝ^2`
  bushfire solution and parabolic front satisfying all hypotheses of the main theorem jointly.
- `Papers.arxiv_2402_15753.exists_counterexample_displayedFrontVelocity`: concrete `C^∞`
  bushfire solution on `ℝ^2 × ℝ` satisfying all standing and local hypotheses of Section 3 for
  which `-∂_t γ(0, 0) ≠ displayedFrontVelocity ...`.

## Source correspondence
- `paper1b.tex` (`arXiv:2402.15753v1`, Sections 3–4):
  - Equation (3.1) and lines 401–408: `extUnitNormal`, `frontNormalVelocity`,
    `displayedFrontVelocity`, `windConvectionTerm_div_norm_gradient`,
    `neg_partialT_gamma_eq_frontNormalVelocity`,
    `neg_partialT_gamma_eq_frontNormalVelocity_coord`,
    `frontNormalVelocity_eq_displayedFrontVelocity_of_norm_eq_one`,
    `neg_partialT_gamma_eq_displayedFrontVelocity_of_norm_eq_one`.
-/

public section

open InnerProductSpace Laplacian MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2402_15753

/-! ### Front normal velocity definitions and positive-homogeneity of the wind term -/

section FrontVelocity

variable {m n : ℕ}

/-- Exterior unit normal `ν(x, t) = - (‖∇ u(x, t)‖⁻¹ • ∇ u(x, t))` to the burning region
`{u(·, t) > Θ₀}` (pointing toward decreasing temperature). -/
@[expose] noncomputable def extUnitNormal
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  -((‖∇ (fun z ↦ u z t) x‖)⁻¹ • ∇ (fun z ↦ u z t) x)

/-- Unfolding identity for `extUnitNormal`. -/
theorem extUnitNormal_def
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    extUnitNormal u x t = -((‖∇ (fun z ↦ u z t) x‖)⁻¹ • ∇ (fun z ↦ u z t) x) := rfl

/-- Away from critical points (`∇ u(x, t) ≠ 0`), `extUnitNormal u x t` has unit Euclidean norm. -/
theorem norm_extUnitNormal
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hgrad : ∇ (fun z ↦ u z t) x ≠ 0) :
    ‖extUnitNormal u x t‖ = 1 := by
  have hpos : 0 < ‖∇ (fun z ↦ u z t) x‖ := norm_pos_iff.mpr hgrad
  rw [extUnitNormal_def, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Dividing `windConvectionTerm` by `‖∇ u(x, t)‖ > 0` brings `‖∇ u(x, t)‖⁻¹` inside the negative
part: `(windConvectionTerm w β α u x t) / ‖∇ u‖ = ⟪w - pyrogenicWind β α u, ‖∇ u‖⁻¹ • ∇ u⟫⁻`. -/
theorem windConvectionTerm_div_norm_gradient
    {w : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hgrad : ∇ (fun z ↦ u z t) x ≠ 0) :
    windConvectionTerm w β α u x t / ‖∇ (fun z ↦ u z t) x‖ =
      (⟪w x t - pyrogenicWind β α u x t,
        (‖∇ (fun z ↦ u z t) x‖)⁻¹ • ∇ (fun z ↦ u z t) x⟫_ℝ)⁻ := by
  set g := ∇ (fun z ↦ u z t) x
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  have hinv_nonneg : 0 ≤ (‖g‖)⁻¹ := inv_nonneg.mpr hg_pos.le
  rw [windConvectionTerm_def, div_eq_mul_inv, inner_smul_right]
  set s := ⟪w x t - pyrogenicWind β α u x t, g⟫_ℝ
  change s⁻ * (‖g‖)⁻¹ = ((‖g‖)⁻¹ * s)⁻
  have hneg_eq : -(‖g‖⁻¹ * s) = ‖g‖⁻¹ * (-s) := (mul_neg _ _).symm
  rw [negPart_def, negPart_def, hneg_eq]
  by_cases hs : 0 ≤ -s
  · have hmul : 0 ≤ ‖g‖⁻¹ * (-s) := mul_nonneg hinv_nonneg hs
    rw [sup_eq_left.mpr hs, sup_eq_left.mpr hmul, mul_comm]
  · push Not at hs
    have hmul : ‖g‖⁻¹ * (-s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hinv_nonneg hs.le
    rw [sup_eq_right.mpr hs.le, sup_eq_right.mpr hmul, zero_mul]

/-- Outward normal velocity of the moving fire front `{u = Θ₀}` at `(x, t)` with mean curvature
`H`:
`-c H + c ∂²_ν u / ‖∇ u‖ + (1 / ‖∇ u‖) ∫ (u - Θ₀)₊ K + ⟪w - β(u) ∇u / ‖∇u‖^α, ‖∇u‖⁻¹ • ∇u⟫⁻`. -/
@[expose] noncomputable def frontNormalVelocity
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -c x t * H +
    c x t * fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
      (extUnitNormal u x t) (extUnitNormal u x t) / ‖∇ (fun z ↦ u z t) x‖ +
    combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K x t / ‖∇ (fun z ↦ u z t) x‖ +
    (⟪w x t - pyrogenicWind β α u x t,
      (‖∇ (fun z ↦ u z t) x‖)⁻¹ • ∇ (fun z ↦ u z t) x⟫_ℝ)⁻

/-- Unfolding identity for `frontNormalVelocity`. -/
theorem frontNormalVelocity_def
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    frontNormalVelocity u c Θ₀ K w β α H x t =
      -c x t * H +
        c x t * fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
          (extUnitNormal u x t) (extUnitNormal u x t) / ‖∇ (fun z ↦ u z t) x‖ +
        combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K x t / ‖∇ (fun z ↦ u z t) x‖ +
        (⟪w x t - pyrogenicWind β α u x t,
          (‖∇ (fun z ↦ u z t) x‖)⁻¹ • ∇ (fun z ↦ u z t) x⟫_ℝ)⁻ := rfl

/-- Unnormalized front-velocity expression in which the wind/convection inner product pairs with
`∇ u` directly rather than the unit vector `(‖∇ u‖)⁻¹ • ∇ u`. -/
@[expose] noncomputable def displayedFrontVelocity
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -c x t * H +
    c x t * fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
      (extUnitNormal u x t) (extUnitNormal u x t) / ‖∇ (fun z ↦ u z t) x‖ +
    combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K x t / ‖∇ (fun z ↦ u z t) x‖ +
    windConvectionTerm w β α u x t

/-- Unfolding identity for `displayedFrontVelocity`. -/
theorem displayedFrontVelocity_def
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    displayedFrontVelocity u c Θ₀ K w β α H x t =
      -c x t * H +
        c x t * fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
          (extUnitNormal u x t) (extUnitNormal u x t) / ‖∇ (fun z ↦ u z t) x‖ +
        combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K x t / ‖∇ (fun z ↦ u z t) x‖ +
        windConvectionTerm w β α u x t := rfl

/-- When `‖∇ u(x, t)‖ = 1`, `frontNormalVelocity` and `displayedFrontVelocity` coincide. -/
theorem frontNormalVelocity_eq_displayedFrontVelocity_of_norm_eq_one
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Θ₀ : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ} {H : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hnorm : ‖∇ (fun z ↦ u z t) x‖ = 1) :
    frontNormalVelocity u c Θ₀ K w β α H x t =
      displayedFrontVelocity u c Θ₀ K w β α H x t := by
  rw [frontNormalVelocity_def, displayedFrontVelocity_def, windConvectionTerm_def, hnorm,
    inv_one, one_smul]

/-- **Hybrid geometric evolution theorem for the bushfire front**: if `u` satisfies the bushfire
PDE at `(0, 0)` for constant ignition temperature `Θ₀`, and `{u = Θ₀}` is parameterized near
`(0, 0)` by `x_n = γ(x', t)` with `γ(0, 0) = 0`, `∇_{x'} γ(0, 0) = 0`, and `0 < ∂_{x_n} u(0, 0)`
(so `{u > Θ₀}` lies locally in `{x_n > γ(x', t)}`), then the outward normal velocity
`-∂_t γ(0, 0)` equals
`frontNormalVelocity u c Θ₀ K w β α (TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0) 0 0`. -/
theorem neg_partialT_gamma_eq_frontNormalVelocity
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    {Θ₀ : ℝ}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {β : ℝ → ℝ} {α : ℝ}
    {γ : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hsol : IsBushfireSolutionAt u c (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K w β α 0 0)
    (hu_st : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ u p.1 p.2) (0, 0))
    (hu_x2 : ContDiffAt ℝ 2 (fun x ↦ u x 0) 0)
    (hγ_x2 : ContDiffAt ℝ 2 (fun y' ↦ γ y' 0) 0)
    (hγ_t : DifferentiableAt ℝ (fun t ↦ γ 0 t) 0)
    (hγ0 : γ 0 0 = 0)
    (hgrad_γ : ∇ (fun y' ↦ γ y' 0) 0 = 0)
    (hlevel_x : (fun y' ↦ u (embedSpace y' (γ y' 0)) 0) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hlevel_t : (fun t ↦ u (embedSpace 0 (γ 0 t)) t) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hpos : 0 < partialCoord (fun x ↦ u x 0) (Fin.last m) 0) :
    -deriv (fun t ↦ γ 0 t) 0 =
      frontNormalVelocity u c Θ₀ K w β α
        (TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0) 0 0 := by
  have hu₀_diff : DifferentiableAt ℝ (fun x ↦ u x 0) 0 := hu_x2.differentiableAt (by norm_num)
  have hγ_x_diff : DifferentiableAt ℝ (fun y' ↦ γ y' 0) 0 := hγ_x2.differentiableAt (by norm_num)
  have hnorm_eq : ‖∇ (fun z ↦ u z 0) 0‖ = partialCoord (fun z ↦ u z 0) (Fin.last m) 0 :=
    norm_gradient_eq_partial_last hu₀_diff hγ_x_diff hγ0 hgrad_γ hlevel_x hpos.le
  have hnorm_pos : 0 < ‖∇ (fun z ↦ u z 0) 0‖ := by linarith
  have hnorm_ne : ‖∇ (fun z ↦ u z 0) 0‖ ≠ 0 := hnorm_pos.ne'
  have hgrad_ne : ∇ (fun z ↦ u z 0) 0 ≠ 0 := norm_ne_zero_iff.mp hnorm_ne
  have htime := norm_gradient_mul_partialT_add_partialT_eq_zero
    hu_st hγ_x_diff hγ_t hγ0 hgrad_γ hlevel_x hlevel_t hpos.le
  have hdt_gamma :
      -deriv (fun t ↦ γ 0 t) 0 = deriv (fun t ↦ u 0 t) 0 / ‖∇ (fun z ↦ u z 0) 0‖ := by
    rw [eq_div_iff hnorm_ne]
    linarith
  rw [isBushfireSolutionAt_iff] at hsol
  have h12w := laplacian_sub_secondNormal_add_norm_grad_mul_meanCurvature
    hu_x2 hγ_x2 hγ0 hgrad_γ hlevel_x hpos.le
  have hnu :
      fderiv ℝ (fderiv ℝ (fun z ↦ u z 0)) 0 (extUnitNormal u 0 0) (extUnitNormal u 0 0) =
        secondPartialCoord (fun z ↦ u z 0) (Fin.last m) (Fin.last m) 0 :=
    secondNormalDeriv_eq_secondPartial_last hu₀_diff hγ_x_diff hγ0 hgrad_γ hlevel_x hpos
  have hlap_div :
      c 0 0 * Δ (fun z ↦ u z 0) 0 / ‖∇ (fun z ↦ u z 0) 0‖ =
        -c 0 0 * TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0 +
          c 0 0 * fderiv ℝ (fderiv ℝ (fun z ↦ u z 0)) 0
            (extUnitNormal u 0 0) (extUnitNormal u 0 0) / ‖∇ (fun z ↦ u z 0) 0‖ := by
    rw [hnu]
    have hlap_eq :
        Δ (fun z ↦ u z 0) 0 =
          secondPartialCoord (fun z ↦ u z 0) (Fin.last m) (Fin.last m) 0 -
            ‖∇ (fun z ↦ u z 0) 0‖ * TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0 := by
      linarith
    rw [hlap_eq]
    field_simp [hnorm_ne]
    ring
  rw [hdt_gamma, hsol, add_div, add_div, hlap_div,
    windConvectionTerm_div_norm_gradient hgrad_ne, frontNormalVelocity_def]

/-- Coordinate form of `neg_partialT_gamma_eq_frontNormalVelocity` with the normal second partial
derivative `∂²_{x_n} u(0, 0)` written explicitly. -/
theorem neg_partialT_gamma_eq_frontNormalVelocity_coord
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    {Θ₀ : ℝ}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {β : ℝ → ℝ} {α : ℝ}
    {γ : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hsol : IsBushfireSolutionAt u c (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K w β α 0 0)
    (hu_st : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ u p.1 p.2) (0, 0))
    (hu_x2 : ContDiffAt ℝ 2 (fun x ↦ u x 0) 0)
    (hγ_x2 : ContDiffAt ℝ 2 (fun y' ↦ γ y' 0) 0)
    (hγ_t : DifferentiableAt ℝ (fun t ↦ γ 0 t) 0)
    (hγ0 : γ 0 0 = 0)
    (hgrad_γ : ∇ (fun y' ↦ γ y' 0) 0 = 0)
    (hlevel_x : (fun y' ↦ u (embedSpace y' (γ y' 0)) 0) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hlevel_t : (fun t ↦ u (embedSpace 0 (γ 0 t)) t) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hpos : 0 < partialCoord (fun x ↦ u x 0) (Fin.last m) 0) :
    -deriv (fun t ↦ γ 0 t) 0 =
      -c 0 0 * TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0 +
        c 0 0 * secondPartialCoord (fun z ↦ u z 0) (Fin.last m) (Fin.last m) 0 /
          ‖∇ (fun z ↦ u z 0) 0‖ +
        combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K 0 0 / ‖∇ (fun z ↦ u z 0) 0‖ +
        (⟪w 0 0 - pyrogenicWind β α u 0 0,
          (‖∇ (fun z ↦ u z 0) 0‖)⁻¹ • ∇ (fun z ↦ u z 0) 0⟫_ℝ)⁻ := by
  have hu₀_diff : DifferentiableAt ℝ (fun x ↦ u x 0) 0 := hu_x2.differentiableAt (by norm_num)
  have hγ_x_diff : DifferentiableAt ℝ (fun y' ↦ γ y' 0) 0 := hγ_x2.differentiableAt (by norm_num)
  have hnu :
      fderiv ℝ (fderiv ℝ (fun z ↦ u z 0)) 0 (extUnitNormal u 0 0) (extUnitNormal u 0 0) =
        secondPartialCoord (fun z ↦ u z 0) (Fin.last m) (Fin.last m) 0 :=
    secondNormalDeriv_eq_secondPartial_last hu₀_diff hγ_x_diff hγ0 hgrad_γ hlevel_x hpos
  rw [neg_partialT_gamma_eq_frontNormalVelocity hsol hu_st hu_x2 hγ_x2 hγ_t hγ0 hgrad_γ
      hlevel_x hlevel_t hpos, frontNormalVelocity_def, hnu]

/-- Under unit gradient normalization `‖∇ u(0, 0)‖ = 1`, `-∂_t γ(0, 0)` agrees with the
unnormalized expression `displayedFrontVelocity`. -/
theorem neg_partialT_gamma_eq_displayedFrontVelocity_of_norm_eq_one
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    {Θ₀ : ℝ}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {β : ℝ → ℝ} {α : ℝ}
    {γ : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hsol : IsBushfireSolutionAt u c (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K w β α 0 0)
    (hu_st : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ u p.1 p.2) (0, 0))
    (hu_x2 : ContDiffAt ℝ 2 (fun x ↦ u x 0) 0)
    (hγ_x2 : ContDiffAt ℝ 2 (fun y' ↦ γ y' 0) 0)
    (hγ_t : DifferentiableAt ℝ (fun t ↦ γ 0 t) 0)
    (hγ0 : γ 0 0 = 0)
    (hgrad_γ : ∇ (fun y' ↦ γ y' 0) 0 = 0)
    (hlevel_x : (fun y' ↦ u (embedSpace y' (γ y' 0)) 0) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hlevel_t : (fun t ↦ u (embedSpace 0 (γ 0 t)) t) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hpos : 0 < partialCoord (fun x ↦ u x 0) (Fin.last m) 0)
    (hnorm : ‖∇ (fun z ↦ u z 0) 0‖ = 1) :
    -deriv (fun t ↦ γ 0 t) 0 =
      displayedFrontVelocity u c Θ₀ K w β α
        (TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0) 0 0 := by
  rw [neg_partialT_gamma_eq_frontNormalVelocity hsol hu_st hu_x2 hγ_x2 hγ_t hγ0 hgrad_γ
      hlevel_x hlevel_t hpos,
    frontNormalVelocity_eq_displayedFrontVelocity_of_norm_eq_one hnorm]

end FrontVelocity

/-! ### Joint non-vacuity witness and counterexample to unnormalized Equation (3.1) -/

section PlanarWitnessAndCounterexample

private noncomputable abbrev proj2_0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2)

private noncomputable abbrev proj2_1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (1 : Fin 2)

private noncomputable abbrev proj1_0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

/-- Helper: temperature profile `u(x, t) = a * x₁ - (b / 2) * x₀² + v * t` on `ℝ^2 × ℝ`. -/
private noncomputable def planarProfile (a b v : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  a * x 1 - (b / 2) * (x 0) ^ 2 + v * t

private theorem contDiff_planarProfile_uncurried (a b v : ℝ) (k : ℕ) :
    ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ planarProfile a b v p.1 p.2) := by
  have hx0 : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
    proj2_0.contDiff.comp contDiff_fst
  have hx1 : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
    proj2_1.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2) := contDiff_snd
  exact ((contDiff_const.mul hx1).sub (contDiff_const.mul (hx0.pow 2))).add (contDiff_const.mul ht)

private theorem contDiff_planarProfile_space (a b v t : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarProfile a b v x t) :=
  (contDiff_planarProfile_uncurried a b v k).comp (contDiff_id.prodMk contDiff_const)

private theorem deriv_planarProfile_time (a b v : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ planarProfile a b v x s) t = v := by
  have hd : HasDerivAt (fun s ↦ planarProfile a b v x s) (0 + v * 1) t := by
    unfold planarProfile
    exact (hasDerivAt_const t (a * x 1 - b / 2 * x 0 ^ 2)).add
      ((hasDerivAt_id t).const_mul v)
  simpa using hd.deriv

private theorem hasFDerivAt_planarProfile_space (a b v : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarProfile a b v z t)
      (a • proj2_1 - (b * x 0) • proj2_0) x := by
  unfold planarProfile
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 1) (a • proj2_1) x :=
    (proj2_1.hasFDerivAt (x := x)).const_mul a
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (b / 2) * (z 0) ^ 2)
      ((b * x 0) • proj2_0) x := by
    have hp0 := proj2_0.hasFDerivAt (x := x)
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
        ((2 * x 0) • proj2_0) x := by
      simpa [sq, two_mul, add_smul] using hp0.fun_mul hp0
    refine (hsq.const_mul (b / 2)).congr_fderiv ?_
    ext z
    simp only [smul_apply, smul_eq_mul]
    ring
  exact ((h1.sub h0).add (hasFDerivAt_const (v * t) x)).congr_fderiv (add_zero _)

private theorem partialCoord_planarProfile_last_origin (a b v t : ℝ) :
    partialCoord (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarProfile a b v z t) (Fin.last 1) 0 =
      a := by
  rw [partialCoord_def, (hasFDerivAt_planarProfile_space a b v 0 t).fderiv]
  simp [proj2_0, proj2_1]

private theorem laplacian_planarProfile (a b v : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarProfile a b v z t) x = -b := by
  have hfderiv :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarProfile a b v z t) =
        fun z ↦ a • proj2_1 - (b * z 0) • proj2_0 :=
    funext fun z ↦ (hasFDerivAt_planarProfile_space a b v z t).fderiv
  let L2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    -((b • proj2_0).smulRight proj2_0)
  have hfderiv2 :
      HasFDerivAt (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarProfile a b v z t)) L2 x := by
    rw [hfderiv]
    have hb : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ b * z 0) (b • proj2_0) x :=
      (proj2_0.hasFDerivAt (x := x)).const_mul b
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (b * z 0) • proj2_0)
        ((b • proj2_0).smulRight proj2_0) x :=
      hb.smul_const proj2_0
    exact ((hasFDerivAt_const (a • proj2_1) x).sub hlin).congr_fderiv (zero_sub _)
  rw [laplacian_eq_sum_secondPartialCoord, Fin.sum_univ_two,
    secondPartialCoord_def, secondPartialCoord_def, hfderiv2.fderiv]
  simp [L2, proj2_0]

/-- Parabolic front `γ_{a, b, v}(y', t) = (b / (2 * a)) * (y' 0)^2 - (v / a) * t` on `ℝ^1 × ℝ`. -/
private noncomputable def planarFront (a b v : ℝ)
    (y' : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  (b / (2 * a)) * (y' 0) ^ 2 - (v / a) * t

private theorem contDiff_planarFront_space (a b v t : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun y' : EuclideanSpace ℝ (Fin 1) ↦ planarFront a b v y' t) := by
  unfold planarFront
  exact (contDiff_const.mul (proj1_0.contDiff.pow 2)).sub contDiff_const

private theorem hasDerivAt_planarFront_time (a b v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ planarFront a b v 0 t) (-(v / a)) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ planarFront a b v 0 t) (0 - v / a * 1) 0 := by
    unfold planarFront
    exact (hasDerivAt_const (0 : ℝ)
      ((b / (2 * a)) * ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (v / a))
  simpa using hd

private theorem hasFDerivAt_planarFront_space (a b v : ℝ) (y' : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ planarFront a b v z 0)
      (((b / (2 * a)) * (2 * y' 0)) • proj1_0) y' := by
  unfold planarFront
  have hp0 := proj1_0.hasFDerivAt (x := y')
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2)
      ((2 * y' 0) • proj1_0) y' := by
    simpa [sq, two_mul, add_smul] using hp0.fun_mul hp0
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (b / (2 * a)) * (z 0) ^ 2)
      (((b / (2 * a)) * (2 * y' 0)) • proj1_0) y' := by
    refine (hsq.const_mul (b / (2 * a))).congr_fderiv ?_
    ext z
    simp only [smul_apply, smul_eq_mul]
    ring
  exact (hmul.sub (hasFDerivAt_const (v / a * 0) y')).congr_fderiv (sub_zero _)

private theorem gradient_planarFront_origin (a b v : ℝ) :
    ∇ (fun y' : EuclideanSpace ℝ (Fin 1) ↦ planarFront a b v y' 0) 0 = 0 := by
  ext i
  fin_cases i
  rw [TauCeti.gradient_euclidean_apply, (hasFDerivAt_planarFront_space a b v 0).fderiv]
  simp [proj1_0]

private theorem graphMeanCurvature_planarFront_origin {a : ℝ} (ha : a ≠ 0) (b v : ℝ) :
    TauCeti.graphMeanCurvature (fun y' : EuclideanSpace ℝ (Fin 1) ↦ planarFront a b v y' 0) 0 =
      b / a := by
  have hc2 : ContDiffAt ℝ 2 (fun y' : EuclideanSpace ℝ (Fin 1) ↦ planarFront a b v y' 0) 0 :=
    (contDiff_planarFront_space a b v 0 2).contDiffAt
  rw [graphMeanCurvature_eq_laplacian_of_gradient_eq_zero hc2 (gradient_planarFront_origin a b v),
    laplacian_eq_sum_secondPartialCoord, Fin.sum_univ_one, secondPartialCoord_def]
  have hfderiv :
      fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 1) ↦ planarFront a b v y' 0) =
        fun y' ↦ ((b / a) * y' 0) • proj1_0 := by
    ext y' z
    rw [(hasFDerivAt_planarFront_space a b v y').fderiv]
    simp only [smul_apply, smul_eq_mul]
    field_simp [ha]
  let M2 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    ((b / a) • proj1_0).smulRight proj1_0
  have hf2 :
      HasFDerivAt (fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 1) ↦ planarFront a b v y' 0))
        M2 0 := by
    rw [hfderiv]
    have hb : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ (b / a) * y' 0)
        ((b / a) • proj1_0) 0 :=
      (proj1_0.hasFDerivAt (x := 0)).const_mul (b / a)
    exact hb.smul_const proj1_0
  rw [hf2.fderiv]
  simp [M2, proj1_0]

private theorem planarProfile_embedSpace_planarFront {a : ℝ} (ha : a ≠ 0) (b v : ℝ)
    (y' : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    planarProfile a b v (embedSpace y' (planarFront a b v y' t)) t = 0 := by
  unfold planarProfile planarFront
  have h0 : embedSpace y' ((b / (2 * a)) * (y' 0) ^ 2 - (v / a) * t) 0 = y' 0 :=
    embedSpace_castSucc y' _ 0
  have h1 : embedSpace y' ((b / (2 * a)) * (y' 0) ^ 2 - (v / a) * t) 1 =
      (b / (2 * a)) * (y' 0) ^ 2 - (v / a) * t :=
    embedSpace_last y' _
  rw [h0, h1]
  field_simp [ha]
  ring

/-- **Joint non-vacuity witness on `ℝ^2 × ℝ`**: there exist a smooth temperature field `u`,
positive diffusion `c = 1`, constant ignition threshold `Θ₀ = 0`, environmental wind `w = -3 e₂`,
and a curved parabolic moving front `γ` with strictly positive mean curvature `H(0) > 0`
satisfying `IsBushfireSolution` on all of `ℝ^2 × ℝ` and every hypothesis of
`neg_partialT_gamma_eq_frontNormalVelocity` jointly, with strictly positive front speed
`-∂_t γ(0, 0) > 0`. -/
theorem exists_bushfire_front_witness :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (Θ₀ : ℝ)
      (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (β : ℝ → ℝ) (α : ℝ)
      (γ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ),
      (∀ x t, 0 < c x t) ∧
      (∀ x y, 0 ≤ K x y) ∧
      α ∈ Set.Icc (0 : ℝ) 2 ∧
      IsBushfireSolution u c (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K w β α Set.univ ∧
      DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (0, 0) ∧
      ContDiffAt ℝ 2 (fun x ↦ u x 0) 0 ∧
      ContDiffAt ℝ 2 (fun y' ↦ γ y' 0) 0 ∧
      DifferentiableAt ℝ (fun t ↦ γ 0 t) 0 ∧
      γ 0 0 = 0 ∧
      ∇ (fun y' ↦ γ y' 0) 0 = 0 ∧
      ((fun y' ↦ u (embedSpace y' (γ y' 0)) 0) =ᶠ[nhds 0] fun _ ↦ Θ₀) ∧
      ((fun t ↦ u (embedSpace 0 (γ 0 t)) t) =ᶠ[nhds 0] fun _ ↦ Θ₀) ∧
      0 < partialCoord (fun x ↦ u x 0) (Fin.last 1) 0 ∧
      0 < TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0 ∧
      0 < -deriv (fun t ↦ γ 0 t) 0 := by
  let u := planarProfile 1 1 2
  let c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
  let Θ₀ : ℝ := 0
  let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ -(3 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  let β : ℝ → ℝ := fun _ ↦ 0
  let α : ℝ := 1
  let γ := planarFront 1 1 2
  refine ⟨u, c, Θ₀, K, w, β, α, γ,
    fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ le_rfl,
    ⟨zero_le_one, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, t⟩ _
    rw [isBushfireSolutionAt_iff, deriv_planarProfile_time, laplacian_planarProfile]
    have hcomb : combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K x t = 0 := by
      simp [combustionTerm_def, K]
    have hgrad_x :
        ∇ (fun z ↦ u z t) x =
          (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 -
            (1 * x 0) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext i
      rw [TauCeti.gradient_euclidean_apply,
        (hasFDerivAt_planarProfile_space 1 1 2 x t).fderiv]
      fin_cases i <;> simp [proj2_0, proj2_1]
    have hpyr : pyrogenicWind β α u x t = 0 := by
      simp [pyrogenicWind_def, β]
    have hwind : windConvectionTerm w β α u x t = 3 := by
      rw [windConvectionTerm_def, hpyr, sub_zero, hgrad_x]
      have hinner :
          ⟪w x t, (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 -
            (1 * x 0) • EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ = -3 := by
        simp [w, inner_sub_right, inner_smul_left, inner_smul_right,
          EuclideanSpace.inner_single_right]
      rw [hinner, negPart_def, neg_neg]
      norm_num
    rw [hcomb, hwind]
    simp [c]
    norm_num
  · exact ((contDiff_planarProfile_uncurried 1 1 2 1).contDiffAt).differentiableAt (by norm_num)
  · exact (contDiff_planarProfile_space 1 1 2 0 2).contDiffAt
  · exact (contDiff_planarFront_space 1 1 2 0 2).contDiffAt
  · exact (hasDerivAt_planarFront_time 1 1 2).differentiableAt
  · simp [γ, planarFront]
  · exact gradient_planarFront_origin 1 1 2
  · exact Filter.Eventually.of_forall fun y' ↦
      planarProfile_embedSpace_planarFront one_ne_zero 1 2 y' 0
  · exact Filter.Eventually.of_forall fun t ↦
      planarProfile_embedSpace_planarFront one_ne_zero 1 2 0 t
  · rw [partialCoord_planarProfile_last_origin]
    exact zero_lt_one
  · rw [graphMeanCurvature_planarFront_origin one_ne_zero 1 2]
    norm_num
  · rw [(hasDerivAt_planarFront_time 1 1 2).deriv]
    norm_num

private theorem contDiff_planarFront_uncurried (a b v : ℝ) (k : ℕ) :
    ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ planarFront a b v p.1 p.2) := by
  unfold planarFront
  have hy0 : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0) :=
    proj1_0.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2) := contDiff_snd
  exact (contDiff_const.mul (hy0.pow 2)).sub (contDiff_const.mul ht)

/-- **Counterexample to `displayedFrontVelocity` when `‖∇ u‖ ≠ 1`**: there exist globally `C²`
functions `u` and `γ` on `ℝ^2 × ℝ` and `ℝ^1 × ℝ` (together with `C²` constant parameters `c = 1`,
`K = 0`, `w = -e₂`, `β = 0`, `α = 1`, `Θ₀ = 0`) satisfying `IsBushfireSolution` on all of
`ℝ^2 × ℝ` and all classical smoothness and level-set assumptions (`γ(0, 0) = 0`,
`∇_{x'} γ(0, 0) = 0`, `u(x', γ(x', t), t) = Θ₀` everywhere, `{u > Θ₀} = {x_2 > γ(x_1, t)}`, and
`0 < ∂_{x_2} u(0, 0)`) for which `‖∇ u(0, 0)‖ = 2`, the outward normal velocity is
`-∂_t γ(0, 0) = 1 = frontNormalVelocity ...`, and `displayedFrontVelocity` evaluates to `2 ≠ 1`. -/
theorem exists_counterexample_displayedFrontVelocity :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (Θ₀ : ℝ)
      (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (β : ℝ → ℝ) (α : ℝ)
      (γ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ),
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) ∧
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ γ p.1 p.2) ∧
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ K p.1 p.2) ∧
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ w p.1 p.2) ∧
      ContDiff ℝ 2 β ∧
      (∀ x t, 0 < c x t) ∧
      (∀ x y, 0 ≤ K x y) ∧
      α ∈ Set.Icc (0 : ℝ) 2 ∧
      IsBushfireSolution u c (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K w β α Set.univ ∧
      DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (0, 0) ∧
      ContDiffAt ℝ 2 (fun x ↦ u x 0) 0 ∧
      ContDiffAt ℝ 2 (fun y' ↦ γ y' 0) 0 ∧
      DifferentiableAt ℝ (fun t ↦ γ 0 t) 0 ∧
      (∀ y' t, u (embedSpace y' (γ y' t)) t = Θ₀) ∧
      (∀ x t, Θ₀ < u x t ↔ γ (WithLp.toLp 2 fun i : Fin 1 ↦ x i.castSucc) t < x 1) ∧
      γ 0 0 = 0 ∧
      ∇ (fun y' ↦ γ y' 0) 0 = 0 ∧
      0 < partialCoord (fun x ↦ u x 0) (Fin.last 1) 0 ∧
      -deriv (fun t ↦ γ 0 t) 0 =
        frontNormalVelocity u c Θ₀ K w β α
          (TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0) 0 0 ∧
      -deriv (fun t ↦ γ 0 t) 0 ≠
        displayedFrontVelocity u c Θ₀ K w β α
          (TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0) 0 0 := by
  let u := planarProfile 2 0 2
  let c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
  let Θ₀ : ℝ := 0
  let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ -(1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  let β : ℝ → ℝ := fun _ ↦ 0
  let α : ℝ := 1
  let γ := planarFront 2 0 2
  have ha : (2 : ℝ) ≠ 0 := by norm_num
  have hgrad_all (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
      ∇ (fun z ↦ u z t) x = (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i
    rw [TauCeti.gradient_euclidean_apply,
      (hasFDerivAt_planarProfile_space 2 0 2 x t).fderiv]
    fin_cases i <;> simp [proj2_0, proj2_1]
  have hwind_all (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
      windConvectionTerm w β α u x t = 2 := by
    rw [windConvectionTerm_def, pyrogenicWind_def]
    simp only [β, zero_div, zero_smul, sub_zero, hgrad_all]
    have hinner :
        ⟪w x t, (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1⟫_ℝ = -2 := by
      simp [w, inner_smul_right]
    rw [hinner, negPart_def, neg_neg]
    norm_num
  have hsol_all : IsBushfireSolution u c (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K w β α Set.univ := by
    intro ⟨x, t⟩ _
    rw [isBushfireSolutionAt_iff, deriv_planarProfile_time, laplacian_planarProfile, hwind_all]
    have hcomb : combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K x t = 0 := by
      simp [combustionTerm_def, K]
    rw [hcomb]
    simp [c]
  have hsol0 : IsBushfireSolutionAt u c (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K w β α 0 0 :=
    hsol_all (0, 0) trivial
  have hu_st : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (0, 0) :=
    ((contDiff_planarProfile_uncurried 2 0 2 1).contDiffAt).differentiableAt (by norm_num)
  have hu_x2 : ContDiffAt ℝ 2 (fun x ↦ u x 0) 0 :=
    (contDiff_planarProfile_space 2 0 2 0 2).contDiffAt
  have hγ_x2 : ContDiffAt ℝ 2 (fun y' ↦ γ y' 0) 0 :=
    (contDiff_planarFront_space 2 0 2 0 2).contDiffAt
  have hγ_t : DifferentiableAt ℝ (fun t ↦ γ 0 t) 0 :=
    (hasDerivAt_planarFront_time 2 0 2).differentiableAt
  have hγ0 : γ 0 0 = 0 := by simp [γ, planarFront]
  have hgrad_γ : ∇ (fun y' ↦ γ y' 0) 0 = 0 := gradient_planarFront_origin 2 0 2
  have hlevel_all (y' : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
      u (embedSpace y' (γ y' t)) t = Θ₀ :=
    planarProfile_embedSpace_planarFront ha 0 2 y' t
  have hpos : 0 < partialCoord (fun x ↦ u x 0) (Fin.last 1) 0 := by
    rw [partialCoord_planarProfile_last_origin]
    norm_num
  refine ⟨u, c, Θ₀, K, w, β, α, γ,
    contDiff_planarProfile_uncurried 2 0 2 2,
    contDiff_planarFront_uncurried 2 0 2 2,
    contDiff_const,
    contDiff_const,
    contDiff_const,
    contDiff_const,
    fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ le_rfl,
    ⟨zero_le_one, by norm_num⟩,
    hsol_all,
    hu_st,
    hu_x2,
    hγ_x2,
    hγ_t,
    hlevel_all,
    ?_,
    hγ0,
    hgrad_γ,
    hpos,
    neg_partialT_gamma_eq_frontNormalVelocity hsol0 hu_st hu_x2 hγ_x2 hγ_t hγ0 hgrad_γ
      (Filter.Eventually.of_forall fun y' ↦ hlevel_all y' 0)
      (Filter.Eventually.of_forall fun t ↦ hlevel_all 0 t) hpos,
    ?_⟩
  · intro x t
    simp only [u, γ, Θ₀, planarProfile, planarFront]
    constructor <;> intro h <;> linarith
  · have hdt : -deriv (fun t ↦ γ 0 t) 0 = 1 := by
      rw [(hasDerivAt_planarFront_time 2 0 2).deriv]
      norm_num
    have hH : TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0 = 0 := by
      rw [graphMeanCurvature_planarFront_origin ha 0 2]
      norm_num
    have hf2 :
        fderiv ℝ (fderiv ℝ (fun z ↦ u z 0)) 0 (extUnitNormal u 0 0) (extUnitNormal u 0 0) = 0 := by
      have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ u z 0) =
          fun _ ↦ (2 : ℝ) • proj2_1 := by
        ext z v
        rw [(hasFDerivAt_planarProfile_space 2 0 2 z 0).fderiv]
        simp [proj2_0, proj2_1]
      rw [hf1, fderiv_const_apply]
      simp
    have hcomb0 : combustionTerm u (fun _ _ ↦ (Θ₀ : WithTop ℝ)) K 0 0 = 0 := by
      simp [combustionTerm_def, K]
    have hdisp :
        displayedFrontVelocity u c Θ₀ K w β α
          (TauCeti.graphMeanCurvature (fun y' ↦ γ y' 0) 0) 0 0 = 2 := by
      rw [displayedFrontVelocity_def, hH, hf2, hcomb0, hwind_all]
      simp [c]
    rw [hdt, hdisp]
    norm_num

end PlanarWitnessAndCounterexample

end Papers.arxiv_2402_15753
