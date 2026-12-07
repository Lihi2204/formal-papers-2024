module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v3), https://arxiv.org/abs/2408.08625v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08625.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# 2D Saint-Venant Scaling, Transverse Averaging, and Vorticity Conservation

Formalizes the 2D shallow-water foundations of Section 2 and Section 2.1 of `arXiv:2408.08625v3`
(*A geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels*,
Sergey Gavrilyuk and Mario Ricchiuto) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.IsSaintVenant2DDimensional`: dimensional 2D Saint-Venant equations
  over topography $b(x, y)$ with repaired transverse momentum flux $(h v^2 + g h^2 / 2)_y$.
* `Papers.arxiv_2408_08625.IsSaintVenant2DDimensionless`: dimensionless 2D Saint-Venant system
  with small aspect ratio $\varepsilon = l / L$.
* `Papers.arxiv_2408_08625.isSaintVenant2DDimensional_rescaled_iff`: exact equivalence between
  dimensional and dimensionless 2D Saint-Venant equations under the anisotropic scaling.
* `Papers.arxiv_2408_08625.transverseAvg_mass_momentum_conservation`,
  `Papers.arxiv_2408_08625.transverseAvg_mass_momentum_conservation_of_prismatic`: exact
  transverse-averaged mass and longitudinal momentum conservation laws over a prismatic channel
  $b = b(y)$ under matching wall fluxes (including dry-bank, reflective-wall, and $l$-periodic
  boundary cases), deriving Leibniz integral differentiation directly from $C^1$ regularity.
* `Papers.arxiv_2408_08625.material_u_of_isSaintVenant2DDimensionless`,
  `Papers.arxiv_2408_08625.vorticity_transport_of_isSaintVenant2DDimensionless`,
  `Papers.arxiv_2408_08625.dimensionless_potential_vorticity_conservation`: derivation of
  vorticity transport $\omega_t + u \omega_x + v \omega_y + \omega (u_x + v_y) = 0$ and material
  conservation $\frac{D}{Dt}(\omega / h) = 0$ for $\omega = \varepsilon^2 v_x - u_y$ directly from
  the dimensionless 2D Saint-Venant equations and $C^2$ regularity.
* `Papers.arxiv_2408_08625.irrotational_velocity_integral`,
  `Papers.arxiv_2408_08625.irrotational_favre_velocity_bounds`,
  `Papers.arxiv_2408_08625.irrotational_favre_velocity_isBigO`: irrotational velocity integral
  $u = c + \varepsilon^2 \int_0^y v_x\,ds$, uniform $\mathcal{O}(\varepsilon^2)$ velocity
  deviation bounds, and $\mathcal{O}(\varepsilon^4)$ Favre momentum-flux approximation bounds.

## Source correspondence

* Section 2, eqs. `\eqref{dimensional}` (`\eqref{eq:1a}`–`\eqref{eq:1c}`), `\eqref{eq:eps}`,
  scaling lines 186–190, `\eqref{dimensionless}` (`\eqref{eq:2a}`–`\eqref{eq:2c}`), and boundary
  hypotheses lines 207–209: `IsSaintVenant2DDimensional`, `IsSaintVenant2DDimensionless`,
  `isSaintVenant2DDimensional_rescaled_iff`, `wall_flux_match_of_dry_banks`,
  `wall_flux_match_of_reflective_walls`, `wall_flux_match_of_periodic`.
* Section 2.1, eqs. `\eqref{averaging}` (`\eqref{eq:3a}`–`\eqref{eq:3b}`), vorticity conservation
  and irrotational bounds `\eqref{velocity_ansatz}`, `\eqref{estimation}` (lines 244–300):
  `transverseAvg_mass_momentum_conservation`,
  `transverseAvg_mass_momentum_conservation_of_prismatic`,
  `material_u_of_isSaintVenant2DDimensionless`,
  `vorticity_transport_of_isSaintVenant2DDimensionless`,
  `dimensionless_potential_vorticity_conservation`, `irrotational_velocity_integral`,
  `irrotational_favre_velocity_bounds`, `irrotational_favre_velocity_isBigO`.

## Formalization Notes

* Section 2, eq. `\eqref{eq:1c}` (`JFM_GavrilyukRicchiuto.tex:166`): the printed dimensional
  transverse momentum flux writes $(h u^2 + g h^2 / 2)_y$ instead of $(h v^2 + g h^2 / 2)_y$.
  Only $(h v^2 + g h^2 / 2)_y$ scales to `\eqref{eq:2c}` (`JFM_GavrilyukRicchiuto.tex:197`);
  `printed_eq1c_counterexample` constructs a smooth positive-depth stationary shear flow
  satisfying all standing channel hypotheses, `IsSaintVenant2DDimensional`, and
  `IsSaintVenant2DDimensionless`, on which the printed flux expression fails.
-/

public section

namespace Papers.arxiv_2408_08625

open MeasureTheory Set Filter Asymptotics

private lemma deriv_fn_mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun s ↦ f s * g s) x = deriv f x * g x + f x * deriv g x :=
  ((hf.hasDerivAt.mul hg.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_fn_div {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    deriv (fun s ↦ f s / g s) x = (deriv f x * g x - f x * deriv g x) / (g x) ^ 2 :=
  ((hf.hasDerivAt.div hg.hasDerivAt hg0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_const_mul_comp_mul {F : ℝ → ℝ} {c a z : ℝ}
    (hF : DifferentiableAt ℝ F (a * z)) :
    deriv (fun s ↦ c * F (a * s)) z = c * (a * deriv F (a * z)) := by
  have ha : HasDerivAt (fun s : ℝ ↦ a * s) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  have hc : HasDerivAt (fun s ↦ c * F (a * s)) (c * (deriv F (a * z) * a)) z :=
    ((hF.hasDerivAt.comp z ha).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hc.deriv]
  ring

private lemma deriv_const_mul_comp_div {F : ℝ → ℝ} {c a z : ℝ}
    (hF : DifferentiableAt ℝ F (z / a)) :
    deriv (fun s ↦ c * F (s / a)) z = c * (a⁻¹ * deriv F (z / a)) := by
  have ha : HasDerivAt (fun s : ℝ ↦ s / a) a⁻¹ z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).div_const a
  have hc : HasDerivAt (fun s ↦ c * F (s / a)) (c * (deriv F (z / a) * a⁻¹)) z :=
    ((hF.hasDerivAt.comp z ha).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hc.deriv]
  ring

/-! ### 1. Dimensional and Dimensionless 2D Saint-Venant Equations -/

/-- Dimensional 2D Saint-Venant shallow-water equations over topography $b(x, y)$ with repaired
transverse momentum flux $(h v^2 + g h^2 / 2)_y$. -/
def IsSaintVenant2DDimensional (g : ℝ) (b : ℝ → ℝ → ℝ) (h u v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y,
      deriv (fun s ↦ h s x y) t + deriv (fun ξ ↦ h t ξ y * u t ξ y) x +
        deriv (fun η ↦ h t x η * v t x η) y = 0) ∧
    (∀ t x y,
      deriv (fun s ↦ h s x y * u s x y) t +
        deriv (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + g * (h t ξ y) ^ 2 / 2) x +
        deriv (fun η ↦ h t x η * u t x η * v t x η) y =
        -g * h t x y * deriv (fun ξ ↦ b ξ y) x) ∧
    (∀ t x y,
      deriv (fun s ↦ h s x y * v s x y) t +
        deriv (fun ξ ↦ h t ξ y * u t ξ y * v t ξ y) x +
        deriv (fun η ↦ h t x η * (v t x η) ^ 2 + g * (h t x η) ^ 2 / 2) y =
        -g * h t x y * deriv (fun η ↦ b x η) y)

@[simp]
theorem isSaintVenant2DDimensional_iff (g : ℝ) (b : ℝ → ℝ → ℝ) (h u v : ℝ → ℝ → ℝ → ℝ) :
    IsSaintVenant2DDimensional g b h u v ↔
      (∀ t x y,
          deriv (fun s ↦ h s x y) t + deriv (fun ξ ↦ h t ξ y * u t ξ y) x +
            deriv (fun η ↦ h t x η * v t x η) y = 0) ∧
        (∀ t x y,
          deriv (fun s ↦ h s x y * u s x y) t +
            deriv (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + g * (h t ξ y) ^ 2 / 2) x +
            deriv (fun η ↦ h t x η * u t x η * v t x η) y =
            -g * h t x y * deriv (fun ξ ↦ b ξ y) x) ∧
        (∀ t x y,
          deriv (fun s ↦ h s x y * v s x y) t +
            deriv (fun ξ ↦ h t ξ y * u t ξ y * v t ξ y) x +
            deriv (fun η ↦ h t x η * (v t x η) ^ 2 + g * (h t x η) ^ 2 / 2) y =
            -g * h t x y * deriv (fun η ↦ b x η) y) := by rfl

/-- Dimensionless 2D Saint-Venant system with aspect-ratio parameter $\varepsilon = l / L$ and
non-conservative transverse momentum equation
$\varepsilon^2 (v_t + u v_x + v v_y) + (h + b)_y = 0$. -/
def IsSaintVenant2DDimensionless (ε : ℝ) (b : ℝ → ℝ → ℝ) (h u v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y,
      deriv (fun s ↦ h s x y) t + deriv (fun ξ ↦ h t ξ y * u t ξ y) x +
        deriv (fun η ↦ h t x η * v t x η) y = 0) ∧
    (∀ t x y,
      deriv (fun s ↦ h s x y * u s x y) t +
        deriv (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + (h t ξ y) ^ 2 / 2) x +
        deriv (fun η ↦ h t x η * u t x η * v t x η) y +
        h t x y * deriv (fun ξ ↦ b ξ y) x = 0) ∧
    (∀ t x y,
      ε ^ 2 * (deriv (fun s ↦ v s x y) t + u t x y * deriv (fun ξ ↦ v t ξ y) x +
        v t x y * deriv (fun η ↦ v t x η) y) +
        deriv (fun η ↦ h t x η + b x η) y = 0)

@[simp]
theorem isSaintVenant2DDimensionless_iff (ε : ℝ) (b : ℝ → ℝ → ℝ) (h u v : ℝ → ℝ → ℝ → ℝ) :
    IsSaintVenant2DDimensionless ε b h u v ↔
      (∀ t x y,
          deriv (fun s ↦ h s x y) t + deriv (fun ξ ↦ h t ξ y * u t ξ y) x +
            deriv (fun η ↦ h t x η * v t x η) y = 0) ∧
        (∀ t x y,
          deriv (fun s ↦ h s x y * u s x y) t +
            deriv (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + (h t ξ y) ^ 2 / 2) x +
            deriv (fun η ↦ h t x η * u t x η * v t x η) y +
            h t x y * deriv (fun ξ ↦ b ξ y) x = 0) ∧
        (∀ t x y,
          ε ^ 2 * (deriv (fun s ↦ v s x y) t + u t x y * deriv (fun ξ ↦ v t ξ y) x +
            v t x y * deriv (fun η ↦ v t x η) y) +
            deriv (fun η ↦ h t x η + b x η) y = 0) := by rfl

/-- Under the anisotropic shallow-water scaling $x = L \tilde{x}$, $y = \varepsilon L \tilde{y}$,
$t = (L / c_0) \tilde{t}$ ($c_0^2 = g H$), $u = c_0 \tilde{u}$, $v = \varepsilon c_0 \tilde{v}$,
$h = H \tilde{h}$, and $b = H \tilde{b}$, smooth positive-depth dimensional Saint-Venant solutions
are equivalent to dimensionless Saint-Venant solutions. -/
theorem isSaintVenant2DDimensional_rescaled_iff {g H L ε c₀ : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hε : 0 < ε) (hc₀ : c₀ ^ 2 = g * H) (hc₀_pos : 0 < c₀)
    {b : ℝ → ℝ → ℝ} {h u v : ℝ → ℝ → ℝ → ℝ}
    (hh_pos : ∀ t x y, 0 < h t x y)
    (hh_diff : ∀ t x y, DifferentiableAt ℝ (fun s ↦ h s x y) t ∧
      DifferentiableAt ℝ (fun ξ ↦ h t ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ h t x η) y)
    (hu_diff : ∀ t x y, DifferentiableAt ℝ (fun s ↦ u s x y) t ∧
      DifferentiableAt ℝ (fun ξ ↦ u t ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ u t x η) y)
    (hv_diff : ∀ t x y, DifferentiableAt ℝ (fun s ↦ v s x y) t ∧
      DifferentiableAt ℝ (fun ξ ↦ v t ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ v t x η) y)
    (hb_diff : ∀ x y, DifferentiableAt ℝ (fun ξ ↦ b ξ y) x ∧
      DifferentiableAt ℝ (fun η ↦ b x η) y) :
    let bDim := fun x y ↦ H * b (x / L) (y / (ε * L))
    let hDim := fun t x y ↦ H * h (c₀ / L * t) (x / L) (y / (ε * L))
    let uDim := fun t x y ↦ c₀ * u (c₀ / L * t) (x / L) (y / (ε * L))
    let vDim := fun t x y ↦ ε * c₀ * v (c₀ / L * t) (x / L) (y / (ε * L))
    IsSaintVenant2DDimensional g bDim hDim uDim vDim ↔
      IsSaintVenant2DDimensionless ε b h u v := by
  intro bDim hDim uDim vDim
  have hL_ne : L ≠ 0 := hL.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hH_ne : H ≠ 0 := hH.ne'
  have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
  have hg_eq : g = c₀ ^ 2 * H⁻¹ := by
    apply mul_right_cancel₀ hH_ne
    rw [mul_assoc, inv_mul_cancel₀ hH_ne, mul_one, hc₀]
  have hpoint : ∀ t x y,
      let τ := c₀ / L * t
      let ξ := x / L
      let η := y / (ε * L)
      (deriv (fun s ↦ hDim s x y) t + deriv (fun q ↦ hDim t q y * uDim t q y) x +
          deriv (fun r ↦ hDim t x r * vDim t x r) y =
        H * c₀ * L⁻¹ * (deriv (fun s ↦ h s ξ η) τ + deriv (fun q ↦ h τ q η * u τ q η) ξ +
          deriv (fun r ↦ h τ ξ r * v τ ξ r) η)) ∧
      (deriv (fun s ↦ hDim s x y * uDim s x y) t +
          deriv (fun q ↦ hDim t q y * (uDim t q y) ^ 2 + g * (hDim t q y) ^ 2 / 2) x +
          deriv (fun r ↦ hDim t x r * uDim t x r * vDim t x r) y +
          g * hDim t x y * deriv (fun q ↦ bDim q y) x =
        H * c₀ ^ 2 * L⁻¹ * (deriv (fun s ↦ h s ξ η * u s ξ η) τ +
          deriv (fun q ↦ h τ q η * (u τ q η) ^ 2 + (h τ q η) ^ 2 / 2) ξ +
          deriv (fun r ↦ h τ ξ r * u τ ξ r * v τ ξ r) η +
          h τ ξ η * deriv (fun q ↦ b q η) ξ)) ∧
      (deriv (fun s ↦ hDim s x y * vDim s x y) t +
          deriv (fun q ↦ hDim t q y * uDim t q y * vDim t q y) x +
          deriv (fun r ↦ hDim t x r * (vDim t x r) ^ 2 + g * (hDim t x r) ^ 2 / 2) y +
          g * hDim t x y * deriv (fun r ↦ bDim x r) y =
        ε * c₀ * v τ ξ η * (H * c₀ * L⁻¹ *
          (deriv (fun s ↦ h s ξ η) τ + deriv (fun q ↦ h τ q η * u τ q η) ξ +
            deriv (fun r ↦ h τ ξ r * v τ ξ r) η)) +
          H * c₀ ^ 2 * ε⁻¹ * L⁻¹ * h τ ξ η *
            (ε ^ 2 * (deriv (fun s ↦ v s ξ η) τ + u τ ξ η * deriv (fun q ↦ v τ q η) ξ +
              v τ ξ η * deriv (fun r ↦ v τ ξ r) η) +
              deriv (fun r ↦ h τ ξ r + b ξ r) η)) := by
    intro t x y τ ξ η
    obtain ⟨hht, hhx, hhy⟩ := hh_diff τ ξ η
    obtain ⟨hut, hux, huy⟩ := hu_diff τ ξ η
    obtain ⟨hvt, hvx, hvy⟩ := hv_diff τ ξ η
    obtain ⟨hbx, hby⟩ := hb_diff ξ η
    have hd_ht : deriv (fun s ↦ hDim s x y) t = H * (c₀ / L * deriv (fun s ↦ h s ξ η) τ) :=
      deriv_const_mul_comp_mul hht
    have hd_hux : deriv (fun q ↦ hDim t q y * uDim t q y) x =
        H * c₀ * (L⁻¹ * deriv (fun q ↦ h τ q η * u τ q η) ξ) := by
      have heq : (fun q ↦ hDim t q y * uDim t q y) =
          fun q ↦ (H * c₀) * (h τ (q / L) η * u τ (q / L) η) := by
        ext q; dsimp only [hDim, uDim, τ, η]; ring
      rw [heq]
      exact deriv_const_mul_comp_div (hhx.mul hux)
    have hd_hvy : deriv (fun r ↦ hDim t x r * vDim t x r) y =
        H * ε * c₀ * ((ε * L)⁻¹ * deriv (fun r ↦ h τ ξ r * v τ ξ r) η) := by
      have heq : (fun r ↦ hDim t x r * vDim t x r) =
          fun r ↦ (H * ε * c₀) * (h τ ξ (r / (ε * L)) * v τ ξ (r / (ε * L))) := by
        ext r; dsimp only [hDim, vDim, τ, ξ]; ring
      rw [heq]
      exact deriv_const_mul_comp_div (hhy.mul hvy)
    have hmass_scale : deriv (fun s ↦ hDim s x y) t + deriv (fun q ↦ hDim t q y * uDim t q y) x +
        deriv (fun r ↦ hDim t x r * vDim t x r) y =
        H * c₀ * L⁻¹ * (deriv (fun s ↦ h s ξ η) τ + deriv (fun q ↦ h τ q η * u τ q η) ξ +
          deriv (fun r ↦ h τ ξ r * v τ ξ r) η) := by
      rw [hd_ht, hd_hux, hd_hvy, mul_inv, div_eq_mul_inv]
      have hεinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε_ne
      linear_combination H * c₀ * L⁻¹ * deriv (fun r ↦ h τ ξ r * v τ ξ r) η * hεinv
    have hd_hut : deriv (fun s ↦ hDim s x y * uDim s x y) t =
        H * c₀ * (c₀ / L * deriv (fun s ↦ h s ξ η * u s ξ η) τ) := by
      have heq : (fun s ↦ hDim s x y * uDim s x y) =
          fun s ↦ (H * c₀) * (h (c₀ / L * s) ξ η * u (c₀ / L * s) ξ η) := by
        ext s; dsimp only [hDim, uDim, ξ, η]; ring
      rw [heq]
      exact deriv_const_mul_comp_mul (hht.mul hut)
    have hd_uxflux : deriv (fun q ↦ hDim t q y * (uDim t q y) ^ 2 + g * (hDim t q y) ^ 2 / 2) x =
        H * c₀ ^ 2 * (L⁻¹ * deriv (fun q ↦ h τ q η * (u τ q η) ^ 2 + (h τ q η) ^ 2 / 2) ξ) := by
      have heq : (fun q ↦ hDim t q y * (uDim t q y) ^ 2 + g * (hDim t q y) ^ 2 / 2) =
          fun q ↦ (H * c₀ ^ 2) *
            (h τ (q / L) η * (u τ (q / L) η) ^ 2 + (h τ (q / L) η) ^ 2 / 2) := by
        ext q; dsimp only [hDim, uDim, τ, η]
        linear_combination -H * (h (c₀ / L * t) (q / L) (y / (ε * L))) ^ 2 / 2 * hc₀
      rw [heq]
      exact deriv_const_mul_comp_div ((hhx.mul (hux.pow 2)).add ((hhx.pow 2).div_const 2))
    have hd_huvy : deriv (fun r ↦ hDim t x r * uDim t x r * vDim t x r) y =
        H * ε * c₀ ^ 2 * ((ε * L)⁻¹ * deriv (fun r ↦ h τ ξ r * u τ ξ r * v τ ξ r) η) := by
      have heq : (fun r ↦ hDim t x r * uDim t x r * vDim t x r) =
          fun r ↦ (H * ε * c₀ ^ 2) *
            (h τ ξ (r / (ε * L)) * u τ ξ (r / (ε * L)) * v τ ξ (r / (ε * L))) := by
        ext r; dsimp only [hDim, uDim, vDim, τ, ξ]; ring
      rw [heq]
      exact deriv_const_mul_comp_div ((hhy.mul huy).mul hvy)
    have hd_bx : deriv (fun q ↦ bDim q y) x = H * (L⁻¹ * deriv (fun q ↦ b q η) ξ) :=
      deriv_const_mul_comp_div hbx
    have hmomx_scale : deriv (fun s ↦ hDim s x y * uDim s x y) t +
        deriv (fun q ↦ hDim t q y * (uDim t q y) ^ 2 + g * (hDim t q y) ^ 2 / 2) x +
        deriv (fun r ↦ hDim t x r * uDim t x r * vDim t x r) y +
        g * hDim t x y * deriv (fun q ↦ bDim q y) x =
        H * c₀ ^ 2 * L⁻¹ * (deriv (fun s ↦ h s ξ η * u s ξ η) τ +
          deriv (fun q ↦ h τ q η * (u τ q η) ^ 2 + (h τ q η) ^ 2 / 2) ξ +
          deriv (fun r ↦ h τ ξ r * u τ ξ r * v τ ξ r) η +
          h τ ξ η * deriv (fun q ↦ b q η) ξ) := by
      have hhDim_val : hDim t x y = H * h τ ξ η := rfl
      rw [hd_hut, hd_uxflux, hd_huvy, hd_bx, hhDim_val, hg_eq, mul_inv, div_eq_mul_inv]
      have hεinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε_ne
      have hHinv : H * H⁻¹ = 1 := mul_inv_cancel₀ hH_ne
      linear_combination
        H * c₀ ^ 2 * L⁻¹ * deriv (fun r ↦ h τ ξ r * u τ ξ r * v τ ξ r) η * hεinv +
          H * c₀ ^ 2 * L⁻¹ * h τ ξ η * deriv (fun q ↦ b q η) ξ * hHinv
    have hd_hvt : deriv (fun s ↦ hDim s x y * vDim s x y) t =
        H * ε * c₀ * (c₀ / L * (deriv (fun s ↦ h s ξ η) τ * v τ ξ η +
          h τ ξ η * deriv (fun s ↦ v s ξ η) τ)) := by
      have heq : (fun s ↦ hDim s x y * vDim s x y) =
          fun s ↦ (H * ε * c₀) * (h (c₀ / L * s) ξ η * v (c₀ / L * s) ξ η) := by
        ext s; dsimp only [hDim, vDim, ξ, η]; ring
      rw [heq, deriv_const_mul_comp_mul (F := fun s ↦ h s ξ η * v s ξ η) (hht.mul hvt),
        deriv_fn_mul hht hvt]
    have hd_huvx : deriv (fun q ↦ hDim t q y * uDim t q y * vDim t q y) x =
        H * ε * c₀ ^ 2 * (L⁻¹ * (deriv (fun q ↦ h τ q η * u τ q η) ξ * v τ ξ η +
          h τ ξ η * u τ ξ η * deriv (fun q ↦ v τ q η) ξ)) := by
      have heq : (fun q ↦ hDim t q y * uDim t q y * vDim t q y) =
          fun q ↦ (H * ε * c₀ ^ 2) * ((h τ (q / L) η * u τ (q / L) η) * v τ (q / L) η) := by
        ext q; dsimp only [hDim, uDim, vDim, τ, η]; ring
      have hdiff_hu : DifferentiableAt ℝ (fun q ↦ h τ q η * u τ q η) ξ := hhx.mul hux
      rw [heq,
        deriv_const_mul_comp_div (F := fun q ↦ (h τ q η * u τ q η) * v τ q η)
          (hdiff_hu.mul hvx),
        deriv_fn_mul hdiff_hu hvx]
    have hd_vyflux : deriv (fun r ↦ hDim t x r * (vDim t x r) ^ 2 + g * (hDim t x r) ^ 2 / 2) y =
        H * c₀ ^ 2 * ((ε * L)⁻¹ *
          (ε ^ 2 * (deriv (fun r ↦ h τ ξ r * v τ ξ r) η * v τ ξ η +
            h τ ξ η * v τ ξ η * deriv (fun r ↦ v τ ξ r) η) +
            h τ ξ η * deriv (fun r ↦ h τ ξ r) η)) := by
      have heq : (fun r ↦ hDim t x r * (vDim t x r) ^ 2 + g * (hDim t x r) ^ 2 / 2) =
          fun r ↦ (H * c₀ ^ 2) *
            (ε ^ 2 * ((h τ ξ (r / (ε * L)) * v τ ξ (r / (ε * L))) * v τ ξ (r / (ε * L))) +
              (h τ ξ (r / (ε * L))) ^ 2 / 2) := by
        ext r; dsimp only [hDim, vDim, τ, ξ]
        linear_combination -H * (h (c₀ / L * t) (x / L) (r / (ε * L))) ^ 2 / 2 * hc₀
      have hdiff_hv : DifferentiableAt ℝ (fun r ↦ h τ ξ r * v τ ξ r) η := hhy.mul hvy
      have hdiff_f : DifferentiableAt ℝ
          (fun r ↦ ε ^ 2 * ((h τ ξ r * v τ ξ r) * v τ ξ r) + (h τ ξ r) ^ 2 / 2) η :=
        ((hdiff_hv.mul hvy).const_mul (ε ^ 2)).add ((hhy.pow 2).div_const 2)
      have hderiv_f : deriv
          (fun r ↦ ε ^ 2 * ((h τ ξ r * v τ ξ r) * v τ ξ r) + (h τ ξ r) ^ 2 / 2) η =
          ε ^ 2 * (deriv (fun r ↦ h τ ξ r * v τ ξ r) η * v τ ξ η +
            h τ ξ η * v τ ξ η * deriv (fun r ↦ v τ ξ r) η) +
            h τ ξ η * deriv (fun r ↦ h τ ξ r) η := by
        have h1 : HasDerivAt
            (fun r ↦ ε ^ 2 * ((h τ ξ r * v τ ξ r) * v τ ξ r) + (h τ ξ r) ^ 2 / 2)
            (ε ^ 2 * (deriv (fun r ↦ h τ ξ r * v τ ξ r) η * v τ ξ η +
              h τ ξ η * v τ ξ η * deriv (fun r ↦ v τ ξ r) η) +
              (2 : ℝ) * (h τ ξ η) ^ (2 - 1) * deriv (fun r ↦ h τ ξ r) η / 2) η :=
          (((hdiff_hv.hasDerivAt.mul hvy.hasDerivAt).const_mul (ε ^ 2)).add
            ((hhy.hasDerivAt.pow 2).div_const 2)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ rfl)
        rw [h1.deriv]
        ring
      rw [heq, deriv_const_mul_comp_div hdiff_f, hderiv_f]
    have hd_by : deriv (fun r ↦ bDim x r) y = H * ((ε * L)⁻¹ * deriv (fun r ↦ b ξ r) η) :=
      deriv_const_mul_comp_div hby
    have hd_hby : deriv (fun r ↦ h τ ξ r + b ξ r) η =
        deriv (fun r ↦ h τ ξ r) η + deriv (fun r ↦ b ξ r) η :=
      ((hhy.hasDerivAt.add hby.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
    refine ⟨hmass_scale, hmomx_scale, ?_⟩
    have hhDim_val : hDim t x y = H * h τ ξ η := rfl
    rw [hd_hvt, hd_huvx, hd_vyflux, hd_by, hd_hby, hhDim_val, hg_eq, mul_inv, div_eq_mul_inv]
    have hεinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε_ne
    have hHinv : H * H⁻¹ = 1 := mul_inv_cancel₀ hH_ne
    linear_combination
      H * c₀ ^ 2 * L⁻¹ * ε * deriv (fun r ↦ h τ ξ r * v τ ξ r) η * v τ ξ η * hεinv +
        H * c₀ ^ 2 * L⁻¹ * ε * h τ ξ η * v τ ξ η * deriv (fun r ↦ v τ ξ r) η * hεinv -
        H * ε * c₀ ^ 2 * L⁻¹ * h τ ξ η *
          (deriv (fun s ↦ v s ξ η) τ + u τ ξ η * deriv (fun q ↦ v τ q η) ξ +
            v τ ξ η * deriv (fun r ↦ v τ ξ r) η) * hεinv +
        H * c₀ ^ 2 * ε⁻¹ * L⁻¹ * h τ ξ η * deriv (fun r ↦ b ξ r) η * hHinv
  constructor
  · rintro ⟨hm1, hm2, hm3⟩
    refine ⟨fun τ ξ η ↦ ?_, fun τ ξ η ↦ ?_, fun τ ξ η ↦ ?_⟩
    · specialize hpoint (L / c₀ * τ) (L * ξ) (ε * L * η)
      have hτ : c₀ / L * (L / c₀ * τ) = τ := by field_simp
      have hξ : L * ξ / L = ξ := by field_simp
      have hη : ε * L * η / (ε * L) = η := by field_simp
      have h1 := hm1 (L / c₀ * τ) (L * ξ) (ε * L * η)
      rw [hpoint.1, hτ, hξ, hη] at h1
      have hfac : H * c₀ * L⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hH_ne hc₀_ne) (inv_ne_zero hL_ne)
      exact (mul_eq_zero.mp h1).resolve_left hfac
    · specialize hpoint (L / c₀ * τ) (L * ξ) (ε * L * η)
      have hτ : c₀ / L * (L / c₀ * τ) = τ := by field_simp
      have hξ : L * ξ / L = ξ := by field_simp
      have hη : ε * L * η / (ε * L) = η := by field_simp
      have h2 : deriv (fun s ↦ hDim s (L * ξ) (ε * L * η) * uDim s (L * ξ) (ε * L * η))
          (L / c₀ * τ) +
          deriv (fun q ↦ hDim (L / c₀ * τ) q (ε * L * η) *
            (uDim (L / c₀ * τ) q (ε * L * η)) ^ 2 +
            g * (hDim (L / c₀ * τ) q (ε * L * η)) ^ 2 / 2) (L * ξ) +
          deriv (fun r ↦ hDim (L / c₀ * τ) (L * ξ) r * uDim (L / c₀ * τ) (L * ξ) r *
            vDim (L / c₀ * τ) (L * ξ) r) (ε * L * η) +
          g * hDim (L / c₀ * τ) (L * ξ) (ε * L * η) *
            deriv (fun q ↦ bDim q (ε * L * η)) (L * ξ) = 0 := by
        linarith [hm2 (L / c₀ * τ) (L * ξ) (ε * L * η)]
      rw [hpoint.2.1, hτ, hξ, hη] at h2
      have hfac : H * c₀ ^ 2 * L⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hH_ne (pow_ne_zero 2 hc₀_ne)) (inv_ne_zero hL_ne)
      exact (mul_eq_zero.mp h2).resolve_left hfac
    · specialize hpoint (L / c₀ * τ) (L * ξ) (ε * L * η)
      have hτ : c₀ / L * (L / c₀ * τ) = τ := by field_simp
      have hξ : L * ξ / L = ξ := by field_simp
      have hη : ε * L * η / (ε * L) = η := by field_simp
      have h1 := hm1 (L / c₀ * τ) (L * ξ) (ε * L * η)
      have h3 : deriv (fun s ↦ hDim s (L * ξ) (ε * L * η) * vDim s (L * ξ) (ε * L * η))
          (L / c₀ * τ) +
          deriv (fun q ↦ hDim (L / c₀ * τ) q (ε * L * η) * uDim (L / c₀ * τ) q (ε * L * η) *
            vDim (L / c₀ * τ) q (ε * L * η)) (L * ξ) +
          deriv (fun r ↦ hDim (L / c₀ * τ) (L * ξ) r * (vDim (L / c₀ * τ) (L * ξ) r) ^ 2 +
            g * (hDim (L / c₀ * τ) (L * ξ) r) ^ 2 / 2) (ε * L * η) +
          g * hDim (L / c₀ * τ) (L * ξ) (ε * L * η) *
            deriv (fun r ↦ bDim (L * ξ) r) (ε * L * η) = 0 := by
        linarith [hm3 (L / c₀ * τ) (L * ξ) (ε * L * η)]
      rw [hpoint.1] at h1
      rw [hpoint.2.2, h1, mul_zero, zero_add, hτ, hξ, hη] at h3
      have hfac : H * c₀ ^ 2 * ε⁻¹ * L⁻¹ * h τ ξ η ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hH_ne (pow_ne_zero 2 hc₀_ne))
          (inv_ne_zero hε_ne)) (inv_ne_zero hL_ne)) (hh_pos τ ξ η).ne'
      exact (mul_eq_zero.mp h3).resolve_left hfac
  · rintro ⟨hd1, hd2, hd3⟩
    refine ⟨fun t x y ↦ ?_, fun t x y ↦ ?_, fun t x y ↦ ?_⟩
    · rw [(hpoint t x y).1, hd1, mul_zero]
    · have h2 := (hpoint t x y).2.1
      rw [hd2, mul_zero] at h2
      linarith
    · have h3 := (hpoint t x y).2.2
      rw [hd1, hd3, mul_zero, mul_zero, mul_zero, add_zero] at h3
      linarith

/-- Counterexample for the printed dimensional equation `(hv)_t + (huv)_x + (hu^2 + gh^2/2)_y =
-gh b_y`: a smooth positive-depth stationary shear flow $h = 1, u = y, v = 0, b = 0$ over $[0, l]$
($l > 0$) satisfies zero transverse discharge on both walls, `IsSaintVenant2DDimensional`, and
`IsSaintVenant2DDimensionless`, whereas $\partial_y (h u^2 + g h^2 / 2) = l \neq 0 = -g h b_y$
at the channel midpoint $y = l / 2$. -/
theorem printed_eq1c_counterexample {g ε l : ℝ} (hl : 0 < l) :
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let h : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ y ↦ y
    let v : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    (∀ t x y, 0 < h t x y) ∧
      (∀ t x, h t x 0 * v t x 0 = h t x l * v t x l) ∧
      (∀ t x, h t x 0 * v t x 0 * u t x 0 = h t x l * v t x l * u t x l) ∧
      IsSaintVenant2DDimensional g b h u v ∧
      IsSaintVenant2DDimensionless ε b h u v ∧
      deriv (fun s ↦ h s 0 (l / 2) * v s 0 (l / 2)) 0 +
          deriv (fun ξ ↦ h 0 ξ (l / 2) * u 0 ξ (l / 2) * v 0 ξ (l / 2)) 0 +
          deriv (fun η ↦ h 0 0 η * (u 0 0 η) ^ 2 + g * (h 0 0 η) ^ 2 / 2) (l / 2) ≠
        -g * h 0 0 (l / 2) * deriv (fun η ↦ b 0 η) (l / 2) := by
  refine ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ by simp, fun _ _ ↦ by simp, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  · refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  · have hd : deriv (fun η : ℝ ↦ 1 * η ^ 2 + g * 1 ^ 2 / 2) (l / 2) = l := by
      have hhas : HasDerivAt (fun η : ℝ ↦ 1 * η ^ 2 + g * 1 ^ 2 / 2)
          (1 * (2 * (l / 2) ^ (2 - 1)) + 0) (l / 2) :=
        ((hasDerivAt_pow 2 (l / 2)).const_mul 1).add (hasDerivAt_const (l / 2) (g * 1 ^ 2 / 2))
      rw [hhas.deriv]
      ring
    simp only [mul_zero, deriv_const, zero_add]
    rw [hd]
    linarith

/-! ### 2. Boundary Conditions, Transverse Averaging, and Potential Vorticity -/

/-- Dry-bank boundary conditions $h(t, x, 0) = h(t, x, l) = 0$ imply matching wall fluxes
$(h v)|_{y=0} = (h v)|_{y=l}$ and $(h u v)|_{y=0} = (h u v)|_{y=l}$. -/
theorem wall_flux_match_of_dry_banks {h u v : ℝ → ℝ → ℝ → ℝ} {t x l : ℝ}
    (h0 : h t x 0 = 0) (hl : h t x l = 0) :
    h t x 0 * v t x 0 = h t x l * v t x l ∧
      h t x 0 * u t x 0 * v t x 0 = h t x l * u t x l * v t x l := by
  simp [h0, hl]

/-- Reflective straight-wall boundary conditions $v(t, x, 0) = v(t, x, l) = 0$ imply matching
wall fluxes $(h v)|_{y=0} = (h v)|_{y=l}$ and $(h u v)|_{y=0} = (h u v)|_{y=l}$. -/
theorem wall_flux_match_of_reflective_walls {h u v : ℝ → ℝ → ℝ → ℝ} {t x l : ℝ}
    (hv0 : v t x 0 = 0) (hvl : v t x l = 0) :
    h t x 0 * v t x 0 = h t x l * v t x l ∧
      h t x 0 * u t x 0 * v t x 0 = h t x l * u t x l * v t x l := by
  simp [hv0, hvl]

/-- Periodic transverse boundary conditions $h(t, x, 0) = h(t, x, l)$, $u(t, x, 0) = u(t, x, l)$,
and $v(t, x, 0) = v(t, x, l)$ imply matching wall fluxes $(h v)|_{y=0} = (h v)|_{y=l}$ and
$(h u v)|_{y=0} = (h u v)|_{y=l}$. -/
theorem wall_flux_match_of_periodic {h u v : ℝ → ℝ → ℝ → ℝ} {t x l : ℝ}
    (hh : h t x 0 = h t x l) (hu : u t x 0 = u t x l) (hv : v t x 0 = v t x l) :
    h t x 0 * v t x 0 = h t x l * v t x l ∧
      h t x 0 * u t x 0 * v t x 0 = h t x l * u t x l * v t x l := by
  simp [hh, hu, hv]

/-! ### Internal 2D and 3D Smoothness, Leibniz Differentiation, and Schwarz Symmetry Helpers -/

private lemma diffAt_t3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (s, x, y)) t :=
  ((hF.differentiable (by norm_num)).comp
    (differentiable_id.prodMk ((differentiable_const x).prodMk (differentiable_const y)))) t

private lemma diffAt_x3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t x y : ℝ) :
    DifferentiableAt ℝ (fun ξ ↦ F (t, ξ, y)) x :=
  ((hF.differentiable (by norm_num)).comp
    ((differentiable_const t).prodMk (differentiable_id.prodMk (differentiable_const y)))) x

private lemma diffAt_y3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t x y : ℝ) :
    DifferentiableAt ℝ (fun η ↦ F (t, x, η)) y :=
  ((hF.differentiable (by norm_num)).comp
    ((differentiable_const t).prodMk ((differentiable_const x).prodMk differentiable_id))) y

private lemma diffAt_x2 {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ 1 B) (x y : ℝ) :
    DifferentiableAt ℝ (fun ξ ↦ B (ξ, y)) x :=
  ((hB.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const y))) x

private lemma diffAt_y2 {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ 1 B) (x y : ℝ) :
    DifferentiableAt ℝ (fun η ↦ B (x, η)) y :=
  ((hB.differentiable (by norm_num)).comp ((differentiable_const x).prodMk differentiable_id)) y

private lemma deriv_t_eq_fderiv3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t x y : ℝ) :
    deriv (fun s ↦ F (s, x, y)) t = fderiv ℝ F (t, x, y) (1, 0, 0) :=
  (((hF.differentiable (by norm_num) (t, x, y)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t y)))).deriv

private lemma deriv_x_eq_fderiv3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t x y : ℝ) :
    deriv (fun ξ ↦ F (t, ξ, y)) x = fderiv ℝ F (t, x, y) (0, 1, 0) :=
  (((hF.differentiable (by norm_num) (t, x, y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))).deriv

private lemma deriv_y_eq_fderiv3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t x y : ℝ) :
    deriv (fun η ↦ F (t, x, η)) y = fderiv ℝ F (t, x, y) (0, 0, 1) :=
  (((hF.differentiable (by norm_num) (t, x, y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))).deriv

private lemma deriv_x_eq_fderiv2 {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ 1 B) (x y : ℝ) :
    deriv (fun ξ ↦ B (ξ, y)) x = fderiv ℝ B (x, y) (1, 0) :=
  (((hB.differentiable (by norm_num) (x, y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv

private lemma deriv_y_eq_fderiv2 {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ 1 B) (x y : ℝ) :
    deriv (fun η ↦ B (x, η)) y = fderiv ℝ B (x, y) (0, 1) :=
  (((hB.differentiable (by norm_num) (x, y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv

private lemma contDiff_fderiv_apply3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (v : ℝ × ℝ × ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ F p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hF.fderiv_right (m := (1 : ℕ)) (by norm_num))

private lemma contDiff_fderiv_apply2 {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ 2 B) (v : ℝ × ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ B p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hB.fderiv_right (m := (1 : ℕ)) (by norm_num))

private lemma deriv_y_deriv_t_comm {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (t x y : ℝ) :
    deriv (fun η ↦ deriv (fun s ↦ f s x η) t) y =
      deriv (fun s ↦ deriv (fun η ↦ f s x η) y) t := by
  rw [show (fun η ↦ deriv (fun s ↦ f s x η) t) =
        fun η ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (t, x, η) (1, 0, 0) from
      funext fun η ↦ deriv_t_eq_fderiv3 (hf.of_le (by norm_num)) t x η,
    show (fun s ↦ deriv (fun η ↦ f s x η) y) =
        fun s ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (s, x, y) (0, 0, 1) from
      funext fun s ↦ deriv_y_eq_fderiv3 (hf.of_le (by norm_num)) s x y,
    deriv_y_eq_fderiv3 (contDiff_fderiv_apply3 hf (1, 0, 0)) t x y,
    deriv_t_eq_fderiv3 (contDiff_fderiv_apply3 hf (0, 0, 1)) t x y]
  exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt (by norm_num) (1, 0, 0) (0, 0, 1)

private lemma deriv_x_deriv_t_comm {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (t x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun s ↦ f s ξ y) t) x =
      deriv (fun s ↦ deriv (fun ξ ↦ f s ξ y) x) t := by
  rw [show (fun ξ ↦ deriv (fun s ↦ f s ξ y) t) =
        fun ξ ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (t, ξ, y) (1, 0, 0) from
      funext fun ξ ↦ deriv_t_eq_fderiv3 (hf.of_le (by norm_num)) t ξ y,
    show (fun s ↦ deriv (fun ξ ↦ f s ξ y) x) =
        fun s ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (s, x, y) (0, 1, 0) from
      funext fun s ↦ deriv_x_eq_fderiv3 (hf.of_le (by norm_num)) s x y,
    deriv_x_eq_fderiv3 (contDiff_fderiv_apply3 hf (1, 0, 0)) t x y,
    deriv_t_eq_fderiv3 (contDiff_fderiv_apply3 hf (0, 1, 0)) t x y]
  exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt (by norm_num) (1, 0, 0) (0, 1, 0)

private lemma deriv_y_deriv_x_comm {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (t x y : ℝ) :
    deriv (fun η ↦ deriv (fun ξ ↦ f t ξ η) x) y =
      deriv (fun ξ ↦ deriv (fun η ↦ f t ξ η) y) x := by
  rw [show (fun η ↦ deriv (fun ξ ↦ f t ξ η) x) =
        fun η ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (t, x, η) (0, 1, 0) from
      funext fun η ↦ deriv_x_eq_fderiv3 (hf.of_le (by norm_num)) t x η,
    show (fun ξ ↦ deriv (fun η ↦ f t ξ η) y) =
        fun ξ ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (t, ξ, y) (0, 0, 1) from
      funext fun ξ ↦ deriv_y_eq_fderiv3 (hf.of_le (by norm_num)) t ξ y,
    deriv_y_eq_fderiv3 (contDiff_fderiv_apply3 hf (0, 1, 0)) t x y,
    deriv_x_eq_fderiv3 (contDiff_fderiv_apply3 hf (0, 0, 1)) t x y]
  exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt (by norm_num) (0, 1, 0) (0, 0, 1)

private lemma deriv_y_deriv_x_comm2 {b : ℝ → ℝ → ℝ}
    (hb : ContDiff ℝ 2 (Function.uncurry b)) (x y : ℝ) :
    deriv (fun η ↦ deriv (fun ξ ↦ b ξ η) x) y =
      deriv (fun ξ ↦ deriv (fun η ↦ b ξ η) y) x := by
  rw [show (fun η ↦ deriv (fun ξ ↦ b ξ η) x) =
        fun η ↦ fderiv ℝ (Function.uncurry b) (x, η) (1, 0) from
      funext fun η ↦ deriv_x_eq_fderiv2 (hb.of_le (by norm_num)) x η,
    show (fun ξ ↦ deriv (fun η ↦ b ξ η) y) =
        fun ξ ↦ fderiv ℝ (Function.uncurry b) (ξ, y) (0, 1) from
      funext fun ξ ↦ deriv_y_eq_fderiv2 (hb.of_le (by norm_num)) ξ y,
    deriv_y_eq_fderiv2 (contDiff_fderiv_apply2 hb (1, 0)) x y,
    deriv_x_eq_fderiv2 (contDiff_fderiv_apply2 hb (0, 1)) x y]
  exact TauCeti.fderiv_fderiv_apply_comm hb.contDiffAt (by norm_num) (1, 0) (0, 1)

private lemma leibniz_transverseAvg {l : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x₀ : ℝ) :
    IntervalIntegrable (fun y ↦ deriv (fun x ↦ F (x, y)) x₀) volume 0 l ∧
      Continuous (fun x ↦ transverseAvg l fun y ↦ F (x, y)) ∧
      deriv (fun x ↦ transverseAvg l fun y ↦ F (x, y)) x₀ =
        transverseAvg l (fun y ↦ deriv (fun x ↦ F (x, y)) x₀) := by
  let D : ℝ → ℝ → ℝ := fun x y ↦ deriv (fun z ↦ F (z, y)) x
  have hD_eq : ∀ x y, D x y = fderiv ℝ F (x, y) (1, 0) := fun x y ↦ deriv_x_eq_fderiv2 hF x y
  have hD_cont : Continuous (Function.uncurry D) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
      (hF.continuous_fderiv (by norm_num))).congr fun p ↦ (hD_eq p.1 p.2).symm
  have hleibniz : ∀ z₀ : ℝ, IntervalIntegrable (D z₀) volume 0 l ∧
      HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..l, F (x, y)) (∫ y in (0 : ℝ)..l, D z₀ y) z₀ := by
    intro z₀
    let K : Set (ℝ × ℝ) := Icc (z₀ - 1) (z₀ + 1) ×ˢ uIcc 0 l
    have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn
      ⟨(z₀, 0), ⟨⟨by linarith, by linarith⟩, left_mem_uIcc⟩⟩ hD_cont.abs.continuousOn
    have hU : Icc (z₀ - 1) (z₀ + 1) ∈ nhds z₀ := Icc_mem_nhds (by linarith) (by linarith)
    have h_bound : ∀ᵐ y ∂volume, y ∈ uIoc 0 l → ∀ x ∈ Icc (z₀ - 1) (z₀ + 1),
        ‖D x y‖ ≤ |D p₀.1 p₀.2| :=
      Filter.Eventually.of_forall fun y hy x hx ↦ by
        rw [Real.norm_eq_abs]; exact hp₀ (show (x, y) ∈ K from ⟨hx, uIoc_subset_uIcc hy⟩)
    refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
      (Filter.Eventually.of_forall fun x ↦
        (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 l)
      (hD_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      h_bound intervalIntegrable_const
      (Filter.Eventually.of_forall fun y _ x _ ↦ by
        rw [hD_eq x y]
        exact ((hF.differentiable (by norm_num) (x, y)).hasFDerivAt).comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))
  exact ⟨(hleibniz x₀).1, continuous_iff_continuousAt.mpr fun x ↦ by
      simpa only [transverseAvg_def] using ((hleibniz x).2.const_mul l⁻¹).continuousAt,
    by simpa only [transverseAvg_def] using ((hleibniz x₀).2.const_mul l⁻¹).deriv⟩

/-! ### 2. Transverse-Averaged Conservation and Potential Vorticity -/

private lemma intervalIntegrable_deriv_1d {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    IntervalIntegrable (deriv f) volume a b :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
    (hf.continuous_fderiv (by norm_num))).congr (fun y ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
        fderiv_eq_smul_deriv, one_smul]) |>.intervalIntegrable a b

/-- Transverse-averaged mass and longitudinal momentum conservation equations
$\overline{h}_t + (\overline{h}\langle u\rangle)_x = 0$ and
$(\overline{h}\langle u\rangle)_t + (\overline{h u^2} + \overline{h^2} / 2)_x = 0$, derived
from the 2D conservation laws on $[0, l]$ ($l > 0$) under $C^1$ regularity, nonzero averaged
depth, and matching transverse wall fluxes $(h v)|_0 = (h v)|_l$ and $(h u v)|_0 = (h u v)|_l$,
with Leibniz integral differentiation derived from $C^1$ regularity. -/
theorem transverseAvg_mass_momentum_conservation {l : ℝ} (hl : 0 < l)
    {h u v : ℝ → ℝ → ℝ → ℝ} (t x : ℝ)
    (hh_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ h p.1 p.2.1 p.2.2))
    (hu_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2))
    (hv_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ v p.1 p.2.1 p.2.2))
    (havg_ne : transverseAvg l (h t x) ≠ 0)
    (hmass : ∀ y ∈ Icc (0 : ℝ) l,
      deriv (fun s ↦ h s x y) t + deriv (fun ξ ↦ h t ξ y * u t ξ y) x +
        deriv (fun η ↦ h t x η * v t x η) y = 0)
    (hmom : ∀ y ∈ Icc (0 : ℝ) l,
      deriv (fun s ↦ h s x y * u s x y) t +
        deriv (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + (h t ξ y) ^ 2 / 2) x +
        deriv (fun η ↦ h t x η * u t x η * v t x η) y = 0)
    (hbc_hv : h t x 0 * v t x 0 = h t x l * v t x l)
    (hbc_huv : h t x 0 * u t x 0 * v t x 0 = h t x l * u t x l * v t x l) :
    (partialT (fun s ξ ↦ transverseAvg l (h s ξ)) t x +
        partialX (fun s ξ ↦ transverseAvg l (h s ξ) * favreAvg l (h s ξ) (u s ξ)) t x = 0) ∧
      (partialT (fun s ξ ↦ transverseAvg l (h s ξ) * favreAvg l (h s ξ) (u s ξ)) t x +
        partialX (fun s ξ ↦
          transverseAvg l (fun y ↦ h s ξ y * (u s ξ y) ^ 2 + (h s ξ y) ^ 2 / 2)) t x = 0) := by
  have hh_tx : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ h q.1 x q.2) :=
    hh_cd.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hh_xy : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ h t q.1 q.2) :=
    hh_cd.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hu_tx : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 x q.2) :=
    hu_cd.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hu_xy : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u t q.1 q.2) :=
    hu_cd.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  obtain ⟨hint_ht, hcont_ht, hcomm_ht⟩ := leibniz_transverseAvg (l := l) hh_tx t
  obtain ⟨hint_hux, _, hcomm_hux⟩ := leibniz_transverseAvg (l := l) (hh_xy.mul hu_xy) x
  obtain ⟨hint_hut, _, hcomm_hut⟩ := leibniz_transverseAvg (l := l) (hh_tx.mul hu_tx) t
  obtain ⟨hint_fluxx, _, hcomm_fluxx⟩ := leibniz_transverseAvg (l := l)
    ((hh_xy.mul (hu_xy.pow 2)).add ((hh_xy.pow 2).div_const 2)) x
  have hh_y : ContDiff ℝ 1 (fun η ↦ h t x η) :=
    hh_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hu_y : ContDiff ℝ 1 (fun η ↦ u t x η) :=
    hu_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hv_y : ContDiff ℝ 1 (fun η ↦ v t x η) :=
    hv_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hint_hvy := intervalIntegrable_deriv_1d (hh_y.mul hv_y) 0 l
  have hint_huvy := intervalIntegrable_deriv_1d ((hh_y.mul hu_y).mul hv_y) 0 l
  have h_hv_int : ∫ y in (0 : ℝ)..l, deriv (fun η ↦ h t x η * v t x η) y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (((hh_y.mul hv_y).differentiable (by norm_num)) y).hasDerivAt) hint_hvy,
      hbc_hv, sub_self]
  have h_huv_int : ∫ y in (0 : ℝ)..l, deriv (fun η ↦ h t x η * u t x η * v t x η) y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ ((((hh_y.mul hu_y).mul hv_y).differentiable (by norm_num)) y).hasDerivAt)
      hint_huvy, hbc_huv, sub_self]
  have hfavre_eq_x :
      deriv (fun ξ ↦ transverseAvg l (h t ξ) * favreAvg l (h t ξ) (u t ξ)) x =
        deriv (fun ξ ↦ transverseAvg l (fun y ↦ h t ξ y * u t ξ y)) x :=
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [(leibniz_transverseAvg (l := l) hh_xy 0).2.1.continuousAt.eventually_ne
        havg_ne] with ξ hξ
      exact mul_favreAvg_eq_transverseAvg l hξ (u t ξ))
  have hfavre_eq_t :
      deriv (fun s ↦ transverseAvg l (h s x) * favreAvg l (h s x) (u s x)) t =
        deriv (fun s ↦ transverseAvg l (fun y ↦ h s x y * u s x y)) t :=
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [hcont_ht.continuousAt.eventually_ne havg_ne] with s hs
      exact mul_favreAvg_eq_transverseAvg l hs (u s x))
  constructor
  · simp only [partialT_apply, partialX_apply]
    rw [hfavre_eq_x, hcomm_ht, hcomm_hux, ← transverseAvg_add hint_ht hint_hux, transverseAvg_def]
    have hsum : ∫ y in (0 : ℝ)..l,
        deriv (fun s ↦ h s x y) t + deriv (fun ξ ↦ h t ξ y * u t ξ y) x = 0 := by
      linarith [intervalIntegral.integral_add (hint_ht.add hint_hux) hint_hvy, h_hv_int,
        (intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ))
          (uIcc_of_le hl.le ▸ hmass)).trans intervalIntegral.integral_zero]
    rw [hsum, mul_zero]
  · simp only [partialT_apply, partialX_apply]
    rw [hfavre_eq_t, hcomm_hut, hcomm_fluxx, ← transverseAvg_add hint_hut hint_fluxx,
      transverseAvg_def]
    have hsum : ∫ y in (0 : ℝ)..l, deriv (fun s ↦ h s x y * u s x y) t +
        deriv (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + (h t ξ y) ^ 2 / 2) x = 0 := by
      linarith [intervalIntegral.integral_add (hint_hut.add hint_fluxx) hint_huvy, h_huv_int,
        (intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ))
          (uIcc_of_le hl.le ▸ hmom)).trans intervalIntegral.integral_zero]
    rw [hsum, mul_zero]

/-- Prismatic-channel transverse-averaged conservation corollary: any $C^1$ solution of
`IsSaintVenant2DDimensionless` over a longitudinal-independent bathymetry $b = b_0(y)$ with
nonzero section-averaged depth and matching wall fluxes satisfies the exact averaged mass and
longitudinal momentum equations. -/
theorem transverseAvg_mass_momentum_conservation_of_prismatic {ε l : ℝ} (hl : 0 < l)
    {b₀ : ℝ → ℝ} {h u v : ℝ → ℝ → ℝ → ℝ} (t x : ℝ)
    (hsv : IsSaintVenant2DDimensionless ε (fun _ y ↦ b₀ y) h u v)
    (hh_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ h p.1 p.2.1 p.2.2))
    (hu_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2))
    (hv_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ v p.1 p.2.1 p.2.2))
    (havg_ne : transverseAvg l (h t x) ≠ 0)
    (hbc_hv : h t x 0 * v t x 0 = h t x l * v t x l)
    (hbc_huv : h t x 0 * u t x 0 * v t x 0 = h t x l * u t x l * v t x l) :
    (partialT (fun s ξ ↦ transverseAvg l (h s ξ)) t x +
        partialX (fun s ξ ↦ transverseAvg l (h s ξ) * favreAvg l (h s ξ) (u s ξ)) t x = 0) ∧
      (partialT (fun s ξ ↦ transverseAvg l (h s ξ) * favreAvg l (h s ξ) (u s ξ)) t x +
        partialX (fun s ξ ↦
          transverseAvg l (fun y ↦ h s ξ y * (u s ξ y) ^ 2 + (h s ξ y) ^ 2 / 2)) t x = 0) :=
  transverseAvg_mass_momentum_conservation hl t x hh_cd hu_cd hv_cd havg_ne
    (fun y _ ↦ hsv.1 t x y)
    (fun y _ ↦ by simpa [deriv_const, mul_zero, add_zero] using hsv.2.1 t x y)
    hbc_hv hbc_huv

/-- Non-conservative longitudinal momentum equation
$u_t + u u_x + v u_y + (h + b)_x = 0$ derived from `IsSaintVenant2DDimensionless` at any
nonzero-depth point. -/
theorem material_u_of_isSaintVenant2DDimensionless {ε : ℝ}
    {b : ℝ → ℝ → ℝ} {h u v : ℝ → ℝ → ℝ → ℝ}
    (hsv : IsSaintVenant2DDimensionless ε b h u v)
    (t x y : ℝ) (hh : h t x y ≠ 0)
    (hh_diff : DifferentiableAt ℝ (fun s ↦ h s x y) t ∧
      DifferentiableAt ℝ (fun ξ ↦ h t ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ h t x η) y)
    (hu_diff : DifferentiableAt ℝ (fun s ↦ u s x y) t ∧
      DifferentiableAt ℝ (fun ξ ↦ u t ξ y) x ∧ DifferentiableAt ℝ (fun η ↦ u t x η) y)
    (hv_diff : DifferentiableAt ℝ (fun η ↦ v t x η) y)
    (hb_diff : DifferentiableAt ℝ (fun ξ ↦ b ξ y) x) :
    deriv (fun s ↦ u s x y) t + u t x y * deriv (fun ξ ↦ u t ξ y) x +
      v t x y * deriv (fun η ↦ u t x η) y + deriv (fun ξ ↦ h t ξ y + b ξ y) x = 0 := by
  have h1 := hsv.1 t x y
  have h2 := hsv.2.1 t x y
  have hdx_hux : deriv (fun ξ ↦ h t ξ y * u t ξ y) x =
      deriv (fun ξ ↦ h t ξ y) x * u t x y + h t x y * deriv (fun ξ ↦ u t ξ y) x :=
    deriv_fn_mul hh_diff.2.1 hu_diff.2.1
  have hdy_hvy : deriv (fun η ↦ h t x η * v t x η) y =
      deriv (fun η ↦ h t x η) y * v t x y + h t x y * deriv (fun η ↦ v t x η) y :=
    deriv_fn_mul hh_diff.2.2 hv_diff
  have hdt_hu : deriv (fun s ↦ h s x y * u s x y) t =
      deriv (fun s ↦ h s x y) t * u t x y + h t x y * deriv (fun s ↦ u s x y) t :=
    deriv_fn_mul hh_diff.1 hu_diff.1
  have hdx_flux : deriv (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + (h t ξ y) ^ 2 / 2) x =
      deriv (fun ξ ↦ h t ξ y) x * (u t x y) ^ 2 +
        h t x y * (2 * u t x y * deriv (fun ξ ↦ u t ξ y) x) +
        h t x y * deriv (fun ξ ↦ h t ξ y) x := by
    have hhd : HasDerivAt (fun ξ ↦ h t ξ y * (u t ξ y) ^ 2 + (h t ξ y) ^ 2 / 2)
        (deriv (fun ξ ↦ h t ξ y) x * (u t x y) ^ 2 +
          h t x y * (2 * u t x y ^ (2 - 1) * deriv (fun ξ ↦ u t ξ y) x) +
          2 * h t x y ^ (2 - 1) * deriv (fun ξ ↦ h t ξ y) x / 2) x :=
      ((hh_diff.2.1.hasDerivAt.mul (hu_diff.2.1.hasDerivAt.pow 2)).add
        ((hh_diff.2.1.hasDerivAt.pow 2).div_const 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hhd.deriv]; ring
  have hdy_huv : deriv (fun η ↦ h t x η * u t x η * v t x η) y =
      (deriv (fun η ↦ h t x η) y * u t x y + h t x y * deriv (fun η ↦ u t x η) y) * v t x y +
        h t x y * u t x y * deriv (fun η ↦ v t x η) y := by
    have hhd : HasDerivAt (fun η ↦ h t x η * u t x η * v t x η)
        ((deriv (fun η ↦ h t x η) y * u t x y + h t x y * deriv (fun η ↦ u t x η) y) * v t x y +
          h t x y * u t x y * deriv (fun η ↦ v t x η) y) y :=
      ((hh_diff.2.2.hasDerivAt.mul hu_diff.2.2.hasDerivAt).mul
        hv_diff.hasDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hhd.deriv]
  have hdx_hb : deriv (fun ξ ↦ h t ξ y + b ξ y) x =
      deriv (fun ξ ↦ h t ξ y) x + deriv (fun ξ ↦ b ξ y) x :=
    ((hh_diff.2.1.hasDerivAt.add hb_diff.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
  rw [hdx_hux, hdy_hvy] at h1
  rw [hdt_hu, hdx_flux, hdy_huv] at h2
  have hprod : h t x y * (deriv (fun s ↦ u s x y) t + u t x y * deriv (fun ξ ↦ u t ξ y) x +
      v t x y * deriv (fun η ↦ u t x η) y + deriv (fun ξ ↦ h t ξ y + b ξ y) x) = 0 := by
    rw [hdx_hb]
    linear_combination h2 - u t x y * h1
  exact (mul_eq_zero.mp hprod).resolve_left hh

/-- Dimensionless 2D vorticity transport equation
$\omega_t + u \omega_x + v \omega_y + \omega (u_x + v_y) = 0$ for
$\omega = \varepsilon^2 v_x - u_y$, derived from `IsSaintVenant2DDimensionless` and $C^2$
regularity via mixed-partial symmetry. -/
theorem vorticity_transport_of_isSaintVenant2DDimensionless {ε : ℝ}
    {b : ℝ → ℝ → ℝ} {h u v : ℝ → ℝ → ℝ → ℝ}
    (hsv : IsSaintVenant2DDimensionless ε b h u v)
    (t x y : ℝ) (hh : h t x y ≠ 0)
    (hh_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ h p.1 p.2.1 p.2.2))
    (hu_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2))
    (hv_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ v p.1 p.2.1 p.2.2))
    (hb_cd : ContDiff ℝ 2 (Function.uncurry b)) :
    let ω := fun s ξ η ↦ ε ^ 2 * deriv (fun q ↦ v s q η) ξ - deriv (fun r ↦ u s ξ r) η
    deriv (fun s ↦ ω s x y) t + u t x y * deriv (fun ξ ↦ ω t ξ y) x +
      v t x y * deriv (fun η ↦ ω t x η) y +
      ω t x y * (deriv (fun ξ ↦ u t ξ y) x + deriv (fun η ↦ v t x η) y) = 0 := by
  intro ω
  let H : ℝ × ℝ × ℝ → ℝ := fun p ↦ h p.1 p.2.1 p.2.2
  let U : ℝ × ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2.1 p.2.2
  let V : ℝ × ℝ × ℝ → ℝ := fun p ↦ v p.1 p.2.1 p.2.2
  let B : ℝ × ℝ → ℝ := Function.uncurry b
  have hh1 : ContDiff ℝ 1 H := hh_cd.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 U := hu_cd.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 V := hv_cd.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 B := hb_cd.of_le (by norm_num)
  have hvx_cd := contDiff_fderiv_apply3 hv_cd (0, 1, 0)
  have huy_cd := contDiff_fderiv_apply3 hu_cd (0, 0, 1)
  have e_ut (s ξ η) := deriv_t_eq_fderiv3 hu1 s ξ η
  have e_ux (s ξ η) := deriv_x_eq_fderiv3 hu1 s ξ η
  have e_uy (s ξ η) := deriv_y_eq_fderiv3 hu1 s ξ η
  have e_vt (s ξ η) := deriv_t_eq_fderiv3 hv1 s ξ η
  have e_vx (s ξ η) := deriv_x_eq_fderiv3 hv1 s ξ η
  have e_vy (s ξ η) := deriv_y_eq_fderiv3 hv1 s ξ η
  have e_hx (s ξ η) := deriv_x_eq_fderiv3 hh1 s ξ η
  have e_hy (s ξ η) := deriv_y_eq_fderiv3 hh1 s ξ η
  have e_bx (ξ η) := deriv_x_eq_fderiv2 hb1 ξ η
  have e_by (ξ η) := deriv_y_eq_fderiv2 hb1 ξ η
  dsimp only [U, V, H, B, Function.uncurry] at e_ut e_ux e_uy e_vt e_vx e_vy e_hx e_hy e_bx e_by
  let M₁ : ℝ → ℝ := fun η ↦ fderiv ℝ U (t, x, η) (1, 0, 0) +
    U (t, x, η) * fderiv ℝ U (t, x, η) (0, 1, 0) +
    V (t, x, η) * fderiv ℝ U (t, x, η) (0, 0, 1) +
    fderiv ℝ H (t, x, η) (0, 1, 0) + fderiv ℝ B (x, η) (1, 0)
  let M₂ : ℝ → ℝ := fun ξ ↦ ε ^ 2 * (fderiv ℝ V (t, ξ, y) (1, 0, 0) +
    U (t, ξ, y) * fderiv ℝ V (t, ξ, y) (0, 1, 0) +
    V (t, ξ, y) * fderiv ℝ V (t, ξ, y) (0, 0, 1)) +
    fderiv ℝ H (t, ξ, y) (0, 0, 1) + fderiv ℝ B (ξ, y) (0, 1)
  have hM₁_ev : ∀ᶠ η in nhds y, M₁ η = 0 := by
    have hcont_hy : Continuous (fun η ↦ h t x η) :=
      hh1.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    filter_upwards [hcont_hy.continuousAt.eventually_ne hh] with η hη
    have hmat := material_u_of_isSaintVenant2DDimensionless hsv t x η hη
      ⟨diffAt_t3 hh1 t x η, diffAt_x3 hh1 t x η, diffAt_y3 hh1 t x η⟩
      ⟨diffAt_t3 hu1 t x η, diffAt_x3 hu1 t x η, diffAt_y3 hu1 t x η⟩
      (diffAt_y3 hv1 t x η) (diffAt_x2 hb1 x η)
    have hdx_hb : deriv (fun ξ ↦ h t ξ η + b ξ η) x =
        deriv (fun ξ ↦ h t ξ η) x + deriv (fun ξ ↦ b ξ η) x :=
      (((diffAt_x3 hh1 t x η).hasDerivAt.add (diffAt_x2 hb1 x η).hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
    dsimp [M₁, U, V, H, B]
    rw [← e_ut t x η, ← e_ux t x η, ← e_uy t x η, ← e_hx t x η, ← e_bx x η]
    linarith [hmat, hdx_hb]
  have hM₂_all : ∀ ξ, M₂ ξ = 0 := fun ξ ↦ by
    have hdy_hb : deriv (fun η ↦ h t ξ η + b ξ η) y =
        deriv (fun η ↦ h t ξ η) y + deriv (fun η ↦ b ξ η) y :=
      (((diffAt_y3 hh1 t ξ y).hasDerivAt.add (diffAt_y2 hb1 ξ y).hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
    dsimp [M₂, U, V, H, B]
    rw [← e_vt t ξ y, ← e_vx t ξ y, ← e_vy t ξ y, ← e_hy t ξ y, ← e_by ξ y]
    linarith [hsv.2.2 t ξ y, hdy_hb]
  have hM₁_deriv : deriv M₁ y = 0 := by simpa using Filter.EventuallyEq.deriv_eq hM₁_ev
  have hM₂_deriv : deriv M₂ x = 0 := by
    rw [show M₂ = fun _ ↦ (0 : ℝ) from funext hM₂_all, deriv_const]
  have hM₁_calc : deriv M₁ y =
      deriv (fun η ↦ deriv (fun s ↦ u s x η) t) y +
        (deriv (fun η ↦ u t x η) y * deriv (fun ξ ↦ u t ξ y) x +
          u t x y * deriv (fun η ↦ deriv (fun ξ ↦ u t ξ η) x) y) +
        (deriv (fun η ↦ v t x η) y * deriv (fun r ↦ u t x r) y +
          v t x y * deriv (fun η ↦ deriv (fun r ↦ u t x r) η) y) +
        deriv (fun η ↦ deriv (fun ξ ↦ h t ξ η) x) y +
        deriv (fun η ↦ deriv (fun ξ ↦ b ξ η) x) y := by
    have hhas : HasDerivAt M₁ _ y :=
      ((((((diffAt_y3 (contDiff_fderiv_apply3 hu_cd (1, 0, 0)) t x y).hasDerivAt.add
        ((diffAt_y3 hu1 t x y).hasDerivAt.mul
          (diffAt_y3 (contDiff_fderiv_apply3 hu_cd (0, 1, 0)) t x y).hasDerivAt)).add
        ((diffAt_y3 hv1 t x y).hasDerivAt.mul (diffAt_y3 huy_cd t x y).hasDerivAt)).add
        (diffAt_y3 (contDiff_fderiv_apply3 hh_cd (0, 1, 0)) t x y).hasDerivAt).add
        (diffAt_y2 (contDiff_fderiv_apply2 hb_cd (1, 0)) x y).hasDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hhas.deriv]; simp_rw [← e_ut, ← e_ux, ← e_uy, ← e_hx, ← e_bx]; rfl
  have hM₂_calc : deriv M₂ x =
      ε ^ 2 * (deriv (fun ξ ↦ deriv (fun s ↦ v s ξ y) t) x +
        (deriv (fun ξ ↦ u t ξ y) x * deriv (fun q ↦ v t q y) x +
          u t x y * deriv (fun ξ ↦ deriv (fun q ↦ v t q y) ξ) x) +
        (deriv (fun ξ ↦ v t ξ y) x * deriv (fun η ↦ v t x η) y +
          v t x y * deriv (fun ξ ↦ deriv (fun η ↦ v t ξ η) y) x)) +
        deriv (fun ξ ↦ deriv (fun η ↦ h t ξ η) y) x +
        deriv (fun ξ ↦ deriv (fun η ↦ b ξ η) y) x := by
    have hhas : HasDerivAt M₂ _ x :=
      (((((((diffAt_x3 (contDiff_fderiv_apply3 hv_cd (1, 0, 0)) t x y).hasDerivAt.add
        ((diffAt_x3 hu1 t x y).hasDerivAt.mul (diffAt_x3 hvx_cd t x y).hasDerivAt)).add
        ((diffAt_x3 hv1 t x y).hasDerivAt.mul
          (diffAt_x3 (contDiff_fderiv_apply3 hv_cd (0, 0, 1)) t x y).hasDerivAt)).const_mul
        (ε ^ 2)).add
        (diffAt_x3 (contDiff_fderiv_apply3 hh_cd (0, 0, 1)) t x y).hasDerivAt).add
        (diffAt_x2 (contDiff_fderiv_apply2 hb_cd (0, 1)) x y).hasDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hhas.deriv]; simp_rw [← e_vt, ← e_vx, ← e_vy, ← e_hy, ← e_by]; rfl
  have hω_t : deriv (fun s ↦ ω s x y) t =
      ε ^ 2 * deriv (fun s ↦ deriv (fun q ↦ v s q y) x) t -
        deriv (fun s ↦ deriv (fun r ↦ u s x r) y) t := by
    have hhas : HasDerivAt (fun s ↦ ω s x y) _ t :=
      (((diffAt_t3 hvx_cd t x y).hasDerivAt.const_mul (ε ^ 2)).sub
        (diffAt_t3 huy_cd t x y).hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp [ω]; rw [e_vx s x y, e_uy s x y])
    rw [hhas.deriv]; simp_rw [← e_vx, ← e_uy]
  have hω_x : deriv (fun ξ ↦ ω t ξ y) x =
      ε ^ 2 * deriv (fun ξ ↦ deriv (fun q ↦ v t q y) ξ) x -
        deriv (fun ξ ↦ deriv (fun r ↦ u t ξ r) y) x := by
    have hhas : HasDerivAt (fun ξ ↦ ω t ξ y) _ x :=
      (((diffAt_x3 hvx_cd t x y).hasDerivAt.const_mul (ε ^ 2)).sub
        (diffAt_x3 huy_cd t x y).hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ξ ↦ by dsimp [ω]; rw [e_vx t ξ y, e_uy t ξ y])
    rw [hhas.deriv]; simp_rw [← e_vx, ← e_uy]
  have hω_y : deriv (fun η ↦ ω t x η) y =
      ε ^ 2 * deriv (fun η ↦ deriv (fun q ↦ v t q η) x) y -
        deriv (fun η ↦ deriv (fun r ↦ u t x r) η) y := by
    have hhas : HasDerivAt (fun η ↦ ω t x η) _ y :=
      (((diffAt_y3 hvx_cd t x y).hasDerivAt.const_mul (ε ^ 2)).sub
        (diffAt_y3 huy_cd t x y).hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ by dsimp [ω]; rw [e_vx t x η, e_uy t x η])
    rw [hhas.deriv]; simp_rw [← e_vx, ← e_uy]
  rw [hω_t, hω_x, hω_y]
  rw [deriv_y_deriv_t_comm hu_cd t x y, deriv_y_deriv_x_comm hu_cd t x y,
    deriv_y_deriv_x_comm hh_cd t x y, deriv_y_deriv_x_comm2 hb_cd x y] at hM₁_calc
  rw [deriv_x_deriv_t_comm hv_cd t x y, (deriv_y_deriv_x_comm hv_cd t x y).symm] at hM₂_calc
  linear_combination (hM₂_deriv.symm.trans hM₂_calc).symm - (hM₁_deriv.symm.trans hM₁_calc).symm

/-- Dimensionless 2D potential-vorticity conservation: for any $C^2$ nonzero-depth solution of
`IsSaintVenant2DDimensionless`, the 2D material derivative
$(\partial_t + u \partial_x + v \partial_y)(\omega / h)$ of $\omega = \varepsilon^2 v_x - u_y$
vanishes, without assuming vorticity transport as an external hypothesis. -/
theorem dimensionless_potential_vorticity_conservation {ε : ℝ}
    {b : ℝ → ℝ → ℝ} {h u v : ℝ → ℝ → ℝ → ℝ}
    (hsv : IsSaintVenant2DDimensionless ε b h u v)
    (t x y : ℝ) (hh : h t x y ≠ 0)
    (hh_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ h p.1 p.2.1 p.2.2))
    (hu_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2))
    (hv_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ v p.1 p.2.1 p.2.2))
    (hb_cd : ContDiff ℝ 2 (Function.uncurry b)) :
    let ω := fun s ξ η ↦ ε ^ 2 * deriv (fun q ↦ v s q η) ξ - deriv (fun r ↦ u s ξ r) η
    deriv (fun s ↦ ω s x y / h s x y) t +
      u t x y * deriv (fun ξ ↦ ω t ξ y / h t ξ y) x +
      v t x y * deriv (fun η ↦ ω t x η / h t x η) y = 0 := by
  intro ω
  have hh1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ h p.1 p.2.1 p.2.2) := hh_cd.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) := hu_cd.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ v p.1 p.2.1 p.2.2) := hv_cd.of_le (by norm_num)
  have hω_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ ω p.1 p.2.1 p.2.2) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ ω p.1 p.2.1 p.2.2) = fun p ↦
        ε ^ 2 * fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) p (0, 1, 0) -
          fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) p (0, 0, 1) := by
      ext p; dsimp [ω]
      rw [deriv_x_eq_fderiv3 hv1 p.1 p.2.1 p.2.2, deriv_y_eq_fderiv3 hu1 p.1 p.2.1 p.2.2]
    rw [heq]
    exact ((contDiff_fderiv_apply3 hv_cd (0, 1, 0)).const_smul (ε ^ 2)).sub
      (contDiff_fderiv_apply3 hu_cd (0, 0, 1))
  have hcurl := vorticity_transport_of_isSaintVenant2DDimensionless hsv t x y hh
    hh_cd hu_cd hv_cd hb_cd
  have hmass := hsv.1 t x y
  rw [deriv_fn_mul (diffAt_x3 hh1 t x y) (diffAt_x3 hu1 t x y),
    deriv_fn_mul (diffAt_y3 hh1 t x y) (diffAt_y3 hv1 t x y)] at hmass
  rw [deriv_fn_div (diffAt_t3 hω_cd t x y) (diffAt_t3 hh1 t x y) hh,
    deriv_fn_div (diffAt_x3 hω_cd t x y) (diffAt_x3 hh1 t x y) hh,
    deriv_fn_div (diffAt_y3 hω_cd t x y) (diffAt_y3 hh1 t x y) hh]
  have hDh : deriv (fun s ↦ h s x y) t + u t x y * deriv (fun ξ ↦ h t ξ y) x +
      v t x y * deriv (fun η ↦ h t x η) y =
      -h t x y * (deriv (fun ξ ↦ u t ξ y) x + deriv (fun η ↦ v t x η) y) := by linarith [hmass]
  have hDω : deriv (fun s ↦ ω s x y) t + u t x y * deriv (fun ξ ↦ ω t ξ y) x +
      v t x y * deriv (fun η ↦ ω t x η) y =
      -ω t x y * (deriv (fun ξ ↦ u t ξ y) x + deriv (fun η ↦ v t x η) y) := by linarith [hcurl]
  field_simp
  linear_combination h t x y * hDω - ω t x y * hDh

/-! ### 3. Irrotational Asymptotic Velocity and Momentum-Flux Bounds -/

/-- Irrotational transverse velocity integral: when $\omega = \varepsilon^2 v_x - u_y = 0$ across
$[0, y]$, longitudinal velocity satisfies
$u(t, x, y) = u(t, x, 0) + \varepsilon^2 \int_0^y v_x(t, x, s)\,ds$. -/
theorem irrotational_velocity_integral {ε y : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} (t x : ℝ)
    (hu_deriv : ∀ s ∈ uIcc (0 : ℝ) y,
      HasDerivAt (fun η ↦ u t x η) (deriv (fun η ↦ u t x η) s) s)
    (hv_int : IntervalIntegrable (fun s ↦ deriv (fun ξ ↦ v t ξ s) x) volume 0 y)
    (hω_zero : ∀ s ∈ uIcc (0 : ℝ) y,
      ε ^ 2 * deriv (fun ξ ↦ v t ξ s) x - deriv (fun η ↦ u t x η) s = 0) :
    u t x y = u t x 0 + ε ^ 2 * ∫ s in (0 : ℝ)..y, deriv (fun ξ ↦ v t ξ s) x := by
  have hu_eq : ∀ s ∈ uIcc (0 : ℝ) y,
      deriv (fun η ↦ u t x η) s = ε ^ 2 * deriv (fun ξ ↦ v t ξ s) x := fun s hs ↦ by
    linarith [hω_zero s hs]
  have hu_int : IntervalIntegrable (fun s ↦ deriv (fun η ↦ u t x η) s) volume 0 y :=
    (hv_int.const_mul (ε ^ 2)).congr fun s hs ↦ (hu_eq s (uIoc_subset_uIcc hs)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv hu_int
  have hcongr : ∫ s in (0 : ℝ)..y, deriv (fun η ↦ u t x η) s =
      ε ^ 2 * ∫ s in (0 : ℝ)..y, deriv (fun ξ ↦ v t ξ s) x := by
    rw [intervalIntegral.integral_congr hu_eq, intervalIntegral.integral_const_mul]
  linarith [hftc, hcongr]

/-- Quantitative Section 2.1 irrotational bounds: when $\omega = \varepsilon^2 v_x - u_y = 0$
across $[0, l]$ ($l > 0$), $h \ge 0$ is continuous with $\overline{h} > 0$, and
$|v_x(t, x, s)| \le K$ on $[0, l]$, the centerline velocity deviation from the Favre average is at
most $\varepsilon^2 l K$, the transverse velocity deviation is uniformly at most
$2 \varepsilon^2 l K$, and the Favre momentum-flux residual
$|\overline{h u^2} - \overline{h} \langle u \rangle^2|$ is at most
$4 \varepsilon^4 l^2 K^2 \overline{h}$. -/
theorem irrotational_favre_velocity_bounds {ε l K : ℝ} (hl : 0 < l)
    {h u v : ℝ → ℝ → ℝ → ℝ} (t x : ℝ)
    (hh_nonneg : ∀ y ∈ Icc (0 : ℝ) l, 0 ≤ h t x y)
    (hh_cont : ContinuousOn (h t x) (Icc (0 : ℝ) l))
    (hh_avg : 0 < transverseAvg l (h t x))
    (hu_deriv : ∀ y ∈ Icc (0 : ℝ) l,
      HasDerivAt (fun η ↦ u t x η) (deriv (fun η ↦ u t x η) y) y)
    (hvx_cont : ContinuousOn (fun s ↦ deriv (fun ξ ↦ v t ξ s) x) (Icc (0 : ℝ) l))
    (hvx_bound : ∀ s ∈ Icc (0 : ℝ) l, |deriv (fun ξ ↦ v t ξ s) x| ≤ K)
    (hω_zero : ∀ s ∈ Icc (0 : ℝ) l,
      ε ^ 2 * deriv (fun ξ ↦ v t ξ s) x - deriv (fun η ↦ u t x η) s = 0) :
    |u t x 0 - favreAvg l (h t x) (u t x)| ≤ ε ^ 2 * l * K ∧
      (∀ y ∈ Icc (0 : ℝ) l, |u t x y - favreAvg l (h t x) (u t x)| ≤ 2 * ε ^ 2 * l * K) ∧
      |transverseAvg l (fun y ↦ h t x y * (u t x y) ^ 2) -
        transverseAvg l (h t x) * (favreAvg l (h t x) (u t x)) ^ 2| ≤
        4 * ε ^ 4 * l ^ 2 * K ^ 2 * transverseAvg l (h t x) := by
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hvx_bound 0 ⟨le_rfl, hl.le⟩)
  have hu_eq : ∀ y ∈ Icc (0 : ℝ) l,
      u t x y = u t x 0 + ε ^ 2 * ∫ s in (0 : ℝ)..y, deriv (fun ξ ↦ v t ξ s) x := fun y hy ↦
    irrotational_velocity_integral t x
      (fun s hs ↦ hu_deriv s ((uIcc_of_le hy.1 ▸ Icc_subset_Icc_right hy.2) hs))
      (hvx_cont.mono (uIcc_of_le hy.1 ▸ Icc_subset_Icc_right hy.2)).intervalIntegrable
      fun s hs ↦ hω_zero s ((uIcc_of_le hy.1 ▸ Icc_subset_Icc_right hy.2) hs)
  have hu_cont : ContinuousOn (u t x) (Icc 0 l) :=
    (continuousOn_const.add (continuousOn_const.mul (uIcc_of_le hl.le ▸
      intervalIntegral.continuousOn_primitive_interval'
        ((uIcc_of_le hl.le ▸ hvx_cont).intervalIntegrable) left_mem_uIcc))).congr
      fun y hy ↦ hu_eq y hy
  have hu0_le : ∀ y ∈ Icc (0 : ℝ) l, |u t x y - u t x 0| ≤ ε ^ 2 * l * K := fun y hy ↦ by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ deriv (fun ξ ↦ v t ξ s) x) (a := 0) (b := y) (C := K) fun s hs ↦ by
        have hs' : s ∈ Icc 0 y := uIcc_of_le hy.1 ▸ uIoc_subset_uIcc hs
        rw [Real.norm_eq_abs]; exact hvx_bound s ⟨hs'.1, hs'.2.trans hy.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1), sub_zero] at hnorm
    rw [show u t x y - u t x 0 = ε ^ 2 * ∫ s in (0 : ℝ)..y, deriv (fun ξ ↦ v t ξ s) x from by
      linarith [hu_eq y hy], abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hy.2 hK_nn))
      (sq_nonneg ε)).trans_eq (by ring)
  have hh_u : ContinuousOn (h t x) (uIcc 0 l) := uIcc_of_le hl.le ▸ hh_cont
  have hu_u : ContinuousOn (u t x) (uIcc 0 l) := uIcc_of_le hl.le ▸ hu_cont
  have hh_int : IntervalIntegrable (h t x) volume 0 l := hh_u.intervalIntegrable
  have hhu_int : IntervalIntegrable (fun y ↦ h t x y * u t x y) volume 0 l :=
    (hh_u.mul hu_u).intervalIntegrable
  have hc_bound : |u t x 0 - favreAvg l (h t x) (u t x)| ≤ ε ^ 2 * l * K := by
    have hmul_eq : transverseAvg l (h t x) * (favreAvg l (h t x) (u t x) - u t x 0) =
        transverseAvg l (fun y ↦ h t x y * (u t x y - u t x 0)) := by
      rw [show (fun y ↦ h t x y * (u t x y - u t x 0)) =
          fun y ↦ h t x y * u t x y - u t x 0 * h t x y from funext fun y ↦ by ring,
        transverseAvg_sub hhu_int (hh_int.const_mul (u t x 0)), transverseAvg_smul,
        ← mul_favreAvg_eq_transverseAvg l hh_avg.ne' (u t x)]; ring
    have h1 := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hl.le
      (f := fun y ↦ h t x y * (u t x y - u t x 0))).trans
      (intervalIntegral.integral_mono_on hl.le
        ((hh_u.mul (hu_u.sub continuousOn_const)).norm).intervalIntegrable
        (hh_int.mul_const (ε ^ 2 * l * K)) fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg y hy)]
          exact mul_le_mul_of_nonneg_left (hu0_le y hy) (hh_nonneg y hy))
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const] at h1
    have havg_bound : transverseAvg l (h t x) * |u t x 0 - favreAvg l (h t x) (u t x)| ≤
        transverseAvg l (h t x) * (ε ^ 2 * l * K) := by
      conv_lhs => rw [abs_sub_comm (u t x 0), ← abs_of_pos hh_avg, ← abs_mul, hmul_eq,
        transverseAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hl)]
      rw [transverseAvg_def]
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hl.le)).trans_eq (by ring)
    exact le_of_mul_le_mul_left havg_bound hh_avg
  have hu_bound : ∀ y ∈ Icc (0 : ℝ) l,
      |u t x y - favreAvg l (h t x) (u t x)| ≤ 2 * ε ^ 2 * l * K := fun y hy ↦ by
    rw [show u t x y - favreAvg l (h t x) (u t x) =
      (u t x y - u t x 0) + (u t x 0 - favreAvg l (h t x) (u t x)) from by ring]
    exact (abs_add_le _ _).trans (by linarith [hu0_le y hy, hc_bound])
  refine ⟨hc_bound, hu_bound, ?_⟩
  rw [favreAvg_variance_decomp l hh_int hhu_int ((hh_u.mul (hu_u.pow 2)).intervalIntegrable)
      hh_avg.ne', add_sub_cancel_right, transverseAvg_def, abs_of_nonneg (mul_nonneg
      (inv_nonneg.mpr hl.le) (intervalIntegral.integral_nonneg hl.le fun y hy ↦
        mul_nonneg (hh_nonneg y hy) (sq_nonneg _)))]
  have hmono : ∫ y in (0 : ℝ)..l, h t x y * (u t x y - favreAvg l (h t x) (u t x)) ^ 2 ≤
      ∫ y in (0 : ℝ)..l, (4 * ε ^ 4 * l ^ 2 * K ^ 2) * h t x y :=
    intervalIntegral.integral_mono_on hl.le
      (hh_u.mul ((hu_u.sub continuousOn_const).pow 2)).intervalIntegrable
      (hh_int.const_mul (4 * ε ^ 4 * l ^ 2 * K ^ 2)) fun y hy ↦
        (mul_le_mul_of_nonneg_left (sq_abs (u t x y - favreAvg l (h t x) (u t x)) ▸
          pow_le_pow_left₀ (abs_nonneg _) (hu_bound y hy) 2) (hh_nonneg y hy)).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul] at hmono; rw [transverseAvg_def]
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hl.le)).trans_eq (by ring)

/-- Quantitative Section 2.1 irrotational asymptotic expansions `\eqref{velocity_ansatz}` and
`\eqref{estimation}` as $\varepsilon \to 0^+$:
$c(t, x) - \langle u_\varepsilon \rangle = \mathcal{O}(\varepsilon^2)$,
$u_\varepsilon(t, x, y) - \langle u_\varepsilon \rangle = \mathcal{O}(\varepsilon^2)$ for
$y \in [0, l]$, and
$\overline{h_\varepsilon u_\varepsilon^2} - \overline{h_\varepsilon} \langle u_\varepsilon
\rangle^2 = \mathcal{O}(\varepsilon^4)$. -/
theorem irrotational_favre_velocity_isBigO {l : ℝ} (hl : 0 < l)
    {h_ε u_ε v_ε : ℝ → ℝ → ℝ → ℝ → ℝ} (t x : ℝ)
    (hh_nonneg : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ∀ y ∈ Icc (0 : ℝ) l, 0 ≤ h_ε ε t x y)
    (hh_cont : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ContinuousOn (h_ε ε t x) (Icc (0 : ℝ) l))
    (hh_avg_pos : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < transverseAvg l (h_ε ε t x))
    (hh_avg_bdd :
      (fun ε ↦ transverseAvg l (h_ε ε t x)) =O[nhdsWithin 0 (Ioi 0)] (fun _ ↦ (1 : ℝ)))
    (hu_deriv : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ∀ y ∈ Icc (0 : ℝ) l,
      HasDerivAt (fun η ↦ u_ε ε t x η) (deriv (fun η ↦ u_ε ε t x η) y) y)
    (hvx_cont : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ContinuousOn (fun s ↦ deriv (fun ξ ↦ v_ε ε t ξ s) x) (Icc (0 : ℝ) l))
    (hvx_bdd :
      (fun ε ↦ sSup ((fun s ↦ |deriv (fun ξ ↦ v_ε ε t ξ s) x|) '' Icc (0 : ℝ) l))
        =O[nhdsWithin 0 (Ioi 0)] (fun _ ↦ (1 : ℝ)))
    (hω_zero : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ∀ s ∈ Icc (0 : ℝ) l,
      ε ^ 2 * deriv (fun ξ ↦ v_ε ε t ξ s) x - deriv (fun η ↦ u_ε ε t x η) s = 0) :
    ((fun ε ↦ u_ε ε t x 0 - favreAvg l (h_ε ε t x) (u_ε ε t x))
        =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 2)) ∧
      (∀ y ∈ Icc (0 : ℝ) l,
        (fun ε ↦ u_ε ε t x y - favreAvg l (h_ε ε t x) (u_ε ε t x))
          =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 2)) ∧
      ((fun ε ↦ transverseAvg l (fun y ↦ h_ε ε t x y * (u_ε ε t x y) ^ 2) -
          transverseAvg l (h_ε ε t x) * (favreAvg l (h_ε ε t x) (u_ε ε t x)) ^ 2)
        =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 4)) := by
  obtain ⟨C_h, _, hC_h⟩ := isBigO_iff'.mp hh_avg_bdd
  obtain ⟨C_v, _, hC_v⟩ := isBigO_iff'.mp hvx_bdd
  have hbounds : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      |u_ε ε t x 0 - favreAvg l (h_ε ε t x) (u_ε ε t x)| ≤ l * C_v * |ε ^ 2| ∧
        (∀ y ∈ Icc (0 : ℝ) l,
          |u_ε ε t x y - favreAvg l (h_ε ε t x) (u_ε ε t x)| ≤ 2 * l * C_v * |ε ^ 2|) ∧
        |transverseAvg l (fun y ↦ h_ε ε t x y * (u_ε ε t x y) ^ 2) -
          transverseAvg l (h_ε ε t x) * (favreAvg l (h_ε ε t x) (u_ε ε t x)) ^ 2| ≤
          4 * l ^ 2 * C_v ^ 2 * C_h * |ε ^ 4| := by
    filter_upwards [hh_nonneg, hh_cont, hh_avg_pos, hC_h, hu_deriv, hvx_cont, hC_v,
      hω_zero] with ε hnn hhc havg hc_h hud hvxc hc_v hωz
    rw [Real.norm_eq_abs, norm_one, mul_one] at hc_h hc_v
    have hsup_le : ∀ s ∈ Icc (0 : ℝ) l, |deriv (fun ξ ↦ v_ε ε t ξ s) x| ≤ C_v := fun s hs ↦
      (le_csSup (isCompact_Icc.bddAbove_image hvxc.abs) ⟨s, hs, rfl⟩).trans
        ((le_abs_self _).trans hc_v)
    obtain ⟨hb0, hby, hbm⟩ := irrotational_favre_velocity_bounds hl t x hnn hhc havg hud hvxc
      hsup_le hωz
    have hC_v_nn : 0 ≤ C_v := (abs_nonneg _).trans (hsup_le 0 ⟨le_rfl, hl.le⟩)
    refine ⟨(abs_of_nonneg (sq_nonneg ε) ▸ hb0).trans_eq (by ring),
      fun y hy ↦ (abs_of_nonneg (sq_nonneg ε) ▸ hby y hy).trans_eq (by ring), ?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ ε ^ 4)]
    exact hbm.trans ((mul_le_mul_of_nonneg_left ((abs_of_pos havg) ▸ hc_h)
      (by positivity)).trans_eq (by ring))
  exact ⟨IsBigO.of_bound (l * C_v)
      (hbounds.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h.1),
    fun y hy ↦ IsBigO.of_bound (2 * l * C_v)
      (hbounds.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h.2.1 y hy),
    IsBigO.of_bound (4 * l ^ 2 * C_v ^ 2 * C_h)
      (hbounds.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h.2.2)⟩

end Papers.arxiv_2408_08625
