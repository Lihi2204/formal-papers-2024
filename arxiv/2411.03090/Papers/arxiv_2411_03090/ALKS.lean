module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_03090.AdjointEquilibrium
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adjoint Lattice Kinetic Scheme (ALKS): Variational Sensitivity Derivation

Formalization of the interior continuous-adjoint sensitivity derivation for the Adjoint Lattice
Kinetic Scheme (ALKS) of Tanabe, Yaji, and Ushijima (`arXiv:2411.03090v1`, §2.5 and Appendix A).

## Main declarations

* `Papers.arxiv_2411_03090.spacetime_transport_ibp`: pointwise space-time integration-by-parts
  identity for discrete-velocity transport using `deriv` and `coordPartial`.
* `Papers.arxiv_2411_03090.sum_adjoint_mul_brinkmanVariation`,
  `Papers.arxiv_2411_03090.sum_adjoint_mul_bodyForceVariation`,
  `Papers.arxiv_2411_03090.sum_adjoint_mul_heatSourceVariation`: exact finite-sum source
  pairings.
* `Papers.arxiv_2411_03090.interiorObjVariation`,
  `Papers.arxiv_2411_03090.interiorBoltzmannVariation`, `Papers.arxiv_2411_03090.timeFlux`,
  `Papers.arxiv_2411_03090.timeFlux_eq_zero_of_adjoint_eq_zero`,
  `Papers.arxiv_2411_03090.timeFlux_eq_zero_of_delta_eq_zero`,
  `Papers.arxiv_2411_03090.intervalIntegral_deriv_timeFlux_eq_zero`,
  `Papers.arxiv_2411_03090.spatialFlux`, `Papers.arxiv_2411_03090.adjointHydroResidual`,
  `Papers.arxiv_2411_03090.adjointThermalResidual`,
  `Papers.arxiv_2411_03090.sensitivityIntegrand`,
  `Papers.arxiv_2411_03090.lagrangian_interior_variation_identity`,
  `Papers.arxiv_2411_03090.sensitivity_eq_of_adjoint_eq_zero`: master pointwise first-variation
  identity, terminal/initial time-flux vanishing and interval-integral cancellation, and
  sensitivity extraction when the adjoint Boltzmann equations hold.

## Source correspondence

* `main.tex` (`arXiv:2411.03090v1`):
  * §2.5 (Eqs. (27)–(35)): `sensitivityIntegrand`, `adjointHydroResidual`,
    `adjointThermalResidual`.
  * Appendix A: `spacetime_transport_ibp`,
    `sum_adjoint_mul_brinkmanVariation`, `sum_adjoint_mul_bodyForceVariation`,
    `sum_adjoint_mul_heatSourceVariation`, `timeFlux`, `timeFlux_eq_zero_of_adjoint_eq_zero`,
    `timeFlux_eq_zero_of_delta_eq_zero`, `intervalIntegral_deriv_timeFlux_eq_zero`, `spatialFlux`,
    `lagrangian_interior_variation_identity`, `sensitivity_eq_of_adjoint_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03090

open NumericalAnalysis.LatticeBoltzmann
open scoped InnerProductSpace

/-! ### Space-Time Transport Integration by Parts and Source Pairings -/

section InteriorVariationalIdentities

private lemma inner_eq_coord_sum {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫_ℝ = ∑ α : Fin d, a α * b α := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma diffAt_adjointStress {d Q : ℕ} (S : LatticeStencil d Q)
    {fTilde : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ fTilde y i) x) (α β : Fin d) :
    DifferentiableAt ℝ (fun y ↦ adjointStress S (fTilde y) α β) x := by
  have hfn : (fun y ↦ adjointStress S (fTilde y) α β) =
      fun y ↦ ∑ i : Fin Q, (S.weight i * S.vel i α * S.vel i β) * fTilde y i := by
    ext y; rw [adjointStress_def]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hfX i).const_mul _

private lemma hasCoordPartialsAt_deltaVel {d Q : ℕ} (S : LatticeStencil d Q)
    {δf : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hδfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δf y i) x) :
    HasCoordPartialsAt (fun y ↦ deltaVelocity S (δf y)) x := by
  rw [hasCoordPartialsAt_iff]
  intro α
  have hfn : (fun y ↦ deltaVelocity S (δf y) α) =
      fun y ↦ ∑ j : Fin Q, S.vel j α * δf y j := by
    ext y; rw [deltaVelocity_apply]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun j _ ↦ (hδfX j).const_mul _

private lemma diffAt_deltaTemp {d Q : ℕ}
    {δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hδgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δg y i) x) :
    DifferentiableAt ℝ (fun y ↦ deltaTemp (δg y)) x := by
  have hfn : (fun y ↦ deltaTemp (δg y)) = fun y ↦ ∑ j : Fin Q, δg y j := by
    ext y; rw [deltaTemp_def]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun j _ ↦ hδgX j

private lemma hasCoordPartialsAt_adjHeatFlux {d Q : ℕ} (S : LatticeStencil d Q)
    {gTilde : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ gTilde y i) x) :
    HasCoordPartialsAt (fun y ↦ adjointHeatFlux S (gTilde y)) x := by
  rw [hasCoordPartialsAt_iff]
  intro α
  have hfn : (fun y ↦ adjointHeatFlux S (gTilde y) α) =
      fun y ↦ ∑ i : Fin Q, (S.weight i * S.vel i α) * gTilde y i := by
    ext y; rw [adjointHeatFlux_apply]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hgX i).const_mul _

/-- **Pointwise space-time transport integration by parts**: splits the adjoint-paired
discrete-velocity advection operator `Sh ∂_t(δf_i) + ∑ α, c_{iα} ∂_α(δf_i)` into an exact
time derivative, an exact spatial divergence, and the negated adjoint transport operator paired
against `δf_i`. -/
theorem spacetime_transport_ibp {d Q : ℕ} (S : LatticeStencil d Q) (Sh : ℝ)
    (fTilde δf : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ fTilde s x i) t)
    (hδfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ δf s x i) t)
    (hfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ fTilde t y i) x)
    (hδfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δf t y i) x) :
    ∑ i : Fin Q, fTilde t x i *
        (Sh * deriv (fun s ↦ δf s x i) t +
          ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δf t y i) α x) =
      deriv (fun s ↦ ∑ i : Fin Q, Sh * fTilde s x i * δf s x i) t +
        ∑ α : Fin d,
          coordPartial (fun y ↦ ∑ i : Fin Q, S.vel i α * fTilde t y i * δf t y i) α x +
        ∑ i : Fin Q, (-Sh * deriv (fun s ↦ fTilde s x i) t -
          ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ fTilde t y i) α x) * δf t x i := by
  have hdt : deriv (fun s ↦ ∑ i : Fin Q, Sh * fTilde s x i * δf s x i) t =
      ∑ i : Fin Q, (Sh * deriv (fun s ↦ fTilde s x i) t * δf t x i +
        Sh * fTilde t x i * deriv (fun s ↦ δf s x i) t) := by
    rw [deriv_fun_sum (u := Finset.univ) (A := fun i s ↦ Sh * fTilde s x i * δf s x i)
      fun i _ ↦ ((hfT i).const_mul Sh).mul (hδfT i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_fun_mul ((hfT i).const_mul Sh) (hδfT i), deriv_const_mul Sh (hfT i)]
  have hdx : (∑ α : Fin d,
        coordPartial (fun y ↦ ∑ i : Fin Q, S.vel i α * fTilde t y i * δf t y i) α x) =
      ∑ i : Fin Q, ∑ α : Fin d,
        (S.vel i α * coordPartial (fun y ↦ fTilde t y i) α x * δf t x i +
          S.vel i α * fTilde t x i * coordPartial (fun y ↦ δf t y i) α x) := by
    rw [Finset.sum_comm]
    have hα : ∀ α : Fin d,
        coordPartial (fun y ↦ ∑ i : Fin Q, S.vel i α * fTilde t y i * δf t y i) α x =
          ∑ i : Fin Q,
            (S.vel i α * coordPartial (fun y ↦ fTilde t y i) α x * δf t x i +
              S.vel i α * fTilde t x i * coordPartial (fun y ↦ δf t y i) α x) := fun α ↦ by
      rw [coordPartial_finset_sum Finset.univ (fun i y ↦ S.vel i α * fTilde t y i * δf t y i)
        α fun i _ ↦ ((hfX i).const_mul (S.vel i α)).mul (hδfX i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coordPartial_mul (φ := fun y ↦ S.vel i α * fTilde t y i) (ψ := fun y ↦ δf t y i) α
        ((hfX i).const_mul (S.vel i α)) (hδfX i), coordPartial_const_mul (S.vel i α) α (hfX i)]
    simp_rw [hα]
  rw [hdt, hdx, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : fTilde t x i * ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δf t y i) α x =
      ∑ α : Fin d, S.vel i α * fTilde t x i * coordPartial (fun y ↦ δf t y i) α x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have h2 : (∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ fTilde t y i) α x) * δf t x i =
      ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ fTilde t y i) α x * δf t x i :=
    Finset.sum_mul ..
  rw [mul_add, h1, sub_mul, h2, Finset.sum_add_distrib]
  ring

private lemma sum_adjoint_vel_coord {d Q : ℕ} (S : LatticeStencil d Q)
    (fTilde : Fin Q → ℝ) (v : Fin d → ℝ) :
    ∑ i : Fin Q, fTilde i * (S.weight i * ∑ α : Fin d, S.vel i α * v α) =
      ∑ α : Fin d, v α * adjointVelocity S fTilde α := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [adjointVelocity_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Brinkman penalization variational pairing**: pairing `f̃_i` against the first variation
of the Brinkman drag term `3 Δx w_i c_{iα} (α_γ u_α)` separates into the design sensitivity
contribution `3 Δx δα ⟨u, ũ⟩` and the `δf_j` adjoint source `3 Δx α_γ ⟨c_j, ũ⟩`. -/
theorem sum_adjoint_mul_brinkmanVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (fTilde δf : Fin Q → ℝ) (u : EuclideanSpace ℝ (Fin d)) (dx αBrink δα : ℝ) :
    ∑ i : Fin Q, fTilde i * (3 * dx * S.weight i *
        ∑ α : Fin d, S.vel i α * (δα * u α + αBrink * deltaVelocity S δf α)) =
      3 * dx * δα * ⟪u, adjointVelocity S fTilde⟫_ℝ +
        ∑ j : Fin Q, (3 * dx * αBrink * ⟪S.vel j, adjointVelocity S fTilde⟫_ℝ) * δf j := by
  have hsplit : ∀ i : Fin Q, fTilde i * (3 * dx * S.weight i *
        ∑ α : Fin d, S.vel i α * (δα * u α + αBrink * deltaVelocity S δf α)) =
      (3 * dx) * (fTilde i * (S.weight i * ∑ α : Fin d, S.vel i α * (δα * u α))) +
      (3 * dx * αBrink) *
        (fTilde i * (S.weight i * ∑ α : Fin d, S.vel i α * deltaVelocity S δf α)) := fun i ↦ by
    have hα : (∑ α : Fin d, S.vel i α * (δα * u α + αBrink * deltaVelocity S δf α)) =
        (∑ α : Fin d, S.vel i α * (δα * u α)) +
        αBrink * ∑ α : Fin d, S.vel i α * deltaVelocity S δf α := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hα]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_adjoint_vel_coord]
  have t1 : 3 * dx * ∑ α : Fin d, (δα * u α) * adjointVelocity S fTilde α =
      3 * dx * δα * ⟪u, adjointVelocity S fTilde⟫_ℝ := by
    rw [inner_eq_coord_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have t2 : 3 * dx * αBrink *
        ∑ α : Fin d, deltaVelocity S δf α * adjointVelocity S fTilde α =
      ∑ j : Fin Q, (3 * dx * αBrink * ⟪S.vel j, adjointVelocity S fTilde⟫_ℝ) * δf j := by
    simp_rw [deltaVelocity_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_eq_coord_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [t1, t2]

/-- **Body-force variational pairing**: pairing `f̃_i` against `-3 Δx w_i c_{iα} δG_α`
separates the design variation `δγ`, `δf_j`, and `δg_j` terms via `adjointVelocity`. -/
theorem sum_adjoint_mul_bodyForceVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (fTilde δf δg : Fin Q → ℝ) (dGγ : EuclideanSpace ℝ (Fin d))
    (dGf dGg : Fin d → Fin Q → ℝ) (dx δγ : ℝ) :
    ∑ i : Fin Q, fTilde i * (-3 * dx * S.weight i * ∑ α : Fin d, S.vel i α *
        (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf j + ∑ j : Fin Q, dGg α j * δg j)) =
      -3 * dx * ⟪dGγ, adjointVelocity S fTilde⟫_ℝ * δγ +
        ∑ j : Fin Q, (-3 * dx * ∑ α : Fin d, dGf α j * adjointVelocity S fTilde α) * δf j +
        ∑ j : Fin Q, (-3 * dx * ∑ α : Fin d, dGg α j * adjointVelocity S fTilde α) * δg j := by
  have hfact : ∀ i : Fin Q,
      fTilde i * (-3 * dx * S.weight i * ∑ α : Fin d, S.vel i α *
        (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf j + ∑ j : Fin Q, dGg α j * δg j)) =
      (-3 * dx) * (fTilde i * (S.weight i * ∑ α : Fin d, S.vel i α *
        (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf j + ∑ j : Fin Q, dGg α j * δg j))) :=
    fun i ↦ by ring
  simp_rw [hfact, ← Finset.mul_sum, sum_adjoint_vel_coord, add_mul, Finset.sum_add_distrib,
    mul_add]
  have t1 : -3 * dx * ∑ α : Fin d, dGγ α * δγ * adjointVelocity S fTilde α =
      -3 * dx * ⟪dGγ, adjointVelocity S fTilde⟫_ℝ * δγ := by
    rw [inner_eq_coord_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have t2 : -3 * dx * ∑ α : Fin d, (∑ j : Fin Q, dGf α j * δf j) * adjointVelocity S fTilde α =
      ∑ j : Fin Q, (-3 * dx * ∑ α : Fin d, dGf α j * adjointVelocity S fTilde α) * δf j := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have t3 : -3 * dx * ∑ α : Fin d, (∑ j : Fin Q, dGg α j * δg j) * adjointVelocity S fTilde α =
      ∑ j : Fin Q, (-3 * dx * ∑ α : Fin d, dGg α j * adjointVelocity S fTilde α) * δg j := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [t1, t2, t3]

/-- **Heat-source variational pairing**: pairing `g̃_i` against `-Δx w_i δQ` separates the
design variation `δγ`, `δf_j`, and `δg_j` terms via `adjointTemp`. -/
theorem sum_adjoint_mul_heatSourceVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (gTilde δf δg : Fin Q → ℝ) (dQγ : ℝ) (dQf dQg : Fin Q → ℝ) (dx δγ : ℝ) :
    ∑ i : Fin Q, gTilde i * (-dx * S.weight i *
        (dQγ * δγ + ∑ j : Fin Q, dQf j * δf j + ∑ j : Fin Q, dQg j * δg j)) =
      -dx * dQγ * adjointTemp S gTilde * δγ +
        ∑ j : Fin Q, (-dx * dQf j * adjointTemp S gTilde) * δf j +
        ∑ j : Fin Q, (-dx * dQg j * adjointTemp S gTilde) * δg j := by
  have hfact : ∀ i : Fin Q,
      gTilde i * (-dx * S.weight i *
        (dQγ * δγ + ∑ j : Fin Q, dQf j * δf j + ∑ j : Fin Q, dQg j * δg j)) =
      (S.weight i * gTilde i) * (-dx *
        (dQγ * δγ + ∑ j : Fin Q, dQf j * δf j + ∑ j : Fin Q, dQg j * δg j)) :=
    fun i ↦ by ring
  simp_rw [hfact, ← Finset.sum_mul, ← adjointTemp_def, mul_add, Finset.mul_sum]
  have h2 : (∑ j : Fin Q, adjointTemp S gTilde * (-dx * (dQf j * δf j))) =
      ∑ j : Fin Q, (-dx * dQf j * adjointTemp S gTilde) * δf j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : (∑ j : Fin Q, adjointTemp S gTilde * (-dx * (dQg j * δg j))) =
      ∑ j : Fin Q, (-dx * dQg j * adjointTemp S gTilde) * δg j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2, h3]
  ring

/-- Pointwise first variation `δJ_O` of the interior objective integrand. -/
def interiorObjVariation {Q : ℕ} (dJγ : ℝ) (dJf dJg δf δg : Fin Q → ℝ) (δγ : ℝ) : ℝ :=
  dJγ * δγ + ∑ j : Fin Q, dJf j * δf j + ∑ j : Fin Q, dJg j * δg j

theorem interiorObjVariation_def {Q : ℕ} (dJγ : ℝ) (dJf dJg δf δg : Fin Q → ℝ) (δγ : ℝ) :
    interiorObjVariation dJγ dJf dJg δf δg δγ =
      dJγ * δγ + ∑ j : Fin Q, dJf j * δf j + ∑ j : Fin Q, dJg j * δg j := rfl

/-- Pointwise first variation `δR_O` of the interior hydrodynamic and thermal discrete-velocity
Boltzmann Lagrangian integrand. -/
noncomputable def interiorBoltzmannVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εf εg dx A αBrink dαγ T dBγ dQγ δγ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (u gradT dGγ : EuclideanSpace ℝ (Fin d))
    (dGf dGg : Fin d → Fin Q → ℝ) (dQf dQg : Fin Q → ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin Q, fTilde t x i *
    (Sh * deriv (fun s ↦ δf s x i) t +
      ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δf t y i) α x +
      εf⁻¹ * (δf t x i - lksHydroEqVariation S u (δf t x)
        (fun α β ↦ coordPartial (fun y ↦ deltaVelocity S (δf t y) α) β x) dx A i) +
      3 * dx * S.weight i *
        ∑ α : Fin d, S.vel i α * (dαγ * δγ * u α + αBrink * deltaVelocity S (δf t x) α) -
      3 * dx * S.weight i * ∑ α : Fin d, S.vel i α *
        (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf t x j + ∑ j : Fin Q, dGg α j * δg t x j))) +
  (∑ i : Fin Q, gTilde t x i *
    (Sh * deriv (fun s ↦ δg s x i) t +
      ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δg t y i) α x +
      εg⁻¹ * (δg t x i - lksThermalEqVariation S T (deltaTemp (δg t x)) u gradT
        (spatialGrad (fun y ↦ deltaTemp (δg t y)) x) (δf t x) dx (B x) (dBγ * δγ) i) -
      dx * S.weight i *
        (dQγ * δγ + ∑ j : Fin Q, dQf j * δf t x j + ∑ j : Fin Q, dQg j * δg t x j)))

theorem interiorBoltzmannVariation_def {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εf εg dx A αBrink dαγ T dBγ dQγ δγ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (u gradT dGγ : EuclideanSpace ℝ (Fin d))
    (dGf dGg : Fin d → Fin Q → ℝ) (dQf dQg : Fin Q → ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    interiorBoltzmannVariation S Sh εf εg dx A αBrink dαγ T dBγ dQγ δγ B u gradT dGγ
        dGf dGg dQf dQg fTilde gTilde δf δg t x =
      (∑ i : Fin Q, fTilde t x i *
        (Sh * deriv (fun s ↦ δf s x i) t +
          ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δf t y i) α x +
          εf⁻¹ * (δf t x i - lksHydroEqVariation S u (δf t x)
            (fun α β ↦ coordPartial (fun y ↦ deltaVelocity S (δf t y) α) β x) dx A i) +
          3 * dx * S.weight i *
            ∑ α : Fin d, S.vel i α * (dαγ * δγ * u α + αBrink * deltaVelocity S (δf t x) α) -
          3 * dx * S.weight i * ∑ α : Fin d, S.vel i α *
            (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf t x j +
              ∑ j : Fin Q, dGg α j * δg t x j))) +
      (∑ i : Fin Q, gTilde t x i *
        (Sh * deriv (fun s ↦ δg s x i) t +
          ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δg t y i) α x +
          εg⁻¹ * (δg t x i - lksThermalEqVariation S T (deltaTemp (δg t x)) u gradT
            (spatialGrad (fun y ↦ deltaTemp (δg t y)) x) (δf t x) dx (B x) (dBγ * δγ) i) -
          dx * S.weight i *
            (dQγ * δγ + ∑ j : Fin Q, dQf j * δf t x j + ∑ j : Fin Q, dQg j * δg t x j))) := rfl

/-- Total time-flux density `Sh ∑_i (f̃_i δf_i + g̃_i δg_i)` produced by temporal integration
by parts. -/
def timeFlux {d Q : ℕ} (Sh : ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin Q, Sh * fTilde t x i * δf t x i + ∑ i : Fin Q, Sh * gTilde t x i * δg t x i

theorem timeFlux_def {d Q : ℕ} (Sh : ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeFlux Sh fTilde gTilde δf δg t x =
      ∑ i : Fin Q, Sh * fTilde t x i * δf t x i +
        ∑ i : Fin Q, Sh * gTilde t x i * δg t x i := rfl

/-- Terminal adjoint boundary condition (Eqs. `eq:afinitial`–`eq:aginitial`): when
`f̃(t₁, x) = 0` and `g̃(t₁, x) = 0`, `timeFlux` vanishes at final time `t₁`. -/
theorem timeFlux_eq_zero_of_adjoint_eq_zero {d Q : ℕ} (Sh : ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin Q, fTilde t x i = 0) (hg : ∀ i : Fin Q, gTilde t x i = 0) :
    timeFlux Sh fTilde gTilde δf δg t x = 0 := by
  simp [timeFlux_def, hf, hg]

/-- Initial-condition time-flux vanishing: when initial state variations vanish
(`δf(t₀, x) = 0` and `δg(t₀, x) = 0`), `timeFlux` vanishes at `t₀`. -/
theorem timeFlux_eq_zero_of_delta_eq_zero {d Q : ℕ} (Sh : ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hδf : ∀ i : Fin Q, δf t x i = 0) (hδg : ∀ i : Fin Q, δg t x i = 0) :
    timeFlux Sh fTilde gTilde δf δg t x = 0 := by
  simp [timeFlux_def, hδf, hδg]

/-- Total spatial-flux vector `J_α(y)` produced by spatial integration by parts of the
advection, LKS adjoint stress-divergence, and LKS thermal diffusivity terms. -/
noncomputable def spatialFlux {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (dx A εf εg : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α : Fin d ↦
    ∑ i : Fin Q, S.vel i α * fTilde y i * δf y i -
      εf⁻¹ * dx * A * ∑ β : Fin d,
        (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
          deltaVelocity S (δf y) β +
      ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i -
      εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α)

theorem spatialFlux_def {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (dx A εf εg : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    spatialFlux S B fTilde gTilde δf δg dx A εf εg y =
      WithLp.toLp 2 (fun α : Fin d ↦
        ∑ i : Fin Q, S.vel i α * fTilde y i * δf y i -
          εf⁻¹ * dx * A * ∑ β : Fin d,
            (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
              deltaVelocity S (δf y) β +
          ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i -
          εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α) := rfl

@[simp, grind =]
theorem spatialFlux_apply {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (dx A εf εg : ℝ) (y : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    spatialFlux S B fTilde gTilde δf δg dx A εf εg y α =
      ∑ i : Fin Q, S.vel i α * fTilde y i * δf y i -
        εf⁻¹ * dx * A * ∑ β : Fin d,
          (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
            deltaVelocity S (δf y) β +
        ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i -
        εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α := rfl

/-- Pointwise hydrodynamic adjoint Boltzmann residual corresponding to the coefficient of
`δf_j` in `δJ_O + δR_O`. -/
noncomputable def adjointHydroResidual {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εf εg dx A αBrink T : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (dGf : Fin d → Fin Q → ℝ) (dQf dJf : Fin Q → ℝ)
    (fTilde gTilde : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) : ℝ :=
  -Sh * deriv (fun s ↦ fTilde s x j) t -
    ∑ α : Fin d, S.vel j α * coordPartial (fun y ↦ fTilde t y j) α x +
    εf⁻¹ * (fTilde t x j - adjointHydroEq S (adjointDensity S (fTilde t x))
      (adjointVelocity S (fTilde t x)) u (fun y ↦ adjointStress S (fTilde t y)) dx A x j) +
    3 * dx * αBrink * ⟪S.vel j, adjointVelocity S (fTilde t x)⟫_ℝ -
    3 * εg⁻¹ * T * ⟪adjointHeatFlux S (gTilde t x), S.vel j⟫_ℝ -
    3 * dx * ∑ α : Fin d, dGf α j * adjointVelocity S (fTilde t x) α -
    dx * dQf j * adjointTemp S (gTilde t x) + dJf j

theorem adjointHydroResidual_def {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εf εg dx A αBrink T : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (dGf : Fin d → Fin Q → ℝ) (dQf dJf : Fin Q → ℝ)
    (fTilde gTilde : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointHydroResidual S Sh εf εg dx A αBrink T u dGf dQf dJf fTilde gTilde t x j =
      -Sh * deriv (fun s ↦ fTilde s x j) t -
        ∑ α : Fin d, S.vel j α * coordPartial (fun y ↦ fTilde t y j) α x +
        εf⁻¹ * (fTilde t x j - adjointHydroEq S (adjointDensity S (fTilde t x))
          (adjointVelocity S (fTilde t x)) u (fun y ↦ adjointStress S (fTilde t y)) dx A x j) +
        3 * dx * αBrink * ⟪S.vel j, adjointVelocity S (fTilde t x)⟫_ℝ -
        3 * εg⁻¹ * T * ⟪adjointHeatFlux S (gTilde t x), S.vel j⟫_ℝ -
        3 * dx * ∑ α : Fin d, dGf α j * adjointVelocity S (fTilde t x) α -
        dx * dQf j * adjointTemp S (gTilde t x) + dJf j := rfl

/-- Pointwise thermal adjoint Boltzmann residual corresponding to the coefficient of `δg_j` in
`δJ_O + δR_O`. -/
noncomputable def adjointThermalResidual {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εg dx : ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dGg : Fin d → Fin Q → ℝ) (dQg dJg : Fin Q → ℝ)
    (fTilde gTilde : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) : ℝ :=
  -Sh * deriv (fun s ↦ gTilde s x j) t -
    ∑ α : Fin d, S.vel j α * coordPartial (fun y ↦ gTilde t y j) α x +
    εg⁻¹ * (gTilde t x j - adjointThermalEq (adjointTemp S (gTilde t x)) u
      (fun y ↦ adjointHeatFlux S (gTilde t y)) B dx x) -
    3 * dx * ∑ α : Fin d, dGg α j * adjointVelocity S (fTilde t x) α -
    dx * dQg j * adjointTemp S (gTilde t x) + dJg j

theorem adjointThermalResidual_def {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εg dx : ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dGg : Fin d → Fin Q → ℝ) (dQg dJg : Fin Q → ℝ)
    (fTilde gTilde : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointThermalResidual S Sh εg dx B u dGg dQg dJg fTilde gTilde t x j =
      -Sh * deriv (fun s ↦ gTilde s x j) t -
        ∑ α : Fin d, S.vel j α * coordPartial (fun y ↦ gTilde t y j) α x +
        εg⁻¹ * (gTilde t x j - adjointThermalEq (adjointTemp S (gTilde t x)) u
          (fun y ↦ adjointHeatFlux S (gTilde t y)) B dx x) -
        3 * dx * ∑ α : Fin d, dGg α j * adjointVelocity S (fTilde t x) α -
        dx * dQg j * adjointTemp S (gTilde t x) + dJg j := rfl

/-- Pointwise interior design sensitivity integrand `∂J_O/∂γ + 3 Δx (∂α_γ/∂γ) ⟨u, ũ⟩ -
3 Δx ⟨∂G/∂γ, ũ⟩ - ε_g⁻¹ Δx (∂B_γ/∂γ) ⟨∇T, q̃⟩ - Δx (∂Q/∂γ) T̃`. -/
noncomputable def sensitivityIntegrand {d Q : ℕ} (S : LatticeStencil d Q)
    (dx εg dJγ dαγ dBγ dQγ : ℝ) (u gradT dGγ : EuclideanSpace ℝ (Fin d))
    (fTilde gTilde : Fin Q → ℝ) : ℝ :=
  dJγ + 3 * dx * dαγ * ⟪u, adjointVelocity S fTilde⟫_ℝ -
    3 * dx * ⟪dGγ, adjointVelocity S fTilde⟫_ℝ -
    εg⁻¹ * dx * dBγ * ⟪gradT, adjointHeatFlux S gTilde⟫_ℝ -
    dx * dQγ * adjointTemp S gTilde

theorem sensitivityIntegrand_def {d Q : ℕ} (S : LatticeStencil d Q)
    (dx εg dJγ dαγ dBγ dQγ : ℝ) (u gradT dGγ : EuclideanSpace ℝ (Fin d))
    (fTilde gTilde : Fin Q → ℝ) :
    sensitivityIntegrand S dx εg dJγ dαγ dBγ dQγ u gradT dGγ fTilde gTilde =
      dJγ + 3 * dx * dαγ * ⟪u, adjointVelocity S fTilde⟫_ℝ -
        3 * dx * ⟪dGγ, adjointVelocity S fTilde⟫_ℝ -
        εg⁻¹ * dx * dBγ * ⟪gradT, adjointHeatFlux S gTilde⟫_ℝ -
        dx * dQγ * adjointTemp S gTilde := rfl

private lemma deriv_timeFlux_eq {d Q : ℕ} (Sh : ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ fTilde s x i) t)
    (hδfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ δf s x i) t)
    (hgT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ gTilde s x i) t)
    (hδgT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ δg s x i) t) :
    deriv (fun s ↦ timeFlux Sh fTilde gTilde δf δg s x) t =
      deriv (fun s ↦ ∑ i : Fin Q, Sh * fTilde s x i * δf s x i) t +
        deriv (fun s ↦ ∑ i : Fin Q, Sh * gTilde s x i * δg s x i) t := by
  have h1 : DifferentiableAt ℝ (fun s ↦ ∑ i : Fin Q, Sh * fTilde s x i * δf s x i) t :=
    DifferentiableAt.fun_sum fun i _ ↦ ((hfT i).const_mul Sh).mul (hδfT i)
  have h2 : DifferentiableAt ℝ (fun s ↦ ∑ i : Fin Q, Sh * gTilde s x i * δg s x i) t :=
    DifferentiableAt.fun_sum fun i _ ↦ ((hgT i).const_mul Sh).mul (hδgT i)
  have hfn : (fun s ↦ timeFlux Sh fTilde gTilde δf δg s x) =
      fun s ↦ (∑ i : Fin Q, Sh * fTilde s x i * δf s x i) +
        (∑ i : Fin Q, Sh * gTilde s x i * δg s x i) := by
    ext s; rw [timeFlux_def]
  rw [hfn, deriv_fun_add h1 h2]

private lemma sum_coordPartial_spatialFlux_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (dx A εf εg : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ fTilde y i) x)
    (hδfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δf y i) x)
    (hgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ gTilde y i) x)
    (hδgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δg y i) x)
    (hB : DifferentiableAt ℝ B x) :
    ∑ α : Fin d, coordPartial
        (fun y ↦ spatialFlux S B fTilde gTilde δf δg dx A εf εg y α) α x =
      (∑ α : Fin d, coordPartial (fun y ↦ ∑ i : Fin Q, S.vel i α * fTilde y i * δf y i) α x) -
        εf⁻¹ * dx * A * ∑ β : Fin d, coordPartial (fun y ↦ ∑ α : Fin d,
          (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
            deltaVelocity S (δf y) α) β x +
        (∑ α : Fin d, coordPartial (fun y ↦ ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i) α x) -
        εg⁻¹ * dx * spatialDiv (fun y ↦
          (B y * deltaTemp (δg y)) • adjointHeatFlux S (gTilde y)) x := by
  have hs := diffAt_adjointStress S hfX
  have hδu := hasCoordPartialsAt_deltaVel S hδfX
  have hδT := diffAt_deltaTemp hδgX
  have hq := hasCoordPartialsAt_adjHeatFlux S hgX
  have hterm : ∀ α : Fin d,
      coordPartial (fun y ↦ spatialFlux S B fTilde gTilde δf δg dx A εf εg y α) α x =
        coordPartial (fun y ↦ ∑ i : Fin Q, S.vel i α * fTilde y i * δf y i) α x -
        εf⁻¹ * dx * A * coordPartial (fun y ↦ ∑ β : Fin d,
          (adjointStress S (fTilde y) β α + adjointStress S (fTilde y) α β) *
            deltaVelocity S (δf y) β) α x +
        coordPartial (fun y ↦ ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i) α x -
        εg⁻¹ * dx * coordPartial (fun y ↦
          ((B y * deltaTemp (δg y)) • adjointHeatFlux S (gTilde y)) α) α x := by
    intro α
    have d1 : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin Q, S.vel i α * fTilde y i * δf y i) x :=
      DifferentiableAt.fun_sum fun i _ ↦ ((hfX i).const_mul (S.vel i α)).mul (hδfX i)
    have d2a : DifferentiableAt ℝ (fun y ↦ ∑ β : Fin d,
        (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
          deltaVelocity S (δf y) β) x :=
      DifferentiableAt.fun_sum fun β _ ↦ ((hs α β).add (hs β α)).mul (hδu β)
    have d2b : DifferentiableAt ℝ (fun y ↦ ∑ β : Fin d,
        (adjointStress S (fTilde y) β α + adjointStress S (fTilde y) α β) *
          deltaVelocity S (δf y) β) x :=
      DifferentiableAt.fun_sum fun β _ ↦ ((hs β α).add (hs α β)).mul (hδu β)
    have d2 : DifferentiableAt ℝ (fun y ↦ εf⁻¹ * dx * A * ∑ β : Fin d,
        (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
          deltaVelocity S (δf y) β) x := d2a.const_mul _
    have d3 : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i) x :=
      DifferentiableAt.fun_sum fun i _ ↦ ((hgX i).const_mul (S.vel i α)).mul (hδgX i)
    have d4a : DifferentiableAt ℝ
        (fun y ↦ B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α) x :=
      (hB.mul hδT).mul (hq α)
    have d4b : DifferentiableAt ℝ
        (fun y ↦ ((B y * deltaTemp (δg y)) • adjointHeatFlux S (gTilde y)) α) x := d4a
    have d4 : DifferentiableAt ℝ
        (fun y ↦ εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α) x := by
      have h4eq : (fun y ↦ εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α) =
          fun y ↦ (εg⁻¹ * dx) * (B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α) :=
        funext fun y ↦ by ring
      rw [h4eq]; exact d4a.const_mul _
    have hfn : (fun y ↦ spatialFlux S B fTilde gTilde δf δg dx A εf εg y α) =
        fun y ↦ ((∑ i : Fin Q, S.vel i α * fTilde y i * δf y i) -
          εf⁻¹ * dx * A * ∑ β : Fin d,
            (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
              deltaVelocity S (δf y) β +
          (∑ i : Fin Q, S.vel i α * gTilde y i * δg y i)) -
          εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α := by
      ext y; rw [spatialFlux_apply]
    have hsym : (fun y ↦ ∑ β : Fin d,
          (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
            deltaVelocity S (δf y) β) =
        fun y ↦ ∑ β : Fin d,
          (adjointStress S (fTilde y) β α + adjointStress S (fTilde y) α β) *
            deltaVelocity S (δf y) β := by
      ext y; exact Finset.sum_congr rfl fun β _ ↦ by ring
    have hqeq : (fun y ↦ εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α) =
        fun y ↦ (εg⁻¹ * dx) * ((B y * deltaTemp (δg y)) • adjointHeatFlux S (gTilde y)) α := by
      ext y; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hfn,
      coordPartial_sub (φ := fun y ↦ (∑ i : Fin Q, S.vel i α * fTilde y i * δf y i) -
          εf⁻¹ * dx * A * ∑ β : Fin d,
            (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
              deltaVelocity S (δf y) β + ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i)
        (ψ := fun y ↦ εg⁻¹ * dx * B y * deltaTemp (δg y) * adjointHeatFlux S (gTilde y) α)
        α ((d1.sub d2).add d3) d4,
      coordPartial_add (φ := fun y ↦ (∑ i : Fin Q, S.vel i α * fTilde y i * δf y i) -
          εf⁻¹ * dx * A * ∑ β : Fin d,
            (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
              deltaVelocity S (δf y) β)
        (ψ := fun y ↦ ∑ i : Fin Q, S.vel i α * gTilde y i * δg y i) α (d1.sub d2) d3,
      coordPartial_sub (φ := fun y ↦ ∑ i : Fin Q, S.vel i α * fTilde y i * δf y i)
        (ψ := fun y ↦ εf⁻¹ * dx * A * ∑ β : Fin d,
          (adjointStress S (fTilde y) α β + adjointStress S (fTilde y) β α) *
            deltaVelocity S (δf y) β) α d1 d2]
    rw [coordPartial_const_mul (εf⁻¹ * dx * A) α d2a, hsym, hqeq,
      coordPartial_const_mul (εg⁻¹ * dx) α d4b]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← spatialDiv_def]

/-- **Master pointwise first-variation theorem**: the sum of the interior objective variation
`δJ_O` and the interior Boltzmann Lagrangian variation `δR_O` decomposes identically into the
space-time divergence `∂_t(timeFlux) + ∑ α, ∂_α(spatialFlux_α)`, the adjoint Boltzmann
residuals paired with `(δf_j, δg_j)`, and `sensitivityIntegrand * δγ`. -/
theorem lagrangian_interior_variation_identity {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εf εg dx A αBrink dαγ T dJγ dBγ dQγ δγ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (u gradT dGγ : EuclideanSpace ℝ (Fin d))
    (dGf dGg : Fin d → Fin Q → ℝ) (dQf dQg dJf dJg : Fin Q → ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ fTilde s x i) t)
    (hδfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ δf s x i) t)
    (hfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ fTilde t y i) x)
    (hδfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δf t y i) x)
    (hgT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ gTilde s x i) t)
    (hδgT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ δg s x i) t)
    (hgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ gTilde t y i) x)
    (hδgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δg t y i) x)
    (hB : DifferentiableAt ℝ B x) :
    interiorObjVariation dJγ dJf dJg (δf t x) (δg t x) δγ +
      interiorBoltzmannVariation S Sh εf εg dx A αBrink dαγ T dBγ dQγ δγ B u gradT dGγ
        dGf dGg dQf dQg fTilde gTilde δf δg t x =
      deriv (fun s ↦ timeFlux Sh fTilde gTilde δf δg s x) t +
        ∑ α : Fin d, coordPartial
          (fun y ↦ spatialFlux S B (fTilde t) (gTilde t) (δf t) (δg t) dx A εf εg y α) α x +
        ∑ j : Fin Q, adjointHydroResidual S Sh εf εg dx A αBrink T u dGf dQf dJf
          fTilde gTilde t x j * δf t x j +
        ∑ j : Fin Q, adjointThermalResidual S Sh εg dx B u dGg dQg dJg
          fTilde gTilde t x j * δg t x j +
        sensitivityIntegrand S dx εg dJγ dαγ dBγ dQγ u gradT dGγ
          (fTilde t x) (gTilde t x) * δγ := by
  have hL_split :
      interiorBoltzmannVariation S Sh εf εg dx A αBrink dαγ T dBγ dQγ δγ B u gradT dGγ
          dGf dGg dQf dQg fTilde gTilde δf δg t x =
        (∑ i : Fin Q, fTilde t x i * (Sh * deriv (fun s ↦ δf s x i) t +
          ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δf t y i) α x)) +
        εf⁻¹ * (∑ i : Fin Q, fTilde t x i * δf t x i - ∑ i : Fin Q, fTilde t x i *
          lksHydroEqVariation S u (δf t x)
            (fun α β ↦ coordPartial (fun y ↦ deltaVelocity S (δf t y) α) β x) dx A i) +
        (∑ i : Fin Q, fTilde t x i * (3 * dx * S.weight i *
          ∑ α : Fin d, S.vel i α * (dαγ * δγ * u α + αBrink * deltaVelocity S (δf t x) α))) +
        (∑ i : Fin Q, fTilde t x i * (-3 * dx * S.weight i * ∑ α : Fin d, S.vel i α *
          (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf t x j + ∑ j : Fin Q, dGg α j * δg t x j))) +
        (∑ i : Fin Q, gTilde t x i * (Sh * deriv (fun s ↦ δg s x i) t +
          ∑ α : Fin d, S.vel i α * coordPartial (fun y ↦ δg t y i) α x)) +
        εg⁻¹ * (∑ i : Fin Q, gTilde t x i * δg t x i - ∑ i : Fin Q, gTilde t x i *
          lksThermalEqVariation S T (deltaTemp (δg t x)) u gradT
            (spatialGrad (fun y ↦ deltaTemp (δg t y)) x) (δf t x) dx (B x) (dBγ * δγ) i) +
        (∑ i : Fin Q, gTilde t x i * (-dx * S.weight i *
          (dQγ * δγ + ∑ j : Fin Q, dQf j * δf t x j + ∑ j : Fin Q, dQg j * δg t x j))) := by
    rw [interiorBoltzmannVariation_def]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hf_ε : (∑ i : Fin Q, fTilde t x i * (εf⁻¹ * (δf t x i - lksHydroEqVariation S u (δf t x)
          (fun α β ↦ coordPartial (fun y ↦ deltaVelocity S (δf t y) α) β x) dx A i))) =
        εf⁻¹ * (∑ i : Fin Q, fTilde t x i * δf t x i - ∑ i : Fin Q, fTilde t x i *
          lksHydroEqVariation S u (δf t x)
            (fun α β ↦ coordPartial (fun y ↦ deltaVelocity S (δf t y) α) β x) dx A i) := by
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hg_ε : (∑ i : Fin Q, gTilde t x i * (εg⁻¹ * (δg t x i -
          lksThermalEqVariation S T (deltaTemp (δg t x)) u gradT
            (spatialGrad (fun y ↦ deltaTemp (δg t y)) x) (δf t x) dx (B x) (dBγ * δγ) i))) =
        εg⁻¹ * (∑ i : Fin Q, gTilde t x i * δg t x i - ∑ i : Fin Q, gTilde t x i *
          lksThermalEqVariation S T (deltaTemp (δg t x)) u gradT
            (spatialGrad (fun y ↦ deltaTemp (δg t y)) x) (δf t x) dx (B x) (dBγ * δγ) i) := by
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hf_neg : (∑ i : Fin Q, fTilde t x i * (3 * dx * S.weight i * ∑ α : Fin d, S.vel i α *
          (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf t x j + ∑ j : Fin Q, dGg α j * δg t x j))) =
        -(∑ i : Fin Q, fTilde t x i * (-3 * dx * S.weight i * ∑ α : Fin d, S.vel i α *
          (dGγ α * δγ + ∑ j : Fin Q, dGf α j * δf t x j + ∑ j : Fin Q, dGg α j * δg t x j))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hg_neg : (∑ i : Fin Q, gTilde t x i * (dx * S.weight i *
          (dQγ * δγ + ∑ j : Fin Q, dQf j * δf t x j + ∑ j : Fin Q, dQg j * δg t x j))) =
        -(∑ i : Fin Q, gTilde t x i * (-dx * S.weight i *
          (dQγ * δγ + ∑ j : Fin Q, dQf j * δf t x j + ∑ j : Fin Q, dQg j * δg t x j))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [mul_sub, Finset.sum_sub_distrib] at hf_ε hg_ε
    simp only [mul_add, Finset.sum_add_distrib] at hf_neg hg_neg
    rw [hf_ε, hg_ε, hf_neg, hg_neg]
    ring
  have hadjF : εf⁻¹ * (∑ i : Fin Q, fTilde t x i * δf t x i -
        ∑ i : Fin Q, fTilde t x i * lksHydroEqVariation S u (δf t x)
          (fun α β ↦ coordPartial (fun y ↦ deltaVelocity S (δf t y) α) β x) dx A i) =
      -(εf⁻¹ * dx * A * ∑ β : Fin d, coordPartial (fun y ↦ ∑ α : Fin d,
          (adjointStress S (fTilde t y) α β + adjointStress S (fTilde t y) β α) *
            deltaVelocity S (δf t y) α) β x) +
        ∑ j : Fin Q, (εf⁻¹ * (fTilde t x j - adjointHydroEq S (adjointDensity S (fTilde t x))
          (adjointVelocity S (fTilde t x)) u (fun y ↦ adjointStress S (fTilde t y)) dx A x j)) *
          δf t x j := by
    rw [sum_adjoint_mul_lksHydroEqVariation,
      sum_adjointStress_mul_coordPartial_eq (diffAt_adjointStress S hfX)
        (hasCoordPartialsAt_deltaVel S hδfX)]
    have hmul : εf⁻¹ * (∑ i : Fin Q, fTilde t x i * δf t x i -
          (∑ j : Fin Q, adjointHydroEqAlg S (fTilde t x) u j * δf t x j +
            dx * A * (∑ β : Fin d, coordPartial (fun y ↦ ∑ α : Fin d,
              (adjointStress S (fTilde t y) α β + adjointStress S (fTilde t y) β α) *
                deltaVelocity S (δf t y) α) β x -
              ∑ α : Fin d, (∑ β : Fin d, coordPartial (fun y ↦
                adjointStress S (fTilde t y) α β + adjointStress S (fTilde t y) β α) β x) *
                deltaVelocity S (δf t x) α))) =
        -(εf⁻¹ * dx * A * ∑ β : Fin d, coordPartial (fun y ↦ ∑ α : Fin d,
            (adjointStress S (fTilde t y) α β + adjointStress S (fTilde t y) β α) *
              deltaVelocity S (δf t y) α) β x) +
          (εf⁻¹ * ∑ j : Fin Q, fTilde t x j * δf t x j -
            εf⁻¹ * ∑ j : Fin Q, adjointHydroEqAlg S (fTilde t x) u j * δf t x j +
            -εf⁻¹ * (dx * A * (-∑ α : Fin d, (∑ β : Fin d, coordPartial (fun y ↦
              adjointStress S (fTilde t y) α β + adjointStress S (fTilde t y) β α) β x) *
              deltaVelocity S (δf t x) α))) := by ring
    rw [hmul, interior_adjointStress_pairing_eq]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjointHydroEq_adjointMoments_eq_sub]
    ring
  have hadjG : εg⁻¹ * (∑ i : Fin Q, gTilde t x i * δg t x i -
        ∑ i : Fin Q, gTilde t x i * lksThermalEqVariation S T (deltaTemp (δg t x)) u gradT
          (spatialGrad (fun y ↦ deltaTemp (δg t y)) x) (δf t x) dx (B x) (dBγ * δγ) i) =
      -(εg⁻¹ * dx * spatialDiv (fun y ↦
          (B y * deltaTemp (δg t y)) • adjointHeatFlux S (gTilde t y)) x) +
        ∑ j : Fin Q, (εg⁻¹ * (gTilde t x j - adjointThermalEq (adjointTemp S (gTilde t x)) u
          (fun y ↦ adjointHeatFlux S (gTilde t y)) B dx x)) * δg t x j +
        ∑ j : Fin Q, (-3 * εg⁻¹ * T * ⟪adjointHeatFlux S (gTilde t x), S.vel j⟫_ℝ) * δf t x j +
        (-εg⁻¹ * dx * dBγ * ⟪gradT, adjointHeatFlux S (gTilde t x)⟫_ℝ) * δγ := by
    have hprod := thermalDiffusivity_adjointHeatFlux_product_rule hB
      (diffAt_deltaTemp hδgX) (hasCoordPartialsAt_adjHeatFlux S hgX)
    rw [sum_adjoint_mul_lksThermalEqVariation, mul_assoc dx (B x), hprod]
    have hT : (adjointTemp S (gTilde t x) + 3 * ⟪adjointHeatFlux S (gTilde t x), u⟫_ℝ) *
          deltaTemp (δg t x) -
        dx * (B x * spatialDiv (fun y ↦ adjointHeatFlux S (gTilde t y)) x +
          ⟪spatialGrad B x, adjointHeatFlux S (gTilde t x)⟫_ℝ) * deltaTemp (δg t x) =
        adjointThermalEq (adjointTemp S (gTilde t x)) u
          (fun y ↦ adjointHeatFlux S (gTilde t y)) B dx x * deltaTemp (δg t x) := by
      rw [← thermal_adjoint_interior_pairing_eq (adjointTemp S (gTilde t x)) u
        (fun y ↦ adjointHeatFlux S (gTilde t y)) B dx x]
      ring
    have hmul : εg⁻¹ * (∑ i : Fin Q, gTilde t x i * δg t x i -
          ((adjointTemp S (gTilde t x) + 3 * ⟪adjointHeatFlux S (gTilde t x), u⟫_ℝ) *
            deltaTemp (δg t x) +
            3 * T * ∑ j : Fin Q, ⟪adjointHeatFlux S (gTilde t x), S.vel j⟫_ℝ * δf t x j +
            dx * (spatialDiv (fun y ↦ (B y * deltaTemp (δg t y)) • adjointHeatFlux S (gTilde t y))
              x - (B x * spatialDiv (fun y ↦ adjointHeatFlux S (gTilde t y)) x +
              ⟪spatialGrad B x, adjointHeatFlux S (gTilde t x)⟫_ℝ) * deltaTemp (δg t x)) +
            dx * (dBγ * δγ) * ⟪adjointHeatFlux S (gTilde t x), gradT⟫_ℝ)) =
        -(εg⁻¹ * dx * spatialDiv (fun y ↦
            (B y * deltaTemp (δg t y)) • adjointHeatFlux S (gTilde t y)) x) +
          (εg⁻¹ * ∑ j : Fin Q, gTilde t x j * δg t x j -
            εg⁻¹ * ((adjointTemp S (gTilde t x) + 3 * ⟪adjointHeatFlux S (gTilde t x), u⟫_ℝ) *
              deltaTemp (δg t x) -
              dx * (B x * spatialDiv (fun y ↦ adjointHeatFlux S (gTilde t y)) x +
                ⟪spatialGrad B x, adjointHeatFlux S (gTilde t x)⟫_ℝ) * deltaTemp (δg t x))) +
          (-3 * εg⁻¹ * T) *
            ∑ j : Fin Q, ⟪adjointHeatFlux S (gTilde t x), S.vel j⟫_ℝ * δf t x j +
          (-εg⁻¹ * dx * dBγ * ⟪gradT, adjointHeatFlux S (gTilde t x)⟫_ℝ) * δγ := by
      rw [real_inner_comm (adjointHeatFlux S (gTilde t x)) gradT]; ring
    rw [hmul, hT, deltaTemp_def, Finset.mul_sum]
    congr 1
    congr 1
    · congr 1
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL_split, spacetime_transport_ibp S Sh fTilde δf t x hfT hδfT hfX hδfX,
    spacetime_transport_ibp S Sh gTilde δg t x hgT hδgT hgX hδgX, hadjF, hadjG,
    sum_adjoint_mul_brinkmanVariation, sum_adjoint_mul_bodyForceVariation,
    sum_adjoint_mul_heatSourceVariation,
    deriv_timeFlux_eq Sh fTilde gTilde δf δg t x hfT hδfT hgT hδgT,
    sum_coordPartial_spatialFlux_eq S B (fTilde t) (gTilde t) (δf t) (δg t) dx A εf εg x
      hfX hδfX hgX hδgX hB,
    interiorObjVariation_def, sensitivityIntegrand_def]
  have hsumF : (∑ j : Fin Q, adjointHydroResidual S Sh εf εg dx A αBrink T u dGf dQf dJf
        fTilde gTilde t x j * δf t x j) =
      ∑ j : Fin Q, (dJf j * δf t x j +
        (-Sh * deriv (fun s ↦ fTilde s x j) t -
          ∑ α : Fin d, S.vel j α * coordPartial (fun y ↦ fTilde t y j) α x) * δf t x j +
        εf⁻¹ * (fTilde t x j - adjointHydroEq S (adjointDensity S (fTilde t x))
          (adjointVelocity S (fTilde t x)) u (fun y ↦ adjointStress S (fTilde t y)) dx A x j) *
          δf t x j +
        (3 * dx * αBrink * ⟪S.vel j, adjointVelocity S (fTilde t x)⟫_ℝ) * δf t x j +
        (-3 * εg⁻¹ * T * ⟪adjointHeatFlux S (gTilde t x), S.vel j⟫_ℝ) * δf t x j +
        (-3 * dx * ∑ α : Fin d, dGf α j * adjointVelocity S (fTilde t x) α) * δf t x j +
        (-dx * dQf j * adjointTemp S (gTilde t x)) * δf t x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjointHydroResidual_def]; ring
  have hsumG : (∑ j : Fin Q, adjointThermalResidual S Sh εg dx B u dGg dQg dJg
        fTilde gTilde t x j * δg t x j) =
      ∑ j : Fin Q, (dJg j * δg t x j +
        (-Sh * deriv (fun s ↦ gTilde s x j) t -
          ∑ α : Fin d, S.vel j α * coordPartial (fun y ↦ gTilde t y j) α x) * δg t x j +
        εg⁻¹ * (gTilde t x j - adjointThermalEq (adjointTemp S (gTilde t x)) u
          (fun y ↦ adjointHeatFlux S (gTilde t y)) B dx x) * δg t x j +
        (-3 * dx * ∑ α : Fin d, dGg α j * adjointVelocity S (fTilde t x) α) * δg t x j +
        (-dx * dQg j * adjointTemp S (gTilde t x)) * δg t x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjointThermalResidual_def]; ring
  rw [hsumF, hsumG]
  simp only [Finset.sum_add_distrib]
  ring

/-- **Pointwise interior sensitivity extraction**: when both `adjointHydroResidual` and
`adjointThermalResidual` vanish identically across `j : Fin Q`, the interior variation minus
the exact time-derivative and spatial-divergence flux terms equals `sensitivityIntegrand * δγ`. -/
theorem sensitivity_eq_of_adjoint_eq_zero {d Q : ℕ} (S : LatticeStencil d Q)
    (Sh εf εg dx A αBrink dαγ T dJγ dBγ dQγ δγ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (u gradT dGγ : EuclideanSpace ℝ (Fin d))
    (dGf dGg : Fin d → Fin Q → ℝ) (dQf dQg dJf dJg : Fin Q → ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ fTilde s x i) t)
    (hδfT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ δf s x i) t)
    (hfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ fTilde t y i) x)
    (hδfX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δf t y i) x)
    (hgT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ gTilde s x i) t)
    (hδgT : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ δg s x i) t)
    (hgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ gTilde t y i) x)
    (hδgX : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ δg t y i) x)
    (hB : DifferentiableAt ℝ B x)
    (hF : ∀ j : Fin Q, adjointHydroResidual S Sh εf εg dx A αBrink T u dGf dQf dJf
      fTilde gTilde t x j = 0)
    (hG : ∀ j : Fin Q, adjointThermalResidual S Sh εg dx B u dGg dQg dJg
      fTilde gTilde t x j = 0) :
    (interiorObjVariation dJγ dJf dJg (δf t x) (δg t x) δγ +
      interiorBoltzmannVariation S Sh εf εg dx A αBrink dαγ T dBγ dQγ δγ B u gradT dGγ
        dGf dGg dQf dQg fTilde gTilde δf δg t x) -
      (deriv (fun s ↦ timeFlux Sh fTilde gTilde δf δg s x) t +
        ∑ α : Fin d, coordPartial
          (fun y ↦ spatialFlux S B (fTilde t) (gTilde t) (δf t) (δg t) dx A εf εg y α) α x) =
      sensitivityIntegrand S dx εg dJγ dαγ dBγ dQγ u gradT dGγ
        (fTilde t x) (gTilde t x) * δγ := by
  have hid := lagrangian_interior_variation_identity S Sh εf εg dx A αBrink dαγ T dJγ dBγ dQγ δγ
    B u gradT dGγ dGf dGg dQf dQg dJf dJg fTilde gTilde δf δg t x
    hfT hδfT hfX hδfX hgT hδgT hgX hδgX hB
  simp only [hF, hG, zero_mul, Finset.sum_const_zero, add_zero] at hid
  linarith

/-- **Integrated temporal boundary flux cancellation**: integrating `∂_t(timeFlux(s, x))` over
`[t₀, t₁]` yields `0` whenever the terminal adjoint boundary conditions `f̃(t₁, x) = 0`,
`g̃(t₁, x) = 0` (Eqs. `eq:afinitial`–`eq:aginitial`) and zero initial variations `δf(t₀, x) = 0`,
`δg(t₀, x) = 0` hold. -/
theorem intervalIntegral_deriv_timeFlux_eq_zero {d Q : ℕ} (Sh : ℝ)
    (fTilde gTilde δf δg : ℝ → EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    {t₀ t₁ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf₁ : ∀ i : Fin Q, fTilde t₁ x i = 0)
    (hg₁ : ∀ i : Fin Q, gTilde t₁ x i = 0)
    (hδf₀ : ∀ i : Fin Q, δf t₀ x i = 0)
    (hδg₀ : ∀ i : Fin Q, δg t₀ x i = 0)
    (hdiff : ∀ s ∈ Set.uIcc t₀ t₁,
      DifferentiableAt ℝ (fun τ ↦ timeFlux Sh fTilde gTilde δf δg τ x) s)
    (hint : IntervalIntegrable
      (fun s ↦ deriv (fun τ ↦ timeFlux Sh fTilde gTilde δf δg τ x) s)
      MeasureTheory.volume t₀ t₁) :
    (∫ s in t₀..t₁, deriv (fun τ ↦ timeFlux Sh fTilde gTilde δf δg τ x) s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ (hdiff s hs).hasDerivAt) hint,
    timeFlux_eq_zero_of_adjoint_eq_zero Sh fTilde gTilde δf δg hf₁ hg₁,
    timeFlux_eq_zero_of_delta_eq_zero Sh fTilde gTilde δf δg hδf₀ hδg₀, sub_zero]

end InteriorVariationalIdentities

end Papers.arxiv_2411_03090

end
