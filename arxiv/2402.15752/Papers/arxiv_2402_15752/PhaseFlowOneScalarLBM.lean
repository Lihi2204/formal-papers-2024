module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baihui Chen, Chengjie Zhan, Zhenhua Chai,
   Baochang Shi, "A phase-field-based lattice Boltzmann method for two-phase flows with the
   interfacial mass/heat transfer", arXiv:2402.15752 (v1), https://arxiv.org/abs/2402.15752v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.DiscreteVelocityLattice
public import Papers.arxiv_2402_15752.GoverningEquations
public import Papers.arxiv_2402_15752.TransportEquations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice Boltzmann Models for Phase Field, Flow Field, and One-Scalar Transport

Formalizes Sections 3.1, 3.2, and 3.4 (lines 213–272 and 365–390) of `arXiv:2402.15752v1`:

1. **Section 3.1 (Phase-field LB model, Eqs. 216–234)**: equilibrium distribution
   $f_i^{\mathrm{eq}}$, source distribution $F_i$, BGK evolution step `phaseFieldStep`,
   zeroth/first/second velocity moments, BGK moment residuals, and mobility
   $M = \delta t(\tau_f - 1/2) c_s^2$.
2. **Section 3.2 (Flow-field LB model, Eqs. 240–271)**: equilibrium distribution
   $g_i^{\mathrm{eq}}$ with quadratic velocity weight $s_i(\mathbf{u})$, force distribution
   $G_i$, BGK evolution step `flowFieldStep`, macroscopic velocity and non-equilibrium pressure
   recovery formulas (`recoverFlowVelocity_of_moment`, `recoverFlowPressure_of_moment`,
   Eqs. 263–266), `D2Q9` instantiation, and dynamic viscosity
   $\mu = \rho \delta t(\tau_g - 1/2) c_s^2$.
3. **Section 3.4 (One-scalar LB model, Eqs. 368–389)**: equilibrium distribution
   $h_{3,i}^{\mathrm{eq}}$ with jump factor $K_{\mathrm{eff}}$, source distribution $H_{3,i}$,
   BGK evolution step `oneScalarStep`, zeroth/first/second velocity moments recovering $c$,
   $c\mathbf{u}$, and $c_s^2 (c / K_{\mathrm{eff}}) \mathbf{I}$, and effective diffusivity
   $D_{\mathrm{eff}} = \delta t(\tau_{h_3} - 1/2) c_s^2$.

## Main declarations

- `Papers.arxiv_2402_15752.phaseFieldEq`, `phaseFieldSource`, `phaseFieldStep`,
  `phaseFieldMobility`, `phaseFieldStep_zeroth_moment_residual`,
  `phaseFieldStep_first_moment_residual`: phase-field LB model and moment identities.
- `Papers.arxiv_2402_15752.flowFieldEq`, `flowForceSource`, `flowFieldStep`,
  `flowDynamicViscosity`, `recoverFlowVelocity_of_moment`, `recoverFlowPressure_of_moment`,
  `recoverFlowPressure_d2q9`: incompressible Navier–Stokes LB model and moment recovery.
- `Papers.arxiv_2402_15752.oneScalarEq`, `oneScalarSource`, `oneScalarStep`,
  `oneScalarEffectiveDiffusivity`, `sum_oneScalarEq_mul_vel_coord`: consistent one-scalar LB
  model and non-Fickian second moment recovering $\nabla(c / K_{\mathrm{eff}})$.

## Source correspondence

- `document.tex`: Sections 3.1 (lines 213–235), 3.2
  (lines 237–272), and 3.4 (lines 365–390) of `arXiv:2402.15752v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15752

open NumericalAnalysis.FiniteVolume

section PhaseFlowOneScalar

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-! ### Section 3.1: Lattice Boltzmann model for phase field -/

/-- Phase-field equilibrium distribution function
$f_i^{\mathrm{eq}} = \omega_i \phi (1 + \frac{\mathbf{c}_i \cdot \mathbf{u}}{c_s^2})$
in Eq. (220). -/
noncomputable def phaseFieldEq (φ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  linearEquilibrium L φ (φ • u) i

/-- Unfolding lemma for `phaseFieldEq`. -/
theorem phaseFieldEq_def (φ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phaseFieldEq L φ u i = linearEquilibrium L φ (φ • u) i :=
  rfl

/-- Phase-field source distribution function
$F_i = \omega_i \left[\frac{\mathbf{c}_i \cdot \partial_t(\phi\mathbf{u})}{c_s^2}
+ \mathbf{c}_i \cdot \frac{4\phi(1-\phi)}{W}\mathbf{n}\right]$ in Eq. (224). -/
noncomputable def phaseFieldSource (dtPhiU n : EuclideanSpace ℝ (Fin d)) (W φ : ℝ) (i : ι) : ℝ :=
  L.weight i * (inner ℝ (L.vel i) dtPhiU / L.soundSpeed ^ 2 +
    inner ℝ (L.vel i) (((4 * φ * (1 - φ)) / W) • n))

/-- Unfolding lemma for `phaseFieldSource`. -/
theorem phaseFieldSource_def (dtPhiU n : EuclideanSpace ℝ (Fin d)) (W φ : ℝ) (i : ι) :
    phaseFieldSource L dtPhiU n W φ i =
      L.weight i * (inner ℝ (L.vel i) dtPhiU / L.soundSpeed ^ 2 +
        inner ℝ (L.vel i) (((4 * φ * (1 - φ)) / W) • n)) :=
  rfl

/-- Phase-field LB evolution update (Eq. 216). -/
noncomputable def phaseFieldStep (τf δt f φ : ℝ) (u dtPhiU n : EuclideanSpace ℝ (Fin d))
    (W : ℝ) (i : ι) : ℝ :=
  bgkCollisionStep τf δt f (phaseFieldEq L φ u i) (phaseFieldSource L dtPhiU n W φ i) 0

/-- Unfolding lemma for `phaseFieldStep`. -/
theorem phaseFieldStep_def (τf δt f φ : ℝ) (u dtPhiU n : EuclideanSpace ℝ (Fin d))
    (W : ℝ) (i : ι) :
    phaseFieldStep L τf δt f φ u dtPhiU n W i =
      bgkCollisionStep τf δt f (phaseFieldEq L φ u i) (phaseFieldSource L dtPhiU n W φ i) 0 :=
  rfl

/-- Phase-field mobility $M = \delta t (\tau_f - 1/2) c_s^2$ in Eq. (234). -/
noncomputable def phaseFieldMobility (τf δt : ℝ) : ℝ :=
  bgkDiffusivity τf δt L.soundSpeed

/-- Unfolding lemma for `phaseFieldMobility`. -/
theorem phaseFieldMobility_def (τf δt : ℝ) :
    phaseFieldMobility L τf δt = bgkDiffusivity τf δt L.soundSpeed :=
  rfl

/-- Positivity of `phaseFieldMobility` when $\delta t > 0$ and $\tau_f > 1/2$. -/
theorem phaseFieldMobility_pos {τf δt : ℝ} (hδt : 0 < δt) (hτ : 1 / 2 < τf) :
    0 < phaseFieldMobility L τf δt :=
  bgkDiffusivity_pos hδt hτ L.soundSpeed_pos.ne'

@[simp]
theorem sum_phaseFieldEq (φ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phaseFieldEq L φ u i = φ :=
  sum_linearEquilibrium L φ (φ • u)

@[simp]
theorem sum_phaseFieldEq_smul_vel (φ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phaseFieldEq L φ u i • L.vel i = φ • u :=
  sum_linearEquilibrium_smul_vel L φ (φ • u)

@[simp]
theorem sum_phaseFieldEq_mul_vel_coord (φ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    ∑ i, phaseFieldEq L φ u i * L.vel i α * L.vel i β =
      if α = β then L.soundSpeed ^ 2 * φ else 0 :=
  sum_linearEquilibrium_mul_vel_coord L φ (φ • u) α β

/-- Zeroth moment of `phaseFieldSource` vanishes: $\sum_i F_i = 0$. -/
@[simp]
theorem sum_phaseFieldSource (dtPhiU n : EuclideanSpace ℝ (Fin d)) (W φ : ℝ) :
    ∑ i, phaseFieldSource L dtPhiU n W φ i = 0 := by
  have h1 : ∀ i, phaseFieldSource L dtPhiU n W φ i =
      (L.weight i * inner ℝ (L.vel i) dtPhiU) / L.soundSpeed ^ 2 +
      L.weight i * inner ℝ (L.vel i) (((4 * φ * (1 - φ)) / W) • n) := by
    intro i; rw [phaseFieldSource_def]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div,
    L.sum_weight_mul_inner, zero_div, add_zero]

/-- First velocity moment of `phaseFieldSource`:
$\sum_i \mathbf{c}_i F_i = \partial_t(\phi \mathbf{u})
+ c_s^2 \frac{4\phi(1-\phi)}{W}\mathbf{n}$. -/
@[simp]
theorem sum_phaseFieldSource_smul_vel (dtPhiU n : EuclideanSpace ℝ (Fin d)) (W φ : ℝ) :
    ∑ i, phaseFieldSource L dtPhiU n W φ i • L.vel i =
      dtPhiU + (L.soundSpeed ^ 2 * ((4 * φ * (1 - φ)) / W)) • n := by
  have h1 : ∀ i, phaseFieldSource L dtPhiU n W φ i • L.vel i =
      (1 / L.soundSpeed ^ 2) • ((L.weight i * inner ℝ (L.vel i) dtPhiU) • L.vel i) +
      (L.weight i * inner ℝ (L.vel i) (((4 * φ * (1 - φ)) / W) • n)) • L.vel i := by
    intro i
    ext α
    simp only [phaseFieldSource_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, L.sum_weight_mul_inner_smul,
    smul_smul, one_div_mul_cancel L.soundSpeed_sq_ne_zero, one_smul]

/-- Zeroth-moment difference quotient of `phaseFieldStep` (Eq. 216):
$\frac{1}{\delta t}\left(\sum_i f_i^{\mathrm{next}} - \sum_i f_i\right)
= -\frac{1}{\tau_f \delta t}\left(\sum_i f_i - \phi\right)$. -/
theorem phaseFieldStep_zeroth_moment_residual {τf δt φ W : ℝ}
    (hτ : τf ≠ 0) (hδt : δt ≠ 0) (f fNext : ι → ℝ)
    (u dtPhiU n : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, fNext i = phaseFieldStep L τf δt (f i) φ u dtPhiU n W i) :
    ((∑ i, fNext i) - ∑ i, f i) / δt =
      -(1 / (τf * δt)) * ((∑ i, f i) - φ) := by
  have hpt : ∀ i, (fNext i - f i) / δt =
      -(1 / (τf * δt)) * (f i - phaseFieldEq L φ u i) +
        (1 - 1 / (2 * τf)) * phaseFieldSource L dtPhiU n W φ i + 0 := by
    intro i
    exact bgkCollisionStep_eq_residual hτ hδt (hstep i)
  calc
    ((∑ i, fNext i) - ∑ i, f i) / δt
      = ∑ i, (fNext i - f i) / δt := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
    _ = ∑ i, (-(1 / (τf * δt)) * (f i - phaseFieldEq L φ u i) +
          (1 - 1 / (2 * τf)) * phaseFieldSource L dtPhiU n W φ i + 0) :=
          Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = -(1 / (τf * δt)) * ((∑ i, f i) - φ) := by
          simp only [add_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, sum_phaseFieldEq, sum_phaseFieldSource, mul_zero, add_zero]

/-- First-moment difference quotient of `phaseFieldStep` (Eq. 216):
$\frac{1}{\delta t}\left(\sum_i \mathbf{c}_i f_i^{\mathrm{next}} - \sum_i \mathbf{c}_i f_i\right)
= -\frac{1}{\tau_f \delta t}\left(\sum_i \mathbf{c}_i f_i - \phi \mathbf{u}\right)
+ \left(1 - \frac{1}{2\tau_f}\right)
\left(\partial_t(\phi \mathbf{u}) + c_s^2 \frac{4\phi(1-\phi)}{W}\mathbf{n}\right)$. -/
theorem phaseFieldStep_first_moment_residual {τf δt φ W : ℝ}
    (hτ : τf ≠ 0) (hδt : δt ≠ 0) (f fNext : ι → ℝ)
    (u dtPhiU n : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, fNext i = phaseFieldStep L τf δt (f i) φ u dtPhiU n W i) :
    (1 / δt) • ((∑ i, fNext i • L.vel i) - ∑ i, f i • L.vel i) =
      -(1 / (τf * δt)) • ((∑ i, f i • L.vel i) - φ • u) +
        (1 - 1 / (2 * τf)) • (dtPhiU + (L.soundSpeed ^ 2 * ((4 * φ * (1 - φ)) / W)) • n) := by
  have hpt : ∀ i, (fNext i - f i) / δt =
      -(1 / (τf * δt)) * (f i - phaseFieldEq L φ u i) +
        (1 - 1 / (2 * τf)) * phaseFieldSource L dtPhiU n W φ i := by
    intro i
    simpa only [add_zero] using bgkCollisionStep_eq_residual hτ hδt (hstep i)
  have hsum_eq : (1 / δt) • ((∑ i, fNext i • L.vel i) - ∑ i, f i • L.vel i) =
      ∑ i, ((fNext i - f i) / δt) • L.vel i := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, smul_smul]
    congr 1
    ring
  rw [hsum_eq]
  have hterm : ∀ i, ((fNext i - f i) / δt) • L.vel i =
      -(1 / (τf * δt)) • (f i • L.vel i - phaseFieldEq L φ u i • L.vel i) +
        (1 - 1 / (2 * τf)) • (phaseFieldSource L dtPhiU n W φ i • L.vel i) := by
    intro i
    rw [hpt i, add_smul, mul_sub, sub_smul, mul_smul, mul_smul, mul_smul, smul_sub]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_phaseFieldEq_smul_vel, sum_phaseFieldSource_smul_vel]

/-! ### Section 3.2: Lattice Boltzmann model for flow field -/

/-- Incompressible Navier–Stokes equilibrium distribution function $g_i^{\mathrm{eq}}$
(Eqs. 245–250):
$g_0^{\mathrm{eq}} = \frac{p}{c_s^2}(\omega_0 - 1) + \rho s_0(\mathbf{u})$ for $i = \mathrm{rest}$,
and $g_i^{\mathrm{eq}} = \frac{p}{c_s^2}\omega_i + \rho s_i(\mathbf{u})$
for $i \neq \mathrm{rest}$. -/
noncomputable def flowFieldEq [DecidableEq ι] (p ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i : ι) : ℝ :=
  if i = L.rest then
    (p / L.soundSpeed ^ 2) * (L.weight i - 1) + ρ * quadVelocityWeight L u i
  else
    (p / L.soundSpeed ^ 2) * L.weight i + ρ * quadVelocityWeight L u i

/-- Unfolding lemma for `flowFieldEq`. -/
theorem flowFieldEq_def [DecidableEq ι] (p ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) :
    flowFieldEq L p ρ u i =
      if i = L.rest then
        (p / L.soundSpeed ^ 2) * (L.weight i - 1) + ρ * quadVelocityWeight L u i
      else
        (p / L.soundSpeed ^ 2) * L.weight i + ρ * quadVelocityWeight L u i :=
  rfl

/-- Force distribution function $G_i$ for surface tension, gravity, and density-gradient
coupling (Eq. 258):
$G_i = \omega_i \left[\frac{\mathbf{c}_i \cdot (\mu_\phi \nabla\phi + \mathbf{G})}{c_s^2}
+ \frac{(\rho_1 - \rho_2)(\mathbf{u} \cdot \mathbf{c}_i)
(\nabla\phi \cdot \mathbf{c}_i)}{c_s^2}\right]$. -/
noncomputable def flowForceSource (muPhi ρ₁ ρ₂ : ℝ)
    (gradPhi bodyForce u : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  L.weight i * (inner ℝ (L.vel i) (surfaceTensionForce muPhi gradPhi + bodyForce) /
    L.soundSpeed ^ 2 +
    ((ρ₁ - ρ₂) * inner ℝ u (L.vel i) * inner ℝ gradPhi (L.vel i)) / L.soundSpeed ^ 2)

/-- Unfolding lemma for `flowForceSource`. -/
theorem flowForceSource_def (muPhi ρ₁ ρ₂ : ℝ)
    (gradPhi bodyForce u : EuclideanSpace ℝ (Fin d)) (i : ι) :
    flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i =
      L.weight i * (inner ℝ (L.vel i) (surfaceTensionForce muPhi gradPhi + bodyForce) /
        L.soundSpeed ^ 2 +
        ((ρ₁ - ρ₂) * inner ℝ u (L.vel i) * inner ℝ gradPhi (L.vel i)) / L.soundSpeed ^ 2) :=
  rfl

/-- At the rest velocity `L.rest`, `flowForceSource` vanishes identically because
$\mathbf{c}_{\mathrm{rest}} = 0$. -/
@[simp]
theorem flowForceSource_rest (muPhi ρ₁ ρ₂ : ℝ)
    (gradPhi bodyForce u : EuclideanSpace ℝ (Fin d)) :
    flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u L.rest = 0 := by
  simp [flowForceSource_def, L.vel_rest]

/-- Flow-field LB evolution update (Eq. 240). -/
noncomputable def flowFieldStep [DecidableEq ι] (τg δt g p ρ muPhi ρ₁ ρ₂ : ℝ)
    (u gradPhi bodyForce : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  bgkCollisionStep τg δt g (flowFieldEq L p ρ u i)
    (flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i) 0

/-- Unfolding lemma for `flowFieldStep`. -/
theorem flowFieldStep_def [DecidableEq ι] (τg δt g p ρ muPhi ρ₁ ρ₂ : ℝ)
    (u gradPhi bodyForce : EuclideanSpace ℝ (Fin d)) (i : ι) :
    flowFieldStep L τg δt g p ρ muPhi ρ₁ ρ₂ u gradPhi bodyForce i =
      bgkCollisionStep τg δt g (flowFieldEq L p ρ u i)
        (flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i) 0 :=
  rfl

/-- Fluid dynamic viscosity $\mu = \rho \delta t (\tau_g - 1/2) c_s^2$ in Eq. (271). -/
noncomputable def flowDynamicViscosity (ρ τg δt : ℝ) : ℝ :=
  ρ * bgkDiffusivity τg δt L.soundSpeed

/-- Unfolding lemma for `flowDynamicViscosity`. -/
theorem flowDynamicViscosity_def (ρ τg δt : ℝ) :
    flowDynamicViscosity L ρ τg δt = ρ * bgkDiffusivity τg δt L.soundSpeed :=
  rfl

/-- Positivity of `flowDynamicViscosity` when $\rho > 0$, $\delta t > 0$, and $\tau_g > 1/2$. -/
theorem flowDynamicViscosity_pos {ρ τg δt : ℝ} (hρ : 0 < ρ) (hδt : 0 < δt) (hτ : 1 / 2 < τg) :
    0 < flowDynamicViscosity L ρ τg δt :=
  mul_pos hρ (bgkDiffusivity_pos hδt hτ L.soundSpeed_pos.ne')

/-- Zeroth moment of `flowFieldEq` vanishes: $\sum_i g_i^{\mathrm{eq}} = 0$. -/
@[simp]
theorem sum_flowFieldEq [DecidableEq ι] (p ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, flowFieldEq L p ρ u i = 0 := by
  have h1 : ∀ i, flowFieldEq L p ρ u i =
      (p / L.soundSpeed ^ 2) * L.weight i + ρ * quadVelocityWeight L u i -
      if i = L.rest then p / L.soundSpeed ^ 2 else 0 := by
    intro i
    simp only [flowFieldEq_def]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    L.sum_weight, sum_quadVelocityWeight, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- First velocity moment of `flowFieldEq` equals momentum density $\rho \mathbf{u}$:
$\sum_i \mathbf{c}_i g_i^{\mathrm{eq}} = \rho \mathbf{u}$. -/
@[simp]
theorem sum_flowFieldEq_smul_vel [DecidableEq ι] (p ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, flowFieldEq L p ρ u i • L.vel i = ρ • u := by
  have h1 : ∀ i, flowFieldEq L p ρ u i • L.vel i =
      (p / L.soundSpeed ^ 2) • (L.weight i • L.vel i) +
      ρ • (quadVelocityWeight L u i • L.vel i) := by
    intro i
    simp only [flowFieldEq_def]
    split_ifs with hi
    · rw [hi, L.vel_rest]
      simp
    · rw [add_smul, mul_smul, mul_smul]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, L.first_moment,
    sum_quadVelocityWeight_smul_vel, smul_zero, zero_add]

/-- Zeroth moment of `flowForceSource` (Eq. 266 density-gradient correction):
$\sum_i G_i = (\rho_1 - \rho_2) (\mathbf{u} \cdot \nabla\phi)$. -/
@[simp]
theorem sum_flowForceSource (muPhi ρ₁ ρ₂ : ℝ)
    (gradPhi bodyForce u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i =
      (ρ₁ - ρ₂) * inner ℝ u gradPhi := by
  have h1 : ∀ i, flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i =
      (L.weight i * inner ℝ (L.vel i) (surfaceTensionForce muPhi gradPhi + bodyForce)) /
        L.soundSpeed ^ 2 +
      ((ρ₁ - ρ₂) * (L.weight i * inner ℝ (L.vel i) u * inner ℝ (L.vel i) gradPhi)) /
        L.soundSpeed ^ 2 := by
    intro i
    simp only [flowForceSource_def, real_inner_comm u (L.vel i), real_inner_comm gradPhi (L.vel i)]
    ring
  have h2 : ∑ i, L.weight i * inner ℝ (L.vel i) u * inner ℝ (L.vel i) gradPhi =
      L.soundSpeed ^ 2 * inner ℝ u gradPhi := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v gradPhi)
      (L.sum_weight_mul_inner_smul u)
    simp only [sum_inner, inner_smul_left] at h
    exact h
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    L.sum_weight_mul_inner, h2, zero_div, zero_add]
  have hcs : L.soundSpeed ≠ 0 := L.soundSpeed_pos.ne'
  field_simp

/-- First velocity moment of `flowForceSource`:
$\sum_i \mathbf{c}_i G_i = \mu_\phi \nabla\phi + \mathbf{G}$. -/
@[simp]
theorem sum_flowForceSource_smul_vel (muPhi ρ₁ ρ₂ : ℝ)
    (gradPhi bodyForce u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i • L.vel i =
      surfaceTensionForce muPhi gradPhi + bodyForce := by
  ext α
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    flowForceSource_def]
  have h1 : ∀ i, L.weight i * (inner ℝ (L.vel i) (surfaceTensionForce muPhi gradPhi + bodyForce) /
      L.soundSpeed ^ 2 +
      ((ρ₁ - ρ₂) * inner ℝ u (L.vel i) * inner ℝ gradPhi (L.vel i)) / L.soundSpeed ^ 2) *
      L.vel i α =
      (L.weight i * inner ℝ (L.vel i) (surfaceTensionForce muPhi gradPhi + bodyForce) *
        L.vel i α) / L.soundSpeed ^ 2 +
      ((ρ₁ - ρ₂) * (L.weight i * inner ℝ (L.vel i) u *
        inner ℝ (L.vel i) gradPhi * L.vel i α)) / L.soundSpeed ^ 2 := by
    intro i
    rw [real_inner_comm u (L.vel i), real_inner_comm gradPhi (L.vel i)]
    ring
  have h2 : ∑ i, L.weight i * inner ℝ (L.vel i) (surfaceTensionForce muPhi gradPhi + bodyForce) *
      L.vel i α = L.soundSpeed ^ 2 * (surfaceTensionForce muPhi gradPhi + bodyForce) α := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α)
      (L.sum_weight_mul_inner_smul (surfaceTensionForce muPhi gradPhi + bodyForce))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  have h3 : ∑ i, L.weight i * inner ℝ (L.vel i) u * inner ℝ (L.vel i) gradPhi * L.vel i α = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc
      ∑ i, L.weight i * (∑ β, u β * L.vel i β) * (∑ γ, gradPhi γ * L.vel i γ) * L.vel i α
        = ∑ i, ∑ γ, (L.weight i * ∑ β, u β * L.vel i β) *
            (gradPhi γ * L.vel i γ) * L.vel i α := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i, ∑ γ, ∑ β, u β * gradPhi γ *
            (L.weight i * L.vel i α * L.vel i β * L.vel i γ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = ∑ γ, ∑ β, u β * gradPhi γ *
            (∑ i, L.weight i * L.vel i α * L.vel i β * L.vel i γ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum]
      _ = 0 := by simp [L.third_moment]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, h2, h3]
  have hcs : L.soundSpeed ≠ 0 := L.soundSpeed_pos.ne'
  field_simp
  ring

/-- Zeroth-moment difference quotient of `flowFieldStep` (Eq. 240):
$\frac{1}{\delta t}\left(\sum_i g_i^{\mathrm{next}} - \sum_i g_i\right)
= -\frac{1}{\tau_g \delta t}\sum_i g_i
+ \left(1 - \frac{1}{2\tau_g}\right)(\rho_1 - \rho_2)(\mathbf{u} \cdot \nabla\phi)$. -/
theorem flowFieldStep_zeroth_moment_residual [DecidableEq ι] {τg δt p ρ muPhi ρ₁ ρ₂ : ℝ}
    (hτ : τg ≠ 0) (hδt : δt ≠ 0) (g gNext : ι → ℝ)
    (u gradPhi bodyForce : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, gNext i = flowFieldStep L τg δt (g i) p ρ muPhi ρ₁ ρ₂ u gradPhi bodyForce i) :
    ((∑ i, gNext i) - ∑ i, g i) / δt =
      -(1 / (τg * δt)) * (∑ i, g i) +
        (1 - 1 / (2 * τg)) * ((ρ₁ - ρ₂) * inner ℝ u gradPhi) := by
  have hpt : ∀ i, (gNext i - g i) / δt =
      -(1 / (τg * δt)) * (g i - flowFieldEq L p ρ u i) +
        (1 - 1 / (2 * τg)) * flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i := by
    intro i
    simpa only [add_zero] using bgkCollisionStep_eq_residual hτ hδt (hstep i)
  calc
    ((∑ i, gNext i) - ∑ i, g i) / δt
      = ∑ i, (gNext i - g i) / δt := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
    _ = ∑ i, (-(1 / (τg * δt)) * (g i - flowFieldEq L p ρ u i) +
          (1 - 1 / (2 * τg)) * flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i) :=
          Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = -(1 / (τg * δt)) * (∑ i, g i) +
          (1 - 1 / (2 * τg)) * ((ρ₁ - ρ₂) * inner ℝ u gradPhi) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_flowFieldEq, sum_flowForceSource, sub_zero]

/-- First-moment difference quotient of `flowFieldStep` (Eq. 240):
$\frac{1}{\delta t}\left(\sum_i \mathbf{c}_i g_i^{\mathrm{next}} - \sum_i \mathbf{c}_i g_i\right)
= -\frac{1}{\tau_g \delta t}\left(\sum_i \mathbf{c}_i g_i - \rho \mathbf{u}\right)
+ \left(1 - \frac{1}{2\tau_g}\right)(\mu_\phi \nabla\phi + \mathbf{G})$. -/
theorem flowFieldStep_first_moment_residual [DecidableEq ι] {τg δt p ρ muPhi ρ₁ ρ₂ : ℝ}
    (hτ : τg ≠ 0) (hδt : δt ≠ 0) (g gNext : ι → ℝ)
    (u gradPhi bodyForce : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, gNext i = flowFieldStep L τg δt (g i) p ρ muPhi ρ₁ ρ₂ u gradPhi bodyForce i) :
    (1 / δt) • ((∑ i, gNext i • L.vel i) - ∑ i, g i • L.vel i) =
      -(1 / (τg * δt)) • ((∑ i, g i • L.vel i) - ρ • u) +
        (1 - 1 / (2 * τg)) • (surfaceTensionForce muPhi gradPhi + bodyForce) := by
  have hpt : ∀ i, (gNext i - g i) / δt =
      -(1 / (τg * δt)) * (g i - flowFieldEq L p ρ u i) +
        (1 - 1 / (2 * τg)) * flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i := by
    intro i
    simpa only [add_zero] using bgkCollisionStep_eq_residual hτ hδt (hstep i)
  have hsum_eq : (1 / δt) • ((∑ i, gNext i • L.vel i) - ∑ i, g i • L.vel i) =
      ∑ i, ((gNext i - g i) / δt) • L.vel i := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, smul_smul]
    congr 1
    ring
  rw [hsum_eq]
  have hterm : ∀ i, ((gNext i - g i) / δt) • L.vel i =
      -(1 / (τg * δt)) • (g i • L.vel i - flowFieldEq L p ρ u i • L.vel i) +
        (1 - 1 / (2 * τg)) •
          (flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i • L.vel i) := by
    intro i
    rw [hpt i, add_smul, mul_sub, sub_smul, mul_smul, mul_smul, mul_smul, smul_sub]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_flowFieldEq_smul_vel, sum_flowForceSource_smul_vel]

/-- Trapezoidal half-step shifted equilibrium momentum identity for the flow field:
$\sum_i \mathbf{c}_i (g_i^{\mathrm{eq}} - \frac{\delta t}{2} G_i)
= \rho \mathbf{u} - \frac{\delta t}{2}(\mu_\phi \nabla\phi + \mathbf{G})$. -/
theorem sum_flowFieldEq_sub_half_flowForceSource_smul_vel [DecidableEq ι]
    (δt p ρ muPhi ρ₁ ρ₂ : ℝ) (gradPhi bodyForce u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, (flowFieldEq L p ρ u i -
        (δt / 2) * flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i) • L.vel i =
      ρ • u - (δt / 2) • (surfaceTensionForce muPhi gradPhi + bodyForce) := by
  have h1 : ∀ i, (flowFieldEq L p ρ u i -
      (δt / 2) * flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i) • L.vel i =
      flowFieldEq L p ρ u i • L.vel i -
        (δt / 2) • (flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i • L.vel i) := by
    intro i
    rw [sub_smul, mul_smul]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_flowFieldEq_smul_vel, sum_flowForceSource_smul_vel]

/-- Macroscopic fluid velocity recovery formula (Eq. 263):
$\mathbf{u} = \frac{1}{\rho} \left[\sum_i \mathbf{c}_i g_i
+ \frac{\delta t}{2}(\mu_\phi \nabla\phi + \mathbf{G})\right]$
whenever $\rho \neq 0$ and the distribution $g_i$ satisfies the trapezoidal momentum relation
$\sum_i \mathbf{c}_i g_i = \rho \mathbf{u}
- \frac{\delta t}{2}(\mu_\phi \nabla\phi + \mathbf{G})$. -/
theorem recoverFlowVelocity_of_moment {δt ρ muPhi : ℝ} (hρ : ρ ≠ 0)
    (g : ι → ℝ) (u gradPhi bodyForce : EuclideanSpace ℝ (Fin d))
    (hmom1 : ∑ i, g i • L.vel i =
      ρ • u - (δt / 2) • (surfaceTensionForce muPhi gradPhi + bodyForce)) :
    (1 / ρ) • ((∑ i, g i • L.vel i) +
      (δt / 2) • (surfaceTensionForce muPhi gradPhi + bodyForce)) = u := by
  rw [hmom1, sub_add_cancel, smul_smul, one_div_mul_cancel hρ, one_smul]

/-- Non-equilibrium hydrodynamic pressure recovery formula (Eq. 266):
$$
p = \frac{c_s^2}{1 - \omega_{\mathrm{rest}}} \left[\sum_{i \neq \mathrm{rest}} g_i
+ \frac{\delta t}{2}(\rho_1 - \rho_2)\mathbf{u} \cdot \nabla\phi
+ \rho s_{\mathrm{rest}}(\mathbf{u})\right]
$$
whenever $\omega_{\mathrm{rest}} \neq 1$, $\sum_i (g_i + \frac{\delta t}{2} G_i) = 0$, and
$g_{\mathrm{rest}} = g_{\mathrm{rest}}^{\mathrm{eq}}$. -/
theorem recoverFlowPressure_of_moment [DecidableEq ι] {δt p ρ muPhi ρ₁ ρ₂ : ℝ}
    (hw : L.weight L.rest ≠ 1) (g : ι → ℝ)
    (u gradPhi bodyForce : EuclideanSpace ℝ (Fin d))
    (hsum0 : ∑ i, (g i + (δt / 2) *
      flowForceSource L muPhi ρ₁ ρ₂ gradPhi bodyForce u i) = 0)
    (hrest : g L.rest = flowFieldEq L p ρ u L.rest) :
    (L.soundSpeed ^ 2 / (1 - L.weight L.rest)) *
      ((∑ i ∈ Finset.univ.erase L.rest, g i) +
        (δt / 2) * ((ρ₁ - ρ₂) * inner ℝ u gradPhi) +
        ρ * quadVelocityWeight L u L.rest) = p := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_flowForceSource] at hsum0
  have hsplit := Finset.add_sum_erase Finset.univ g (Finset.mem_univ L.rest)
  have herase : ∑ i ∈ Finset.univ.erase L.rest, g i =
      -(δt / 2) * ((ρ₁ - ρ₂) * inner ℝ u gradPhi) - flowFieldEq L p ρ u L.rest := by
    linarith [hsum0, hsplit, hrest]
  rw [herase]
  simp only [flowFieldEq_def, ↓reduceIte]
  have hcs : L.soundSpeed ≠ 0 := L.soundSpeed_pos.ne'
  have h1w : 1 - L.weight L.rest ≠ 0 := sub_ne_zero.mpr hw.symm
  field_simp
  ring

/-- Equilibrium specialization of Eq. (266) (`recoverFlowPressure_of_moment`):
$\frac{c_s^2}{1 - \omega_{\mathrm{rest}}} \left[\sum_{i \neq \mathrm{rest}} g_i^{\mathrm{eq}}
+ \rho s_{\mathrm{rest}}(\mathbf{u})\right] = p$ whenever $\omega_{\mathrm{rest}} \neq 1$. -/
theorem recoverFlowPressure_of_eq [DecidableEq ι] {p ρ : ℝ}
    (hw : L.weight L.rest ≠ 1) (u : EuclideanSpace ℝ (Fin d)) :
    (L.soundSpeed ^ 2 / (1 - L.weight L.rest)) *
      ((∑ i ∈ Finset.univ.erase L.rest, flowFieldEq L p ρ u i) +
        ρ * quadVelocityWeight L u L.rest) = p := by
  have h := recoverFlowPressure_of_moment L (δt := 0) (p := p) (ρ := ρ) (muPhi := 0)
    (ρ₁ := ρ) (ρ₂ := ρ) hw (flowFieldEq L p ρ u) u 0 0
    (by simp) rfl
  simpa using h

/-- Explicit `D2Q9` instantiation of the non-equilibrium pressure recovery formula (Eq. 266),
discharging $\omega_{\mathrm{rest}} = 4/9 \neq 1$ automatically. -/
theorem recoverFlowPressure_d2q9 {δt p ρ muPhi ρ₁ ρ₂ : ℝ} (g : Fin 9 → ℝ)
    (u gradPhi bodyForce : EuclideanSpace ℝ (Fin 2))
    (hsum0 : ∑ i, (g i + (δt / 2) *
      flowForceSource d2q9 muPhi ρ₁ ρ₂ gradPhi bodyForce u i) = 0)
    (hrest : g d2q9.rest = flowFieldEq d2q9 p ρ u d2q9.rest) :
    (d2q9.soundSpeed ^ 2 / (1 - d2q9.weight d2q9.rest)) *
      ((∑ i ∈ Finset.univ.erase d2q9.rest, g i) +
        (δt / 2) * ((ρ₁ - ρ₂) * inner ℝ u gradPhi) +
        ρ * quadVelocityWeight d2q9 u d2q9.rest) = p :=
  recoverFlowPressure_of_moment d2q9 d2q9_weight_rest_ne_one g u gradPhi bodyForce hsum0 hrest

/-! ### Section 3.4: Lattice Boltzmann model for one-scalar equation -/

/-- One-scalar equilibrium distribution function $h_{3,i}^{\mathrm{eq}}$ (Eqs. 372–377):
$h_{3,0}^{\mathrm{eq}} = c + (\omega_0 - 1)\frac{c}{K_{\mathrm{eff}}}$ for $i = \mathrm{rest}$,
and $h_{3,i}^{\mathrm{eq}} = \omega_i \frac{c}{K_{\mathrm{eff}}}
+ \omega_i \frac{\mathbf{c}_i \cdot (c\mathbf{u})}{c_s^2}$ for $i \neq \mathrm{rest}$. -/
noncomputable def oneScalarEq [DecidableEq ι] (c KEff : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i : ι) : ℝ :=
  if i = L.rest then
    c + (L.weight i - 1) * (c / KEff)
  else
    L.weight i * (c / KEff) + L.weight i * (inner ℝ (L.vel i) (c • u) / L.soundSpeed ^ 2)

/-- Unfolding lemma for `oneScalarEq`. -/
theorem oneScalarEq_def [DecidableEq ι] (c KEff : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) :
    oneScalarEq L c KEff u i =
      if i = L.rest then
        c + (L.weight i - 1) * (c / KEff)
      else
        L.weight i * (c / KEff) + L.weight i * (inner ℝ (L.vel i) (c • u) / L.soundSpeed ^ 2) :=
  rfl

/-- One-scalar auxiliary source distribution function
$H_{3,i} = \omega_i \frac{\mathbf{c}_i \cdot \partial_t(c\mathbf{u})}{c_s^2}$ (Eq. 381). -/
noncomputable def oneScalarSource (dtCU : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  L.weight i * (inner ℝ (L.vel i) dtCU / L.soundSpeed ^ 2)

/-- Unfolding lemma for `oneScalarSource`. -/
theorem oneScalarSource_def (dtCU : EuclideanSpace ℝ (Fin d)) (i : ι) :
    oneScalarSource L dtCU i = L.weight i * (inner ℝ (L.vel i) dtCU / L.soundSpeed ^ 2) :=
  rfl

/-- One-scalar LB evolution update (Eq. 368). -/
noncomputable def oneScalarStep [DecidableEq ι] (τh₃ δt h₃ c KEff : ℝ)
    (u dtCU : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  bgkCollisionStep τh₃ δt h₃ (oneScalarEq L c KEff u i) (oneScalarSource L dtCU i) 0

/-- Unfolding lemma for `oneScalarStep`. -/
theorem oneScalarStep_def [DecidableEq ι] (τh₃ δt h₃ c KEff : ℝ)
    (u dtCU : EuclideanSpace ℝ (Fin d)) (i : ι) :
    oneScalarStep L τh₃ δt h₃ c KEff u dtCU i =
      bgkCollisionStep τh₃ δt h₃ (oneScalarEq L c KEff u i) (oneScalarSource L dtCU i) 0 :=
  rfl

/-- Effective diffusivity $D_{\mathrm{eff}} = \delta t (\tau_{h_3} - 1/2) c_s^2$ in Eq. (389). -/
noncomputable def oneScalarEffectiveDiffusivity (τh₃ δt : ℝ) : ℝ :=
  bgkDiffusivity τh₃ δt L.soundSpeed

/-- Unfolding lemma for `oneScalarEffectiveDiffusivity`. -/
theorem oneScalarEffectiveDiffusivity_def (τh₃ δt : ℝ) :
    oneScalarEffectiveDiffusivity L τh₃ δt = bgkDiffusivity τh₃ δt L.soundSpeed :=
  rfl

/-- Positivity of `oneScalarEffectiveDiffusivity` when $\delta t > 0$ and $\tau_{h_3} > 1/2$. -/
theorem oneScalarEffectiveDiffusivity_pos {τh₃ δt : ℝ} (hδt : 0 < δt) (hτ : 1 / 2 < τh₃) :
    0 < oneScalarEffectiveDiffusivity L τh₃ δt :=
  bgkDiffusivity_pos hδt hτ L.soundSpeed_pos.ne'

/-- Zeroth moment of `oneScalarEq`: $\sum_i h_{3,i}^{\mathrm{eq}} = c$ (Eq. 385). -/
@[simp]
theorem sum_oneScalarEq [DecidableEq ι] (c KEff : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, oneScalarEq L c KEff u i = c := by
  have h1 : ∀ i, oneScalarEq L c KEff u i =
      linearEquilibrium L (c / KEff) (c • u) i +
      if i = L.rest then c - c / KEff else 0 := by
    intro i
    simp only [oneScalarEq_def, linearEquilibrium_def]
    split_ifs with hi
    · rw [hi, L.vel_rest, inner_zero_left, zero_div, add_zero]
      ring
    · ring
  simp_rw [h1, Finset.sum_add_distrib, sum_linearEquilibrium, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp

/-- First velocity moment of `oneScalarEq`:
$\sum_i \mathbf{c}_i h_{3,i}^{\mathrm{eq}} = c \mathbf{u}$. -/
@[simp]
theorem sum_oneScalarEq_smul_vel [DecidableEq ι] (c KEff : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, oneScalarEq L c KEff u i • L.vel i = c • u := by
  have h1 : ∀ i, oneScalarEq L c KEff u i • L.vel i =
      linearEquilibrium L (c / KEff) (c • u) i • L.vel i := by
    intro i
    simp only [oneScalarEq_def, linearEquilibrium_def]
    split_ifs with hi
    · rw [hi, L.vel_rest, smul_zero, smul_zero]
    · ring_nf
  simp_rw [h1, sum_linearEquilibrium_smul_vel]

/-- Second velocity tensor moment of `oneScalarEq`:
$\sum_i c_{i\alpha} c_{i\beta} h_{3,i}^{\mathrm{eq}}
= \delta_{\alpha\beta} c_s^2 (c / K_{\mathrm{eff}})$,
which generates the non-Fickian diffusive flux $D_{\mathrm{eff}} \nabla(c / K_{\mathrm{eff}})$
in Eq. (`\ref{31}`). -/
@[simp]
theorem sum_oneScalarEq_mul_vel_coord [DecidableEq ι] (c KEff : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    ∑ i, oneScalarEq L c KEff u i * L.vel i α * L.vel i β =
      if α = β then L.soundSpeed ^ 2 * (c / KEff) else 0 := by
  have h1 : ∀ i, oneScalarEq L c KEff u i * L.vel i α * L.vel i β =
      linearEquilibrium L (c / KEff) (c • u) i * L.vel i α * L.vel i β := by
    intro i
    simp only [oneScalarEq_def, linearEquilibrium_def]
    split_ifs with hi
    · have hrest : L.vel L.rest α = 0 := by rw [L.vel_rest]; rfl
      rw [hi, hrest]
      ring
    · ring
  simp_rw [h1, sum_linearEquilibrium_mul_vel_coord]

/-- Zeroth moment of `oneScalarSource` vanishes: $\sum_i H_{3,i} = 0$. -/
@[simp]
theorem sum_oneScalarSource (dtCU : EuclideanSpace ℝ (Fin d)) :
    ∑ i, oneScalarSource L dtCU i = 0 := by
  simp only [oneScalarSource_def, ← mul_div_assoc, ← Finset.sum_div,
    L.sum_weight_mul_inner, zero_div]

/-- First velocity moment of `oneScalarSource`:
$\sum_i \mathbf{c}_i H_{3,i} = \partial_t(c \mathbf{u})$. -/
@[simp]
theorem sum_oneScalarSource_smul_vel (dtCU : EuclideanSpace ℝ (Fin d)) :
    ∑ i, oneScalarSource L dtCU i • L.vel i = dtCU := by
  have h1 : ∀ i, oneScalarSource L dtCU i • L.vel i =
      (1 / L.soundSpeed ^ 2) • ((L.weight i * inner ℝ (L.vel i) dtCU) • L.vel i) := by
    intro i
    ext α
    simp only [oneScalarSource_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1, ← Finset.smul_sum, L.sum_weight_mul_inner_smul, smul_smul,
    one_div_mul_cancel L.soundSpeed_sq_ne_zero, one_smul]

/-- Zeroth-moment difference quotient of `oneScalarStep` (Eq. 368):
$\frac{1}{\delta t}\left(\sum_i h_{3,i}^{\mathrm{next}} - \sum_i h_{3,i}\right)
= -\frac{1}{\tau_{h_3} \delta t}\left(\sum_i h_{3,i} - c\right)$. -/
theorem oneScalarStep_zeroth_moment_residual [DecidableEq ι] {τh₃ δt c KEff : ℝ}
    (hτ : τh₃ ≠ 0) (hδt : δt ≠ 0) (h₃ h₃Next : ι → ℝ)
    (u dtCU : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, h₃Next i = oneScalarStep L τh₃ δt (h₃ i) c KEff u dtCU i) :
    ((∑ i, h₃Next i) - ∑ i, h₃ i) / δt =
      -(1 / (τh₃ * δt)) * ((∑ i, h₃ i) - c) := by
  have hpt : ∀ i, (h₃Next i - h₃ i) / δt =
      -(1 / (τh₃ * δt)) * (h₃ i - oneScalarEq L c KEff u i) +
        (1 - 1 / (2 * τh₃)) * oneScalarSource L dtCU i := by
    intro i
    simpa only [add_zero] using bgkCollisionStep_eq_residual hτ hδt (hstep i)
  calc
    ((∑ i, h₃Next i) - ∑ i, h₃ i) / δt
      = ∑ i, (h₃Next i - h₃ i) / δt := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
    _ = ∑ i, (-(1 / (τh₃ * δt)) * (h₃ i - oneScalarEq L c KEff u i) +
          (1 - 1 / (2 * τh₃)) * oneScalarSource L dtCU i) :=
          Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = -(1 / (τh₃ * δt)) * ((∑ i, h₃ i) - c) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_oneScalarEq, sum_oneScalarSource, mul_zero, add_zero]

/-- First-moment difference quotient of `oneScalarStep` (Eq. 368):
$\frac{1}{\delta t}\left(\sum_i \mathbf{c}_i h_{3,i}^{\mathrm{next}}
- \sum_i \mathbf{c}_i h_{3,i}\right)
= -\frac{1}{\tau_{h_3} \delta t}\left(\sum_i \mathbf{c}_i h_{3,i} - c \mathbf{u}\right)
+ \left(1 - \frac{1}{2\tau_{h_3}}\right)\partial_t(c \mathbf{u})$. -/
theorem oneScalarStep_first_moment_residual [DecidableEq ι] {τh₃ δt c KEff : ℝ}
    (hτ : τh₃ ≠ 0) (hδt : δt ≠ 0) (h₃ h₃Next : ι → ℝ)
    (u dtCU : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, h₃Next i = oneScalarStep L τh₃ δt (h₃ i) c KEff u dtCU i) :
    (1 / δt) • ((∑ i, h₃Next i • L.vel i) - ∑ i, h₃ i • L.vel i) =
      -(1 / (τh₃ * δt)) • ((∑ i, h₃ i • L.vel i) - c • u) +
        (1 - 1 / (2 * τh₃)) • dtCU := by
  have hpt : ∀ i, (h₃Next i - h₃ i) / δt =
      -(1 / (τh₃ * δt)) * (h₃ i - oneScalarEq L c KEff u i) +
        (1 - 1 / (2 * τh₃)) * oneScalarSource L dtCU i := by
    intro i
    simpa only [add_zero] using bgkCollisionStep_eq_residual hτ hδt (hstep i)
  have hsum_eq : (1 / δt) • ((∑ i, h₃Next i • L.vel i) - ∑ i, h₃ i • L.vel i) =
      ∑ i, ((h₃Next i - h₃ i) / δt) • L.vel i := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, smul_smul]
    congr 1
    ring
  rw [hsum_eq]
  have hterm : ∀ i, ((h₃Next i - h₃ i) / δt) • L.vel i =
      -(1 / (τh₃ * δt)) • (h₃ i • L.vel i - oneScalarEq L c KEff u i • L.vel i) +
        (1 - 1 / (2 * τh₃)) • (oneScalarSource L dtCU i • L.vel i) := by
    intro i
    rw [hpt i, add_smul, mul_sub, sub_smul, mul_smul, mul_smul, mul_smul, smul_sub]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_oneScalarEq_smul_vel, sum_oneScalarSource_smul_vel]

end PhaseFlowOneScalar

end Papers.arxiv_2402_15752
