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
public import Papers.arxiv_2402_15752.PhaseFlowOneScalarLBM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice Boltzmann Model for the Two-Scalar Mass/Heat Transfer Equations

Formalizes Section 3.3 (lines 274–363) of `arXiv:2402.15752v1`: the single-relaxation-time
lattice Boltzmann (LB) model with auxiliary source and interface-flux distribution functions for
the two-scalar interfacial mass/heat transfer system (`\ref{1.1}`).

## Main declarations

- `Papers.arxiv_2402_15752.twoScalarEq1`, `twoScalarEq2`: equilibrium distribution functions
  $h_{1,i}^{\mathrm{eq}}, h_{2,i}^{\mathrm{eq}}$ (`\ref{h_equilibrium}`) and their zeroth,
  first, and second velocity moments.
- `Papers.arxiv_2402_15752.twoScalarSource1`, `twoScalarSource2`: source distribution
  functions $H_{1,i}, H_{2,i}$ (`\ref{macro}`) and their zeroth and first velocity moments.
- `Papers.arxiv_2402_15752.twoScalarFluxSource1`, `twoScalarFluxSource2`: auxiliary
  interface gradient distribution functions $\widetilde{H}_{1,i}, \widetilde{H}_{2,i}$
  (`\ref{derivate_1}`, `\ref{derivate_2}`) and their moments.
- `Papers.arxiv_2402_15752.twoScalarStep1`, `twoScalarStep2`,
  `twoScalarStep1_zeroth_moment_residual`, `twoScalarStep1_first_moment_residual`: LB evolution
  steps (`\ref{LB_two_1}`) and BGK moment difference quotients.
- `Papers.arxiv_2402_15752.IsMacroConcentrations`, `solveMacroConcentrations`,
  `macroConcentrationDenom_pos`, `isMacroConcentrations_iff_solveMacroConcentrations`: implicit
  macroscopic concentration recovery system (Eqs. 313–316), total scalar conservation, and
  algebraic solution.
- `Papers.arxiv_2402_15752.localGradC1`, `localGradC2`, `localGradPhiNorm`, `localGradPhi`,
  `paperLocalGradPhiNorm`, `paperLocalGradPhiNorm_counterexample_d2q9`, `isotropicGrad`,
  `isotropicLaplacian`: local LB gradient recovery schemes (`\ref{39}`, Eqs. 348–354) and
  second-order isotropic finite-difference operators (Eqs. 357, 361).

## Source correspondence

- `document.tex`: Section 3.3 (lines 274–363) of
  `arXiv:2402.15752v1`.

## Formalization Notes

- In `document.tex:354` (Section 3.3), the coefficient $B$ in the local phase-field gradient
  norm formula $|\nabla\phi| = (-|C| - B) / D$ is printed as $B = 4 M \delta t \phi(1-\phi)/W$,
  which includes an extraneous $\delta t$ factor: since $M = \delta t(\tau_f - 1/2)c_s^2$
  (Eq. 234) already absorbs $\delta t$, the first-order phase-field moment gives
  $B = 4 M \phi(1-\phi)/W$. `localGradPhiNorm` and `localGradPhi` use the dimensionally
  consistent coefficient $B = 4 M \phi(1-\phi)/W$, while `paperLocalGradPhiNorm` records the
  printed formula and `paperLocalGradPhiNorm_counterexample_d2q9` exhibits a `D2Q9` counterexample
  for $\delta t = 2$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_15752

open NumericalAnalysis.FiniteVolume

section TwoScalarDistributions

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- Equilibrium distribution function $h_{1,i}^{\mathrm{eq}} = \omega_i c_1
(1 + \frac{\mathbf{c}_i \cdot \mathbf{u}}{c_s^2})$ (`\ref{h_equilibrium}`). -/
noncomputable def twoScalarEq1 (c₁ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  linearEquilibrium L c₁ (c₁ • u) i

/-- Equilibrium distribution function $h_{2,i}^{\mathrm{eq}} = \omega_i c_2
(1 + \frac{\mathbf{c}_i \cdot \mathbf{u}}{c_s^2})$ (`\ref{h_equilibrium}`). -/
noncomputable def twoScalarEq2 (c₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  linearEquilibrium L c₂ (c₂ • u) i

/-- Unfolding lemma for `twoScalarEq1` in the paper's factored form. -/
theorem twoScalarEq1_def (c₁ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) :
    twoScalarEq1 L c₁ u i = L.weight i * c₁ * (1 + inner ℝ (L.vel i) u / L.soundSpeed ^ 2) := by
  simp only [twoScalarEq1, linearEquilibrium_def, inner_smul_right]
  ring

/-- Unfolding lemma for `twoScalarEq2` in the paper's factored form. -/
theorem twoScalarEq2_def (c₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : ι) :
    twoScalarEq2 L c₂ u i = L.weight i * c₂ * (1 + inner ℝ (L.vel i) u / L.soundSpeed ^ 2) := by
  simp only [twoScalarEq2, linearEquilibrium_def, inner_smul_right]
  ring

@[simp]
theorem sum_twoScalarEq1 (c₁ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarEq1 L c₁ u i = c₁ :=
  sum_linearEquilibrium L c₁ (c₁ • u)

@[simp]
theorem sum_twoScalarEq2 (c₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarEq2 L c₂ u i = c₂ :=
  sum_linearEquilibrium L c₂ (c₂ • u)

@[simp]
theorem sum_twoScalarEq1_smul_vel (c₁ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarEq1 L c₁ u i • L.vel i = c₁ • u :=
  sum_linearEquilibrium_smul_vel L c₁ (c₁ • u)

@[simp]
theorem sum_twoScalarEq2_smul_vel (c₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarEq2 L c₂ u i • L.vel i = c₂ • u :=
  sum_linearEquilibrium_smul_vel L c₂ (c₂ • u)

@[simp]
theorem sum_twoScalarEq1_mul_vel_coord (c₁ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    ∑ i, twoScalarEq1 L c₁ u i * L.vel i α * L.vel i β =
      if α = β then L.soundSpeed ^ 2 * c₁ else 0 :=
  sum_linearEquilibrium_mul_vel_coord L c₁ (c₁ • u) α β

@[simp]
theorem sum_twoScalarEq2_mul_vel_coord (c₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    ∑ i, twoScalarEq2 L c₂ u i * L.vel i α * L.vel i β =
      if α = β then L.soundSpeed ^ 2 * c₂ else 0 :=
  sum_linearEquilibrium_mul_vel_coord L c₂ (c₂ • u) α β

/-- Primary source distribution function $H_{1,i}$ for species 1 (`\ref{macro}`):
$H_{1,i} = \omega_i \left(\frac{\mathbf{c}_i \cdot \partial_t(c_1 \mathbf{u})}{c_s^2}
+ \mathbf{c}_i \cdot \frac{4(1-\phi)c_1}{W}\mathbf{n}
+ A D_m [K_{\mathrm{eq}} c_2 \phi - c_1(1-\phi)]\right)$. -/
noncomputable def twoScalarSource1 (dtC₁U n : EuclideanSpace ℝ (Fin d))
    (W φ c₁ c₂ A Dm KEq : ℝ) (i : ι) : ℝ :=
  L.weight i * (inner ℝ (L.vel i) dtC₁U / L.soundSpeed ^ 2 +
    inner ℝ (L.vel i) (((4 * (1 - φ) * c₁) / W) • n) +
    interfacialTransferSource A Dm KEq φ c₁ c₂)

/-- Unfolding lemma for `twoScalarSource1`. -/
theorem twoScalarSource1_def (dtC₁U n : EuclideanSpace ℝ (Fin d))
    (W φ c₁ c₂ A Dm KEq : ℝ) (i : ι) :
    twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i =
      L.weight i * (inner ℝ (L.vel i) dtC₁U / L.soundSpeed ^ 2 +
        inner ℝ (L.vel i) (((4 * (1 - φ) * c₁) / W) • n) +
        interfacialTransferSource A Dm KEq φ c₁ c₂) :=
  rfl

/-- Primary source distribution function $H_{2,i}$ for species 2 (`\ref{macro}`):
$H_{2,i} = \omega_i \left(\frac{\mathbf{c}_i \cdot \partial_t(c_2 \mathbf{u})}{c_s^2}
- \mathbf{c}_i \cdot \frac{4\phi c_2}{W}\mathbf{n}
+ A D_m [c_1(1-\phi) - K_{\mathrm{eq}} c_2 \phi]\right)$. -/
noncomputable def twoScalarSource2 (dtC₂U n : EuclideanSpace ℝ (Fin d))
    (W φ c₁ c₂ A Dm KEq : ℝ) (i : ι) : ℝ :=
  L.weight i * (inner ℝ (L.vel i) dtC₂U / L.soundSpeed ^ 2 -
    inner ℝ (L.vel i) (((4 * φ * c₂) / W) • n) -
    interfacialTransferSource A Dm KEq φ c₁ c₂)

/-- Unfolding lemma for `twoScalarSource2`. -/
theorem twoScalarSource2_def (dtC₂U n : EuclideanSpace ℝ (Fin d))
    (W φ c₁ c₂ A Dm KEq : ℝ) (i : ι) :
    twoScalarSource2 L dtC₂U n W φ c₁ c₂ A Dm KEq i =
      L.weight i * (inner ℝ (L.vel i) dtC₂U / L.soundSpeed ^ 2 -
        inner ℝ (L.vel i) (((4 * φ * c₂) / W) • n) -
        interfacialTransferSource A Dm KEq φ c₁ c₂) :=
  rfl

/-- Auxiliary interface flux distribution function $\widetilde{H}_{1,i}$ for species 1
(`\ref{derivate_1}`):
$\widetilde{H}_{1,i} = -\omega_i D_m \nabla\phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2)$. -/
noncomputable def twoScalarFluxSource1 (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  L.weight i * interfaceGradientSource Dm gradPhi gradCombined

/-- Unfolding lemma for `twoScalarFluxSource1`. -/
theorem twoScalarFluxSource1_def (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) (i : ι) :
    twoScalarFluxSource1 L Dm gradPhi gradCombined i =
      L.weight i * interfaceGradientSource Dm gradPhi gradCombined :=
  rfl

/-- Auxiliary interface flux distribution function $\widetilde{H}_{2,i}$ for species 2
(`\ref{derivate_2}`):
$\widetilde{H}_{2,i} = \omega_i D_m \nabla\phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2)$. -/
noncomputable def twoScalarFluxSource2 (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  -L.weight i * interfaceGradientSource Dm gradPhi gradCombined

/-- Unfolding lemma for `twoScalarFluxSource2`. -/
theorem twoScalarFluxSource2_def (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) (i : ι) :
    twoScalarFluxSource2 L Dm gradPhi gradCombined i =
      -L.weight i * interfaceGradientSource Dm gradPhi gradCombined :=
  rfl

/-- Zeroth moment of $H_{1,i}$ (Eq. 767):
$\sum_i H_{1,i} = A D_m [K_{\mathrm{eq}} c_2 \phi - c_1(1-\phi)]$. -/
@[simp]
theorem sum_twoScalarSource1 (dtC₁U n : EuclideanSpace ℝ (Fin d)) (W φ c₁ c₂ A Dm KEq : ℝ) :
    ∑ i, twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i =
      interfacialTransferSource A Dm KEq φ c₁ c₂ := by
  have h1 : ∀ i, twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i =
      (L.weight i * inner ℝ (L.vel i) dtC₁U) / L.soundSpeed ^ 2 +
      L.weight i * inner ℝ (L.vel i) (((4 * (1 - φ) * c₁) / W) • n) +
      L.weight i * interfacialTransferSource A Dm KEq φ c₁ c₂ := by
    intro i; rw [twoScalarSource1_def]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    L.sum_weight_mul_inner, L.sum_weight, zero_div, zero_add, one_mul]

/-- Zeroth moment of $H_{2,i}$:
$\sum_i H_{2,i} = -A D_m [K_{\mathrm{eq}} c_2 \phi - c_1(1-\phi)]$. -/
@[simp]
theorem sum_twoScalarSource2 (dtC₂U n : EuclideanSpace ℝ (Fin d)) (W φ c₁ c₂ A Dm KEq : ℝ) :
    ∑ i, twoScalarSource2 L dtC₂U n W φ c₁ c₂ A Dm KEq i =
      -interfacialTransferSource A Dm KEq φ c₁ c₂ := by
  have h1 : ∀ i, twoScalarSource2 L dtC₂U n W φ c₁ c₂ A Dm KEq i =
      (L.weight i * inner ℝ (L.vel i) dtC₂U) / L.soundSpeed ^ 2 -
      L.weight i * inner ℝ (L.vel i) (((4 * φ * c₂) / W) • n) -
      L.weight i * interfacialTransferSource A Dm KEq φ c₁ c₂ := by
    intro i; rw [twoScalarSource2_def]; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    L.sum_weight_mul_inner, L.sum_weight, zero_div, sub_self, zero_sub, one_mul]

/-- First velocity moment of $H_{1,i}$ (Eq. 768):
$\sum_i \mathbf{c}_i H_{1,i} = \partial_t(c_1 \mathbf{u})
+ c_s^2 \frac{4(1-\phi)c_1}{W}\mathbf{n}$. -/
@[simp]
theorem sum_twoScalarSource1_smul_vel (dtC₁U n : EuclideanSpace ℝ (Fin d))
    (W φ c₁ c₂ A Dm KEq : ℝ) :
    ∑ i, twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i • L.vel i =
      dtC₁U + (L.soundSpeed ^ 2 * ((4 * (1 - φ) * c₁) / W)) • n := by
  have h1 : ∀ i, twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i • L.vel i =
      (1 / L.soundSpeed ^ 2) • ((L.weight i * inner ℝ (L.vel i) dtC₁U) • L.vel i) +
      (L.weight i * inner ℝ (L.vel i) (((4 * (1 - φ) * c₁) / W) • n)) • L.vel i +
      interfacialTransferSource A Dm KEq φ c₁ c₂ • (L.weight i • L.vel i) := by
    intro i
    ext α
    simp only [twoScalarSource1_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, L.sum_weight_mul_inner_smul,
    L.first_moment, smul_zero, add_zero, smul_smul,
    one_div_mul_cancel L.soundSpeed_sq_ne_zero, one_smul]

/-- First velocity moment of $H_{2,i}$:
$\sum_i \mathbf{c}_i H_{2,i} = \partial_t(c_2 \mathbf{u}) - c_s^2 \frac{4\phi c_2}{W}\mathbf{n}$. -/
@[simp]
theorem sum_twoScalarSource2_smul_vel (dtC₂U n : EuclideanSpace ℝ (Fin d))
    (W φ c₁ c₂ A Dm KEq : ℝ) :
    ∑ i, twoScalarSource2 L dtC₂U n W φ c₁ c₂ A Dm KEq i • L.vel i =
      dtC₂U - (L.soundSpeed ^ 2 * ((4 * φ * c₂) / W)) • n := by
  have h1 : ∀ i, twoScalarSource2 L dtC₂U n W φ c₁ c₂ A Dm KEq i • L.vel i =
      (1 / L.soundSpeed ^ 2) • ((L.weight i * inner ℝ (L.vel i) dtC₂U) • L.vel i) -
      (L.weight i * inner ℝ (L.vel i) (((4 * φ * c₂) / W) • n)) • L.vel i -
      interfacialTransferSource A Dm KEq φ c₁ c₂ • (L.weight i • L.vel i) := by
    intro i
    ext α
    simp only [twoScalarSource2_def, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.smul_sum, L.sum_weight_mul_inner_smul,
    L.first_moment, smul_zero, sub_zero, smul_smul,
    one_div_mul_cancel L.soundSpeed_sq_ne_zero, one_smul]

/-- Zeroth moment of $\widetilde{H}_{1,i}$ (Eq. 769):
$\sum_i \widetilde{H}_{1,i} = -D_m \nabla\phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2)$. -/
@[simp]
theorem sum_twoScalarFluxSource1 (Dm : ℝ) (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarFluxSource1 L Dm gradPhi gradCombined i =
      interfaceGradientSource Dm gradPhi gradCombined := by
  simp [twoScalarFluxSource1_def, ← Finset.sum_mul, L.sum_weight]

/-- Zeroth moment of $\widetilde{H}_{2,i}$:
$\sum_i \widetilde{H}_{2,i} = D_m \nabla\phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2)$. -/
@[simp]
theorem sum_twoScalarFluxSource2 (Dm : ℝ) (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarFluxSource2 L Dm gradPhi gradCombined i =
      -interfaceGradientSource Dm gradPhi gradCombined := by
  simp [twoScalarFluxSource2_def, ← Finset.sum_mul, L.sum_weight]

/-- First velocity moment of $\widetilde{H}_{1,i}$ vanishes by isotropy. -/
@[simp]
theorem sum_twoScalarFluxSource1_smul_vel (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarFluxSource1 L Dm gradPhi gradCombined i • L.vel i = 0 := by
  have h1 : ∀ i, twoScalarFluxSource1 L Dm gradPhi gradCombined i • L.vel i =
      interfaceGradientSource Dm gradPhi gradCombined • (L.weight i • L.vel i) := by
    intro i
    ext α
    simp only [twoScalarFluxSource1_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1, ← Finset.smul_sum, L.first_moment, smul_zero]

/-- First velocity moment of $\widetilde{H}_{2,i}$ vanishes by isotropy. -/
@[simp]
theorem sum_twoScalarFluxSource2_smul_vel (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) :
    ∑ i, twoScalarFluxSource2 L Dm gradPhi gradCombined i • L.vel i = 0 := by
  have h1 : ∀ i, twoScalarFluxSource2 L Dm gradPhi gradCombined i • L.vel i =
      (-interfaceGradientSource Dm gradPhi gradCombined) • (L.weight i • L.vel i) := by
    intro i
    ext α
    simp only [twoScalarFluxSource2_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1, ← Finset.smul_sum, L.first_moment, smul_zero]

/-- Post-collision LB update (`\ref{LB_two_1}`) for species 1. -/
noncomputable def twoScalarStep1 (τh₁ δt h₁ c₁ : ℝ)
    (u dtC₁U n gradPhi gradCombined : EuclideanSpace ℝ (Fin d))
    (W φ c₂ A Dm KEq : ℝ) (i : ι) : ℝ :=
  bgkCollisionStep τh₁ δt h₁
    (twoScalarEq1 L c₁ u i)
    (twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i)
    (twoScalarFluxSource1 L Dm gradPhi gradCombined i)

/-- Unfolding lemma for `twoScalarStep1`. -/
theorem twoScalarStep1_def (τh₁ δt h₁ c₁ : ℝ)
    (u dtC₁U n gradPhi gradCombined : EuclideanSpace ℝ (Fin d))
    (W φ c₂ A Dm KEq : ℝ) (i : ι) :
    twoScalarStep1 L τh₁ δt h₁ c₁ u dtC₁U n gradPhi gradCombined W φ c₂ A Dm KEq i =
      bgkCollisionStep τh₁ δt h₁
        (twoScalarEq1 L c₁ u i)
        (twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i)
        (twoScalarFluxSource1 L Dm gradPhi gradCombined i) :=
  rfl

/-- Post-collision LB update (`\ref{LB_two_1}`b) for species 2. -/
noncomputable def twoScalarStep2 (τh₂ δt h₂ c₂ : ℝ)
    (u dtC₂U n gradPhi gradCombined : EuclideanSpace ℝ (Fin d))
    (W φ c₁ A Dm KEq : ℝ) (i : ι) : ℝ :=
  bgkCollisionStep τh₂ δt h₂
    (twoScalarEq2 L c₂ u i)
    (twoScalarSource2 L dtC₂U n W φ c₁ c₂ A Dm KEq i)
    (twoScalarFluxSource2 L Dm gradPhi gradCombined i)

/-- Unfolding lemma for `twoScalarStep2`. -/
theorem twoScalarStep2_def (τh₂ δt h₂ c₂ : ℝ)
    (u dtC₂U n gradPhi gradCombined : EuclideanSpace ℝ (Fin d))
    (W φ c₁ A Dm KEq : ℝ) (i : ι) :
    twoScalarStep2 L τh₂ δt h₂ c₂ u dtC₂U n gradPhi gradCombined W φ c₁ A Dm KEq i =
      bgkCollisionStep τh₂ δt h₂
        (twoScalarEq2 L c₂ u i)
        (twoScalarSource2 L dtC₂U n W φ c₁ c₂ A Dm KEq i)
        (twoScalarFluxSource2 L Dm gradPhi gradCombined i) :=
  rfl

/-- Zeroth-moment difference quotient of `twoScalarStep1` (`\ref{LB_two_1}`):
$\frac{1}{\delta t}\left(\sum_i h_{1,i}^{\mathrm{next}} - \sum_i h_{1,i}\right)
= -\frac{1}{\tau_{h_1}\delta t}\left(\sum_i h_{1,i} - c_1\right)
+ \left(1 - \frac{1}{2\tau_{h_1}}\right) M_{H_1}
- D_m \nabla\phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2)$. -/
theorem twoScalarStep1_zeroth_moment_residual {τh₁ δt c₁ W φ c₂ A Dm KEq : ℝ}
    (hτ : τh₁ ≠ 0) (hδt : δt ≠ 0) (h₁ h₁Next : ι → ℝ)
    (u dtC₁U n gradPhi gradCombined : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, h₁Next i =
      twoScalarStep1 L τh₁ δt (h₁ i) c₁ u dtC₁U n gradPhi gradCombined W φ c₂ A Dm KEq i) :
    ((∑ i, h₁Next i) - ∑ i, h₁ i) / δt =
      -(1 / (τh₁ * δt)) * ((∑ i, h₁ i) - c₁) +
        (1 - 1 / (2 * τh₁)) * interfacialTransferSource A Dm KEq φ c₁ c₂ +
        interfaceGradientSource Dm gradPhi gradCombined := by
  have hpt : ∀ i, (h₁Next i - h₁ i) / δt =
      -(1 / (τh₁ * δt)) * (h₁ i - twoScalarEq1 L c₁ u i) +
        (1 - 1 / (2 * τh₁)) * twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i +
        twoScalarFluxSource1 L Dm gradPhi gradCombined i := by
    intro i
    exact bgkCollisionStep_eq_residual hτ hδt (hstep i)
  calc
    ((∑ i, h₁Next i) - ∑ i, h₁ i) / δt
      = ∑ i, (h₁Next i - h₁ i) / δt := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
    _ = ∑ i, (-(1 / (τh₁ * δt)) * (h₁ i - twoScalarEq1 L c₁ u i) +
          (1 - 1 / (2 * τh₁)) * twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i +
          twoScalarFluxSource1 L Dm gradPhi gradCombined i) :=
          Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = -(1 / (τh₁ * δt)) * ((∑ i, h₁ i) - c₁) +
          (1 - 1 / (2 * τh₁)) * interfacialTransferSource A Dm KEq φ c₁ c₂ +
          interfaceGradientSource Dm gradPhi gradCombined := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_twoScalarEq1, sum_twoScalarSource1, sum_twoScalarFluxSource1]

/-- First-moment difference quotient of `twoScalarStep1` (`\ref{LB_two_1}`):
$\frac{1}{\delta t}\left(\sum_i \mathbf{c}_i h_{1,i}^{\mathrm{next}}
- \sum_i \mathbf{c}_i h_{1,i}\right)
= -\frac{1}{\tau_{h_1}\delta t}\left(\sum_i \mathbf{c}_i h_{1,i} - c_1 \mathbf{u}\right)
+ \left(1 - \frac{1}{2\tau_{h_1}}\right)
\left(\partial_t(c_1\mathbf{u}) + c_s^2 \frac{4(1-\phi)c_1}{W}\mathbf{n}\right)$. -/
theorem twoScalarStep1_first_moment_residual {τh₁ δt c₁ W φ c₂ A Dm KEq : ℝ}
    (hτ : τh₁ ≠ 0) (hδt : δt ≠ 0) (h₁ h₁Next : ι → ℝ)
    (u dtC₁U n gradPhi gradCombined : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i, h₁Next i =
      twoScalarStep1 L τh₁ δt (h₁ i) c₁ u dtC₁U n gradPhi gradCombined W φ c₂ A Dm KEq i) :
    (1 / δt) • ((∑ i, h₁Next i • L.vel i) - ∑ i, h₁ i • L.vel i) =
      -(1 / (τh₁ * δt)) • ((∑ i, h₁ i • L.vel i) - c₁ • u) +
        (1 - 1 / (2 * τh₁)) •
          (dtC₁U + (L.soundSpeed ^ 2 * ((4 * (1 - φ) * c₁) / W)) • n) := by
  have hpt : ∀ i, (h₁Next i - h₁ i) / δt =
      -(1 / (τh₁ * δt)) * (h₁ i - twoScalarEq1 L c₁ u i) +
        (1 - 1 / (2 * τh₁)) * twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i +
        twoScalarFluxSource1 L Dm gradPhi gradCombined i := by
    intro i
    exact bgkCollisionStep_eq_residual hτ hδt (hstep i)
  have hsum_eq : (1 / δt) • ((∑ i, h₁Next i • L.vel i) - ∑ i, h₁ i • L.vel i) =
      ∑ i, ((h₁Next i - h₁ i) / δt) • L.vel i := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, smul_smul]
    congr 1
    ring
  rw [hsum_eq]
  have hterm : ∀ i, ((h₁Next i - h₁ i) / δt) • L.vel i =
      -(1 / (τh₁ * δt)) • (h₁ i • L.vel i - twoScalarEq1 L c₁ u i • L.vel i) +
        (1 - 1 / (2 * τh₁)) •
          (twoScalarSource1 L dtC₁U n W φ c₁ c₂ A Dm KEq i • L.vel i) +
        twoScalarFluxSource1 L Dm gradPhi gradCombined i • L.vel i := by
    intro i
    rw [hpt i, add_smul, add_smul, mul_sub, sub_smul, mul_smul, mul_smul, mul_smul, smul_sub]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_twoScalarEq1_smul_vel, sum_twoScalarSource1_smul_vel,
    sum_twoScalarFluxSource1_smul_vel, add_zero]

end TwoScalarDistributions

/-! ### Implicit macroscopic concentration system and algebraic solution (Eqs. 313–316) -/

/-- Implicit coupled system (Eqs. 313–316) relating macroscopic concentrations $(c_1, c_2)$
to the zeroth moments $S_1 = \sum_i h_{1,i}$ and $S_2 = \sum_i h_{2,i}$:
$c_1 = S_1 + \frac{\delta t}{2} A D_m [K_{\mathrm{eq}} c_2 \phi - c_1(1-\phi)]$,
$c_2 = S_2 + \frac{\delta t}{2} A D_m [c_1(1-\phi) - K_{\mathrm{eq}} c_2 \phi]$. -/
def IsMacroConcentrations (δt A Dm KEq φ S₁ S₂ c₁ c₂ : ℝ) : Prop :=
  c₁ = S₁ + (δt / 2) * interfacialTransferSource A Dm KEq φ c₁ c₂ ∧
  c₂ = S₂ - (δt / 2) * interfacialTransferSource A Dm KEq φ c₁ c₂

/-- Characterization of `IsMacroConcentrations`. -/
theorem isMacroConcentrations_iff {δt A Dm KEq φ S₁ S₂ c₁ c₂ : ℝ} :
    IsMacroConcentrations δt A Dm KEq φ S₁ S₂ c₁ c₂ ↔
      c₁ = S₁ + (δt / 2) * interfacialTransferSource A Dm KEq φ c₁ c₂ ∧
      c₂ = S₂ - (δt / 2) * interfacialTransferSource A Dm KEq φ c₁ c₂ :=
  Iff.rfl

/-- Conservation of total concentration $c_1 + c_2 = S_1 + S_2$ under `IsMacroConcentrations`. -/
theorem IsMacroConcentrations.sum_eq {δt A Dm KEq φ S₁ S₂ c₁ c₂ : ℝ}
    (h : IsMacroConcentrations δt A Dm KEq φ S₁ S₂ c₁ c₂) :
    c₁ + c₂ = S₁ + S₂ := by
  linarith [h.1, h.2]

/-- Algebraic solution of the coupled linear system in Eqs. (313–316) for the macroscopic
concentrations $(c_1, c_2)$ given zeroth distribution moments $(S_1, S_2)$. -/
noncomputable def solveMacroConcentrations (δt A Dm KEq φ S₁ S₂ : ℝ) : ℝ × ℝ :=
  let α := (δt / 2) * A * Dm
  let denom := 1 + α * (1 - φ + KEq * φ)
  let c₁ := (S₁ + α * KEq * φ * (S₁ + S₂)) / denom
  (c₁, S₁ + S₂ - c₁)

/-- Unfolding lemma for `solveMacroConcentrations`. -/
theorem solveMacroConcentrations_def (δt A Dm KEq φ S₁ S₂ : ℝ) :
    solveMacroConcentrations δt A Dm KEq φ S₁ S₂ =
      (((S₁ + ((δt / 2) * A * Dm) * KEq * φ * (S₁ + S₂)) /
        (1 + ((δt / 2) * A * Dm) * (1 - φ + KEq * φ))),
       S₁ + S₂ - (S₁ + ((δt / 2) * A * Dm) * KEq * φ * (S₁ + S₂)) /
        (1 + ((δt / 2) * A * Dm) * (1 - φ + KEq * φ))) :=
  rfl

/-- Strict positivity of the macroscopic recovery denominator
$1 + \frac{\delta t}{2} A D_m (1 - \phi + K_{\mathrm{eq}} \phi)$ whenever
$\delta t, A, D_m, K_{\mathrm{eq}} \ge 0$ and $\phi \in [0, 1]$. -/
theorem macroConcentrationDenom_pos {δt A Dm KEq φ : ℝ}
    (hδt : 0 ≤ δt) (hA : 0 ≤ A) (hDm : 0 ≤ Dm) (hK : 0 ≤ KEq) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) :
    0 < 1 + ((δt / 2) * A * Dm) * (1 - φ + KEq * φ) := by
  have h1 : 0 ≤ (δt / 2) * A * Dm := mul_nonneg (mul_nonneg (by linarith) hA) hDm
  have h2 : 0 ≤ 1 - φ + KEq * φ := by nlinarith
  nlinarith

/-- Equivalence between the implicit macroscopic concentration system (Eqs. 313–316) and the
algebraic solution `solveMacroConcentrations` whenever the denominator is nonzero. -/
theorem isMacroConcentrations_iff_solveMacroConcentrations
    {δt A Dm KEq φ S₁ S₂ c₁ c₂ : ℝ}
    (hden : 1 + ((δt / 2) * A * Dm) * (1 - φ + KEq * φ) ≠ 0) :
    IsMacroConcentrations δt A Dm KEq φ S₁ S₂ c₁ c₂ ↔
      (c₁, c₂) = solveMacroConcentrations δt A Dm KEq φ S₁ S₂ := by
  simp only [IsMacroConcentrations, solveMacroConcentrations_def, interfacialTransferSource_def,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hsum : c₁ + c₂ = S₁ + S₂ := by linarith
    have hc₁ : c₁ = (S₁ + (δt / 2) * A * Dm * KEq * φ * (S₁ + S₂)) /
        (1 + (δt / 2) * A * Dm * (1 - φ + KEq * φ)) := by
      rw [eq_div_iff hden]
      have hc₂ : c₂ = S₁ + S₂ - c₁ := by linarith
      rw [hc₂] at h1
      linarith [show (δt / 2) * (A * Dm * (KEq * (S₁ + S₂ - c₁) * φ - c₁ * (1 - φ))) =
        (δt / 2) * A * Dm * KEq * φ * (S₁ + S₂) -
          c₁ * ((δt / 2) * A * Dm * (1 - φ + KEq * φ)) by ring]
    exact ⟨hc₁, by linarith⟩
  · rintro ⟨hc₁, hc₂⟩
    have hsum : c₁ + c₂ = S₁ + S₂ := by linarith [hc₂]
    have hmul : c₁ * (1 + (δt / 2) * A * Dm * (1 - φ + KEq * φ)) =
        S₁ + (δt / 2) * A * Dm * KEq * φ * (S₁ + S₂) := by
      rw [hc₁, div_mul_cancel₀ _ hden]
    have h1 : c₁ = S₁ + (δt / 2) * (A * Dm * (KEq * c₂ * φ - c₁ * (1 - φ))) := by
      linear_combination hmul - (δt / 2) * A * Dm * KEq * φ * hsum
    exact ⟨h1, by linarith⟩

/-! ### Local LB gradient computation & second-order isotropic stencils (Eqs. 339–361) -/

section LocalGradients

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- Local LB gradient scheme for species 1 (`\ref{39}`a, Eq. 339):
$\nabla c_1 = \frac{1}{\tau_{h_1} \delta t c_s^2} \left[-\sum_i \mathbf{c}_i h_{1,i}
+ c_1 \mathbf{u} - \frac{\delta t}{2} \partial_t(c_1 \mathbf{u})
+ D_1 \frac{4(1-\phi)c_1}{W} \mathbf{n}\right]$. -/
noncomputable def localGradC1 (τh₁ δt W φ c₁ : ℝ) (h₁ : ι → ℝ)
    (u dtC₁U n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let D₁ := bgkDiffusivity τh₁ δt L.soundSpeed
  (1 / (τh₁ * δt * L.soundSpeed ^ 2)) •
    (-(∑ i, h₁ i • L.vel i) + c₁ • u - (δt / 2) • dtC₁U +
      (D₁ * (4 * (1 - φ) * c₁ / W)) • n)

/-- Unfolding lemma for `localGradC1`. -/
theorem localGradC1_def (τh₁ δt W φ c₁ : ℝ) (h₁ : ι → ℝ)
    (u dtC₁U n : EuclideanSpace ℝ (Fin d)) :
    localGradC1 L τh₁ δt W φ c₁ h₁ u dtC₁U n =
      (1 / (τh₁ * δt * L.soundSpeed ^ 2)) •
        (-(∑ i, h₁ i • L.vel i) + c₁ • u - (δt / 2) • dtC₁U +
          (bgkDiffusivity τh₁ δt L.soundSpeed * (4 * (1 - φ) * c₁ / W)) • n) :=
  rfl

/-- Local LB gradient scheme for species 2 (`\ref{39}`b, Eq. 342):
$\nabla c_2 = \frac{1}{\tau_{h_2} \delta t c_s^2} \left[-\sum_i \mathbf{c}_i h_{2,i}
+ c_2 \mathbf{u} - \frac{\delta t}{2} \partial_t(c_2 \mathbf{u})
- D_2 \frac{4\phi c_2}{W} \mathbf{n}\right]$. -/
noncomputable def localGradC2 (τh₂ δt W φ c₂ : ℝ) (h₂ : ι → ℝ)
    (u dtC₂U n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let D₂ := bgkDiffusivity τh₂ δt L.soundSpeed
  (1 / (τh₂ * δt * L.soundSpeed ^ 2)) •
    (-(∑ i, h₂ i • L.vel i) + c₂ • u - (δt / 2) • dtC₂U -
      (D₂ * (4 * φ * c₂ / W)) • n)

/-- Unfolding lemma for `localGradC2`. -/
theorem localGradC2_def (τh₂ δt W φ c₂ : ℝ) (h₂ : ι → ℝ)
    (u dtC₂U n : EuclideanSpace ℝ (Fin d)) :
    localGradC2 L τh₂ δt W φ c₂ h₂ u dtC₂U n =
      (1 / (τh₂ * δt * L.soundSpeed ^ 2)) •
        (-(∑ i, h₂ i • L.vel i) + c₂ • u - (δt / 2) • dtC₂U -
          (bgkDiffusivity τh₂ δt L.soundSpeed * (4 * φ * c₂ / W)) • n) :=
  rfl

/-- Repaired local LB gradient norm formula for the phase field (Eqs. 348–354):
$|\nabla \phi| = \frac{-\|C\| - B}{D}$ where $D = -\tau_f \delta t c_s^2$,
$B = \frac{4 M \phi(1-\phi)}{W}$ (with $M = \delta t(\tau_f - 1/2)c_s^2$ from Eq. 234), and
$C = \sum_i \mathbf{c}_i f_i - \phi \mathbf{u} + \frac{\delta t}{2}\partial_t(\phi \mathbf{u})$. -/
noncomputable def localGradPhiNorm (τf δt M W φ : ℝ) (f : ι → ℝ)
    (u dtPhiU : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let D := -τf * δt * L.soundSpeed ^ 2
  let B := 4 * M * φ * (1 - φ) / W
  let C := (∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU
  (-‖C‖ - B) / D

/-- Unfolding lemma for `localGradPhiNorm`. -/
theorem localGradPhiNorm_def (τf δt M W φ : ℝ) (f : ι → ℝ)
    (u dtPhiU : EuclideanSpace ℝ (Fin d)) :
    localGradPhiNorm L τf δt M W φ f u dtPhiU =
      (-‖(∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU‖ -
        4 * M * φ * (1 - φ) / W) / (-τf * δt * L.soundSpeed ^ 2) :=
  rfl

/-- Repaired local LB gradient vector formula for the phase field (Eq. 351):
$\nabla \phi = \frac{C}{D + B / |\nabla \phi|}$ with $B = \frac{4 M \phi(1-\phi)}{W}$. -/
noncomputable def localGradPhi (τf δt M W φ : ℝ) (f : ι → ℝ)
    (u dtPhiU : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let D := -τf * δt * L.soundSpeed ^ 2
  let B := 4 * M * φ * (1 - φ) / W
  let C := (∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU
  let gNorm := localGradPhiNorm L τf δt M W φ f u dtPhiU
  (1 / (D + B / gNorm)) • C

/-- Unfolding lemma for `localGradPhi`. -/
theorem localGradPhi_def (τf δt M W φ : ℝ) (f : ι → ℝ)
    (u dtPhiU : EuclideanSpace ℝ (Fin d)) :
    localGradPhi L τf δt M W φ f u dtPhiU =
      (1 / (-τf * δt * L.soundSpeed ^ 2 +
        (4 * M * φ * (1 - φ) / W) / localGradPhiNorm L τf δt M W φ f u dtPhiU)) •
        ((∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU) :=
  rfl

/-- Exactness of `localGradPhiNorm` and `localGradPhi` (Eqs. 348–354): whenever the
non-equilibrium momentum flux
$C = \sum_i \mathbf{c}_i f_i - \phi \mathbf{u} + \frac{\delta t}{2}\partial_t(\phi \mathbf{u})$
satisfies the first-order phase-field Chapman–Enskog identity
$C = (-\tau_f \delta t c_s^2 + \frac{4 M \phi(1-\phi)/W}{\|\nabla\phi\|})\nabla\phi$
with $\nabla\phi \neq 0$, $D = -\tau_f \delta t c_s^2 \neq 0$, and
$D + B / \|\nabla\phi\| < 0$, the local scheme recovers $\|\nabla\phi\|$ and $\nabla\phi$
identically for every time step $\delta t \neq 0$. -/
theorem localGradPhi_exact {τf δt M W φ : ℝ} {f : ι → ℝ}
    {u dtPhiU gradPhi : EuclideanSpace ℝ (Fin d)}
    (hgrad : gradPhi ≠ 0)
    (hD : -τf * δt * L.soundSpeed ^ 2 ≠ 0)
    (hcoef_neg : -τf * δt * L.soundSpeed ^ 2 +
      (4 * M * φ * (1 - φ) / W) / ‖gradPhi‖ < 0)
    (hC : (∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU =
      (-τf * δt * L.soundSpeed ^ 2 +
        (4 * M * φ * (1 - φ) / W) / ‖gradPhi‖) • gradPhi) :
    localGradPhiNorm L τf δt M W φ f u dtPhiU = ‖gradPhi‖ ∧
      localGradPhi L τf δt M W φ f u dtPhiU = gradPhi := by
  set D := -τf * δt * L.soundSpeed ^ 2
  set B := 4 * M * φ * (1 - φ) / W
  change D + B / ‖gradPhi‖ < 0 at hcoef_neg
  have hgnorm_pos : 0 < ‖gradPhi‖ := norm_pos_iff.mpr hgrad
  have h1 : B / ‖gradPhi‖ * ‖gradPhi‖ = B := div_mul_cancel₀ B hgnorm_pos.ne'
  have hnormC : ‖(∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU‖ =
      -(D + B / ‖gradPhi‖) * ‖gradPhi‖ := by
    rw [hC, norm_smul, Real.norm_eq_abs, abs_of_neg hcoef_neg]
  have hrecNorm : localGradPhiNorm L τf δt M W φ f u dtPhiU = ‖gradPhi‖ := by
    rw [localGradPhiNorm_def]
    change (-‖(∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU‖ - B) / D = ‖gradPhi‖
    rw [hnormC]
    have hnum : -(-(D + B / ‖gradPhi‖) * ‖gradPhi‖) - B = D * ‖gradPhi‖ := by
      calc
        -(-(D + B / ‖gradPhi‖) * ‖gradPhi‖) - B =
            D * ‖gradPhi‖ + B / ‖gradPhi‖ * ‖gradPhi‖ - B := by ring
        _ = D * ‖gradPhi‖ := by rw [h1]; ring
    rw [hnum, mul_div_cancel_left₀ _ hD]
  refine ⟨hrecNorm, ?_⟩
  rw [localGradPhi_def]
  change (1 / (D + B / localGradPhiNorm L τf δt M W φ f u dtPhiU)) •
    ((∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU) = gradPhi
  rw [hrecNorm, hC, smul_smul, one_div_mul_cancel hcoef_neg.ne, one_smul]

/-- Unrepaired phase-field gradient norm formula printed in `document.tex:354`, which uses
$B_{\mathrm{paper}} = 4 M \delta t \phi(1-\phi)/W$ with an extra factor of $\delta t$. -/
noncomputable def paperLocalGradPhiNorm (τf δt M W φ : ℝ) (f : ι → ℝ)
    (u dtPhiU : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let D := -τf * δt * L.soundSpeed ^ 2
  let B := 4 * M * δt * φ * (1 - φ) / W
  let C := (∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU
  (-‖C‖ - B) / D

/-- Unfolding lemma for `paperLocalGradPhiNorm`. -/
theorem paperLocalGradPhiNorm_def (τf δt M W φ : ℝ) (f : ι → ℝ)
    (u dtPhiU : EuclideanSpace ℝ (Fin d)) :
    paperLocalGradPhiNorm L τf δt M W φ f u dtPhiU =
      (-‖(∑ i, f i • L.vel i) - φ • u + (δt / 2) • dtPhiU‖ -
        4 * M * δt * φ * (1 - φ) / W) / (-τf * δt * L.soundSpeed ^ 2) :=
  rfl

/-- Concrete `D2Q9` counterexample showing that `paperLocalGradPhiNorm` (`document.tex:354`)
fails to recover $\|\nabla\phi\|$ when $\delta t \neq 1$: on `d2q9` with $\delta t = 2$,
$\tau_f = 1$, $M = \mathrm{phaseFieldMobility}\;\mathrm{d2q9}\;1\;2 = 1/3$, $W = 1$,
$\phi = 1/2$, and $\nabla\phi = \mathbf{c}_1 \neq 0$, a distribution $f$ satisfying the exact
first-order phase-field moment identity has `paperLocalGradPhiNorm ≠ ‖∇φ‖`, whereas the repaired
`localGradPhiNorm` recovers `‖∇φ‖` identically. -/
theorem paperLocalGradPhiNorm_counterexample_d2q9 :
    let δt : ℝ := 2
    let τf : ℝ := 1
    let M : ℝ := phaseFieldMobility d2q9 τf δt
    let W : ℝ := 1
    let φ : ℝ := 1 / 2
    let gradPhi : EuclideanSpace ℝ (Fin 2) := (1 / ‖d2q9.vel 1‖) • d2q9.vel 1
    let coef : ℝ := -τf * δt * d2q9.soundSpeed ^ 2 + (4 * M * φ * (1 - φ) / W) / ‖gradPhi‖
    let f : Fin 9 → ℝ := fun i ↦
      phaseFieldEq d2q9 φ 0 i +
        ((coef * ‖gradPhi‖) / d2q9.soundSpeed ^ 2) * (d2q9.weight i * inner ℝ (d2q9.vel i) gradPhi)
    gradPhi ≠ 0 ∧
      ((∑ i, f i • d2q9.vel i) - φ • 0 + (δt / 2) • 0 = coef • gradPhi) ∧
      localGradPhiNorm d2q9 τf δt M W φ f 0 0 = ‖gradPhi‖ ∧
      paperLocalGradPhiNorm d2q9 τf δt M W φ f 0 0 ≠ ‖gradPhi‖ := by
  intro δt τf M W φ gradPhi coef f
  have hv1_pos : 0 < ‖d2q9.vel 1‖ := norm_pos_iff.mpr d2q9_vel_one_ne_zero
  have hgnorm : ‖gradPhi‖ = 1 := by
    simp only [gradPhi, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hv1_pos),
      one_div_mul_cancel hv1_pos.ne']
  have hgrad : gradPhi ≠ 0 := by
    intro h
    simp [h] at hgnorm
  have hcs2 : d2q9.soundSpeed ^ 2 = 1 / 3 := by
    rw [d2q9_soundSpeed, Real.sq_sqrt (by norm_num)]
  have hM : M = 1 / 3 := by
    simp only [M, phaseFieldMobility_def, bgkDiffusivity_def, hcs2, τf, δt]
    norm_num
  have hcoef_val : coef = -1 / 3 := by
    simp only [coef, hcs2, hM, hgnorm, τf, δt, W, φ]
    norm_num
  have hmom : (∑ i, f i • d2q9.vel i) - φ • 0 + (δt / 2) • 0 = coef • gradPhi := by
    have hsum_f : ∑ i, f i • d2q9.vel i = coef • gradPhi := by
      have h1 : ∀ i, f i • d2q9.vel i =
          phaseFieldEq d2q9 φ 0 i • d2q9.vel i +
            ((coef * ‖gradPhi‖) / d2q9.soundSpeed ^ 2) •
              ((d2q9.weight i * inner ℝ (d2q9.vel i) gradPhi) • d2q9.vel i) := by
        intro i
        simp only [f, add_smul, mul_smul]
      simp_rw [h1, Finset.sum_add_distrib, sum_phaseFieldEq_smul_vel, ← Finset.smul_sum,
        d2q9.sum_weight_mul_inner_smul, smul_zero, zero_add, smul_smul, hgnorm, hcs2]
      ext α
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsum_f]
    simp
  have hrep : localGradPhiNorm d2q9 τf δt M W φ f 0 0 = ‖gradPhi‖ := by
    refine (localGradPhi_exact d2q9 hgrad ?_ ?_ hmom).1
    · simp only [hcs2, τf, δt]; norm_num
    · change coef < 0; rw [hcoef_val]; norm_num
  refine ⟨hgrad, hmom, hrep, ?_⟩
  rw [paperLocalGradPhiNorm_def]
  have hC : (∑ i, f i • d2q9.vel i) - φ • (0 : EuclideanSpace ℝ (Fin 2)) +
      (δt / 2) • (0 : EuclideanSpace ℝ (Fin 2)) = coef • gradPhi := hmom
  rw [hC, norm_smul, Real.norm_eq_abs, hcoef_val, hgnorm, hM, hcs2]
  simp only [τf, δt, W, φ]
  norm_num

/-- Second-order isotropic central difference gradient operator (Eq. 357):
$\nabla \chi(\mathbf{x}) = \sum_{i \neq 0}
\frac{\omega_i \mathbf{c}_i \chi(\mathbf{x} + \mathbf{c}_i \delta t)}{c_s^2 \delta t}$. -/
noncomputable def isotropicGrad [DecidableEq ι] (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (δt : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (L.soundSpeed ^ 2 * δt)) •
    ∑ i ∈ Finset.univ.erase L.rest, (L.weight i * χ (x + δt • L.vel i)) • L.vel i

/-- Unfolding lemma for `isotropicGrad`. -/
theorem isotropicGrad_def [DecidableEq ι] (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (δt : ℝ) :
    isotropicGrad L χ x δt =
      (1 / (L.soundSpeed ^ 2 * δt)) •
        ∑ i ∈ Finset.univ.erase L.rest, (L.weight i * χ (x + δt • L.vel i)) • L.vel i :=
  rfl

/-- Second-order isotropic central difference Laplacian operator (Eq. 361):
$\nabla^2 \chi(\mathbf{x}) = \sum_{i \neq 0}
\frac{2\omega_i [\chi(\mathbf{x} + \mathbf{c}_i \delta t) - \chi(\mathbf{x})]}
{c_s^2 \delta t^2}$. -/
noncomputable def isotropicLaplacian [DecidableEq ι] (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (δt : ℝ) : ℝ :=
  (2 / (L.soundSpeed ^ 2 * δt ^ 2)) *
    ∑ i ∈ Finset.univ.erase L.rest, L.weight i * (χ (x + δt • L.vel i) - χ x)

/-- Unfolding lemma for `isotropicLaplacian`. -/
theorem isotropicLaplacian_def [DecidableEq ι] (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (δt : ℝ) :
    isotropicLaplacian L χ x δt =
      (2 / (L.soundSpeed ^ 2 * δt ^ 2)) *
        ∑ i ∈ Finset.univ.erase L.rest, L.weight i * (χ (x + δt • L.vel i) - χ x) :=
  rfl

/-- Exactness of `isotropicGrad` and `isotropicLaplacian` on any affine scalar field
$\chi(\mathbf{x}) = a + \mathbf{g} \cdot \mathbf{x}$ for $\delta t \neq 0$:
$\nabla \chi(\mathbf{x}) = \mathbf{g}$ and $\nabla^2 \chi(\mathbf{x}) = 0$. -/
theorem isotropic_operators_exact_affine [DecidableEq ι]
    (a : ℝ) (g x : EuclideanSpace ℝ (Fin d)) {δt : ℝ} (hδt : δt ≠ 0) :
    isotropicGrad L (fun y ↦ a + inner ℝ g y) x δt = g ∧
      isotropicLaplacian L (fun y ↦ a + inner ℝ g y) x δt = 0 := by
  have hden : L.soundSpeed ^ 2 * δt ≠ 0 := mul_ne_zero L.soundSpeed_sq_ne_zero hδt
  have hfull1 : ∑ i ∈ Finset.univ.erase L.rest,
      (L.weight i * (a + inner ℝ g (x + δt • L.vel i))) • L.vel i =
      ∑ i, (L.weight i * (a + inner ℝ g (x + δt • L.vel i))) • L.vel i := by
    have h := Finset.add_sum_erase Finset.univ
      (fun i ↦ (L.weight i * (a + inner ℝ g (x + δt • L.vel i))) • L.vel i)
      (Finset.mem_univ L.rest)
    rw [L.vel_rest, smul_zero, zero_add] at h
    exact h
  have hgrad : isotropicGrad L (fun y ↦ a + inner ℝ g y) x δt = g := by
    rw [isotropicGrad_def, hfull1]
    have hterm : ∀ i, (L.weight i * (a + inner ℝ g (x + δt • L.vel i))) • L.vel i =
        (a + inner ℝ g x) • (L.weight i • L.vel i) +
          δt • ((L.weight i * inner ℝ (L.vel i) g) • L.vel i) := by
      intro i
      rw [inner_add_right, inner_smul_right, real_inner_comm g (L.vel i)]
      ext α
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, L.first_moment,
      L.sum_weight_mul_inner_smul, smul_zero, zero_add, smul_smul]
    rw [mul_comm δt, one_div_mul_cancel hden, one_smul]
  refine ⟨hgrad, ?_⟩
  rw [isotropicLaplacian_def]
  have hfull2 : ∑ i ∈ Finset.univ.erase L.rest,
      L.weight i * ((a + inner ℝ g (x + δt • L.vel i)) - (a + inner ℝ g x)) =
      ∑ i, L.weight i * ((a + inner ℝ g (x + δt • L.vel i)) - (a + inner ℝ g x)) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun i ↦ L.weight i * ((a + inner ℝ g (x + δt • L.vel i)) - (a + inner ℝ g x)))
      (Finset.mem_univ L.rest)
    simp only [L.vel_rest, smul_zero, add_zero, sub_self, mul_zero, zero_add] at h
    exact h
  rw [hfull2]
  have hterm2 : ∀ i, L.weight i * ((a + inner ℝ g (x + δt • L.vel i)) - (a + inner ℝ g x)) =
      δt * (L.weight i * inner ℝ (L.vel i) g) := by
    intro i
    rw [inner_add_right, inner_smul_right, real_inner_comm g (L.vel i)]
    ring
  simp_rw [hterm2, ← Finset.mul_sum, L.sum_weight_mul_inner, mul_zero]

/-- Exactness of `isotropicLaplacian` on the quadratic potential
$\chi(\mathbf{x}) = \|\mathbf{x}\|^2$ at the origin for $\delta t \neq 0$:
$\nabla^2(\|\cdot\|^2)(0) = 2 d$. -/
theorem isotropicLaplacian_norm_sq_zero [DecidableEq ι] {δt : ℝ} (hδt : δt ≠ 0) :
    isotropicLaplacian L (fun y ↦ ‖y‖ ^ 2) 0 δt = 2 * (d : ℝ) := by
  rw [isotropicLaplacian_def]
  have hfull : ∑ i ∈ Finset.univ.erase L.rest,
      L.weight i * (‖(0 : EuclideanSpace ℝ (Fin d)) + δt • L.vel i‖ ^ 2 -
        ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      ∑ i, L.weight i * (δt ^ 2 * ‖L.vel i‖ ^ 2) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun i ↦ L.weight i * (‖(0 : EuclideanSpace ℝ (Fin d)) + δt • L.vel i‖ ^ 2 -
        ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2))
      (Finset.mem_univ L.rest)
    have hrest : L.weight L.rest * (‖(0 : EuclideanSpace ℝ (Fin d)) + δt • L.vel L.rest‖ ^ 2 -
        ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) = 0 := by
      simp [L.vel_rest]
    rw [hrest, zero_add] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [norm_smul, Real.norm_eq_abs, mul_pow]
  have hnormsq : ∑ i, L.weight i * ‖L.vel i‖ ^ 2 = (d : ℝ) * L.soundSpeed ^ 2 := by
    have h1 : ∀ i, L.weight i * ‖L.vel i‖ ^ 2 =
        ∑ α : Fin d, L.weight i * L.vel i α * L.vel i α := by
      intro i
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp [L.second_moment]
  rw [hfull]
  have h2 : ∑ i, L.weight i * (δt ^ 2 * ‖L.vel i‖ ^ 2) =
      δt ^ 2 * ∑ i, L.weight i * ‖L.vel i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2, hnormsq]
  field_simp [L.soundSpeed_pos.ne', hδt]

end LocalGradients

end Papers.arxiv_2402_15752
