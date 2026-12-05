module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyasu Koizumi, "Constrained Hamiltonian
   dynamics for electrons in magnetic field and additional forces besides the Lorentz force
   acting on electrons", arXiv:2404.18019 (v1), https://arxiv.org/abs/2404.18019, DOI:
   https://doi.org/10.1088/1751-8121/ad8199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Papers.arxiv_2404_18019.VectorCalculusCompat

/-!
# Electromagnetic Potentials, Gauge Invariance, and Generalized Newton Dynamics

Formalization of Sections 1, 2.2–2.3, and 3.1–3.2 of Hiroyasu Koizumi, *Constrained Hamiltonian
dynamics for electrons in magnetic field and additional forces besides the Lorentz force acting
on electrons* (`arXiv:2404.18019v1`).

## Main declarations

* `lorentzForce`, `electricFieldPot`, `magneticFieldPot`, `quantumVelocityField`,
  `chemicalPotential`, `convectiveDerivative`: electromagnetic potentials, Lorentz force,
  Berry-phase electron velocity field, chemical potential, and convective derivative on
  $\mathbb{R}^3 \times \mathbb{R}$.
* `magneticFieldPot_gauge_invariant`, `electricFieldPot_gauge_invariant`,
  `quantumVelocityField_gauge_invariant`, `chemicalPotential_gauge_invariant`: gauge invariance
  under simultaneous electromagnetic and Berry-phase transformations.
* `convectiveDerivative_quantumVelocityField_eq`: convective acceleration expansion retaining
  singularity curl and space-time derivative commutator terms.
* `generalized_newton_before_chem_pot`, `generalized_newton_eq`,
  `generalized_newton_eq_of_contDiff_spacetime`: generalized Newton equations with electromagnetic,
  chemical-potential gradient, kinetic-energy gradient, and Berry-phase singularity forces.
* `single_valued_chi_newton_eq`, `classical_single_electron_newton_eq`,
  `steady_wire_ohmic_balance`, `steady_wire_drift_velocity`: single-valued phase, classical
  single-electron, and steady-state Ohmic wire reductions.

## Source correspondence

* Section 1: `lorentzForce`, `electricFieldPot`,
  `magneticFieldPot`.
* Section 2.2 (`\label{eq12v2}`, lines 717–732): `quantumVelocityField`,
  `convectiveDerivative`, `convectiveDerivative_quantumVelocityField_eq`.
* Section 2.3 (lines 741–780): `chemicalPotential`,
  `quantumVelocityField_gauge_invariant`, `chemicalPotential_gauge_invariant`,
  `generalized_newton_before_chem_pot`, `generalized_newton_eq`,
  `generalized_newton_eq_of_contDiff_spacetime`.
* Section 3.1 (lines 786–792): `classical_single_electron_newton_eq`.
* Section 3.2: `single_valued_chi_newton_eq`,
  `steady_wire_ohmic_balance`, `steady_wire_drift_velocity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18019.Dynamics

open ContinuousLinearMap EuclideanSpace IncompressibleNavierStokes InnerProductSpace
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Electromagnetic fields, quantum velocity field, and convective derivative -/

section Definitions

/-- Lorentz force $\mathbf{F}_{\mathrm{Lorentz}} = q(\mathbf{E} + \mathbf{v} \times \mathbf{B})$
acting on a particle of charge $q$ moving with velocity $\mathbf{v}$ in electric field
$\mathbf{E}$ and magnetic field $\mathbf{B}$. -/
@[expose] def lorentzForce (q : ℝ) (E B v : Vec3) : Vec3 :=
  q • (E + crossProduct3D v B)

theorem lorentzForce_def :
    lorentzForce = fun q E B v ↦ q • (E + crossProduct3D v B) := rfl

@[simp] theorem lorentzForce_apply (q : ℝ) (E B v : Vec3) :
    lorentzForce q E B v = q • (E + crossProduct3D v B) := rfl

/-- Electric field $\mathbf{E}(x, t) = -\partial_t \mathbf{A}(x, t) - \nabla \varphi(x, t)$
determined by a vector potential $\mathbf{A}$ and scalar potential $\varphi$. -/
@[expose] def electricFieldPot (A : Vec3 → ℝ → Vec3) (φ : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ) : Vec3 :=
  -deriv (A x) t - ∇ (fun y ↦ φ y t) x

theorem electricFieldPot_def :
    electricFieldPot = fun A φ x t ↦ -deriv (A x) t - ∇ (fun y ↦ φ y t) x := rfl

@[simp] theorem electricFieldPot_apply (A : Vec3 → ℝ → Vec3) (φ : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ) :
    electricFieldPot A φ x t = -deriv (A x) t - ∇ (fun y ↦ φ y t) x := rfl

/-- Magnetic field $\mathbf{B}(x, t) = (\nabla \times \mathbf{A})(x, t)$ determined by a vector
potential $\mathbf{A}$. -/
@[expose] def magneticFieldPot (A : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  vecCurl (fun y ↦ A y t) x

theorem magneticFieldPot_def :
    magneticFieldPot = fun A x t ↦ vecCurl (fun y ↦ A y t) x := rfl

@[simp] theorem magneticFieldPot_apply (A : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    magneticFieldPot A x t = vecCurl (fun y ↦ A y t) x := rfl

/-- Electron velocity field
$\mathbf{v}(x, t) = \frac{e}{m_e}\left(\mathbf{A}(x, t) - \frac{\hbar}{2e} \nabla \chi(x, t)\right)$
incorporating the vector potential $\mathbf{A}$ and the Berry-connection phase $\chi$. -/
@[expose] def quantumVelocityField (e m_e hbar : ℝ) (A : Vec3 → ℝ → Vec3) (χ : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ) : Vec3 :=
  (e / m_e) • (A x t - (hbar / (2 * e)) • ∇ (fun y ↦ χ y t) x)

theorem quantumVelocityField_def :
    quantumVelocityField = fun e m_e hbar A χ x t ↦
      (e / m_e) • (A x t - (hbar / (2 * e)) • ∇ (fun y ↦ χ y t) x) := rfl

@[simp] theorem quantumVelocityField_apply (e m_e hbar : ℝ) (A : Vec3 → ℝ → Vec3)
    (χ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    quantumVelocityField e m_e hbar A χ x t =
      (e / m_e) • (A x t - (hbar / (2 * e)) • ∇ (fun y ↦ χ y t) x) := rfl

/-- Gauge-invariant chemical potential
$\mu(x, t) = e\left(\varphi(x, t) + \frac{\hbar}{2e} \partial_t \chi(x, t)\right)$
combining the scalar potential $\varphi$ and the temporal derivative of $\chi$. -/
@[expose] def chemicalPotential (e hbar : ℝ) (φ χ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) : ℝ :=
  e * (φ x t + (hbar / (2 * e)) * deriv (χ x) t)

theorem chemicalPotential_def :
    chemicalPotential = fun e hbar φ χ x t ↦
      e * (φ x t + (hbar / (2 * e)) * deriv (χ x) t) := rfl

@[simp] theorem chemicalPotential_apply (e hbar : ℝ) (φ χ : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ) :
    chemicalPotential e hbar φ χ x t =
      e * (φ x t + (hbar / (2 * e)) * deriv (χ x) t) := rfl

/-- Material (convective) time derivative
$\frac{d\mathbf{v}}{dt}(x, t) = \partial_t \mathbf{v}(x, t) +
(\mathbf{v} \cdot \nabla)\mathbf{v}(x, t)$ of a time-dependent spatial velocity field
$\mathbf{v}$. -/
@[expose] def convectiveDerivative (v : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  deriv (v x) t + spatialConvection (fun y ↦ v y t) (fun y ↦ v y t) x

theorem convectiveDerivative_def :
    convectiveDerivative = fun v x t ↦
      deriv (v x) t + spatialConvection (fun y ↦ v y t) (fun y ↦ v y t) x := rfl

@[simp] theorem convectiveDerivative_apply (v : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    convectiveDerivative v x t =
      deriv (v x) t + spatialConvection (fun y ↦ v y t) (fun y ↦ v y t) x := rfl

/-- Relation $\partial_t \mathbf{A}(x, t) = -\mathbf{E}(x, t) - \nabla \varphi(x, t)$ solving
the electric-potential definition for $\partial_t \mathbf{A}$. -/
theorem deriv_pot_eq_neg_electricFieldPot_sub_gradient (A : Vec3 → ℝ → Vec3)
    (φ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    deriv (A x) t = -electricFieldPot A φ x t - ∇ (fun y ↦ φ y t) x := by
  simp only [electricFieldPot_apply]
  abel

end Definitions

/-! ### 2. Private vector-calculus and differentiability helpers -/

section Helpers

private lemma crossProduct3D_add_right (a b c : Vec3) :
    crossProduct3D a (b + c) = crossProduct3D a b + crossProduct3D a c := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

private lemma crossProduct3D_sub_right (a b c : Vec3) :
    crossProduct3D a (b - c) = crossProduct3D a b - crossProduct3D a c := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

private lemma crossProduct3D_smul_right (r : ℝ) (a b : Vec3) :
    crossProduct3D a (r • b) = r • crossProduct3D a b := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

private lemma gradient_add_apply {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y + g y) x = ∇ f x + ∇ g x := by
  have hfn : (fun y ↦ f y + g y) = f + g := rfl
  simp [gradient, hfn, fderiv_add hf hg]

private lemma gradient_sub_apply {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x := by
  have hfn : (fun y ↦ f y - g y) = f - g := rfl
  simp [gradient, hfn, fderiv_sub hf hg]

private lemma gradient_const_mul_apply (c : ℝ) {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x := by
  have hfn : (fun y ↦ c * f y) = c • f := rfl
  simp [gradient, hfn, fderiv_const_smul hf c]

private lemma deriv_add_vec {u w : ℝ → Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hw : DifferentiableAt ℝ w t) :
    deriv (fun s ↦ u s + w s) t = deriv u t + deriv w t :=
  (hu.hasDerivAt.add hw.hasDerivAt).deriv

private lemma deriv_sub_vec {u w : ℝ → Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hw : DifferentiableAt ℝ w t) :
    deriv (fun s ↦ u s - w s) t = deriv u t - deriv w t :=
  (hu.hasDerivAt.sub hw.hasDerivAt).deriv

private lemma deriv_const_smul_vec (c : ℝ) {u : ℝ → Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ c • u s) t = c • deriv u t :=
  (hu.hasDerivAt.const_smul c).deriv

private lemma deriv_add_real {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ f s + g s) t = deriv f t + deriv g t :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

private lemma deriv_const_mul_real (c : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ c * f s) t = c * deriv f t := by
  have h := (hf.hasDerivAt.const_smul c).deriv
  simp only [smul_eq_mul] at h
  exact h

private lemma differentiableAt_quantumVelocityField_space (e m_e hbar : ℝ)
    {A : Vec3 → ℝ → Vec3} {χ : Vec3 → ℝ → ℝ} {x : Vec3} {t : ℝ}
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hgradχx : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ χ z t) y) x) :
    DifferentiableAt ℝ (fun y ↦ quantumVelocityField e m_e hbar A χ y t) x := by
  have heq : (fun y ↦ quantumVelocityField e m_e hbar A χ y t) =
      fun y ↦ (e / m_e) • (A y t - (hbar / (2 * e)) • ∇ (fun z ↦ χ z t) y) := rfl
  rw [heq]
  exact (hAx.sub (hgradχx.const_smul (hbar / (2 * e)))).const_smul (e / m_e)

private lemma differentiableAt_norm_sq_space {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y ↦ ‖w y‖ ^ 2) x := by
  have heq : (fun y ↦ ‖w y‖ ^ 2) = fun y ↦ ∑ j : Fin 3, w y j * w y j :=
    funext fun y ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  rw [heq]
  have hcoord : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ w y j) x :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hw
  exact DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).mul (hcoord j)

private lemma differentiableAt_gradient_time_of_contDiff {χ : Vec3 → ℝ → ℝ}
    (hχ : ContDiff ℝ 2 (Function.uncurry χ)) (x : Vec3) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ χ y s) x) t := by
  have hχ1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry χ)) :=
    hχ.fderiv_right (m := 1) (by norm_num)
  have hf_fst : ∀ s : ℝ, fderiv ℝ (fun y ↦ χ y s) x =
      (fderiv ℝ (Function.uncurry χ) (x, s)).comp (inl ℝ Vec3 ℝ) := fun s ↦ by
    ext v
    have hcomp : HasFDerivAt (fun y : Vec3 ↦ (y, s)) (inl ℝ Vec3 ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have hfun : (Function.uncurry χ ∘ fun y : Vec3 ↦ (y, s)) = fun y ↦ χ y s := rfl
    rw [← hfun]
    exact congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L v)
      (((hχ.differentiable (by norm_num) (x, s)).hasFDerivAt.comp x hcomp).fderiv)
  have hd_fderiv : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fun y ↦ χ y s) x) t := by
    rw [show (fun s ↦ fderiv ℝ (fun y ↦ χ y s) x) =
        fun s ↦ (fderiv ℝ (Function.uncurry χ) (x, s)).comp (inl ℝ Vec3 ℝ) from funext hf_fst]
    let compInl : (Vec3 × ℝ →L[ℝ] ℝ) →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
      (compL ℝ Vec3 (Vec3 × ℝ) ℝ).flip (inl ℝ Vec3 ℝ)
    exact compInl.differentiableAt.comp t
      ((hχ1.differentiable one_ne_zero (x, t)).comp t
        ((differentiableAt_const x).prodMk differentiableAt_id))
  exact ((toDual ℝ Vec3).symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
    ).comp t hd_fderiv

private lemma differentiableAt_timeDeriv_space_of_contDiff {χ : Vec3 → ℝ → ℝ}
    (hχ : ContDiff ℝ 2 (Function.uncurry χ)) (x : Vec3) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ deriv (χ y) t) x := by
  have hχ1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry χ)) :=
    hχ.fderiv_right (m := 1) (by norm_num)
  have hderiv_eq : (fun y ↦ deriv (χ y) t) =
      fun y ↦ fderiv ℝ (Function.uncurry χ) (y, t) (0, 1) := by
    ext y
    have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : Vec3), (1 : ℝ)) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    have hfun : (Function.uncurry χ ∘ fun s : ℝ ↦ (y, s)) = χ y := rfl
    rw [← hfun]
    exact ((hχ.differentiable (by norm_num) (y, t)).hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  rw [hderiv_eq]
  have harg : DifferentiableAt ℝ (fun y : Vec3 ↦ (y, t)) x :=
    (differentiableAt_id (𝕜 := ℝ) (x := x)).prodMk (differentiableAt_const t)
  exact ((hχ1.clm_apply contDiff_const).differentiable one_ne_zero (x, t)).comp x harg

end Helpers

/-! ### 3. Electromagnetic and Berry-phase gauge invariance -/

section GaugeInvariance

/-- Invariance of the magnetic field $\mathbf{B} = \nabla \times \mathbf{A}$ under a spatial
gradient gauge transformation $\mathbf{A} \mapsto \mathbf{A} + \nabla \Lambda$. -/
theorem magneticFieldPot_gauge_invariant (A : Vec3 → ℝ → Vec3) (Λ : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ)
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hΛ : ContDiff ℝ 2 (fun y ↦ Λ y t)) :
    magneticFieldPot (fun y s ↦ A y s + ∇ (fun z ↦ Λ z s) y) x t =
      magneticFieldPot A x t := by
  have hgradΛ : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ Λ z t) y) x :=
    (hΛ.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hadd : vecCurl ((fun y ↦ A y t) + fun y ↦ ∇ (fun z ↦ Λ z t) y) x =
      vecCurl (fun y ↦ A y t) x + vecCurl (fun y ↦ ∇ (fun z ↦ Λ z t) y) x :=
    vecCurl_add hAx hgradΛ
  simp only [magneticFieldPot_apply]
  change vecCurl ((fun y ↦ A y t) + fun y ↦ ∇ (fun z ↦ Λ z t) y) x = vecCurl (fun y ↦ A y t) x
  rw [hadd, vecCurl_gradient_eq_zero hΛ x, add_zero]

/-- Invariance of the electric field $\mathbf{E} = -\partial_t \mathbf{A} - \nabla \varphi$
under a space-time gauge transformation
$(\mathbf{A}, \varphi) \mapsto (\mathbf{A} + \nabla \Lambda, \varphi - \partial_t \Lambda)$. -/
theorem electricFieldPot_gauge_invariant (A : Vec3 → ℝ → Vec3)
    (φ Λ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hAt : DifferentiableAt ℝ (A x) t)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hΛ : ContDiff ℝ 2 (Function.uncurry Λ)) :
    electricFieldPot (fun y s ↦ A y s + ∇ (fun z ↦ Λ z s) y)
      (fun y s ↦ φ y s - deriv (Λ y) s) x t = electricFieldPot A φ x t := by
  have hgradΛt : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ Λ y s) x) t :=
    differentiableAt_gradient_time_of_contDiff hΛ x t
  have hdtΛx : DifferentiableAt ℝ (fun y ↦ deriv (Λ y) t) x :=
    differentiableAt_timeDeriv_space_of_contDiff hΛ x t
  have hcomm : deriv (fun s ↦ ∇ (fun y ↦ Λ y s) x) t = ∇ (fun y ↦ deriv (Λ y) t) x :=
    deriv_gradient_eq_gradient_deriv hΛ x t
  simp only [electricFieldPot_apply]
  rw [deriv_add_vec hAt hgradΛt, gradient_sub_apply hφx hdtΛx, hcomm]
  abel

/-- Gauge invariance of the electron velocity field
$\mathbf{v} = \frac{e}{m_e}\left(\mathbf{A} - \frac{\hbar}{2e}\nabla\chi\right)$
under $\mathbf{A} \mapsto \mathbf{A} + \nabla\Lambda$ and
$\chi \mapsto \chi + \frac{2e}{\hbar}\Lambda$. -/
theorem quantumVelocityField_gauge_invariant (e m_e hbar : ℝ) (he : e ≠ 0) (hhbar : hbar ≠ 0)
    (A : Vec3 → ℝ → Vec3) (χ Λ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hχx : DifferentiableAt ℝ (fun y ↦ χ y t) x)
    (hΛx : DifferentiableAt ℝ (fun y ↦ Λ y t) x) :
    quantumVelocityField e m_e hbar
      (fun y s ↦ A y s + ∇ (fun z ↦ Λ z s) y)
      (fun y s ↦ χ y s + (2 * e / hbar) * Λ y s) x t =
      quantumVelocityField e m_e hbar A χ x t := by
  simp only [quantumVelocityField_apply]
  rw [gradient_add_apply hχx (hΛx.const_mul (2 * e / hbar)),
    gradient_const_mul_apply (2 * e / hbar) hΛx, smul_add, smul_smul]
  have hcoeff : (hbar / (2 * e)) * (2 * e / hbar) = 1 := by
    field_simp [he, hhbar]
  rw [hcoeff, one_smul]
  congr 1
  abel

/-- Gauge invariance of the chemical potential
$\mu = e\left(\varphi + \frac{\hbar}{2e}\partial_t\chi\right)$
under $\varphi \mapsto \varphi - \partial_t\Lambda$ and
$\chi \mapsto \chi + \frac{2e}{\hbar}\Lambda$. -/
theorem chemicalPotential_gauge_invariant (e hbar : ℝ) (he : e ≠ 0) (hhbar : hbar ≠ 0)
    (φ χ Λ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hχt : DifferentiableAt ℝ (χ x) t)
    (hΛt : DifferentiableAt ℝ (Λ x) t) :
    chemicalPotential e hbar
      (fun y s ↦ φ y s - deriv (Λ y) s)
      (fun y s ↦ χ y s + (2 * e / hbar) * Λ y s) x t =
      chemicalPotential e hbar φ χ x t := by
  simp only [chemicalPotential_apply]
  rw [deriv_add_real hχt (hΛt.const_mul (2 * e / hbar)),
    deriv_const_mul_real (2 * e / hbar) hΛt]
  have hcoeff : (hbar / (2 * e)) * (2 * e / hbar) = 1 := by
    field_simp [he, hhbar]
  congr 1
  calc
    φ x t - deriv (Λ x) t + hbar / (2 * e) * (deriv (χ x) t + 2 * e / hbar * deriv (Λ x) t) =
      φ x t - deriv (Λ x) t + hbar / (2 * e) * deriv (χ x) t +
        ((hbar / (2 * e)) * (2 * e / hbar)) * deriv (Λ x) t := by ring
    _ = φ x t + hbar / (2 * e) * deriv (χ x) t := by
      rw [hcoeff]; ring

end GaugeInvariance

/-! ### 4. Convective velocity derivative and generalized Newton equation -/

section GeneralizedNewton

/-- Convective time derivative of the quantum velocity field $\mathbf{v}$, expanding
$\frac{d\mathbf{v}}{dt} = \partial_t \mathbf{v} + \frac{1}{2}\nabla \|\mathbf{v}\|^2 -
\mathbf{v} \times (\nabla \times \mathbf{v})$ into vector-potential and Berry-phase
contributions while preserving $\nabla \times (\nabla \chi)$ for multi-valued $\chi$. -/
theorem convectiveDerivative_quantumVelocityField_eq (e m_e hbar : ℝ) (he : e ≠ 0)
    (A : Vec3 → ℝ → Vec3) (χ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hgradχx : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ χ z t) y) x)
    (hAt : DifferentiableAt ℝ (A x) t)
    (hgradχt : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ χ y s) x) t) :
    convectiveDerivative (quantumVelocityField e m_e hbar A χ) x t =
      (e / m_e) • deriv (A x) t -
      (hbar / (2 * m_e)) • deriv (fun s ↦ ∇ (fun y ↦ χ y s) x) t +
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖quantumVelocityField e m_e hbar A χ y t‖ ^ 2) x -
      (e / m_e) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (magneticFieldPot A x t) +
      (hbar / (2 * m_e)) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (vecCurl (fun y ↦ ∇ (fun z ↦ χ z t) y) x) := by
  let v := quantumVelocityField e m_e hbar A χ
  have hvx : DifferentiableAt ℝ (fun y ↦ v y t) x :=
    differentiableAt_quantumVelocityField_space e m_e hbar hAx hgradχx
  have hdt_v : deriv (v x) t =
      (e / m_e) • deriv (A x) t -
      (hbar / (2 * m_e)) • deriv (fun s ↦ ∇ (fun y ↦ χ y s) x) t := by
    have hd1 : deriv (fun s ↦ (hbar / (2 * e)) • ∇ (fun y ↦ χ y s) x) t =
        (hbar / (2 * e)) • deriv (fun s ↦ ∇ (fun y ↦ χ y s) x) t :=
      deriv_const_smul_vec (hbar / (2 * e)) hgradχt
    have hd2 : deriv (fun s ↦ A x s - (hbar / (2 * e)) • ∇ (fun y ↦ χ y s) x) t =
        deriv (A x) t - deriv (fun s ↦ (hbar / (2 * e)) • ∇ (fun y ↦ χ y s) x) t :=
      deriv_sub_vec hAt (hgradχt.const_smul (hbar / (2 * e)))
    have hd3 : deriv (v x) t =
        (e / m_e) • deriv (fun s ↦ A x s - (hbar / (2 * e)) • ∇ (fun y ↦ χ y s) x) t :=
      deriv_const_smul_vec (e / m_e) (hAt.sub (hgradχt.const_smul (hbar / (2 * e))))
    rw [hd3, hd2, hd1, smul_sub, smul_smul]
    have hcoeff : (e / m_e) * (hbar / (2 * e)) = hbar / (2 * m_e) := by
      field_simp [he]
    rw [hcoeff]
  have hcurl_v : vecCurl (fun y ↦ v y t) x =
      (e / m_e) • (magneticFieldPot A x t -
        (hbar / (2 * e)) • vecCurl (fun y ↦ ∇ (fun z ↦ χ z t) y) x) := by
    have hc1 : vecCurl (fun y ↦ (hbar / (2 * e)) • ∇ (fun z ↦ χ z t) y) x =
        (hbar / (2 * e)) • vecCurl (fun y ↦ ∇ (fun z ↦ χ z t) y) x :=
      vecCurl_smul (hbar / (2 * e)) (fun y ↦ ∇ (fun z ↦ χ z t) y) x
    have hc2 : vecCurl (fun y ↦ A y t - (hbar / (2 * e)) • ∇ (fun z ↦ χ z t) y) x =
        vecCurl (fun y ↦ A y t) x -
          vecCurl (fun y ↦ (hbar / (2 * e)) • ∇ (fun z ↦ χ z t) y) x :=
      vecCurl_sub hAx (hgradχx.const_smul (hbar / (2 * e)))
    have hc3 : vecCurl (fun y ↦ v y t) x =
        (e / m_e) • vecCurl (fun y ↦ A y t - (hbar / (2 * e)) • ∇ (fun z ↦ χ z t) y) x :=
      vecCurl_smul (e / m_e) (fun y ↦ A y t - (hbar / (2 * e)) • ∇ (fun z ↦ χ z t) y) x
    rw [hc3, hc2, hc1, magneticFieldPot_apply]
  have hcross : crossProduct3D (v x t) (vecCurl (fun y ↦ v y t) x) =
      (e / m_e) • crossProduct3D (v x t) (magneticFieldPot A x t) -
      (hbar / (2 * m_e)) • crossProduct3D (v x t)
        (vecCurl (fun y ↦ ∇ (fun z ↦ χ z t) y) x) := by
    rw [hcurl_v, crossProduct3D_smul_right,
      crossProduct3D_sub_right, crossProduct3D_smul_right, smul_sub, smul_smul]
    have hcoeff : (e / m_e) * (hbar / (2 * e)) = hbar / (2 * m_e) := by
      field_simp [he]
    rw [hcoeff]
  rw [convectiveDerivative_apply, hdt_v,
    spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt hvx,
    hcross]
  dsimp only [v]
  abel

/-- Intermediate generalized Newton equation obtained from the convective velocity derivative
by substituting $\partial_t \mathbf{A} = -\mathbf{E} - \nabla \varphi$ and isolating the
commutator $(\nabla \partial_t - \partial_t \nabla)\chi$. -/
theorem generalized_newton_before_chem_pot (e m_e hbar : ℝ) (he : e ≠ 0)
    (A : Vec3 → ℝ → Vec3) (φ χ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hgradχx : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ χ z t) y) x)
    (hAt : DifferentiableAt ℝ (A x) t)
    (hgradχt : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ χ y s) x) t)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hdtχx : DifferentiableAt ℝ (fun y ↦ deriv (χ y) t) x) :
    convectiveDerivative (quantumVelocityField e m_e hbar A χ) x t =
      (-e / m_e) • electricFieldPot A φ x t +
      (-e / m_e) • ∇ (fun y ↦ φ y t + (hbar / (2 * e)) * deriv (χ y) t) x +
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖quantumVelocityField e m_e hbar A χ y t‖ ^ 2) x -
      (e / m_e) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (magneticFieldPot A x t) +
      (hbar / (2 * m_e)) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (vecCurl (fun y ↦ ∇ (fun z ↦ χ z t) y) x) +
      (hbar / (2 * m_e)) • (∇ (fun y ↦ deriv (χ y) t) x -
        deriv (fun s ↦ ∇ (fun y ↦ χ y s) x) t) := by
  rw [convectiveDerivative_quantumVelocityField_eq e m_e hbar he A χ x t hAx hgradχx hAt hgradχt,
    deriv_pot_eq_neg_electricFieldPot_sub_gradient A φ x t,
    gradient_add_apply hφx (hdtχx.const_mul (hbar / (2 * e))),
    gradient_const_mul_apply (hbar / (2 * e)) hdtχx,
    smul_sub, smul_neg, smul_add, smul_smul, smul_sub]
  have hc1 : (e / m_e) • electricFieldPot A φ x t =
      -((-e / m_e) • electricFieldPot A φ x t) := by
    rw [← neg_smul]; congr 1; ring
  have hc2 : (e / m_e) • ∇ (fun y ↦ φ y t) x =
      -((-e / m_e) • ∇ (fun y ↦ φ y t) x) := by
    rw [← neg_smul]; congr 1; ring
  have hc3 : (-e / m_e) * (hbar / (2 * e)) = -(hbar / (2 * m_e)) := by
    field_simp [he]
  rw [hc1, hc2, hc3, neg_smul]
  abel

/-- Generalized Newton equation in terms of the chemical potential $\mu$, retaining both the
spatial curl $\nabla \times (\nabla \chi)$ and the space-time derivative commutator
$(\nabla \partial_t - \partial_t \nabla)\chi$. -/
theorem generalized_newton_eq (e m_e hbar : ℝ) (he : e ≠ 0)
    (A : Vec3 → ℝ → Vec3) (φ χ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hgradχx : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ χ z t) y) x)
    (hAt : DifferentiableAt ℝ (A x) t)
    (hgradχt : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ χ y s) x) t)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hdtχx : DifferentiableAt ℝ (fun y ↦ deriv (χ y) t) x) :
    convectiveDerivative (quantumVelocityField e m_e hbar A χ) x t =
      (-e / m_e) • electricFieldPot A φ x t -
      (1 / m_e) • ∇ (fun y ↦ chemicalPotential e hbar φ χ y t) x +
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖quantumVelocityField e m_e hbar A χ y t‖ ^ 2) x +
      (-e / m_e) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (magneticFieldPot A x t) +
      (hbar / (2 * m_e)) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (vecCurl (fun y ↦ ∇ (fun z ↦ χ z t) y) x) +
      (hbar / (2 * m_e)) • (∇ (fun y ↦ deriv (χ y) t) x -
        deriv (fun s ↦ ∇ (fun y ↦ χ y s) x) t) := by
  have hμ_grad : ∇ (fun y ↦ chemicalPotential e hbar φ χ y t) x =
      e • ∇ (fun y ↦ φ y t + (hbar / (2 * e)) * deriv (χ y) t) x := by
    simp only [chemicalPotential_apply]
    exact gradient_const_mul_apply e (hφx.add (hdtχx.const_mul (hbar / (2 * e))))
  rw [generalized_newton_before_chem_pot e m_e hbar he A φ χ x t hAx hgradχx hAt hgradχt hφx hdtχx,
    hμ_grad, smul_smul]
  have hc1 : (1 / m_e) * e = -(-e / m_e) := by ring
  have hc2 : (e / m_e) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
      (magneticFieldPot A x t) =
      -((-e / m_e) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (magneticFieldPot A x t)) := by
    rw [← neg_smul]; congr 1; ring
  rw [hc1, neg_smul, hc2]
  abel

/-- Generalized Newton equation when the phase field $\chi$ is $C^2$ on space-time: Schwarz
symmetry eliminates both $(\nabla \partial_t - \partial_t \nabla)\chi$ and
$\nabla \times (\nabla \chi)$. -/
theorem generalized_newton_eq_of_contDiff_spacetime (e m_e hbar : ℝ) (he : e ≠ 0)
    (A : Vec3 → ℝ → Vec3) (φ χ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hAt : DifferentiableAt ℝ (A x) t)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hχ : ContDiff ℝ 2 (Function.uncurry χ)) :
    convectiveDerivative (quantumVelocityField e m_e hbar A χ) x t =
      (-e / m_e) • electricFieldPot A φ x t -
      (1 / m_e) • ∇ (fun y ↦ chemicalPotential e hbar φ χ y t) x +
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖quantumVelocityField e m_e hbar A χ y t‖ ^ 2) x +
      (-e / m_e) • crossProduct3D (quantumVelocityField e m_e hbar A χ x t)
        (magneticFieldPot A x t) := by
  have hχ_space : ContDiff ℝ 2 (fun y ↦ χ y t) :=
    hχ.comp (contDiff_id.prodMk contDiff_const)
  have hgradχx : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ χ z t) y) x :=
    (hχ_space.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hgradχt : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ χ y s) x) t :=
    differentiableAt_gradient_time_of_contDiff hχ x t
  have hdtχx : DifferentiableAt ℝ (fun y ↦ deriv (χ y) t) x :=
    differentiableAt_timeDeriv_space_of_contDiff hχ x t
  have hcomm : deriv (fun s ↦ ∇ (fun y ↦ χ y s) x) t = ∇ (fun y ↦ deriv (χ y) t) x :=
    deriv_gradient_eq_gradient_deriv hχ x t
  rw [generalized_newton_eq e m_e hbar he A φ χ x t hAx hgradχx hAt hgradχt hφx hdtχx,
    vecCurl_gradient_eq_zero hχ_space x, hcomm,
    crossProduct3D_zero_right, sub_self, smul_zero, add_zero, add_zero]

end GeneralizedNewton

/-! ### 5. Classical, single-valued, and steady-state wire reductions -/

section Reductions

/-- Many-electron Newton equation without multivalued $\chi$: for a $C^2$ space-time phase
$\chi$, multiplying by $m_e$ yields
$m_e \frac{d\mathbf{v}}{dt} = \mathbf{F}_{\mathrm{Lorentz}} - \nabla \mu +
\nabla\left(\frac{m_e}{2} \|\mathbf{v}\|^2\right)$. -/
theorem single_valued_chi_newton_eq (e m_e hbar : ℝ) (he : e ≠ 0) (hm : m_e ≠ 0)
    (A : Vec3 → ℝ → Vec3) (φ χ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hAt : DifferentiableAt ℝ (A x) t)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hχ : ContDiff ℝ 2 (Function.uncurry χ)) :
    m_e • convectiveDerivative (quantumVelocityField e m_e hbar A χ) x t =
      lorentzForce (-e) (electricFieldPot A φ x t) (magneticFieldPot A x t)
        (quantumVelocityField e m_e hbar A χ x t) -
      ∇ (fun y ↦ chemicalPotential e hbar φ χ y t) x +
      ∇ (fun y ↦ (m_e / 2) * ‖quantumVelocityField e m_e hbar A χ y t‖ ^ 2) x := by
  have hχ_space : ContDiff ℝ 2 (fun y ↦ χ y t) :=
    hχ.comp (contDiff_id.prodMk contDiff_const)
  have hgradχx : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ χ z t) y) x :=
    (hχ_space.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hvx : DifferentiableAt ℝ (fun y ↦ quantumVelocityField e m_e hbar A χ y t) x :=
    differentiableAt_quantumVelocityField_space e m_e hbar hAx hgradχx
  have hnorm_diff : DifferentiableAt ℝ
      (fun y ↦ ‖quantumVelocityField e m_e hbar A χ y t‖ ^ 2) x :=
    differentiableAt_norm_sq_space hvx
  rw [generalized_newton_eq_of_contDiff_spacetime e m_e hbar he A φ χ x t hAx hAt hφx hχ,
    smul_add, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    gradient_const_mul_apply (m_e / 2) hnorm_diff, lorentzForce_apply, smul_add]
  have hc1 : m_e * (-e / m_e) = -e := by field_simp [hm]
  have hc2 : m_e * (1 / m_e) = 1 := by field_simp [hm]
  have hc3 : m_e * (1 / 2 : ℝ) = m_e / 2 := by ring
  rw [hc1, hc2, hc3, one_smul]
  abel

/-- Classical single-electron Lorentz equation $m_e \frac{d\mathbf{v}}{dt} =
\mathbf{F}_{\mathrm{Lorentz}}$ obtained by setting $\chi = 0$ and omitting the many-body
gradients $\nabla \mu$ and $\nabla \|\mathbf{v}\|^2$. -/
theorem classical_single_electron_newton_eq (e m_e hbar : ℝ) (he : e ≠ 0) (hm : m_e ≠ 0)
    (A : Vec3 → ℝ → Vec3) (φ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hAx : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hAt : DifferentiableAt ℝ (A x) t)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hμ : ∇ (fun y ↦ chemicalPotential e hbar φ 0 y t) x = 0)
    (hv2 : ∇ (fun y ↦ ‖quantumVelocityField e m_e hbar A 0 y t‖ ^ 2) x = 0) :
    m_e • convectiveDerivative (quantumVelocityField e m_e hbar A 0) x t =
      lorentzForce (-e) (electricFieldPot A φ x t) (magneticFieldPot A x t)
        (quantumVelocityField e m_e hbar A 0 x t) := by
  have hzero : DifferentiableAt ℝ (fun y : Vec3 ↦ ∇ (fun _ : Vec3 ↦ (0 : ℝ)) y) x := by
    simp
  have hvx : DifferentiableAt ℝ (fun y ↦ quantumVelocityField e m_e hbar A 0 y t) x :=
    differentiableAt_quantumVelocityField_space e m_e hbar hAx hzero
  have hnorm_diff : DifferentiableAt ℝ
      (fun y ↦ ‖quantumVelocityField e m_e hbar A 0 y t‖ ^ 2) x :=
    differentiableAt_norm_sq_space hvx
  rw [single_valued_chi_newton_eq e m_e hbar he hm A φ 0 x t hAx hAt hφx contDiff_const,
    hμ, gradient_const_mul_apply (m_e / 2) hnorm_diff, hv2, smul_zero, sub_zero, add_zero]

/-- Steady-state force balance $-\nabla \mu - \frac{m_e}{\tau} \mathbf{v} = 0$ in a straight
metallic wire under steady flow ($m_e \frac{d\mathbf{v}}{dt} = 0$), compensating positive
background ($\mathbf{E} = 0$), longitudinal $\nabla \|\mathbf{v}\|^2 = 0$, vanishing magnetic cross
force $\mathbf{v} \times \mathbf{B} = 0$, and relaxation drag $-\frac{m_e}{\tau}\mathbf{v}$. -/
theorem steady_wire_ohmic_balance (e m_e τ : ℝ)
    (A : Vec3 → ℝ → Vec3) (φ : Vec3 → ℝ → ℝ)
    (v : Vec3 → ℝ → Vec3) (μ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hsteady : m_e • convectiveDerivative v x t = 0)
    (hE : electricFieldPot A φ x t = 0)
    (hB : crossProduct3D (v x t) (magneticFieldPot A x t) = 0)
    (hv2 : ∇ (fun y ↦ ‖v y t‖ ^ 2) x = 0)
    (hrelax : m_e • convectiveDerivative v x t =
      lorentzForce (-e) (electricFieldPot A φ x t) (magneticFieldPot A x t) (v x t) -
      ∇ (fun y ↦ μ y t) x +
      ∇ (fun y ↦ (m_e / 2) * ‖v y t‖ ^ 2) x -
      (m_e / τ) • v x t) :
    -∇ (fun y ↦ μ y t) x - (m_e / τ) • v x t = 0 := by
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖v y t‖ ^ 2) x :=
    differentiableAt_norm_sq_space hvx
  rw [hsteady, lorentzForce_apply, hE, hB, add_zero, smul_zero, zero_sub,
    gradient_const_mul_apply (m_e / 2) hnorm_diff, hv2, smul_zero, add_zero] at hrelax
  exact hrelax.symm

/-- Steady-state Ohmic drift velocity $\mathbf{v} = -\frac{\tau}{m_e} \nabla \mu$ solving the
relaxed balance $-\nabla \mu - \frac{m_e}{\tau} \mathbf{v} = 0$ when $m_e \neq 0$ and
$\tau \neq 0$. -/
theorem steady_wire_drift_velocity (m_e τ : ℝ) (hm : m_e ≠ 0) (hτ : τ ≠ 0)
    (v : Vec3 → ℝ → Vec3) (μ : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ)
    (hbal : -∇ (fun y ↦ μ y t) x - (m_e / τ) • v x t = 0) :
    v x t = -(τ / m_e) • ∇ (fun y ↦ μ y t) x := by
  have h1 : (m_e / τ) • v x t = -∇ (fun y ↦ μ y t) x := by
    have hadd := congr_arg (fun w ↦ w + (m_e / τ) • v x t) hbal
    exact (by simpa [sub_eq_add_neg, add_assoc] using hadd :
      -∇ (fun y ↦ μ y t) x = (m_e / τ) • v x t).symm
  have h2 := congr_arg (fun w : Vec3 ↦ (τ / m_e) • w) h1
  rw [smul_smul] at h2
  have hc : (τ / m_e) * (m_e / τ) = 1 := by field_simp [hm, hτ]
  rw [hc, one_smul, smul_neg, ← neg_smul] at h2
  exact h2

end Reductions

end Papers.arxiv_2404_18019.Dynamics
