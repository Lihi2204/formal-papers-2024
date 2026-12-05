module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Changxiao Nigel Shen, Antoine Cerfon,
Sriramkrishnan Muralikrishnan, "A particle-in-Fourier method with semi-discrete energy
conservation for non-periodic boundary conditions", arXiv:2403.13911 (v3),
https://arxiv.org/abs/2403.13911. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Geometry.Sphere.Triangle
public import Papers.arxiv_2403_13911.VicoGreen

/-!
# Vlasov-Poisson Characteristics, Spectral Solvers, and Particle-in-Fourier Conservation

This module formalizes the continuous Vlasov-Poisson foundations, particle charge spreading,
non-uniform Fourier transforms, spectral Poisson solvers, and continuous-time particle-in-Fourier
(PIF) momentum and energy conservation laws from `arXiv:2403.13911v3`.

## Main declarations

* `Papers.arxiv_2403_13911.norm_add_cross_eq_norm_sub_cross`: Cayley isometric norm identity
  `‖v + EuclideanSpace.cross v b‖ = ‖v - EuclideanSpace.cross v b‖` on
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2403_13911.vlasovResidual`, `Papers.arxiv_2403_13911.vlasovChargeDensity`:
  Vlasov transport operator in `E` and uniform `B₀`, velocity-moment charge density `q ∫ f dv`,
  characteristic conservation `Papers.arxiv_2403_13911.hasDerivAt_along_newtonLorentz`, and
  single-particle kinetic power balance
  `Papers.arxiv_2403_13911.hasDerivAt_newtonLorentz_kineticEnergy`.
* `Papers.arxiv_2403_13911.particleChargeDensity`, `Papers.arxiv_2403_13911.picGridDFT`,
  `Papers.arxiv_2403_13911.picInterpolateField`: PIC shape-function charge spreading, grid DFT,
  and field interpolation, with continuous
  (`Papers.arxiv_2403_13911.integral_particleChargeDensity`) and discrete
  (`Papers.arxiv_2403_13911.sum_particleChargeDensity_eq`) charge conservation and
  spreading-interpolation adjointness
  (`Papers.arxiv_2403_13911.sum_particleChargeDensity_mul_eq`).
* `Papers.arxiv_2403_13911.nufftType1`, `Papers.arxiv_2403_13911.nufftType2`,
  `Papers.arxiv_2403_13911.particleStructureFactor`: Type-1/Type-2 NUFFTs and Hermitian
  adjointness (`Papers.arxiv_2403_13911.sum_conj_nufftType1_mul_eq`).
* `Papers.arxiv_2403_13911.integral_particleChargeDensity_mul_exp`,
  `Papers.arxiv_2403_13911.setIntegral_unitBox_particleChargeDensity_mul_exp`,
  `Papers.arxiv_2403_13911.im_fourierPhys_eq_zero_of_even`,
  `Papers.arxiv_2403_13911.fourierPhys_neg_eq_of_even`,
  `Papers.arxiv_2403_13911.sq_fourierPhys_eq_norm_sq_of_even`: PIF Fourier charge deposition on
  `ℝ^d` and `[-1/2, 1/2]^d`, with reality, evenness, and `Ŝ(k)² = ‖Ŝ(k)‖²` for integrable even
  shapes.
* `Papers.arxiv_2403_13911.spectralPotentialMode`,
  `Papers.arxiv_2403_13911.spectralElectricMode`,
  `Papers.arxiv_2403_13911.spectralPotentialReal`,
  `Papers.arxiv_2403_13911.spectralElectricFieldReal`:
  spectral Poisson solver modes and reconstructions satisfying `E = -∇φ` and `-Δφ = ρ_K`.
* `Papers.arxiv_2403_13911.pifChargeMode`, `Papers.arxiv_2403_13911.pifPotentialMode`,
  `Papers.arxiv_2403_13911.pifPotentialEnergy`, `Papers.arxiv_2403_13911.pifKineticEnergy`,
  `Papers.arxiv_2403_13911.pifElecAccelComplex`, `Papers.arxiv_2403_13911.pifElecAccel`: PIF
  spectral modes, energies, and electrostatic accelerations, with periodic mode equivalence
  (`Papers.arxiv_2403_13911.pifPeriodicAccelMode_eq_pifElecAccelComplex`), reality
  (`Papers.arxiv_2403_13911.pifElecAccelComplex_eq`), momentum conservation
  (`Papers.arxiv_2403_13911.sum_smul_pifElecAccel_eq_zero`), potential-energy directional
  derivative (`Papers.arxiv_2403_13911.hasDerivAt_pifPotentialEnergy_line`), and Hamiltonian
  energy conservation (`Papers.arxiv_2403_13911.hasDerivAt_pifTotalEnergy_electrostatic`,
  `Papers.arxiv_2403_13911.hasDerivAt_pifTotalEnergy_magnetized`).

## Source correspondence

* §2, Eqs. (1)–(3) (`\label{eq:VP1}`, `\label{eq:VP2}`):
  `Papers.arxiv_2403_13911.vlasovResidual`, `Papers.arxiv_2403_13911.vlasovChargeDensity`,
  `Papers.arxiv_2403_13911.hasDerivAt_along_newtonLorentz`,
  `Papers.arxiv_2403_13911.hasDerivAt_newtonLorentz_kineticEnergy`.
* §2.1, Eq. (4) (`\label{pic_rho}`), Eqs. (5)–(9) (`\label{e5}`, `\label{eq:spec_phi}`,
  `\label{eq:spec_E}`, PIC field interpolation): `Papers.arxiv_2403_13911.particleChargeDensity`,
  `Papers.arxiv_2403_13911.integral_particleChargeDensity`,
  `Papers.arxiv_2403_13911.sum_particleChargeDensity_eq`, `Papers.arxiv_2403_13911.picGridDFT`,
  `Papers.arxiv_2403_13911.spectralPotentialMode`,
  `Papers.arxiv_2403_13911.spectralElectricMode`,
  `Papers.arxiv_2403_13911.spectralElectricMode_eq`,
  `Papers.arxiv_2403_13911.spectralPotentialReal`,
  `Papers.arxiv_2403_13911.spectralElectricFieldReal`,
  `Papers.arxiv_2403_13911.neg_fderiv_spectralPotentialReal`,
  `Papers.arxiv_2403_13911.neg_laplacian_spectralPotentialReal`,
  `Papers.arxiv_2403_13911.picInterpolateField`,
  `Papers.arxiv_2403_13911.sum_particleChargeDensity_mul_eq`.
* §2.2, Eqs. (10)–(14) (`\label{e9}`, `\label{e10}`, Type-1 & Type-2 NUFFT):
  `Papers.arxiv_2403_13911.nufftType1`, `Papers.arxiv_2403_13911.nufftType2`,
  `Papers.arxiv_2403_13911.particleStructureFactor`,
  `Papers.arxiv_2403_13911.sum_conj_nufftType1_mul_eq`,
  `Papers.arxiv_2403_13911.integral_particleChargeDensity_mul_exp`,
  `Papers.arxiv_2403_13911.setIntegral_unitBox_particleChargeDensity_mul_exp`,
  `Papers.arxiv_2403_13911.im_fourierPhys_eq_zero_of_even`,
  `Papers.arxiv_2403_13911.fourierPhys_neg_eq_of_even`,
  `Papers.arxiv_2403_13911.sq_fourierPhys_eq_norm_sq_of_even`,
  `Papers.arxiv_2403_13911.pifPeriodicAccelMode_eq_pifElecAccelComplex`.
* §3.1, Eqs. (29)–(30) (`\label{eq:acc}`, `\label{eq:phi}`):
  `Papers.arxiv_2403_13911.pifChargeMode`,
  `Papers.arxiv_2403_13911.pifPotentialMode`, `Papers.arxiv_2403_13911.pifElecAccelComplex`,
  `Papers.arxiv_2403_13911.pifElecAccel`, `Papers.arxiv_2403_13911.pifElecAccelComplex_eq`.
* §3.4, Eqs. (56)–(59) (Algorithm steps 3–5): `Papers.arxiv_2403_13911.nufftType1_const_one`,
  `Papers.arxiv_2403_13911.pifPotentialMode`,
  `Papers.arxiv_2403_13911.pifElecAccelComplex_eq_nufftType2`.
* §3.5.1, Eqs. (60)–(61) (`\label{eq:E}`), Eqs. (76)–(77) (`\label{eq:id}`, `\label{eq:pe}`):
  `Papers.arxiv_2403_13911.pifPotentialEnergy`, `Papers.arxiv_2403_13911.pifKineticEnergy`,
  `Papers.arxiv_2403_13911.sum_conj_pifChargeMode_mul_pifPotentialMode`,
  `Papers.arxiv_2403_13911.sum_smul_pifElecAccel_eq_zero`,
  `Papers.arxiv_2403_13911.hasDerivAt_pifPotentialEnergy_line`,
  `Papers.arxiv_2403_13911.hasDerivAt_pifTotalEnergy_electrostatic`,
  `Papers.arxiv_2403_13911.hasDerivAt_pifTotalEnergy_magnetized`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace Laplacian

namespace Papers.arxiv_2403_13911

/-! ### Newton-Lorentz Characteristics and Continuous Vlasov-Poisson System -/

/-- Cayley isometric identity: adding or subtracting `v × b` yields vectors of equal Euclidean
norm, since `v` is orthogonal to `v × b`. -/
theorem norm_add_cross_eq_norm_sub_cross (v b : EuclideanSpace ℝ (Fin 3)) :
    ‖v + EuclideanSpace.cross v b‖ = ‖v - EuclideanSpace.cross v b‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_add_sq_real, norm_sub_sq_real, EuclideanSpace.inner_self_cross]; ring

/-- Residual of the single-species Vlasov transport equation with charge `q`, mass `m`, electric
field `E`, and uniform magnetic field `B₀`. -/
def vlasovResidual (q m : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ f x v s) t + fderiv ℝ (fun y ↦ f y v t) x v +
    fderiv ℝ (fun w ↦ f x w t) v ((q / m) • (E x t + EuclideanSpace.cross v B₀))

theorem vlasovResidual_def (q m : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    vlasovResidual q m B₀ E f x v t = deriv (fun s ↦ f x v s) t + fderiv ℝ (fun y ↦ f y v t) x v +
      fderiv ℝ (fun w ↦ f x w t) v ((q / m) • (E x t + EuclideanSpace.cross v B₀)) := by rfl

/-- Macroscopic Vlasov-Poisson charge density `ρ(x, t) = q ∫ f(x, v, t) dv` obtained by velocity
integration of the phase-space distribution `f` with species charge `q`. -/
def vlasovChargeDensity (q : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  q * ∫ v, f x v t

theorem vlasovChargeDensity_def (q : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    vlasovChargeDensity q f x t = q * ∫ v, f x v t := by rfl

/-- Along any differentiable phase-space trajectory `(X, V)` satisfying the Newton-Lorentz
characteristic equations at time `t`, the time derivative of a `C¹` distribution `f(X(s), V(s), s)`
equals the Vlasov transport residual evaluated at `(X(t), V(t), t)`. -/
theorem hasDerivAt_along_newtonLorentz (q m : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V ((q / m) • (E (X t) t + EuclideanSpace.cross (V t) B₀)) t) :
    HasDerivAt (fun s ↦ f (X s) (V s) s) (vlasovResidual q m B₀ E f (X t) (V t) t) t := by
  let F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  let p₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ := (X t, V t, t)
  let a : EuclideanSpace ℝ (Fin 3) := (q / m) • (E (X t) t + EuclideanSpace.cross (V t) B₀)
  have hF : HasFDerivAt F (fderiv ℝ F p₀) p₀ := ((hf.differentiable one_ne_zero) p₀).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ f (X s) (V s) s) (fderiv ℝ F p₀ (V t, a, 1)) t := by
    change HasDerivAt (F ∘ fun s ↦ (X s, V s, s)) (fderiv ℝ F p₀ (V t, a, 1)) t
    exact hF.comp_hasDerivAt t (hX.prodMk (hV.prodMk (hasDerivAt_id t)))
  have ht_part : deriv (fun s ↦ f (X t) (V t) s) t = fderiv ℝ F p₀ (0, 0, 1) := by
    have hc : HasDerivAt (F ∘ fun s : ℝ ↦ (X t, V t, s)) (fderiv ℝ F p₀ (0, 0, 1)) t :=
      hF.comp_hasDerivAt t
        ((hasDerivAt_const t (X t)).prodMk ((hasDerivAt_const t (V t)).prodMk (hasDerivAt_id t)))
    exact hc.deriv
  have hx_part : fderiv ℝ (fun y ↦ f y (V t) t) (X t) (V t) = fderiv ℝ F p₀ (V t, 0, 0) :=
    congrArg (· (V t)) ((hF.comp (X t) ((hasFDerivAt_id (X t)).prodMk
      ((hasFDerivAt_const (V t) (X t)).prodMk (hasFDerivAt_const t (X t))))).fderiv :
        fderiv ℝ (F ∘ fun y ↦ (y, V t, t)) (X t) = _)
  have hv_part : fderiv ℝ (fun w ↦ f (X t) w t) (V t) a = fderiv ℝ F p₀ (0, a, 0) :=
    congrArg (· a) ((hF.comp (V t) ((hasFDerivAt_const (X t) (V t)).prodMk
      ((hasFDerivAt_id (V t)).prodMk (hasFDerivAt_const t (V t))))).fderiv :
        fderiv ℝ (F ∘ fun w ↦ (X t, w, t)) (V t) = _)
  have hsplit : (V t, a, (1 : ℝ)) = (0, 0, 1) + (V t, 0, 0) + (0, a, 0) := by ext <;> simp
  rwa [vlasovResidual_def, ht_part, hx_part, hv_part, ← map_add, ← map_add, ← hsplit]

/-- When `f` satisfies the Vlasov equation at `(X(t), V(t), t)`, its derivative along the
Newton-Lorentz characteristic vanishes at `t`. -/
theorem hasDerivAt_zero_along_newtonLorentz (q m : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V ((q / m) • (E (X t) t + EuclideanSpace.cross (V t) B₀)) t)
    (hVlasov : vlasovResidual q m B₀ E f (X t) (V t) t = 0) :
    HasDerivAt (fun s ↦ f (X s) (V s) s) 0 t := by
  simpa [hVlasov] using hasDerivAt_along_newtonLorentz q m B₀ E f X V t hf hX hV

/-- Global conservation of a `C¹` solution `f` of the Vlasov equation along a Newton-Lorentz
characteristic trajectory `(X, V)`. -/
theorem eq_along_newtonLorentz_of_vlasovResidual_eq_zero (q m : ℝ)
    (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hX : ∀ s, HasDerivAt X (V s) s)
    (hV : ∀ s, HasDerivAt V ((q / m) • (E (X s) s + EuclideanSpace.cross (V s) B₀)) s)
    (hVlasov : ∀ s, vlasovResidual q m B₀ E f (X s) (V s) s = 0) (t s : ℝ) :
    f (X t) (V t) t = f (X s) (V s) s := by
  have hzero : ∀ τ, HasDerivAt (fun r ↦ f (X r) (V r) r) 0 τ := fun τ ↦
    hasDerivAt_zero_along_newtonLorentz q m B₀ E f X V τ hf (hX τ) (hV τ) (hVlasov τ)
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hzero τ).differentiableAt)
    (fun τ ↦ (hzero τ).deriv) t s

/-- Single-particle kinetic energy evolution along a Newton-Lorentz trajectory: for `m ≠ 0`, the
time derivative of `(m / 2) ‖V(s)‖²` equals the electric power `q ⟪V(t), E(X(t), t)⟫`, as the
magnetic Lorentz force performs zero mechanical work. -/
theorem hasDerivAt_newtonLorentz_kineticEnergy {q m : ℝ} (hm : m ≠ 0)
    (B₀ : EuclideanSpace ℝ (Fin 3)) (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hV : HasDerivAt V ((q / m) • (E (X t) t + EuclideanSpace.cross (V t) B₀)) t) :
    HasDerivAt (fun s ↦ (m / 2) * ‖V s‖ ^ 2) (q * ⟪V t, E (X t) t⟫_ℝ) t := by
  have hnorm : (fun s ↦ (m / 2) * ‖V s‖ ^ 2) = fun s ↦ (m / 2) * ⟪V s, V s⟫_ℝ := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [hnorm]
  convert (hV.inner ℝ hV).const_mul (m / 2) using 1
  rw [real_inner_comm (V t) ((q / m) • (E (X t) t + EuclideanSpace.cross (V t) B₀)),
    inner_smul_right, inner_add_right, EuclideanSpace.inner_self_cross, add_zero]
  field_simp [hm]; ring

/-! ### Particle Charge Spreading and Exact Charge Conservation -/

/-- Particle charge density spread from `Np` particles at positions `X` with charge `q` and shape
function `S`. -/
def particleChargeDensity {d Np : ℕ} (q : ℝ) (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, q * S (X j - x)

theorem particleChargeDensity_def {d Np : ℕ} (q : ℝ) (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    particleChargeDensity q S X x = ∑ j, q * S (X j - x) := by rfl

@[simp, grind =] theorem particleChargeDensity_zero_charge {d Np : ℕ}
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : particleChargeDensity 0 S X x = 0 := by
  simp [particleChargeDensity]

@[simp, grind =] theorem particleChargeDensity_zero_shape {d Np : ℕ} (q : ℝ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    particleChargeDensity q 0 X x = 0 := by simp [particleChargeDensity]

@[simp, grind =] theorem particleChargeDensity_fin_zero {d : ℕ} (q : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin 0 → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : particleChargeDensity q S X x = 0 := by
  simp [particleChargeDensity]

/-- Nonnegativity of the spread charge density for nonnegative charge `q` and nonnegative shape
kernel `S`. -/
theorem particleChargeDensity_nonneg {d Np : ℕ} {q : ℝ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (hq : 0 ≤ q) (hS : ∀ y, 0 ≤ S y)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ particleChargeDensity q S X x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg hq (hS (X j - x))

private instance (d : ℕ) : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq⟩

/-- Integrability of the spread particle charge density whenever the shape function `S` is
integrable with respect to Lebesgue volume. -/
theorem integrable_particleChargeDensity {d Np : ℕ} (q : ℝ)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (hS : Integrable S volume) : Integrable (particleChargeDensity q S X) volume :=
  integrable_finsetSum Finset.univ fun j _ ↦ (hS.comp_sub_left (X j)).const_mul q

/-- Continuous exact charge conservation: for a unit-mass integrable shape function `S`, the
spatial integral of `particleChargeDensity q S X` equals the total particle charge `Np * q`. -/
theorem integral_particleChargeDensity {d Np : ℕ} (q : ℝ)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (hS : Integrable S volume) (hS_int : ∫ y, S y = 1) :
    ∫ x, particleChargeDensity q S X x = (Np : ℝ) * q := by
  unfold particleChargeDensity
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hS.comp_sub_left (X j)).const_mul q]
  have hterm : ∀ j : Fin Np, (∫ x, q * S (X j - x)) = q := fun j ↦ by
    rw [integral_const_mul, integral_sub_left_eq_self S volume (X j), hS_int, mul_one]
  simp [hterm]

/-- Discrete grid exact charge conservation: if the quadrature-weighted shape kernel sums to `1`
around every particle position `X j`, then the weighted grid sum of `particleChargeDensity` equals
the total particle charge `Np * q`. -/
theorem sum_particleChargeDensity_eq {d Np : ℕ} (q w : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (grid : Finset (EuclideanSpace ℝ (Fin d)))
    (hgrid : ∀ j : Fin Np, ∑ g ∈ grid, w * S (X j - g) = 1) :
    ∑ g ∈ grid, w * particleChargeDensity q S X g = (Np : ℝ) * q := by
  simp only [particleChargeDensity, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ j : Fin Np, (∑ g ∈ grid, w * (q * S (X j - g))) = q := fun j ↦ by
    rw [show (∑ g ∈ grid, w * (q * S (X j - g))) = q * ∑ g ∈ grid, w * S (X j - g) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring, hgrid j, mul_one]
  simp [hterm]

/-- Discrete Fourier transform `ρ̂(k) = ∑_{x ∈ grid} ρ(x) exp(-i ⟪k, x⟫)` of a real grid charge
density `ρ` over a finite spatial grid. -/
def picGridDFT {d : ℕ} (grid : Finset (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ x ∈ grid, (ρ x : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))

theorem picGridDFT_def {d : ℕ} (grid : Finset (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    picGridDFT grid ρ k =
      ∑ x ∈ grid, (ρ x : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by rfl

/-- Particle-in-cell field interpolation `E(Xⱼ) = ∑_{x ∈ grid} S(x - Xⱼ) • E(x)` from a finite
spatial grid to particle `j` using shape function `S`. -/
def picInterpolateField {d Np : ℕ} (grid : Finset (EuclideanSpace ℝ (Fin d)))
    (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (j : Fin Np) : EuclideanSpace ℝ (Fin d) :=
  ∑ x ∈ grid, S (x - X j) • E x

theorem picInterpolateField_def {d Np : ℕ} (grid : Finset (EuclideanSpace ℝ (Fin d)))
    (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (j : Fin Np) :
    picInterpolateField grid S E X j = ∑ x ∈ grid, S (x - X j) • E x := by rfl

@[simp, grind =]
theorem picInterpolateField_apply {d Np : ℕ} (grid : Finset (EuclideanSpace ℝ (Fin d)))
    (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (j : Fin Np) (i : Fin d) :
    picInterpolateField grid S E X j i = ∑ x ∈ grid, S (x - X j) * E x i := by
  simp [picInterpolateField]

/-- Exact spreading-interpolation adjointness on a finite spatial grid: for an even shape function
`S`, pairing `particleChargeDensity q S X` with any scalar grid potential `φ` equals summing the
shape-interpolated potentials across all particles. -/
theorem sum_particleChargeDensity_mul_eq {d Np : ℕ} (q : ℝ)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hEven : Function.Even S)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (grid : Finset (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ x ∈ grid, particleChargeDensity q S X x * φ x =
      ∑ j : Fin Np, q * ∑ x ∈ grid, S (x - X j) * φ x := by
  simp only [particleChargeDensity, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show X j - x = -(x - X j) by abel, hEven (x - X j), mul_assoc]

/-! ### Type-1 and Type-2 NUFFT and Exact Hermitian Duality -/

/-- Type-1 non-uniform discrete Fourier transform from particle locations `X` with complex weights
`c` to wavevector `k`. -/
def nufftType1 {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d)) (c : Fin Np → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ j, c j * Complex.exp (-Complex.I * (⟪X j, k⟫_ℝ : ℂ))

theorem nufftType1_def {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d)) (c : Fin Np → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) :
    nufftType1 X c k = ∑ j, c j * Complex.exp (-Complex.I * (⟪X j, k⟫_ℝ : ℂ)) := by rfl

/-- Type-2 non-uniform discrete Fourier transform from a finite wavevector set `K` and Fourier
coefficients `fHat` to particle index `j`. -/
def nufftType2 {d Np : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (fHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (j : Fin Np) : ℂ :=
  ∑ k ∈ K, fHat k * Complex.exp (Complex.I * (⟪X j, k⟫_ℝ : ℂ))

theorem nufftType2_def {d Np : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (fHat : EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin Np) :
    nufftType2 K X fHat j = ∑ k ∈ K, fHat k * Complex.exp (Complex.I * (⟪X j, k⟫_ℝ : ℂ)) := by rfl

/-- Particle structure factor `X̂(k) = ∑ⱼ exp(-i ⟪Xⱼ, k⟫)` evaluated by a unit-weight Type-1
NUFFT. -/
def particleStructureFactor {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ j, Complex.exp (-Complex.I * (⟪X j, k⟫_ℝ : ℂ))

theorem particleStructureFactor_def {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) :
    particleStructureFactor X k = ∑ j, Complex.exp (-Complex.I * (⟪X j, k⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem particleStructureFactor_zero {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    particleStructureFactor X 0 = Np := by simp [particleStructureFactor]

@[simp, grind =]
theorem particleStructureFactor_neg {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) :
    particleStructureFactor X (-k) = starRingEnd ℂ (particleStructureFactor X k) := by
  simp only [particleStructureFactor, inner_neg_right, ofReal_neg, mul_neg, map_sum,
    ← Complex.exp_conj]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1; simp

/-- Negating the wavevector preserves the Euclidean norm of `particleStructureFactor`. -/
theorem norm_particleStructureFactor_neg {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) :
    ‖particleStructureFactor X (-k)‖ = ‖particleStructureFactor X k‖ := by
  rw [particleStructureFactor_neg, RCLike.norm_conj]

@[simp, grind =]
theorem nufftType1_const_one {d Np : ℕ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) :
    nufftType1 X (fun _ ↦ 1) k = particleStructureFactor X k := by
  simp [nufftType1, particleStructureFactor]

/-- Exact Hermitian adjointness between the Type-1 and Type-2 non-uniform discrete Fourier
transforms with respect to the standard `ℓ²` inner products on mode space `K` and particle space
`Fin Np`. -/
theorem sum_conj_nufftType1_mul_eq {d Np : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (c : Fin Np → ℂ)
    (fHat : EuclideanSpace ℝ (Fin d) → ℂ) :
    ∑ k ∈ K, starRingEnd ℂ (nufftType1 X c k) * fHat k =
      ∑ j, starRingEnd ℂ (c j) * nufftType2 K X fHat j := by
  simp only [nufftType1, nufftType2, map_sum, map_mul, ← Complex.exp_conj, Finset.sum_mul,
    Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_neg, conj_I, conj_ofReal, neg_neg]; ring

/-! ### Fourier Charge Deposition in Free Space and on the Periodic Unit Box -/

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_mul_fourierPhase {d : ℕ} (q : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hf : Integrable f μ)
    (k : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ (q : ℂ) * (f x : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) μ := by
  have hexp : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (innerSL ℝ k).continuous))
  refine (hf.norm.const_mul |q|).mono'
    ((continuous_const.aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable).mul
      hexp.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_neg_I_mul_ofReal,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma shift_even_fourierIntegrand {d : ℕ} (q : ℝ) {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hEven : Function.Even S) (a k : EuclideanSpace ℝ (Fin d)) :
    (fun y : EuclideanSpace ℝ (Fin d) ↦
      (q : ℂ) * (S (a - (a + y)) : ℂ) * Complex.exp (-Complex.I * (⟪k, a + y⟫_ℝ : ℂ))) =
    fun y ↦ (q : ℂ) * ((S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) *
      Complex.exp (-Complex.I * (⟪a, k⟫_ℝ : ℂ)) := by
  ext y
  have hexp : -Complex.I * (⟪k, a + y⟫_ℝ : ℂ) =
      (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) + (-Complex.I * (⟪a, k⟫_ℝ : ℂ)) := by
    rw [inner_add_right, real_inner_comm k a]; push_cast; ring
  rw [show a - (a + y) = -y by abel, hEven y, hexp, Complex.exp_add]; ring

/-- Free-space Fourier transform of `particleChargeDensity`: for an integrable even shape function
`S` on `ℝ^d`, the Fourier mode of the spread charge density factors into `q`, the Fourier transform
of `S`, and `particleStructureFactor X k`. -/
theorem integral_particleChargeDensity_mul_exp {d Np : ℕ} (q : ℝ)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) (hS : Integrable S volume) (hEven : Function.Even S) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (particleChargeDensity q S X x : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      (q : ℂ) *
        (∫ y : EuclideanSpace ℝ (Fin d), (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) *
        particleStructureFactor X k := by
  have hsum_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (particleChargeDensity q S X x : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
      fun x ↦ ∑ j : Fin Np,
        (q : ℂ) * (S (X j - x) : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
    ext x; simp only [particleChargeDensity, ofReal_sum, ofReal_mul, Finset.sum_mul]
  rw [hsum_eq, integral_finsetSum Finset.univ fun j _ ↦
    integrable_mul_fourierPhase q (hS.comp_sub_left (X j)) k]
  have hterm : ∀ j : Fin Np,
      (∫ x : EuclideanSpace ℝ (Fin d),
        (q : ℂ) * (S (X j - x) : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
      (q : ℂ) * (∫ y : EuclideanSpace ℝ (Fin d),
        (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) *
        Complex.exp (-Complex.I * (⟪X j, k⟫_ℝ : ℂ)) := fun j ↦ by
    rw [← integral_add_left_eq_self _ (X j), shift_even_fourierIntegrand q hEven (X j) k,
      integral_mul_const, integral_const_mul]
  simp only [hterm, ← Finset.mul_sum, particleStructureFactor]

/-- For an integrable even real function `S` on `ℝ^d`, the Fourier integral
`∫ y, S(y) exp(-i ⟪k, y⟫) dy` has vanishing imaginary part. -/
theorem im_fourierPhys_eq_zero_of_even {d : ℕ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS : Integrable S volume) (hEven : Function.Even S) (k : EuclideanSpace ℝ (Fin d)) :
    (∫ y : EuclideanSpace ℝ (Fin d),
      (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))).im = 0 := by
  have hg : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) volume := by
    simpa only [ofReal_one, one_mul] using integrable_mul_fourierPhase 1 hS k
  change Complex.imCLM (∫ y : EuclideanSpace ℝ (Fin d),
    (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) = 0
  rw [← Complex.imCLM.integral_comp_comm hg]
  have him : (fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.imCLM ((S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)))) =
      fun y ↦ -(S y * Real.sin ⟪k, y⟫_ℝ) := funext fun y ↦ by
    change ((S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))).im = _
    rw [Complex.im_ofReal_mul,
      show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = ((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [-Complex.ofReal_sin, Real.sin_neg]
  rw [him]
  have hodd := integral_neg_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦
    -(S y * Real.sin ⟪k, y⟫_ℝ)) volume
  have hneg : (fun y : EuclideanSpace ℝ (Fin d) ↦ -(S (-y) * Real.sin ⟪k, -y⟫_ℝ)) =
      fun y ↦ -(-(S y * Real.sin ⟪k, y⟫_ℝ)) := funext fun y ↦ by
    rw [hEven y, inner_neg_right, Real.sin_neg, mul_neg]
  rw [hneg, integral_neg] at hodd; linarith

/-- For an even real function `S` on `ℝ^d`, its Fourier integral is invariant under wavevector
negation `k ↦ -k`. -/
theorem fourierPhys_neg_eq_of_even {d : ℕ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hEven : Function.Even S) (k : EuclideanSpace ℝ (Fin d)) :
    (∫ y : EuclideanSpace ℝ (Fin d), (S y : ℂ) * Complex.exp (-Complex.I * (⟪-k, y⟫_ℝ : ℂ))) =
      ∫ y : EuclideanSpace ℝ (Fin d), (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) := by
  rw [← integral_neg_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦
    (S y : ℂ) * Complex.exp (-Complex.I * (⟪-k, y⟫_ℝ : ℂ))) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [hEven y, inner_neg_left, inner_neg_right, neg_neg]

/-- For an integrable even real function `S` on `ℝ^d`, the square of its Fourier integral equals the
squared Euclidean norm `(‖SHat k‖ ^ 2 : ℂ)`. -/
theorem sq_fourierPhys_eq_norm_sq_of_even {d : ℕ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS : Integrable S volume) (hEven : Function.Even S) (k : EuclideanSpace ℝ (Fin d)) :
    (∫ y : EuclideanSpace ℝ (Fin d), (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) ^ 2 =
      (‖∫ y : EuclideanSpace ℝ (Fin d),
        (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ ^ 2 : ℂ) := by
  set z : ℂ := ∫ y : EuclideanSpace ℝ (Fin d), (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))
  have hz : z = (z.re : ℂ) := Complex.ext rfl (im_fourierPhys_eq_zero_of_even hS hEven k)
  rw [hz, Complex.norm_real, Real.norm_eq_abs, ← ofReal_pow, ← ofReal_pow, sq_abs]

/-- Periodic wavevector `2π n` on `[-1/2, 1/2]^d` indexed by `n : Fin d → ℤ`. -/
def periodicWavevector {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (2 * Real.pi) • (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (n i : ℝ))

theorem periodicWavevector_def {d : ℕ} (n : Fin d → ℤ) :
    periodicWavevector n =
      (2 * Real.pi) • (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (n i : ℝ)) := by rfl

@[simp, grind =]
theorem periodicWavevector_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    periodicWavevector n i = 2 * Real.pi * (n i : ℝ) := by simp [periodicWavevector]

private def unitBoxIoc (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)}

private def integerLattice (d : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := {z | ∀ i : Fin d, ∃ m : ℤ, z i = (m : ℝ)}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' ha hb i := by
    obtain ⟨ma, hma⟩ := ha i; obtain ⟨mb, hmb⟩ := hb i; exact ⟨ma + mb, by simp [hma, hmb]⟩
  neg_mem' ha i := by obtain ⟨ma, hma⟩ := ha i; exact ⟨-ma, by simp [hma]⟩

private instance (d : ℕ) : Countable (integerLattice d) := by
  refine Function.Injective.countable (f := fun z : integerLattice d ↦
    (fun i : Fin d ↦ ⌊(z : EuclideanSpace ℝ (Fin d)) i⌋)) fun z w hzw ↦ ?_
  ext i; obtain ⟨mz, hmz⟩ := z.2 i; obtain ⟨mw, hmw⟩ := w.2 i
  have hi := congrFun hzw i; dsimp at hi
  rw [hmz, hmw, Int.floor_intCast, Int.floor_intCast] at hi; rw [hmz, hmw, hi]

private instance (d : ℕ) : MeasurableConstVAdd (integerLattice d) (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun c ↦ measurable_const_add (c : EuclideanSpace ℝ (Fin d))⟩

private instance (d : ℕ) :
    VAddInvariantMeasure (integerLattice d) (EuclideanSpace ℝ (Fin d)) volume :=
  ⟨fun c s _ ↦ measure_preimage_add volume (c : EuclideanSpace ℝ (Fin d)) s⟩

private lemma isAddFundamentalDomain_shift_unitBoxIoc {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    IsAddFundamentalDomain (integerLattice d) ((a + ·) '' unitBoxIoc d) volume := by
  have hset : (a + ·) '' unitBoxIoc d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Set.Ioc (a i + (-1 / 2 : ℝ)) (a i + (1 / 2 : ℝ)) := by
    ext x
    simp only [Set.mem_image, unitBoxIoc, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun ⟨y, hy, hxy⟩ i ↦ ?_, fun hx ↦ ⟨x - a, fun i ↦ ?_, by abel⟩⟩
    · subst hxy; simp only [PiLp.add_apply, Set.mem_Ioc]
      exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
    · simp only [PiLp.sub_apply, Set.mem_Ioc]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hmeas : MeasurableSet ((a + ·) '' unitBoxIoc d) := hset ▸ MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable
  refine IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet fun x ↦ ?_
  have hex : ∀ i : Fin d,
      ∃! m : ℤ, x i + m • (1 : ℝ) ∈ Set.Ioc (a i + (-1 / 2 : ℝ)) (a i + (-1 / 2 : ℝ) + 1) :=
    fun i ↦ existsUnique_add_zsmul_mem_Ioc zero_lt_one (x i) (a i + (-1 / 2 : ℝ))
  choose m hm_mem hm_uniq using hex
  let g₀ : integerLattice d :=
    ⟨(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (m i : ℝ)), fun i ↦ ⟨m i, rfl⟩⟩
  refine ⟨g₀, ?_, fun g hg ↦ ?_⟩
  · dsimp only; rw [hset, Set.mem_iInter]; intro i
    have hm := hm_mem i; dsimp only at hm; rw [zsmul_one] at hm
    simp only [Set.mem_preimage, Set.mem_Ioc]
    have hg₀ : (g₀ +ᵥ x) i = (m i : ℝ) + x i := rfl
    rw [hg₀]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · dsimp only at hg; rw [hset, Set.mem_iInter] at hg; ext i
    obtain ⟨k, hk⟩ := g.2 i
    have hgi : a i + (-1 / 2 : ℝ) < (g : EuclideanSpace ℝ (Fin d)) i + x i ∧
        (g : EuclideanSpace ℝ (Fin d)) i + x i ≤ a i + (1 / 2 : ℝ) := hg i
    have hgk : x i + k • (1 : ℝ) ∈ Set.Ioc (a i + (-1 / 2 : ℝ)) (a i + (-1 / 2 : ℝ) + 1) := by
      rw [zsmul_one]; exact ⟨by linarith [hgi.1, hk], by linarith [hgi.2, hk]⟩
    change (g : EuclideanSpace ℝ (Fin d)) i = (m i : ℝ)
    rw [hk, hm_uniq i k hgk]

private lemma restrict_unitBoxIoc_eq_restrict_unitBox (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitBoxIoc d) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitBox d) := by
  have hpreIcc : unitBox d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp only [mem_unitBox_iff, Set.mem_preimage, Set.mem_univ_pi]
  have hpreIoc : unitBoxIoc d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp only [unitBoxIoc, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  have h1 : ENNReal.ofReal ((1 / 2 : ℝ) - (-1 / 2)) = 1 := by norm_num
  have hvol_Icc : volume (unitBox d) = 1 := by
    rw [hpreIcc, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc, h1, one_pow]
  have hvol_Ioc : volume (unitBoxIoc d) = 1 := by
    rw [hpreIoc, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet,
      MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Ioc, h1, one_pow]
  have hmeasIoc : MeasurableSet (unitBoxIoc d) :=
    hpreIoc ▸ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
      (PiLp.volume_preserving_ofLp (Fin d)).measurable
  exact Measure.restrict_congr_set <|
    ae_eq_of_subset_of_measure_ge
      (fun x hx ↦ mem_unitBox_iff.mpr fun i ↦ Set.Ioc_subset_Icc_self (hx i))
      (by rw [hvol_Ioc, hvol_Icc]) hmeasIoc.nullMeasurableSet
      (by rw [hvol_Icc]; exact ENNReal.one_ne_top)

private lemma periodic_integerLattice_of_coord {d : ℕ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hPer : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), S (x + EuclideanSpace.single i 1) = S x)
    (g : integerLattice d) (x : EuclideanSpace ℝ (Fin d)) :
    S (x + (g : EuclideanSpace ℝ (Fin d))) = S x := by
  have hsingle : ∀ (i : Fin d) (m : ℤ) (y : EuclideanSpace ℝ (Fin d)),
      S (y + (m : ℝ) • EuclideanSpace.single i (1 : ℝ)) = S y := fun i m y ↦ by
    have hp : Function.Periodic (fun t : ℝ ↦ S (y + t • EuclideanSpace.single i (1 : ℝ))) 1 :=
      fun t ↦ by dsimp only; rw [add_smul, one_smul, ← add_assoc, hPer]
    simpa using hp.zsmul m 0
  choose m hm using g.2
  rw [show (g : EuclideanSpace ℝ (Fin d)) =
      ∑ i : Fin d, (m i : ℝ) • EuclideanSpace.single i (1 : ℝ) by
    ext j; simp [Pi.single_apply, hm j]]
  suffices ∀ s : Finset (Fin d),
      S (x + ∑ i ∈ s, (m i : ℝ) • EuclideanSpace.single i (1 : ℝ)) = S x from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, ← add_assoc, add_right_comm x, hsingle, ih]

/-- Periodic unit-box Fourier transform of `particleChargeDensity`: for an even, coordinatewise
`1`-periodic shape function `S` integrable on `[-1/2, 1/2]^d` and any integer mode vector
`n : Fin d → ℤ`, the integral over `[-1/2, 1/2]^d` at wavevector `k = 2π n` factors into `q`, the
unit-box Fourier coefficient of `S`, and `particleStructureFactor X (periodicWavevector n)`. -/
theorem setIntegral_unitBox_particleChargeDensity_mul_exp {d Np : ℕ} (q : ℝ)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℤ) (hS : IntegrableOn S (unitBox d) volume)
    (hPer : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), S (x + EuclideanSpace.single i 1) = S x)
    (hEven : Function.Even S) :
    ∫ x in unitBox d,
        (particleChargeDensity q S X x : ℂ) *
          Complex.exp (-Complex.I * (⟪periodicWavevector n, x⟫_ℝ : ℂ)) =
      (q : ℂ) *
        (∫ y in unitBox d,
          (S y : ℂ) * Complex.exp (-Complex.I * (⟪periodicWavevector n, y⟫_ℝ : ℂ))) *
        particleStructureFactor X (periodicWavevector n) := by
  let k := periodicWavevector n
  have hfund0 : IsAddFundamentalDomain (integerLattice d) (unitBoxIoc d) volume := by
    simpa using isAddFundamentalDomain_shift_unitBoxIoc (0 : EuclideanSpace ℝ (Fin d))
  have hS_inv : ∀ (g : integerLattice d) (x : EuclideanSpace ℝ (Fin d)), S (g +ᵥ x) = S x := by
    intro g x; change S ((g : EuclideanSpace ℝ (Fin d)) + x) = S x
    rw [add_comm]; exact periodic_integerLattice_of_coord hPer g x
  have hsub_inv : ∀ (j : Fin Np) (g : integerLattice d) (x : EuclideanSpace ℝ (Fin d)),
      S (X j - (g +ᵥ x)) = S (X j - x) := fun j g x ↦ by
    have hrew : X j - ((g : EuclideanSpace ℝ (Fin d)) + x) =
        ((-g : integerLattice d) : EuclideanSpace ℝ (Fin d)) + (X j - x) := by
      simp [sub_eq_add_neg, add_assoc, add_comm]
    change S (X j - ((g : EuclideanSpace ℝ (Fin d)) + x)) = S (X j - x)
    rw [hrew]; exact hS_inv (-g) (X j - x)
  have hexp_inv : ∀ (g : integerLattice d) (x : EuclideanSpace ℝ (Fin d)),
      Complex.exp (-Complex.I * (⟪k, g +ᵥ x⟫_ℝ : ℂ)) =
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := fun g x ↦ by
    choose m hm using g.2
    have hinner : ⟪k, (g : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        ((∑ i : Fin d, n i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [PiLp.inner_apply]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, k, periodicWavevector_apply, hm i]; ring
    change Complex.exp (-Complex.I * (⟪k, (g : EuclideanSpace ℝ (Fin d)) + x⟫_ℝ : ℂ)) = _
    rw [inner_add_right, ofReal_add, mul_add, Complex.exp_add, hinner,
      show -Complex.I * ((((∑ i : Fin d, n i * m i : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        ((-(∑ i : Fin d, n i * m i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hSj_int : ∀ j : Fin Np,
      IntegrableOn (fun x ↦ (q : ℂ) * (S (X j - x) : ℂ) *
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) (unitBox d) volume := fun j ↦ by
    have hSj_shift : IntegrableOn (fun x ↦ S (X j - x)) ((X j + ·) '' unitBoxIoc d) volume := by
      rw [(measurePreserving_add_left volume (X j)).integrableOn_image
        (measurableEmbedding_addLeft (X j))]
      have hcomp : ((fun x ↦ S (X j - x)) ∘ (X j + ·)) = S := by
        ext y; simp only [Function.comp_apply, sub_add_cancel_left]; exact hEven y
      rw [hcomp, IntegrableOn, restrict_unitBoxIoc_eq_restrict_unitBox]; exact hS
    have hSj_ioc : IntegrableOn (fun x ↦ S (X j - x)) (unitBoxIoc d) volume :=
      (hfund0.integrableOn_iff (isAddFundamentalDomain_shift_unitBoxIoc (X j))
        (hsub_inv j)).mpr hSj_shift
    rw [IntegrableOn, restrict_unitBoxIoc_eq_restrict_unitBox] at hSj_ioc
    exact integrable_mul_fourierPhase q hSj_ioc k
  have hsum_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (particleChargeDensity q S X x : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
      fun x ↦ ∑ j : Fin Np,
        (q : ℂ) * (S (X j - x) : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
    ext x; simp only [particleChargeDensity, ofReal_sum, ofReal_mul, Finset.sum_mul]
  rw [hsum_eq, integral_finsetSum Finset.univ fun j _ ↦ hSj_int j]
  have hterm : ∀ j : Fin Np,
      (∫ x in unitBox d,
        (q : ℂ) * (S (X j - x) : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
      (q : ℂ) * (∫ y in unitBox d,
        (S y : ℂ) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) *
        Complex.exp (-Complex.I * (⟪X j, k⟫_ℝ : ℂ)) := fun j ↦ by
    let F : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
      (q : ℂ) * (S (X j - x) : ℂ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))
    have hF_inv : ∀ (g : integerLattice d) (x : EuclideanSpace ℝ (Fin d)), F (g +ᵥ x) = F x :=
      fun g x ↦ by dsimp [F]; rw [hexp_inv g x, hsub_inv j g x]
    change (∫ x in unitBox d, F x) = _
    rw [← restrict_unitBoxIoc_eq_restrict_unitBox,
      hfund0.setIntegral_eq (isAddFundamentalDomain_shift_unitBoxIoc (X j)) hF_inv,
      (measurePreserving_add_left volume (X j)).setIntegral_image_emb
        (measurableEmbedding_addLeft (X j)),
      restrict_unitBoxIoc_eq_restrict_unitBox,
      show (fun y ↦ F (X j + y)) = _ from shift_even_fourierIntegrand q hEven (X j) k,
      integral_mul_const, integral_const_mul]
  simp only [hterm, ← Finset.mul_sum, particleStructureFactor, k]

/-! ### Spectral Poisson Solver and Physical-Space Differential Identities -/

/-- Spectral Poisson potential mode `φ̂(k) = ρ̂(k) / ‖k‖²`. -/
def spectralPotentialMode {d : ℕ} (ρHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) : ℂ := ρHat k / (‖k‖ ^ 2 : ℂ)

theorem spectralPotentialMode_def {d : ℕ} (ρHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) :
    spectralPotentialMode ρHat k = ρHat k / (‖k‖ ^ 2 : ℂ) := by rfl

/-- Spectral Poisson electric-field mode `Êᵢ(k) = (kᵢ / (i ‖k‖²)) ρ̂(k)`. -/
def spectralElectricMode {d : ℕ} (ρHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℂ :=
  ((k i : ℂ) / (Complex.I * (‖k‖ ^ 2 : ℂ))) * ρHat k

theorem spectralElectricMode_def {d : ℕ} (ρHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spectralElectricMode ρHat k i = ((k i : ℂ) / (Complex.I * (‖k‖ ^ 2 : ℂ))) * ρHat k := by rfl

/-- Algebraic Fourier-space gradient relation `Êᵢ(k) = -i kᵢ φ̂(k)`. -/
theorem spectralElectricMode_eq {d : ℕ} (ρHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spectralElectricMode ρHat k i = -Complex.I * (k i : ℂ) * spectralPotentialMode ρHat k := by
  simp only [spectralElectricMode, spectralPotentialMode, div_eq_mul_inv, mul_inv, Complex.inv_I]
  ring

/-- Real-valued physical-space electrostatic potential reconstructed from Fourier modes `φHat`
over a finite wavevector set `K`. -/
def spectralPotentialReal {d : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (φHat : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k ∈ K, φHat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re

theorem spectralPotentialReal_def {d : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (φHat : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    spectralPotentialReal K φHat x =
      (∑ k ∈ K, φHat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re := by rfl

/-- Real-valued physical-space electric field reconstructed from component Fourier modes `EHat`
over a finite wavevector set `K`. -/
def spectralElectricFieldReal {d : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (EHat : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    (∑ k ∈ K, EHat k i * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re

theorem spectralElectricFieldReal_def {d : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (EHat : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    spectralElectricFieldReal K EHat x =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
        (∑ k ∈ K, EHat k i * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re := by rfl

@[simp, grind =]
theorem spectralElectricFieldReal_apply {d : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (EHat : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spectralElectricFieldReal K EHat x i =
      (∑ k ∈ K, EHat k i * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re := by rfl

private def realFourierMode1D (c : ℂ) (t : ℝ) : ℝ := (c * Complex.exp (Complex.I * (t : ℂ))).re

private lemma realFourierMode1D_eq (c : ℂ) (t : ℝ) :
    realFourierMode1D c t = c.re * Real.cos t - c.im * Real.sin t := by
  dsimp [realFourierMode1D]
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma hasDerivAt_realFourierMode1D (c : ℂ) (t : ℝ) :
    HasDerivAt (realFourierMode1D c) (realFourierMode1D (Complex.I * c) t) t := by
  have heq : realFourierMode1D c = fun s ↦ c.re * Real.cos s - c.im * Real.sin s := by
    ext s; exact realFourierMode1D_eq c s
  rw [heq, realFourierMode1D_eq]
  convert ((Real.hasDerivAt_cos t).const_mul c.re).sub ((Real.hasDerivAt_sin t).const_mul c.im)
    using 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  ring

private lemma contDiff_realFourierMode {d : ℕ} (c : ℂ) (k : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦
      (c * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (c * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re) =
      fun x ↦ c.re * Real.cos ⟪k, x⟫_ℝ - c.im * Real.sin ⟪k, x⟫_ℝ := by
    ext x; exact realFourierMode1D_eq c ⟪k, x⟫_ℝ
  rw [heq]
  exact (contDiff_const.mul (Real.contDiff_cos.comp (innerSL ℝ k).contDiff)).sub
    (contDiff_const.mul (Real.contDiff_sin.comp (innerSL ℝ k).contDiff))

private lemma hasFDerivAt_realFourierMode {d : ℕ} (c : ℂ) (k x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        (c * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))).re)
      (realFourierMode1D (Complex.I * c) ⟪k, x⟫_ℝ • innerSL ℝ k) x :=
  (hasDerivAt_realFourierMode1D c ⟪k, x⟫_ℝ).comp_hasFDerivAt x (innerSL ℝ k).hasFDerivAt

private lemma laplacian_realFourierMode {d : ℕ} (c : ℂ) (k x : EuclideanSpace ℝ (Fin d)) :
    (Δ fun y : EuclideanSpace ℝ (Fin d) ↦
      (c * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))).re) x =
      -(‖k‖ ^ 2 * (c * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (c * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))).re
  have hg1 : fderiv ℝ g = fun y ↦ realFourierMode1D (Complex.I * c) ⟪k, y⟫_ℝ • innerSL ℝ k := by
    ext y v; exact congrArg (· v) (hasFDerivAt_realFourierMode c k y).fderiv
  have hcoef : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      realFourierMode1D (Complex.I * c) ⟪k, y⟫_ℝ)
      (realFourierMode1D (Complex.I * (Complex.I * c)) ⟪k, x⟫_ℝ • innerSL ℝ k) x :=
    (hasDerivAt_realFourierMode1D (Complex.I * c) ⟪k, x⟫_ℝ).comp_hasFDerivAt x
      (innerSL ℝ k).hasFDerivAt
  have hII : realFourierMode1D (Complex.I * (Complex.I * c)) ⟪k, x⟫_ℝ = -g x := by
    have hc : Complex.I * (Complex.I * c) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
        -(c * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
      rw [← mul_assoc Complex.I, Complex.I_mul_I]; ring
    dsimp [realFourierMode1D, g]; rw [hc, Complex.neg_re]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x]
  have hterm : ∀ i : Fin d, iteratedFDeriv ℝ 2 g x ![b i, b i] = -(g x * ⟪k, b i⟫_ℝ ^ 2) :=
    fun i ↦ by
      rw [iteratedFDeriv_two_apply, hg1, (hcoef.smul_const (innerSL ℝ k)).fderiv]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hII]
      ring
  simp_rw [hterm]
  rw [show (∑ i : Fin d, -(g x * ⟪k, b i⟫_ℝ ^ 2)) = -g x * ∑ i : Fin d, ⟪k, b i⟫_ℝ ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, b.sum_sq_inner_left k]
  ring

/-- Exact physical-space gradient relation `E = -∇φ`: whenever `EHat k i = -i kᵢ φHat k` on `K`,
the negative directional derivative of `spectralPotentialReal K φHat` equals the inner product with
`spectralElectricFieldReal K EHat`. -/
theorem neg_fderiv_spectralPotentialReal {d : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (φHat : EuclideanSpace ℝ (Fin d) → ℂ) (EHat : EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (hE : ∀ k ∈ K, ∀ i : Fin d, EHat k i = -Complex.I * (k i : ℂ) * φHat k)
    (x v : EuclideanSpace ℝ (Fin d)) :
    -fderiv ℝ (spectralPotentialReal K φHat) x v =
      ⟪spectralElectricFieldReal K EHat x, v⟫_ℝ := by
  have hsum_fn : spectralPotentialReal K φHat =
      ∑ k ∈ K, fun y ↦ (φHat k * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))).re := by
    ext y; simp [spectralPotentialReal]
  have hfderiv : HasFDerivAt (spectralPotentialReal K φHat)
      (∑ k ∈ K, realFourierMode1D (Complex.I * φHat k) ⟪k, x⟫_ℝ • innerSL ℝ k) x := by
    rw [hsum_fn]; exact HasFDerivAt.sum fun k _ ↦ hasFDerivAt_realFourierMode (φHat k) k x
  rw [hfderiv.fderiv, sum_apply, ← Finset.sum_neg_distrib, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, spectralElectricFieldReal_apply, Complex.re_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, realFourierMode1D]
  rw [PiLp.inner_apply k v]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hE k hk i, show -Complex.I * (k i : ℂ) * φHat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      (k i : ℂ) * (-(Complex.I * φHat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))) by ring,
    Complex.re_ofReal_mul, Complex.neg_re]; ring

/-- Exact physical-space Poisson equation `-Δφ = ρ_K`: for any finite wavevector set `K` with
`0 ∉ K` and `φHat k = ρHat k / ‖k‖²` on `K`, the negative Laplacian of
`spectralPotentialReal K φHat` reconstructs the truncated charge density
`(∑ k ∈ K, ρHat k * exp(i ⟪k, x⟫)).re`. -/
theorem neg_laplacian_spectralPotentialReal {d : ℕ} {K : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ K) (ρHat φHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ k ∈ K, φHat k = ρHat k / (‖k‖ ^ 2 : ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    -Laplacian.laplacian (spectralPotentialReal K φHat) x =
      (∑ k ∈ K, ρHat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k y ↦ (φHat k * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))).re
  have hsum_fn : spectralPotentialReal K φHat = fun y ↦ ∑ k ∈ K, g k y := by
    ext y; simp [spectralPotentialReal, g]
  have hlap_sum : ∀ s : Finset (EuclideanSpace ℝ (Fin d)),
      (Δ fun y ↦ ∑ k ∈ s, g k y) x = ∑ k ∈ s, (Δ (g k)) x := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      have ha : ContDiffAt ℝ 2 (g a) x := (contDiff_realFourierMode (φHat a) a).contDiffAt
      have hs : ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ s, g k y) x :=
        (ContDiff.sum fun k _ ↦ contDiff_realFourierMode (φHat k) k).contDiffAt
      have hcons : (fun y ↦ ∑ k ∈ Finset.cons a s has, g k y) = g a + fun y ↦ ∑ k ∈ s, g k y := by
        ext y; exact Finset.sum_cons has
      rw [hcons, ha.laplacian_add hs, Finset.sum_cons, ih]
  rw [hsum_fn, hlap_sum K, ← Finset.sum_neg_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp [g]; rw [laplacian_realFourierMode, neg_neg, hφ k hk]
  have hnorm_ne : (‖k‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ h0 (h ▸ hk))
  have hmul : ‖k‖ ^ 2 * (ρHat k / (‖k‖ ^ 2 : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).re =
      (((‖k‖ ^ 2 : ℝ) : ℂ) *
        (ρHat k / (‖k‖ ^ 2 : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))).re :=
    (Complex.re_ofReal_mul (‖k‖ ^ 2)
      (ρHat k / (‖k‖ ^ 2 : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))).symm
  rw [hmul]; push_cast; congr 1; rw [← mul_assoc, mul_div_cancel₀ _ hnorm_ne]

/-! ### PIF Energies, Acceleration, Momentum, and Continuous-Time Energy Conservation -/

/-- Particle-in-Fourier charge density mode `ρ̂(k) = q Ŝ(k) X̂(k)`. -/
def pifChargeMode {d Np : ℕ} (q : ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (q : ℂ) * SHat k * particleStructureFactor X k

theorem pifChargeMode_def {d Np : ℕ} (q : ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (k : EuclideanSpace ℝ (Fin d)) :
    pifChargeMode q SHat X k = (q : ℂ) * SHat k * particleStructureFactor X k := by rfl

/-- Particle-in-Fourier electrostatic potential mode `φ̂(k) = G(k) ρ̂(k)` for a spectral Green
kernel `G`. -/
def pifPotentialMode {d Np : ℕ} (q : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) : ℂ := (G k : ℂ) * pifChargeMode q SHat X k

theorem pifPotentialMode_def {d Np : ℕ} (q : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) :
    pifPotentialMode q G SHat X k = (G k : ℂ) * pifChargeMode q SHat X k := by rfl

/-- Particle-in-Fourier electrostatic potential energy
`U_E = (q² / 2) ∑_{k ∈ K} G(k) ‖Ŝ(k)‖² ‖X̂(k)‖²`. -/
def pifPotentialEnergy {d Np : ℕ} (q : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 * ‖particleStructureFactor X k‖ ^ 2

theorem pifPotentialEnergy_def {d Np : ℕ} (q : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    pifPotentialEnergy q K G SHat X =
      (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 * ‖particleStructureFactor X k‖ ^ 2 := by rfl

/-- Equivalence between the Hermitian mode-pairing potential energy `(1 / 2) ∑_{k ∈ K} conj(ρ̂) φ̂`
and the real quadratic form `pifPotentialEnergy`. -/
theorem sum_conj_pifChargeMode_mul_pifPotentialMode {d Np : ℕ} (q : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℂ) * ∑ k ∈ K, starRingEnd ℂ (pifChargeMode q SHat X k) *
        pifPotentialMode q G SHat X k =
      (pifPotentialEnergy q K G SHat X : ℂ) := by
  simp only [pifChargeMode, pifPotentialMode, pifPotentialEnergy, map_mul, conj_ofReal,
    ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat, ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hS : starRingEnd ℂ (SHat k) * SHat k = (‖SHat k‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hX : starRingEnd ℂ (particleStructureFactor X k) * particleStructureFactor X k =
      (‖particleStructureFactor X k‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  linear_combination ((q : ℂ) ^ 2 / 2) * (G k : ℂ) *
    ((starRingEnd ℂ (particleStructureFactor X k) * particleStructureFactor X k) * hS +
      (‖SHat k‖ ^ 2 : ℂ) * hX)

/-- Particle-in-Fourier total kinetic energy `U_K = (m / 2) ∑ⱼ ‖Vⱼ‖²`. -/
def pifKineticEnergy {d Np : ℕ} (m : ℝ) (V : Fin Np → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m / 2) * ∑ j, ‖V j‖ ^ 2

theorem pifKineticEnergy_def {d Np : ℕ} (m : ℝ) (V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    pifKineticEnergy m V = (m / 2) * ∑ j, ‖V j‖ ^ 2 := by rfl

/-- Complex spectral formula for the `i`-th coordinate of the PIF electrostatic acceleration on
particle `s`. -/
def pifElecAccelComplex {d Np : ℕ} (q m : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) (i : Fin d) : ℂ :=
  ((q / m : ℝ) : ℂ) * (-Complex.I * (q : ℂ) *
    ∑ k ∈ K, (k i : ℂ) * (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) *
      particleStructureFactor X k * Complex.exp (Complex.I * (⟪k, X s⟫_ℝ : ℂ)))

theorem pifElecAccelComplex_def {d Np : ℕ} (q m : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) (i : Fin d) :
    pifElecAccelComplex q m K G SHat X s i =
      ((q / m : ℝ) : ℂ) * (-Complex.I * (q : ℂ) *
        ∑ k ∈ K, (k i : ℂ) * (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) *
          particleStructureFactor X k * Complex.exp (Complex.I * (⟪k, X s⟫_ℝ : ℂ))) := by rfl

/-- Real physical-space PIF electrostatic acceleration on particle `s`. -/
def pifElecAccel {d Np : ℕ} (q m : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) : EuclideanSpace ℝ (Fin d) :=
  (q ^ 2 / m) • ∑ k ∈ K, (G k * ‖SHat k‖ ^ 2 * ∑ j, Real.sin ⟪k, X s - X j⟫_ℝ) • k

theorem pifElecAccel_def {d Np : ℕ} (q m : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) :
    pifElecAccel q m K G SHat X s =
      (q ^ 2 / m) • ∑ k ∈ K, (G k * ‖SHat k‖ ^ 2 * ∑ j, Real.sin ⟪k, X s - X j⟫_ℝ) • k := by rfl

@[simp, grind =]
theorem pifElecAccel_apply {d Np : ℕ} (q m : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) (i : Fin d) :
    pifElecAccel q m K G SHat X s i =
      (q ^ 2 / m) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 * (∑ j, Real.sin ⟪k, X s - X j⟫_ℝ) * k i := by
  simp [pifElecAccel]

/-- Factorization of `pifElecAccelComplex` as a Type-2 NUFFT of the spectral acceleration modes
computed from the unit-weight Type-1 NUFFT of particle positions. -/
theorem pifElecAccelComplex_eq_nufftType2 {d Np : ℕ} (q m : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (s : Fin Np) (i : Fin d) :
    pifElecAccelComplex q m K G SHat X s i =
      nufftType2 K X (fun k ↦ ((q / m : ℝ) : ℂ) * (-Complex.I * (q : ℂ) * (k i : ℂ) *
        (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) * nufftType1 X (fun _ ↦ 1) k)) s := by
  simp only [pifElecAccelComplex, nufftType2, nufftType1_const_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [real_inner_comm (X s) k]; ring

/-- Equivalence between the periodic spectral PIF electrostatic acceleration sum evaluated from
`spectralElectricMode (pifChargeMode q SHat X)` and `pifElecAccelComplex` with periodic Green
multiplier `G(k) = 1 / ‖k‖²`, whenever `0 ∉ K` and `SHat` has zero imaginary part on `K`. -/
theorem pifPeriodicAccelMode_eq_pifElecAccelComplex {d Np : ℕ} (q m : ℝ)
    {K : Finset (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ K)
    {SHat : EuclideanSpace ℝ (Fin d) → ℂ} (hSHat : ∀ k ∈ K, (SHat k).im = 0)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) (i : Fin d) :
    ((q / m : ℝ) : ℂ) * ∑ k ∈ K,
        spectralElectricMode (pifChargeMode q SHat X) k i * SHat k *
          Complex.exp (Complex.I * (⟪k, X s⟫_ℝ : ℂ)) =
      pifElecAccelComplex q m K (fun k ↦ 1 / ‖k‖ ^ 2) SHat X s i := by
  rw [pifElecAccelComplex_def]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnorm_ne : (‖k‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h ↦ h0 (h ▸ hk)))
  have hS_sq : SHat k * SHat k = (‖SHat k‖ : ℂ) ^ 2 := by
    have hz : SHat k = ((SHat k).re : ℂ) := Complex.ext rfl (hSHat k hk)
    rw [hz, Complex.norm_real, Real.norm_eq_abs, ← ofReal_pow, sq_abs]; push_cast; ring
  rw [spectralElectricMode_def, pifChargeMode_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_eq_iff (mul_ne_zero Complex.I_ne_zero hnorm_ne), ofReal_div,
    ofReal_one, ofReal_pow]
  have h1 : 1 / (‖k‖ : ℂ) ^ 2 * (‖k‖ : ℂ) ^ 2 = 1 := one_div_mul_cancel hnorm_ne
  linear_combination (q : ℂ) * (k i : ℂ) * particleStructureFactor X k *
    Complex.exp (Complex.I * (⟪k, X s⟫_ℝ : ℂ)) *
      (hS_sq - (‖SHat k‖ : ℂ) ^ 2 * h1 +
        (1 / (‖k‖ : ℂ) ^ 2) * (‖k‖ : ℂ) ^ 2 * (‖SHat k‖ : ℂ) ^ 2 * Complex.I_mul_I)

/-- When the wavevector set `K` is closed under negation and `G` and `‖SHat‖` are even on `K`,
the complex spectral PIF acceleration `pifElecAccelComplex` is purely real and coincides
coordinatewise with `pifElecAccel`. -/
theorem pifElecAccelComplex_eq {d Np : ℕ} (q m : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (hK : ∀ k ∈ K, -k ∈ K) (hG : ∀ k ∈ K, G (-k) = G k)
    (hS : ∀ k ∈ K, ‖SHat (-k)‖ = ‖SHat k‖) (s : Fin Np) (i : Fin d) :
    pifElecAccelComplex q m K G SHat X s i = (pifElecAccel q m K G SHat X s i : ℂ) := by
  have hexp_prod : ∀ k : EuclideanSpace ℝ (Fin d),
      -Complex.I * (particleStructureFactor X k * Complex.exp (Complex.I * (⟪k, X s⟫_ℝ : ℂ))) =
        (∑ j : Fin Np, (Real.sin ⟪k, X s - X j⟫_ℝ : ℂ)) -
          Complex.I * ∑ j : Fin Np, (Real.cos ⟪k, X s - X j⟫_ℝ : ℂ) := fun k ↦ by
    rw [particleStructureFactor_def, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hphase : (-Complex.I * (⟪X j, k⟫_ℝ : ℂ)) + (Complex.I * (⟪k, X s⟫_ℝ : ℂ)) =
        (⟪k, X s - X j⟫_ℝ : ℂ) * Complex.I := by
      rw [inner_sub_right, real_inner_comm (X j) k]; push_cast; ring
    rw [← mul_assoc, mul_assoc (-Complex.I), ← Complex.exp_add, hphase, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin, mul_add]
    rw [show -Complex.I * (Complex.sin (⟪k, X s - X j⟫_ℝ : ℂ) * Complex.I) =
      Complex.sin (⟪k, X s - X j⟫_ℝ : ℂ) * (-(Complex.I * Complex.I)) by ring,
      Complex.I_mul_I]; ring
  let cosTerm : EuclideanSpace ℝ (Fin d) → ℂ := fun k ↦
    (k i : ℂ) * (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) * ∑ j : Fin Np, (Real.cos ⟪k, X s - X j⟫_ℝ : ℂ)
  have hcos_sum : ∑ k ∈ K, cosTerm k = 0 := by
    have hbij : ∑ k ∈ K, cosTerm (-k) = ∑ k ∈ K, cosTerm k :=
      Finset.sum_nbij' (fun k ↦ -k) (fun k ↦ -k) (fun k hk ↦ hK k hk) (fun k hk ↦ hK k hk)
        (fun k _ ↦ neg_neg k) (fun k _ ↦ neg_neg k) (fun _ _ ↦ rfl)
    have hanti : ∑ k ∈ K, cosTerm (-k) = -∑ k ∈ K, cosTerm k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp [cosTerm]
      rw [hG k hk, hS k hk, show (∑ j : Fin Np, (Real.cos ⟪-k, X s - X j⟫_ℝ : ℂ)) =
        ∑ j : Fin Np, (Real.cos ⟪k, X s - X j⟫_ℝ : ℂ) from
          Finset.sum_congr rfl fun j _ ↦ by rw [inner_neg_left, Real.cos_neg]]
      simp only [ofReal_neg]; ring
    exact (mul_eq_zero.mp (by linear_combination hbij.symm.trans hanti :
      (2 : ℂ) * ∑ k ∈ K, cosTerm k = 0)).resolve_left two_ne_zero
  simp only [pifElecAccelComplex, pifElecAccel_apply, ofReal_mul, ofReal_div, ofReal_pow,
    ofReal_sum]
  have hrewrite : -Complex.I * (q : ℂ) *
        (∑ k ∈ K, (k i : ℂ) * (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) *
          particleStructureFactor X k * Complex.exp (Complex.I * (⟪k, X s⟫_ℝ : ℂ))) =
      (q : ℂ) * (∑ k ∈ K, (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) *
        (∑ j : Fin Np, (Real.sin ⟪k, X s - X j⟫_ℝ : ℂ)) * (k i : ℂ)) -
        Complex.I * (q : ℂ) * ∑ k ∈ K, cosTerm k := by
    rw [mul_comm (-Complex.I) (q : ℂ), mul_assoc (q : ℂ), Finset.mul_sum]
    have hsplit : (∑ k ∈ K, -Complex.I * ((k i : ℂ) * (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) *
          particleStructureFactor X k * Complex.exp (Complex.I * (⟪k, X s⟫_ℝ : ℂ)))) =
        (∑ k ∈ K, (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) *
          (∑ j : Fin Np, (Real.sin ⟪k, X s - X j⟫_ℝ : ℂ)) * (k i : ℂ)) -
          Complex.I * ∑ k ∈ K, cosTerm k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [cosTerm]; linear_combination (k i : ℂ) * (G k : ℂ) * (‖SHat k‖ ^ 2 : ℂ) * hexp_prod k
    rw [hsplit]; ring
  rw [hrewrite, hcos_sum, mul_zero, sub_zero]; simp only [div_eq_mul_inv]; ring

/-- Pairwise antisymmetry cancels the PIF electrostatic interaction sum identically across all
particles. -/
theorem sum_pifInteraction_eq_zero {d Np : ℕ} (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    ∑ s : Fin Np, ∑ k ∈ K,
      (G k * ‖SHat k‖ ^ 2 * ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) • k = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hswap : (∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) =
      -(∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show X j - X s = -(X s - X j) by abel, inner_neg_right, Real.sin_neg]
  rw [show (∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) = 0 by linarith,
    mul_zero, zero_smul]

/-- Exact total electrostatic momentum conservation: the total electrostatic force
`∑ s, m • pifElecAccel q m K G SHat X s` across all particles vanishes identically. -/
theorem sum_smul_pifElecAccel_eq_zero {d Np : ℕ} (q m : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    ∑ s : Fin Np, m • pifElecAccel q m K G SHat X s = 0 := by
  simp only [pifElecAccel, smul_smul, ← Finset.smul_sum]; rw [sum_pifInteraction_eq_zero, smul_zero]

private lemma norm_sq_particleStructureFactor_eq_sum_cos {d Np : ℕ}
    (Y : Fin Np → EuclideanSpace ℝ (Fin d)) (k : EuclideanSpace ℝ (Fin d)) :
    ‖particleStructureFactor Y k‖ ^ 2 =
      ∑ s : Fin Np, ∑ j : Fin Np, Real.cos ⟪k, Y s - Y j⟫_ℝ := by
  have hnorm : (‖particleStructureFactor Y k‖ ^ 2 : ℝ) =
      (starRingEnd ℂ (particleStructureFactor Y k) * particleStructureFactor Y k).re := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm, particleStructureFactor_def, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : starRingEnd ℂ (-Complex.I * (⟪Y s, k⟫_ℝ : ℂ)) + (-Complex.I * (⟪Y j, k⟫_ℝ : ℂ)) =
      (⟪k, Y s - Y j⟫_ℝ : ℂ) * Complex.I := by
    simp only [map_mul, map_neg, conj_I, conj_ofReal, neg_neg]
    rw [inner_sub_right, real_inner_comm (Y s) k, real_inner_comm (Y j) k]; push_cast; ring
  rw [← Complex.exp_add, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

/-- Time derivative of `pifPotentialEnergy` along any differentiable particle trajectory `X(t)`
with instantaneous velocities `V`. -/
theorem hasDerivAt_pifPotentialEnergy {d Np : ℕ} (q : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : ℝ → Fin Np → EuclideanSpace ℝ (Fin d))
    (V : Fin Np → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hX : ∀ s : Fin Np, HasDerivAt (fun τ ↦ X τ s) (V s) t) :
    HasDerivAt (fun τ ↦ pifPotentialEnergy q K G SHat (X τ))
      (-∑ s : Fin Np, ⟪(q ^ 2) • ∑ k ∈ K,
        (G k * ‖SHat k‖ ^ 2 * ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ) • k, V s⟫_ℝ) t := by
  have hrewrite : (fun τ ↦ pifPotentialEnergy q K G SHat (X τ)) =
      fun τ ↦ (q ^ 2 / 2) * (∑ k ∈ K, fun τ ↦ G k * ‖SHat k‖ ^ 2 *
        (∑ s : Fin Np, ∑ j : Fin Np, fun τ ↦ Real.cos ⟪k, X τ s - X τ j⟫_ℝ) τ) τ := by
    ext τ; simp [pifPotentialEnergy, norm_sq_particleStructureFactor_eq_sum_cos]
  rw [hrewrite]
  have hpair : ∀ (k : EuclideanSpace ℝ (Fin d)) (s j : Fin Np),
      HasDerivAt (fun τ ↦ Real.cos ⟪k, X τ s - X τ j⟫_ℝ)
        (-Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V s - V j⟫_ℝ) t := fun k s j ↦ by
    have hinner : HasDerivAt (fun τ ↦ ⟪k, X τ s - X τ j⟫_ℝ) ⟪k, V s - V j⟫_ℝ t := by
      simpa using (hasDerivAt_const t k).inner ℝ ((hX s).sub (hX j))
    exact (Real.hasDerivAt_cos ⟪k, X t s - X t j⟫_ℝ).comp t hinner
  convert ((HasDerivAt.sum fun k _ ↦
      (HasDerivAt.sum fun s _ ↦ HasDerivAt.sum fun j _ ↦ hpair k s j).const_mul
        (G k * ‖SHat k‖ ^ 2)).const_mul (q ^ 2 / 2)) using 1
  have hdouble : ∀ k : EuclideanSpace ℝ (Fin d),
      (∑ s : Fin Np, ∑ j : Fin Np, (-Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V s - V j⟫_ℝ)) =
        -2 * ∑ s : Fin Np, (∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ) * ⟪k, V s⟫_ℝ := fun k ↦ by
    have hsplit : (∑ s : Fin Np, ∑ j : Fin Np,
          (-Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V s - V j⟫_ℝ)) =
        -(∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V s⟫_ℝ) +
          ∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V j⟫_ℝ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_sub_right k (V s) (V j)]; ring
    have hswap : (∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V j⟫_ℝ) =
        -(∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V s⟫_ℝ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show X t j - X t s = -(X t s - X t j) by abel, inner_neg_right, Real.sin_neg]; ring
    rw [hsplit, hswap, Finset.mul_sum, show
      (∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ * ⟪k, V s⟫_ℝ) =
        ∑ s : Fin Np, (∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ) * ⟪k, V s⟫_ℝ from
          Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hdouble]
  simp only [inner_smul_left, sum_inner, conj_trivial, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc (G k), ← Finset.mul_sum]; ring

/-- Exact directional derivative of `pifPotentialEnergy` at `X` along perturbation `dX`. -/
theorem hasDerivAt_pifPotentialEnergy_line {d Np : ℕ} (q : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X dX : Fin Np → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun ε : ℝ ↦ pifPotentialEnergy q K G SHat (X + ε • dX))
      (-∑ s : Fin Np, ⟪(q ^ 2) • ∑ k ∈ K,
        (G k * ‖SHat k‖ ^ 2 * ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) • k, dX s⟫_ℝ) 0 := by
  have hline : ∀ s : Fin Np, HasDerivAt (fun ε : ℝ ↦ (X + ε • dX) s) (dX s) 0 := fun s ↦ by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (dX s)).const_add (X s)
    rw [one_smul] at h0
    exact h0
  have hd := hasDerivAt_pifPotentialEnergy q K G SHat (fun ε ↦ X + ε • dX) dX 0 hline
  simpa only [zero_smul, add_zero] using hd

/-- Directional derivative of `pifPotentialEnergy` expressed directly through the particle forces
`m • pifElecAccel q m K G SHat X s` when `m ≠ 0`. -/
theorem hasDerivAt_pifPotentialEnergy_line_pifElecAccel {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X dX : Fin Np → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun ε : ℝ ↦ pifPotentialEnergy q K G SHat (X + ε • dX))
      (-∑ s : Fin Np, ⟪m • pifElecAccel q m K G SHat X s, dX s⟫_ℝ) 0 := by
  have hforce : ∀ s : Fin Np, m • pifElecAccel q m K G SHat X s =
      (q ^ 2) • ∑ k ∈ K,
        (G k * ‖SHat k‖ ^ 2 * ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) • k := fun s ↦ by
    rw [pifElecAccel_def, smul_smul, mul_div_cancel₀ _ hm]
  simpa only [hforce] using hasDerivAt_pifPotentialEnergy_line q K G SHat X dX

/-- Time derivative of `pifKineticEnergy` along any differentiable velocity trajectory `V(t)`. -/
theorem hasDerivAt_pifKineticEnergy {d Np : ℕ} (m : ℝ)
    (V : ℝ → Fin Np → EuclideanSpace ℝ (Fin d)) (A : Fin Np → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hV : ∀ s : Fin Np, HasDerivAt (fun τ ↦ V τ s) (A s) t) :
    HasDerivAt (fun τ ↦ pifKineticEnergy m (V τ)) (∑ s : Fin Np, ⟪m • A s, V t s⟫_ℝ) t := by
  have hrewrite : (fun τ ↦ pifKineticEnergy m (V τ)) =
      fun τ ↦ (m / 2) * (∑ s : Fin Np, fun τ ↦ ⟪V τ s, V τ s⟫_ℝ) τ := by
    ext τ; simp [pifKineticEnergy]
  rw [hrewrite]
  convert (HasDerivAt.sum fun s _ ↦ (hV s).inner ℝ (hV s)).const_mul (m / 2) using 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_comm (A s) (V t s), inner_smul_left, conj_trivial]; ring

/-- Exact continuous-time PIF Hamiltonian energy conservation in arbitrary spatial dimension `d`
under electrostatic forces `pifElecAccel`. -/
theorem hasDerivAt_pifTotalEnergy_electrostatic {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X V : ℝ → Fin Np → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hX : ∀ s : Fin Np, HasDerivAt (fun τ ↦ X τ s) (V t s) t)
    (hV : ∀ s : Fin Np, HasDerivAt (fun τ ↦ V τ s) (pifElecAccel q m K G SHat (X t) s) t) :
    HasDerivAt (fun τ ↦ pifKineticEnergy m (V τ) + pifPotentialEnergy q K G SHat (X τ)) 0 t := by
  convert (hasDerivAt_pifKineticEnergy m V (pifElecAccel q m K G SHat (X t)) t hV).add
    (hasDerivAt_pifPotentialEnergy q K G SHat X (V t) t hX) using 1
  have hforce : ∀ s : Fin Np, m • pifElecAccel q m K G SHat (X t) s =
      (q ^ 2) • ∑ k ∈ K,
        (G k * ‖SHat k‖ ^ 2 * ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ) • k := fun s ↦ by
    rw [pifElecAccel_def, smul_smul, mul_div_cancel₀ _ hm]
  simp only [hforce, add_neg_cancel]

/-- Exact continuous-time PIF Hamiltonian energy conservation in three dimensions in the presence
of an arbitrary uniform external magnetic field `B₀`. -/
theorem hasDerivAt_pifTotalEnergy_magnetized {Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (B₀ : EuclideanSpace ℝ (Fin 3)) (K : Finset (EuclideanSpace ℝ (Fin 3)))
    (G : EuclideanSpace ℝ (Fin 3) → ℝ) (SHat : EuclideanSpace ℝ (Fin 3) → ℂ)
    (X V : ℝ → Fin Np → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hX : ∀ s : Fin Np, HasDerivAt (fun τ ↦ X τ s) (V t s) t)
    (hV : ∀ s : Fin Np, HasDerivAt (fun τ ↦ V τ s)
      (pifElecAccel q m K G SHat (X t) s + (q / m) • (V t s).cross B₀) t) :
    HasDerivAt (fun τ ↦ pifKineticEnergy m (V τ) + pifPotentialEnergy q K G SHat (X τ)) 0 t := by
  convert (hasDerivAt_pifKineticEnergy m V
    (fun s ↦ pifElecAccel q m K G SHat (X t) s + (q / m) • (V t s).cross B₀) t hV).add
    (hasDerivAt_pifPotentialEnergy q K G SHat X (V t) t hX) using 1
  have hterm : ∀ s : Fin Np,
      ⟪m • (pifElecAccel q m K G SHat (X t) s + (q / m) • (V t s).cross B₀), V t s⟫_ℝ =
      ⟪(q ^ 2) • ∑ k ∈ K,
        (G k * ‖SHat k‖ ^ 2 * ∑ j : Fin Np, Real.sin ⟪k, X t s - X t j⟫_ℝ) • k, V t s⟫_ℝ :=
    fun s ↦ by
      simp only [smul_add, inner_add_left, inner_smul_left, conj_trivial]
      rw [real_inner_comm (V t s) ((V t s).cross B₀),
        EuclideanSpace.inner_self_cross (V t s) B₀, mul_zero, mul_zero, add_zero,
        pifElecAccel_def, inner_smul_left, conj_trivial]
      field_simp [hm]
  simp only [hterm, add_neg_cancel]

end Papers.arxiv_2403_13911
