module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriramkrishnan Muralikrishnan, Robert
   Speck, "Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
   Algorithm for Particle-in-Fourier Schemes", arXiv:2407.00485,
   https://arxiv.org/abs/2407.00485, DOI: https://doi.org/10.1137/24m1673097. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Continuous Vlasov–Poisson Formulation and 3D-3V Plasma Benchmarks

This module formalizes under standard Lean axioms the continuous 3D-3V Vlasov–Poisson
kinematics, charge-density and macro-particle formulations, and the three 3D-3V kinetic plasma
benchmark problems studied by Muralikrishnan and Speck (`arXiv:2407.00485`, Sections 2 and 6).
All three-dimensional spatial and velocity vectors are modeled on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `VlasovPoisson.euclid3Vec`, `VlasovPoisson.euclidCross`, `VlasovPoisson.lorentzAccel`:
  3D Euclidean vector constructor, cross product `v × B`, Lagrange's identity
  `VlasovPoisson.norm_euclidCross_sq_add_inner_sq`, Lipschitz continuity, Newton–Lorentz
  acceleration `(q_e / m_e) • (E + v × B_ext)`, zero magnetic work
  `VlasovPoisson.inner_lorentzAccel_eq`, and Lipschitz estimate
  `VlasovPoisson.norm_lorentzAccel_sub_le`.
* `VlasovPoisson.periodicBox`, `VlasovPoisson.electronChargeDensity`,
  `VlasovPoisson.totalElectronCharge`, `VlasovPoisson.ionBackgroundDensity`,
  `VlasovPoisson.netChargeDensity`, `VlasovPoisson.integral_netChargeDensity_eq_zero`,
  `VlasovPoisson.macroParticleDensity`, `VlasovPoisson.integral_macroParticleDensity`:
  periodic cube `[0, L]³` of volume `L³`, continuous electron and neutralizing ion background
  charge densities, global charge neutrality, and translation-invariant macro-particle mass.
* `VlasovPoisson.integrable_gaussian_euclideanSpace3`,
  `VlasovPoisson.integral_gaussian_euclideanSpace3`:
  integrability and unit normalization of shifted isotropic 3D Gaussians on
  `EuclideanSpace ℝ (Fin 3)`.
* `VlasovPoisson.landauDampingInitDist`, `VlasovPoisson.twoStreamInitDist`:
  3D-3V initial distributions for Landau damping and two-stream instability, positivity and
  nonnegativity, exact marginal electron charge densities, and total charge `Q_e = -L³`.
* `VlasovPoisson.penningPotential`, `VlasovPoisson.penningExtEField`,
  `VlasovPoisson.penningExtBField`, `VlasovPoisson.penningInitDist`:
  3D-3V Penning trap quadrupole potential, external fields, `C^∞` smoothness, `(30 / L)`-Lipschitz
  bound, affine-linearity, negative-gradient relation, exact divergence-freeness, and normalized
  anisotropic 3D-3V Gaussian initial distribution.
* `VlasovPoisson.penningCyclotronFreq`, `VlasovPoisson.penningAxialFreq`,
  `VlasovPoisson.penningModifiedCyclotronFreq`, `VlasovPoisson.penningMagnetronFreq`,
  `VlasovPoisson.penning_freq_scale_separation`, `VlasovPoisson.penning_freq_enclosures`:
  characteristic Penning trap frequencies `ω_c`, `ω_z`, `ω_+`, `ω_-`, algebraic sum/product
  identities, strict timescale separation `0 < ω_- < ω_z < ω_+`, and rational enclosures at
  `B₀ = 5, L = 25`.

## Source correspondence

* Section 2 (`parapif.tex`, lines 158–196): `\eqnlab{Vlasov}`, `\eqnlab{potential}`,
  `\eqnlab{dist_f}`, `\eqnlab{velposPIF}`.
* Section 6.1 (`parapif.tex`, lines 472–505): Landau damping, two-stream instability, and
  Penning trap (`\eqnlab{penning_ext_efield}`).
* Section 6.2.3 (`parapif.tex`, lines 595–600): characteristic Penning trap frequencies
  `ω_+`, `ω_z`, `ω_-` at `B₀ = 5, L = 25`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set WithLp
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2407_00485

namespace VlasovPoisson

/-! ### 1. 3D Euclidean Vectors, Cross Product, and Newton–Lorentz Kinematics -/

/-- Constructs the 3D Euclidean vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclid3Vec (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := toLp 2 ![x, y, z]

theorem euclid3Vec_def (x y z : ℝ) : euclid3Vec x y z = toLp 2 ![x, y, z] := by rfl
@[simp, grind =] theorem euclid3Vec_apply_zero (x y z : ℝ) : euclid3Vec x y z 0 = x := by rfl
@[simp, grind =] theorem euclid3Vec_apply_one (x y z : ℝ) : euclid3Vec x y z 1 = y := by rfl
@[simp, grind =] theorem euclid3Vec_apply_two (x y z : ℝ) : euclid3Vec x y z 2 = z := by rfl
@[simp, grind =] theorem euclid3Vec_zero : euclid3Vec 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm of `euclid3Vec x y z`. -/
theorem norm_sq_euclid3Vec (x y z : ℝ) : ‖euclid3Vec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, euclid3Vec_apply_zero, euclid3Vec_apply_one, euclid3Vec_apply_two,
    Real.norm_eq_abs, sq_abs]

private lemma contDiff_euclid3Vec_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g h : E → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p ↦ euclid3Vec (f p) (g p) (h p)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;> [simpa using hf; simpa using hg; simpa using hh]

/-- Smoothness of the 3D Euclidean vector constructor `euclid3Vec` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_euclid3Vec : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ euclid3Vec p.1 p.2.1 p.2.2) :=
  contDiff_euclid3Vec_comp contDiff_fst (contDiff_fst.comp contDiff_snd)
    (contDiff_snd.comp contDiff_snd)

/-- The 3D Euclidean cross product `v × B` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclidCross (v B : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (crossProduct v.ofLp B.ofLp)

theorem euclidCross_def (v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v B = toLp 2 (crossProduct v.ofLp B.ofLp) := by rfl

@[simp, grind =] theorem euclidCross_apply_zero (v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v B 0 = v 1 * B 2 - v 2 * B 1 := by rfl
@[simp, grind =] theorem euclidCross_apply_one (v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v B 1 = v 2 * B 0 - v 0 * B 2 := by rfl
@[simp, grind =] theorem euclidCross_apply_two (v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v B 2 = v 0 * B 1 - v 1 * B 0 := by rfl
@[simp, grind =] theorem euclidCross_self (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v v = 0 := by simp [euclidCross_def]
@[simp, grind =] theorem euclidCross_zero_left (B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross 0 B = 0 := by simp [euclidCross_def]
@[simp, grind =] theorem euclidCross_zero_right (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v 0 = 0 := by simp [euclidCross_def]

/-- Antisymmetry `v × B = -(B × v)` of the 3D Euclidean cross product. -/
theorem euclidCross_anticomm (v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v B = -euclidCross B v := by ext i; fin_cases i <;> simp <;> ring

/-- Left additivity of the 3D Euclidean cross product. -/
theorem euclidCross_add_left (u v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u + v) B = euclidCross u B + euclidCross v B := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of the 3D Euclidean cross product. -/
theorem euclidCross_add_right (v B₁ B₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v (B₁ + B₂) = euclidCross v B₁ + euclidCross v B₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left subtraction linearity of the 3D Euclidean cross product. -/
theorem euclidCross_sub_left (u v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u - v) B = euclidCross u B - euclidCross v B := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left scalar homogeneity of the 3D Euclidean cross product. -/
theorem euclidCross_smul_left (c : ℝ) (v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • v) B = c • euclidCross v B := by ext i; fin_cases i <;> simp <;> ring

/-- Right scalar homogeneity of the 3D Euclidean cross product. -/
theorem euclidCross_smul_right (c : ℝ) (v B : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v (c • B) = c • euclidCross v B := by ext i; fin_cases i <;> simp <;> ring

/-- Orthogonality of `v × B` to its first argument `v`. -/
@[simp]
theorem inner_self_euclidCross_left (v B : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross v B⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, euclidCross_apply_zero,
    euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Orthogonality of `v × B` to its second argument `B`. -/
@[simp]
theorem inner_self_euclidCross_right (v B : EuclideanSpace ℝ (Fin 3)) :
    ⟪B, euclidCross v B⟫_ℝ = 0 := by
  rw [euclidCross_anticomm, inner_neg_right, inner_self_euclidCross_left, neg_zero]

/-- Lagrange's identity `‖v × B‖² + ⟪v, B⟫² = ‖v‖² ‖B‖²` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_euclidCross_sq_add_inner_sq (v B : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross v B‖ ^ 2 + ⟪v, B⟫_ℝ ^ 2 = ‖v‖ ^ 2 * ‖B‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, euclidCross_apply_zero,
    euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Submultiplicative Euclidean norm bound `‖v × B‖ ≤ ‖v‖ * ‖B‖`. -/
theorem norm_euclidCross_le (v B : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross v B‖ ≤ ‖v‖ * ‖B‖ := by
  have hsq : ‖euclidCross v B‖ ^ 2 ≤ (‖v‖ * ‖B‖) ^ 2 := by
    nlinarith [norm_euclidCross_sq_add_inner_sq v B, sq_nonneg ⟪v, B⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Smoothness (`C^∞`) of the 3D Euclidean cross product as a map on `ℝ³ × ℝ³`. -/
theorem contDiff_euclidCross :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ euclidCross p.1 p.2) := by
  have hc1 : ∀ i : Fin 3,
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 i) :=
    fun i ↦ by simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hc2 : ∀ i : Fin 3,
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2 i) :=
    fun i ↦ by simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have heq :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ euclidCross p.1 p.2) =
        fun p ↦ euclid3Vec (p.1 1 * p.2 2 - p.1 2 * p.2 1)
          (p.1 2 * p.2 0 - p.1 0 * p.2 2) (p.1 0 * p.2 1 - p.1 1 * p.2 0) := by
    ext p i; fin_cases i <;> rfl
  rw [heq]
  exact contDiff_euclid3Vec_comp (((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1)))
    (((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2)))
    (((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0)))

/-- For fixed magnetic field `B`, `v ↦ v × B` is `‖B‖₊`-Lipschitz on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_euclidCross_left (B : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith ‖B‖₊ (fun v ↦ euclidCross v B) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← euclidCross_sub_left, coe_nnNorm]
  simpa [mul_comm] using norm_euclidCross_le (u - v) B

/-- The Newton–Lorentz particle acceleration `(q_e / m_e) • (E + v × B_ext)` in 3D velocity
space (`parapif.tex`). -/
noncomputable def lorentzAccel (q_e m_e : ℝ) (E B_ext v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (q_e / m_e) • (E + euclidCross v B_ext)

theorem lorentzAccel_def (q_e m_e : ℝ) (E B_ext v : EuclideanSpace ℝ (Fin 3)) :
    lorentzAccel q_e m_e E B_ext v = (q_e / m_e) • (E + euclidCross v B_ext) := by rfl

@[simp, grind =]
theorem lorentzAccel_zero_charge (m_e : ℝ) (E B_ext v : EuclideanSpace ℝ (Fin 3)) :
    lorentzAccel 0 m_e E B_ext v = 0 := by simp [lorentzAccel_def]

@[grind =]
theorem lorentzAccel_zero_fields (q_e m_e : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorentzAccel q_e m_e 0 0 v = 0 := by simp [lorentzAccel_def]

@[simp]
theorem lorentzAccel_zero_bfield (q_e m_e : ℝ) (E v : EuclideanSpace ℝ (Fin 3)) :
    lorentzAccel q_e m_e E 0 v = (q_e / m_e) • E := by simp [lorentzAccel_def]

/-- Magnetic fields perform zero mechanical work: the velocity inner product against the
Newton–Lorentz acceleration depends solely on the electric field `E`. -/
theorem inner_lorentzAccel_eq (q_e m_e : ℝ) (E B_ext v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, lorentzAccel q_e m_e E B_ext v⟫_ℝ = (q_e / m_e) * ⟪v, E⟫_ℝ := by
  rw [lorentzAccel_def, real_inner_smul_right, inner_add_right, inner_self_euclidCross_left,
    add_zero]

/-- Joint Lipschitz bound for the Newton–Lorentz acceleration with respect to `(E, v)` whenever
the particle mass `m_e` is nonzero. -/
theorem norm_lorentzAccel_sub_le {q_e m_e : ℝ} (hm : m_e ≠ 0)
    (E₁ E₂ B_ext v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖lorentzAccel q_e m_e E₁ B_ext v₁ - lorentzAccel q_e m_e E₂ B_ext v₂‖ ≤
      (|q_e| / |m_e|) * (‖E₁ - E₂‖ + ‖B_ext‖ * ‖v₁ - v₂‖) := by
  have hsmul : m_e • (lorentzAccel q_e m_e E₁ B_ext v₁ - lorentzAccel q_e m_e E₂ B_ext v₂) =
      q_e • ((E₁ - E₂) + euclidCross (v₁ - v₂) B_ext) := by
    rw [lorentzAccel_def, lorentzAccel_def, ← smul_sub, smul_smul, mul_div_cancel₀ _ hm,
      add_sub_add_comm, euclidCross_sub_left]
  have hnorm := congrArg norm hsmul
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  rw [div_mul_eq_mul_div, le_div_iff₀' (abs_pos.mpr hm), hnorm]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg q_e)
  gcongr; simpa [mul_comm] using norm_euclidCross_le (v₁ - v₂) B_ext

/-! ### 2. Vlasov–Poisson Charge Densities, Neutralizing Background, and Macro-Particles -/

/-- The 3D cubic configuration domain `[0, L]³` in `EuclideanSpace ℝ (Fin 3)`. -/
def periodicBox (L : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, x i ∈ Icc 0 L}

theorem periodicBox_def (L : ℝ) : periodicBox L = {x | ∀ i : Fin 3, x i ∈ Icc 0 L} := by rfl
@[simp, grind =] theorem mem_periodicBox_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ periodicBox L ↔ ∀ i : Fin 3, x i ∈ Icc 0 L := by rfl

private lemma periodicBox_eq_preimage_ofLp (L : ℝ) :
    periodicBox L = ofLp ⁻¹' Icc (0 : Fin 3 → ℝ) (fun _ ↦ L) := by
  ext x; simp [periodicBox_def, mem_Icc, Pi.le_def, forall_and]

/-- Measurability of the 3D cubic configuration domain `periodicBox L`. -/
theorem measurableSet_periodicBox (L : ℝ) : MeasurableSet (periodicBox L) := by
  rw [periodicBox_eq_preimage_ofLp]; exact measurableSet_Icc.preimage (WithLp.measurable_ofLp 2 _)

/-- Lebesgue volume of the 3D configuration cube `periodicBox L = [0, L]³` for `0 ≤ L`. -/
theorem volume_periodicBox {L : ℝ} (hL : 0 ≤ L) :
    volume (periodicBox L) = ENNReal.ofReal (L ^ 3) := by
  rw [periodicBox_eq_preimage_ofLp,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow hL]

private lemma volume_real_periodicBox {L : ℝ} (hL : 0 ≤ L) :
    volume.real (periodicBox L) = L ^ 3 := by
  rw [measureReal_def, volume_periodicBox hL, ENNReal.toReal_ofReal (pow_nonneg hL 3)]

/-- Continuous electron charge density `ρ_e(x) = q_e ∫ f(x, v) dv` (`parapif.tex`, line 166). -/
noncomputable def electronChargeDensity (q_e : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := q_e * ∫ v, f x v

theorem electronChargeDensity_def (q_e : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : electronChargeDensity q_e f x = q_e * ∫ v, f x v := by rfl

@[simp, grind =] theorem electronChargeDensity_zero_charge
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : electronChargeDensity 0 f x = 0 := by
  simp [electronChargeDensity_def]

/-- Total electron charge `Q_e = ∫_{[0, L]³} ρ_e(x) dx` in `periodicBox L`
(`parapif.tex`, line 166). -/
noncomputable def totalElectronCharge (q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x in periodicBox L, electronChargeDensity q_e f x

theorem totalElectronCharge_def (q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalElectronCharge q_e L f = ∫ x in periodicBox L, electronChargeDensity q_e f x := by rfl

@[simp, grind =] theorem totalElectronCharge_zero_charge (L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalElectronCharge 0 L f = 0 := by simp [totalElectronCharge_def]

/-- Uniform immobile neutralizing ion background charge density `ρ_i = Q_e / L³`
(`parapif.tex`, line 167). -/
noncomputable def ionBackgroundDensity (q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  totalElectronCharge q_e L f / L ^ 3

theorem ionBackgroundDensity_def (q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ionBackgroundDensity q_e L f = totalElectronCharge q_e L f / L ^ 3 := by rfl

@[simp, grind =] theorem ionBackgroundDensity_zero_charge (L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ionBackgroundDensity 0 L f = 0 := by simp [ionBackgroundDensity_def]

/-- Net space-charge density `ρ(x) = ρ_e(x) - ρ_i` sourcing Poisson's equation
`-Δϕ = (ρ_e - ρ_i) / ε₀` (`parapif.tex`). -/
noncomputable def netChargeDensity (q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  electronChargeDensity q_e f x - ionBackgroundDensity q_e L f

theorem netChargeDensity_def (q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    netChargeDensity q_e L f x = electronChargeDensity q_e f x - ionBackgroundDensity q_e L f := by
  rfl

@[simp, grind =] theorem netChargeDensity_zero_charge (L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : netChargeDensity 0 L f x = 0 := by simp [netChargeDensity_def]

/-- Exact global charge neutrality on `[0, L]³`: for `0 < L` and an integrable electron charge
density on `periodicBox L`, the net charge density integrates to zero over `periodicBox L`. -/
theorem integral_netChargeDensity_eq_zero {q_e L : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L)
    (hf : IntegrableOn (electronChargeDensity q_e f) (periodicBox L) volume) :
    ∫ x in periodicBox L, netChargeDensity q_e L f x = 0 := by
  have hfin : volume (periodicBox L) < ⊤ :=
    (volume_periodicBox hL.le).trans_lt ENNReal.ofReal_lt_top
  simp_rw [netChargeDensity_def]
  rw [integral_sub hf (integrableOn_const (hs := hfin.ne)), setIntegral_const, smul_eq_mul,
    volume_real_periodicBox hL.le, ionBackgroundDensity_def, totalElectronCharge_def,
    mul_div_cancel₀ _ (pow_ne_zero 3 hL.ne'), sub_self]

/-- Macro-particle spatial density `∑ j, w j * S (x - xPos j)` associated with weights `w`,
shape function `S`, and particle positions `xPos` (`parapif.tex`). -/
def macroParticleDensity {N_p : ℕ} (w : Fin N_p → ℝ) (S : EuclideanSpace ℝ (Fin 3) → ℝ)
    (xPos : Fin N_p → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin N_p, w j * S (x - xPos j)

theorem macroParticleDensity_def {N_p : ℕ} (w : Fin N_p → ℝ) (S : EuclideanSpace ℝ (Fin 3) → ℝ)
    (xPos : Fin N_p → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    macroParticleDensity w S xPos x = ∑ j : Fin N_p, w j * S (x - xPos j) := by rfl

@[simp, grind =] theorem macroParticleDensity_zero_particles (w : Fin 0 → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ) (xPos : Fin 0 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : macroParticleDensity w S xPos x = 0 := by
  simp [macroParticleDensity_def]

/-- Integrability of `macroParticleDensity w S xPos` over `ℝ³` when `S` is integrable. -/
theorem integrable_macroParticleDensity {N_p : ℕ} (w : Fin N_p → ℝ)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : Integrable S)
    (xPos : Fin N_p → EuclideanSpace ℝ (Fin 3)) :
    Integrable (macroParticleDensity w S xPos) := by
  rw [funext (macroParticleDensity_def w S xPos)]
  exact integrable_finsetSum _ fun j _ ↦ (hS.comp_sub_right (xPos j)).const_mul (w j)

/-- Translation invariance of the total mass of `macroParticleDensity`: when `S` is integrable
with `∫ x, S x = 1`, the spatial integral equals `∑ j, w j` independently of `xPos`. -/
theorem integral_macroParticleDensity {N_p : ℕ} (w : Fin N_p → ℝ)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : Integrable S) (hS_one : ∫ x, S x = 1)
    (xPos : Fin N_p → EuclideanSpace ℝ (Fin 3)) :
    ∫ x, macroParticleDensity w S xPos x = ∑ j : Fin N_p, w j := by
  simp_rw [macroParticleDensity_def]
  rw [integral_finsetSum _ fun j _ ↦ (hS.comp_sub_right (xPos j)).const_mul (w j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_sub_right_eq_self S (xPos j), hS_one, mul_one]

/-! ### 3. 3D Gaussian Integrals and Section 6.1 Plasma Benchmark Mini-Apps -/

private lemma integrable_oneDim_gaussian {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    Integrable (fun t : ℝ ↦ (1 / (σ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  refine (((integrable_exp_neg_mul_sq hb).comp_sub_right μ).const_mul
    (1 / (σ * Real.sqrt (2 * Real.pi)))).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; congr 2; ring

private lemma integral_oneDim_gaussian {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    (∫ t : ℝ, (1 / (σ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) = 1 := by
  have heq :
      (fun t : ℝ ↦ (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) =
      fun t : ℝ ↦ (1 / (σ * Real.sqrt (2 * Real.pi))) *
        Real.exp (-(1 / (2 * σ ^ 2)) * (t - μ) ^ 2) := by ext t; congr 2; ring
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) μ,
    integral_gaussian (1 / (2 * σ ^ 2))]
  have hrad : Real.pi / (1 / (2 * σ ^ 2)) = (σ * Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt Real.two_pi_pos.le]; field_simp
  rw [hrad, Real.sqrt_sq (by positivity)]; field_simp

private lemma anisotropicGaussian3D_eq_prod {σ : Fin 3 → ℝ} (hσ : ∀ i, 0 < σ i)
    (μ x : EuclideanSpace ℝ (Fin 3)) :
    (1 / ((σ 0 * σ 1 * σ 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
      Real.exp (-∑ i : Fin 3, (x i - μ i) ^ 2 / (2 * (σ i) ^ 2)) =
    ∏ i : Fin 3, ((1 / (σ i * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(x i - μ i) ^ 2 / (2 * (σ i) ^ 2))) := by
  have hsqrt3 : Real.sqrt (2 * Real.pi) ^ 3 = (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul Real.two_pi_pos.le]
    norm_num
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Fin.prod_univ_three]
  have h1 := (hσ 0).ne'; have h2 := (hσ 1).ne'; have h3 := (hσ 2).ne'
  have hp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hpref :
      1 / ((σ 0 * σ 1 * σ 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2)) =
        1 / (σ 0 * Real.sqrt (2 * Real.pi)) * (1 / (σ 1 * Real.sqrt (2 * Real.pi))) *
          (1 / (σ 2 * Real.sqrt (2 * Real.pi))) := by rw [← hsqrt3]; field_simp
  rw [hpref]; congr 2; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integrable_anisotropicGaussian3D {σ : Fin 3 → ℝ} (hσ : ∀ i, 0 < σ i)
    (μ : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / ((σ 0 * σ 1 * σ 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
        Real.exp (-∑ i : Fin 3, (x i - μ i) ^ 2 / (2 * (σ i) ^ 2))) := by
  simp_rw [anisotropicGaussian3D_eq_prod hσ μ]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact Integrable.fintype_prod_dep fun i ↦ integrable_oneDim_gaussian (hσ i) (μ i)

private lemma integral_anisotropicGaussian3D {σ : Fin 3 → ℝ} (hσ : ∀ i, 0 < σ i)
    (μ : EuclideanSpace ℝ (Fin 3)) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
      (1 / ((σ 0 * σ 1 * σ 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
        Real.exp (-∑ i : Fin 3, (x i - μ i) ^ 2 / (2 * (σ i) ^ 2))) = 1 := by
  simp_rw [anisotropicGaussian3D_eq_prod hσ μ]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ y : Fin 3 → ℝ, ∏ i : Fin 3, ((1 / (σ i * Real.sqrt (2 * Real.pi))) *
    Real.exp (-(y i - μ i) ^ 2 / (2 * (σ i) ^ 2)))) = 1
  rw [integral_fintype_prod_volume_eq_prod (f := fun i (t : ℝ) ↦
    (1 / (σ i * Real.sqrt (2 * Real.pi))) * Real.exp (-(t - μ i) ^ 2 / (2 * (σ i) ^ 2)))]
  exact Finset.prod_eq_one fun i _ ↦ integral_oneDim_gaussian (hσ i) (μ i)

private lemma sum_sq_sub_div_eq_norm_sq (σ : ℝ) (v v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, (v i - v₀ i) ^ 2 / (2 * σ ^ 2) = ‖v - v₀‖ ^ 2 / (2 * σ ^ 2) := by
  rw [← Finset.sum_div, EuclideanSpace.norm_sq_eq]
  exact congrArg (· / (2 * σ ^ 2)) (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs])

/-- Integrability of the normalized shifted isotropic 3D Gaussian density on
`EuclideanSpace ℝ (Fin 3)` for standard deviation `0 < σ` and mean `v₀`. -/
theorem integrable_gaussian_euclideanSpace3 {σ : ℝ} (hσ : 0 < σ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (σ ^ 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
        Real.exp (-‖v - v₀‖ ^ 2 / (2 * σ ^ 2))) := by
  refine (integrable_anisotropicGaussian3D (σ := fun _ ↦ σ) (fun _ ↦ hσ) v₀).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [sum_sq_sub_div_eq_norm_sq]; ring_nf

/-- The normalized shifted isotropic 3D Gaussian density on `EuclideanSpace ℝ (Fin 3)` has unit
integral over `ℝ³` for every `0 < σ` and shift `v₀`. -/
theorem integral_gaussian_euclideanSpace3 {σ : ℝ} (hσ : 0 < σ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3),
      (1 / (σ ^ 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
        Real.exp (-‖v - v₀‖ ^ 2 / (2 * σ ^ 2))) = 1 := by
  have heq :
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        (1 / (σ ^ 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2))) * Real.exp (-‖v - v₀‖ ^ 2 / (2 * σ ^ 2))) =
      fun v : EuclideanSpace ℝ (Fin 3) ↦
        (1 / ((σ * σ * σ) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
          Real.exp (-∑ i : Fin 3, (v i - v₀ i) ^ 2 / (2 * σ ^ 2)) := by
    ext v; rw [sum_sq_sub_div_eq_norm_sq]; ring_nf
  rw [heq]; exact integral_anisotropicGaussian3D (σ := fun _ ↦ σ) (fun _ ↦ hσ) v₀

private lemma integral_stdGaussian_euclideanSpace3 :
    (∫ v : EuclideanSpace ℝ (Fin 3),
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2)) = 1 := by
  have hgauss := integral_gaussian_euclideanSpace3 zero_lt_one (0 : EuclideanSpace ℝ (Fin 3))
  refine (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)).trans hgauss
  have hpow : (2 * Real.pi) ^ (-(3 : ℝ) / 2) = ((2 * Real.pi) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg Real.two_pi_pos.le]
  rw [sub_zero, hpow]; ring_nf

private lemma setIntegral_periodicBox_prod (L : ℝ) (g : Fin 3 → ℝ → ℝ) :
    (∫ x in periodicBox L, ∏ i : Fin 3, g i (x i)) = ∏ i : Fin 3, ∫ t in Icc 0 L, g i t := by
  have hind : ∀ y : Fin 3 → ℝ,
      (Icc (0 : Fin 3 → ℝ) (fun _ ↦ L)).indicator (fun z ↦ ∏ i : Fin 3, g i (z i)) y =
        ∏ i : Fin 3, (Icc 0 L).indicator (g i) (y i) := fun y ↦ by
    by_cases hy : ∀ i : Fin 3, y i ∈ Icc 0 L
    · have hy' : y ∈ Icc (0 : Fin 3 → ℝ) (fun _ ↦ L) := by
        simpa [mem_Icc, Pi.le_def, forall_and] using hy
      rw [indicator_of_mem hy']
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hy i) (g i)).symm
    · have hy' : y ∉ Icc (0 : Fin 3 → ℝ) (fun _ ↦ L) := by
        simpa [mem_Icc, Pi.le_def, forall_and] using hy
      rw [indicator_of_notMem hy']; push Not at hy; obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (g i))).symm
  rw [← integral_indicator (measurableSet_periodicBox L),
    ← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ y : Fin 3 → ℝ,
    (periodicBox L).indicator (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∏ i : Fin 3, g i (x i))
      (toLp 2 y)) = _
  have hcomp : ∀ y : Fin 3 → ℝ,
      (periodicBox L).indicator (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∏ i : Fin 3, g i (x i))
        (toLp 2 y) = ∏ i : Fin 3, (Icc 0 L).indicator (g i) (y i) := fun y ↦ by
    rw [← hind y, periodicBox_eq_preimage_ofLp]
    by_cases hy : y ∈ Icc (0 : Fin 3 → ℝ) (fun _ ↦ L)
    · have hy' : toLp 2 y ∈ ofLp ⁻¹' Icc (0 : Fin 3 → ℝ) (fun _ ↦ L) := hy
      rw [indicator_of_mem hy', indicator_of_mem hy]
    · have hy' : toLp 2 y ∉ ofLp ⁻¹' Icc (0 : Fin 3 → ℝ) (fun _ ↦ L) := hy
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  simp_rw [hcomp]
  rw [integral_fintype_prod_volume_eq_prod (f := fun i t ↦ (Icc 0 L).indicator (g i) t)]
  exact Finset.prod_congr rfl fun i _ ↦ integral_indicator measurableSet_Icc

private lemma setIntegral_one_add_cos_period (α : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ t in Icc 0 (2 * Real.pi / w), (1 + α * Real.cos (w * t))) = 2 * Real.pi / w := by
  have hL : 0 ≤ 2 * Real.pi / w := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  have hderiv : ∀ t ∈ uIcc 0 (2 * Real.pi / w),
      HasDerivAt (fun s : ℝ ↦ s + (α / w) * Real.sin (w * s)) (1 + α * Real.cos (w * t)) t := by
    intro t _; have hw' : w ≠ 0 := hw.ne'
    exact ((hasDerivAt_id' t).add
      (((hasDerivAt_id' t).const_mul w).sin.const_mul (α / w))).congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 + α * Real.cos (w * t)) volume
      0 (2 * Real.pi / w) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_div_cancel₀ _ hw.ne',
    Real.sin_two_pi, mul_zero, mul_zero, Real.sin_zero]; ring

/-! #### 3.1. Landau Damping (`parapif.tex`, Section 6.1.1, lines 472–481) -/

/-- Initial 3D-3V electron phase-space distribution for the Landau damping benchmark
(`parapif.tex`, lines 475–476):
`f₀(x, v) = (2π)^(-3/2) exp(-‖v‖² / 2) ∏_{i=0}^2 (1 + α cos(w x_i))`. -/
noncomputable def landauDampingInitDist (α w : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / 2) *
    ∏ i : Fin 3, (1 + α * Real.cos (w * x i))

theorem landauDampingInitDist_def (α w : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    landauDampingInitDist α w x v =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / 2) *
        ∏ i : Fin 3, (1 + α * Real.cos (w * x i)) := by rfl

/-- Strict positivity of the Landau damping initial distribution everywhere on phase space when
`|α| < 1`. -/
theorem landauDampingInitDist_pos {α : ℝ} (hα : |α| < 1) (w : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : 0 < landauDampingInitDist α w x v := by
  rw [landauDampingInitDist_def]
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos Real.two_pi_pos _) (Real.exp_pos _))
    (Finset.prod_pos fun i _ ↦ ?_)
  have hcos : |α * Real.cos (w * x i)| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg α)).trans_lt (by linarith)
  linarith [(abs_lt.mp hcos).1]

/-- Exact electron charge density of the Landau damping initial distribution obtained by
integrating out the 3D Maxwellian velocity factor. -/
theorem electronChargeDensity_landauDampingInitDist (q_e α w : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    electronChargeDensity q_e (landauDampingInitDist α w) x =
      q_e * ∏ i : Fin 3, (1 + α * Real.cos (w * x i)) := by
  rw [electronChargeDensity_def]; simp_rw [landauDampingInitDist_def]
  rw [integral_mul_const, integral_stdGaussian_euclideanSpace3, one_mul]

/-- Total electron charge `Q_e = q_e L³` of the Landau damping initial distribution over
`[0, L]³` with `L = 2π / w` and `0 < w`. -/
theorem totalElectronCharge_landauDampingInitDist (q_e α : ℝ) {w : ℝ} (hw : 0 < w) :
    totalElectronCharge q_e (2 * Real.pi / w) (landauDampingInitDist α w) =
      q_e * (2 * Real.pi / w) ^ 3 := by
  rw [totalElectronCharge_def]; simp_rw [electronChargeDensity_landauDampingInitDist]
  rw [integral_const_mul,
    setIntegral_periodicBox_prod (2 * Real.pi / w) (fun _ t ↦ 1 + α * Real.cos (w * t))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    setIntegral_one_add_cos_period α hw]

/-- At normalized electron charge `q_e = -1`, the Landau damping initial distribution carries
total electron charge `Q_e = -L³ = -(2π / w)³` (`parapif.tex`, line 481). -/
theorem totalElectronCharge_landauDampingInitDist_neg_one (α : ℝ) {w : ℝ} (hw : 0 < w) :
    totalElectronCharge (-1) (2 * Real.pi / w) (landauDampingInitDist α w) =
      -(2 * Real.pi / w) ^ 3 := by
  simpa using totalElectronCharge_landauDampingInitDist (-1) α hw

/-! #### 3.2. Two-Stream Instability (`parapif.tex`, Section 6.1.2, lines 483–491) -/

/-- Initial 3D-3V electron phase-space distribution for the two-stream instability benchmark
(`parapif.tex`, line 487): a bimodal counter-streaming velocity Gaussian modulated along `x 2`. -/
noncomputable def twoStreamInitDist (σ α w : ℝ) (v_b1 v_b2 x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (σ ^ 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
    ((1 / 2 : ℝ) * Real.exp (-‖v - v_b1‖ ^ 2 / (2 * σ ^ 2)) +
      (1 / 2 : ℝ) * Real.exp (-‖v - v_b2‖ ^ 2 / (2 * σ ^ 2))) *
    (1 + α * Real.cos (w * x 2))

theorem twoStreamInitDist_def (σ α w : ℝ) (v_b1 v_b2 x v : EuclideanSpace ℝ (Fin 3)) :
    twoStreamInitDist σ α w v_b1 v_b2 x v =
      (1 / (σ ^ 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
        ((1 / 2 : ℝ) * Real.exp (-‖v - v_b1‖ ^ 2 / (2 * σ ^ 2)) +
          (1 / 2 : ℝ) * Real.exp (-‖v - v_b2‖ ^ 2 / (2 * σ ^ 2))) *
        (1 + α * Real.cos (w * x 2)) := by rfl

/-- Pointwise nonnegativity of the two-stream instability initial distribution for `0 < σ` and
`|α| ≤ 1`. -/
theorem twoStreamInitDist_nonneg {σ α : ℝ} (hσ : 0 < σ) (hα : |α| ≤ 1) (w : ℝ)
    (v_b1 v_b2 x v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ twoStreamInitDist σ α w v_b1 v_b2 x v := by
  rw [twoStreamInitDist_def]
  have hcos : |α * Real.cos (w * x 2)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg α)).trans (by linarith)
  have hmod : 0 ≤ 1 + α * Real.cos (w * x 2) := by linarith [(abs_le.mp hcos).1]
  have hpref : 0 ≤ 1 / (σ ^ 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2)) := by
    have : 0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
    positivity
  exact mul_nonneg (mul_nonneg hpref (by positivity)) hmod

/-- Exact electron charge density of the two-stream instability initial distribution for `0 < σ`. -/
theorem electronChargeDensity_twoStreamInitDist (q_e : ℝ) {σ : ℝ} (hσ : 0 < σ) (α w : ℝ)
    (v_b1 v_b2 x : EuclideanSpace ℝ (Fin 3)) :
    electronChargeDensity q_e (twoStreamInitDist σ α w v_b1 v_b2) x =
      q_e * (1 + α * Real.cos (w * x 2)) := by
  rw [electronChargeDensity_def]; simp_rw [twoStreamInitDist_def]; rw [integral_mul_const]
  set c := 1 / (σ ^ 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2))
  have hsplit :
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        c * ((1 / 2 : ℝ) * Real.exp (-‖v - v_b1‖ ^ 2 / (2 * σ ^ 2)) +
          (1 / 2 : ℝ) * Real.exp (-‖v - v_b2‖ ^ 2 / (2 * σ ^ 2)))) =
      fun v : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * (c * Real.exp (-‖v - v_b1‖ ^ 2 / (2 * σ ^ 2))) +
          (1 / 2 : ℝ) * (c * Real.exp (-‖v - v_b2‖ ^ 2 / (2 * σ ^ 2))) := by ext v; ring
  rw [hsplit,
    integral_add ((integrable_gaussian_euclideanSpace3 hσ v_b1).const_mul _)
      ((integrable_gaussian_euclideanSpace3 hσ v_b2).const_mul _),
    integral_const_mul (1 / 2 : ℝ) _, integral_const_mul (1 / 2 : ℝ) _,
    integral_gaussian_euclideanSpace3 hσ v_b1, integral_gaussian_euclideanSpace3 hσ v_b2]; ring

/-- At normalized electron charge `q_e = -1`, the two-stream instability initial distribution has
total electron charge `Q_e = -(2π / w)³` on `[0, 2π / w]³` (`parapif.tex`, lines 490–491). -/
theorem totalElectronCharge_twoStreamInitDist {σ : ℝ} (hσ : 0 < σ) (α : ℝ) {w : ℝ} (hw : 0 < w)
    (v_b1 v_b2 : EuclideanSpace ℝ (Fin 3)) :
    totalElectronCharge (-1) (2 * Real.pi / w) (twoStreamInitDist σ α w v_b1 v_b2) =
      -(2 * Real.pi / w) ^ 3 := by
  set L := 2 * Real.pi / w
  have hL : 0 ≤ L := by positivity
  rw [totalElectronCharge_def]
  simp_rw [electronChargeDensity_twoStreamInitDist (-1) hσ α w v_b1 v_b2]; rw [integral_const_mul]
  let g : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1, fun t ↦ 1 + α * Real.cos (w * t)]
  have hprod : ∀ x : EuclideanSpace ℝ (Fin 3),
      1 + α * Real.cos (w * x 2) = ∏ i : Fin 3, g i (x i) := fun x ↦ by
    simp [g, Fin.prod_univ_three]
  simp_rw [hprod]; rw [setIntegral_periodicBox_prod L g, Fin.prod_univ_three]
  have h1 : (∫ _ : ℝ in Icc 0 L, (1 : ℝ)) = L := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hL]
  have hg0 : g 0 = fun _ ↦ 1 := rfl
  have hg1 : g 1 = fun _ ↦ 1 := rfl
  have hg2 : g 2 = fun t ↦ 1 + α * Real.cos (w * t) := rfl
  rw [hg0, hg1, hg2, h1, setIntegral_one_add_cos_period α hw]; ring

/-! #### 3.3. Penning Trap (`parapif.tex`, Sections 6.1.3 and 6.2.3, lines 493–505, 595–600) -/

/-- Electrostatic quadrupole potential of the Penning trap:
`Φ_ext(x) = (15 / (2 L)) ((x_0 - L / 2)² + (x_1 - L / 2)²) - (15 / L) (x_2 - L / 2)²`. -/
noncomputable def penningPotential (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (15 / (2 * L)) * ((x 0 - L / 2) ^ 2 + (x 1 - L / 2) ^ 2) - (15 / L) * (x 2 - L / 2) ^ 2

theorem penningPotential_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    penningPotential L x =
      (15 / (2 * L)) * ((x 0 - L / 2) ^ 2 + (x 1 - L / 2) ^ 2) -
        (15 / L) * (x 2 - L / 2) ^ 2 := by rfl

/-- Quadrupole external electric field of the Penning trap (`parapif.tex`):
`E_ext(x) = (-(15 / L)(x_0 - L / 2), -(15 / L)(x_1 - L / 2), (30 / L)(x_2 - L / 2))`. -/
noncomputable def penningExtEField (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  euclid3Vec (-(15 / L) * (x 0 - L / 2)) (-(15 / L) * (x 1 - L / 2)) ((30 / L) * (x 2 - L / 2))

theorem penningExtEField_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    penningExtEField L x = euclid3Vec (-(15 / L) * (x 0 - L / 2)) (-(15 / L) * (x 1 - L / 2))
      ((30 / L) * (x 2 - L / 2)) := by rfl

@[simp, grind =] theorem penningExtEField_apply_zero (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    penningExtEField L x 0 = -(15 / L) * (x 0 - L / 2) := by rfl
@[simp, grind =] theorem penningExtEField_apply_one (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    penningExtEField L x 1 = -(15 / L) * (x 1 - L / 2) := by rfl
@[simp, grind =] theorem penningExtEField_apply_two (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    penningExtEField L x 2 = (30 / L) * (x 2 - L / 2) := by rfl

/-- Uniform axial external magnetic field `B_ext = (0, 0, 5)` of the Penning trap benchmark
(`parapif.tex`, line 494). -/
noncomputable def penningExtBField : EuclideanSpace ℝ (Fin 3) := euclid3Vec 0 0 5

theorem penningExtBField_def : penningExtBField = euclid3Vec 0 0 5 := by rfl
@[simp, grind =] theorem penningExtBField_apply_zero : penningExtBField 0 = 0 := by rfl
@[simp, grind =] theorem penningExtBField_apply_one : penningExtBField 1 = 0 := by rfl
@[simp, grind =] theorem penningExtBField_apply_two : penningExtBField 2 = 5 := by rfl

/-- Euclidean norm `‖B_ext‖ = 5` of the Penning trap external magnetic field. -/
theorem norm_penningExtBField : ‖penningExtBField‖ = 5 := by
  have hsq : ‖penningExtBField‖ ^ 2 = 5 ^ 2 := by
    rw [penningExtBField_def, norm_sq_euclid3Vec]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Initial 3D-3V electron phase-space distribution for the Penning trap benchmark
(`parapif.tex`, lines 499–504): an anisotropic Gaussian with spatial mean `(L / 2, L / 2, L / 2)`,
spatial standard deviations `(2, 1, 3)`, velocity mean `0`, velocity standard deviation `1`, and
total phase-space mass `Q_abs`. -/
noncomputable def penningInitDist (Q_abs L : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Q_abs *
    ((1 / ((2 * 1 * 3) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
      Real.exp (-((x 0 - L / 2) ^ 2 / (2 * 2 ^ 2) +
        (x 1 - L / 2) ^ 2 / (2 * 1 ^ 2) + (x 2 - L / 2) ^ 2 / (2 * 3 ^ 2)))) *
    (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / 2))

theorem penningInitDist_def (Q_abs L : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    penningInitDist Q_abs L x v =
      Q_abs *
        ((1 / ((2 * 1 * 3) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
          Real.exp (-((x 0 - L / 2) ^ 2 / (2 * 2 ^ 2) +
            (x 1 - L / 2) ^ 2 / (2 * 1 ^ 2) + (x 2 - L / 2) ^ 2 / (2 * 3 ^ 2)))) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / 2)) := by rfl

/-- Integrating `penningInitDist Q_abs L` over velocity and configuration spaces recovers the
prescribed total phase-space mass `Q_abs`. -/
theorem integral_penningInitDist (Q_abs L : ℝ) :
    (∫ x, ∫ v, penningInitDist Q_abs L x v) = Q_abs := by
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∫ v, penningInitDist Q_abs L x v) =
        Q_abs * ((1 / ((2 * 1 * 3) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
          Real.exp (-((x 0 - L / 2) ^ 2 / (2 * 2 ^ 2) +
            (x 1 - L / 2) ^ 2 / (2 * 1 ^ 2) + (x 2 - L / 2) ^ 2 / (2 * 3 ^ 2)))) := fun x ↦ by
    simp_rw [penningInitDist_def]
    rw [integral_const_mul, integral_stdGaussian_euclideanSpace3]; ring
  simp_rw [hinner]; rw [integral_const_mul]
  let σ : Fin 3 → ℝ := ![2, 1, 3]
  have hσ : ∀ i : Fin 3, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  let μ : EuclideanSpace ℝ (Fin 3) := euclid3Vec (L / 2) (L / 2) (L / 2)
  have hx_eq :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 / ((2 * 1 * 3) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
          Real.exp (-((x 0 - L / 2) ^ 2 / (2 * 2 ^ 2) +
            (x 1 - L / 2) ^ 2 / (2 * 1 ^ 2) + (x 2 - L / 2) ^ 2 / (2 * 3 ^ 2)))) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 / ((σ 0 * σ 1 * σ 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2))) *
          Real.exp (-∑ i : Fin 3, (x i - μ i) ^ 2 / (2 * (σ i) ^ 2)) := by
    ext x; simp [σ, μ, Fin.sum_univ_three, add_assoc]
  rw [hx_eq, integral_anisotropicGaussian3D hσ μ, mul_one]

/-- Smoothness (`C^∞`) of the Penning trap quadrupole electric field `penningExtEField L`. -/
theorem contDiff_penningExtEField (L : ℝ) : ContDiff ℝ ⊤ (penningExtEField L) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    fun i ↦ by simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_euclid3Vec_comp (contDiff_const.mul ((hc 0).sub contDiff_const))
    (contDiff_const.mul ((hc 1).sub contDiff_const))
    (contDiff_const.mul ((hc 2).sub contDiff_const))

/-- Sharp global `(30 / L)`-Lipschitz bound for `penningExtEField L` when `0 < L`. -/
theorem norm_penningExtEField_sub_le {L : ℝ} (hL : 0 < L) (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖penningExtEField L x - penningExtEField L y‖ ≤ (30 / L) * ‖x - y‖ := by
  have hsub : penningExtEField L x - penningExtEField L y =
      euclid3Vec (-(15 / L) * (x 0 - y 0)) (-(15 / L) * (x 1 - y 1)) ((30 / L) * (x 2 - y 2)) := by
    ext i; fin_cases i <;> simp <;> ring
  have h15_le : (15 / L) ^ 2 ≤ (30 / L) ^ 2 := by
    have hpos : 0 ≤ 15 / L := by positivity
    have hle : 15 / L ≤ 30 / L := div_le_div_of_nonneg_right (by norm_num) hL.le
    nlinarith
  have hsq : ‖penningExtEField L x - penningExtEField L y‖ ^ 2 ≤ ((30 / L) * ‖x - y‖) ^ 2 := by
    simp_rw [hsub, norm_sq_euclid3Vec, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, neg_sq]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private noncomputable def penningLinearPart (L : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      (![-(15 / L), -(15 / L), 30 / L] i) • EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma hasFDerivAt_penningExtEField (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (penningExtEField L) (penningLinearPart L) x := by
  have heq : penningExtEField L = fun y ↦ penningLinearPart L y -
      penningLinearPart L (euclid3Vec (L / 2) (L / 2) (L / 2)) := by
    ext y i; fin_cases i <;> simp [penningLinearPart, EuclideanSpace.equiv] <;> ring
  rw [heq]; exact (penningLinearPart L).hasFDerivAt.sub_const _

/-- Affine-linearity of `penningExtEField L`: its Fréchet derivative is constant across `ℝ³`. -/
theorem fderiv_penningExtEField_eq (L : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (penningExtEField L) x = fderiv ℝ (penningExtEField L) y := by
  rw [(hasFDerivAt_penningExtEField L x).fderiv, (hasFDerivAt_penningExtEField L y).fderiv]

/-- Vanishing difference of the Fréchet derivatives of `penningExtEField L` at any two points,
reflecting exact affine-linearity of the quadrupole field. -/
theorem fderiv_penningExtEField_sub_eq_zero (L : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (penningExtEField L) x - fderiv ℝ (penningExtEField L) y = 0 := by
  rw [fderiv_penningExtEField_eq L x y, sub_self]

/-- Negative-gradient relation `DΦ_ext(x)[h] = -⟪E_ext(x), h⟫` between `penningPotential L` and
`penningExtEField L` for `L ≠ 0`. -/
theorem fderiv_penningPotential_apply {L : ℝ} (hL : L ≠ 0) (x h : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (penningPotential L) x h = -⟪penningExtEField L x, h⟫_ℝ := by
  let d : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦
    (x i - L / 2) • EuclideanSpace.proj (𝕜 := ℝ) i + (x i - L / 2) • EuclideanSpace.proj (𝕜 := ℝ) i
  have hsq : ∀ i : Fin 3,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y i - L / 2) ^ 2) (d i) x := fun i ↦ by
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i - L / 2)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).sub_const (L / 2)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y i - L / 2) ^ 2) =
        fun y ↦ (y i - L / 2) * (y i - L / 2) := by ext y; ring
    rw [hfun]
    exact hd.fun_mul hd
  have hpot : HasFDerivAt (penningPotential L)
      ((15 / (2 * L)) • (d 0 + d 1) - (15 / L) • d 2) x :=
    (((hsq 0).add (hsq 1)).const_mul (15 / (2 * L))).sub ((hsq 2).const_mul (15 / L))
  rw [hpot.fderiv, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [d, sub_apply, smul_apply, add_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    Fin.isValue, RCLike.inner_apply, conj_trivial, penningExtEField_apply_zero,
    penningExtEField_apply_one, penningExtEField_apply_two]
  apply mul_left_cancel₀ hL
  have h2L : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hL
  field_simp; ring

/-- Exact divergence-freeness `∇ · E_ext = 0` of the Penning trap quadrupole electric field in
vacuum (`-(15 / L) - (15 / L) + (30 / L) = 0`) for `L ≠ 0`. -/
theorem sum_fderiv_penningExtEField_eq_zero {L : ℝ} (hL : L ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3,
      fderiv ℝ (fun y ↦ penningExtEField L y i) x (EuclideanSpace.single i 1)) = 0 := by
  let c : Fin 3 → ℝ := ![-(15 / L), -(15 / L), 30 / L]
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ penningExtEField L y i)
      (c i • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ penningExtEField L y i) =
        fun y ↦ c i * (y i - L / 2) := by ext y; fin_cases i <;> rfl
    rw [heq]; exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).sub_const (L / 2)).const_mul _
  simp_rw [fun i ↦ (hcoord i).fderiv]; rw [Fin.sum_univ_three]
  have hc0 : c 0 = -(15 / L) := rfl
  have hc1 : c 1 = -(15 / L) := rfl
  have hc2 : c 2 = 30 / L := rfl
  simp only [Fin.isValue, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one]
  change c 0 + c 1 + c 2 = 0; rw [hc0, hc1, hc2]
  apply mul_left_cancel₀ hL
  rw [mul_zero, mul_add, mul_add, mul_neg, mul_div_cancel₀ _ hL, mul_div_cancel₀ _ hL]; norm_num

/-! #### 3.4. Characteristic Penning Trap Frequencies (`parapif.tex`, Section 6.2.3) -/

/-- Unperturbed cyclotron frequency `ω_c = |B₀|` in normalized units (`|q_e / m_e| = 1`). -/
noncomputable def penningCyclotronFreq (B₀ : ℝ) : ℝ := |B₀|

theorem penningCyclotronFreq_def (B₀ : ℝ) : penningCyclotronFreq B₀ = |B₀| := by rfl

/-- Axial oscillation frequency `ω_z = √(30 / L)` of the Penning trap quadrupole potential in
normalized units (`|q_e / m_e| = 1`). -/
noncomputable def penningAxialFreq (L : ℝ) : ℝ := Real.sqrt (30 / L)

theorem penningAxialFreq_def (L : ℝ) : penningAxialFreq L = Real.sqrt (30 / L) := by rfl

/-- Fast modified cyclotron frequency `ω_+ = (ω_c + √(ω_c² - 2 ω_z²)) / 2` of the Penning trap
(`parapif.tex`, line 597). -/
noncomputable def penningModifiedCyclotronFreq (B₀ L : ℝ) : ℝ :=
  (penningCyclotronFreq B₀ +
    Real.sqrt (penningCyclotronFreq B₀ ^ 2 - 2 * penningAxialFreq L ^ 2)) / 2

theorem penningModifiedCyclotronFreq_def (B₀ L : ℝ) :
    penningModifiedCyclotronFreq B₀ L =
      (penningCyclotronFreq B₀ +
        Real.sqrt (penningCyclotronFreq B₀ ^ 2 - 2 * penningAxialFreq L ^ 2)) / 2 := by rfl

/-- Slow magnetron drift frequency `ω_- = (ω_c - √(ω_c² - 2 ω_z²)) / 2` of the Penning trap
(`parapif.tex`, line 597). -/
noncomputable def penningMagnetronFreq (B₀ L : ℝ) : ℝ :=
  (penningCyclotronFreq B₀ -
    Real.sqrt (penningCyclotronFreq B₀ ^ 2 - 2 * penningAxialFreq L ^ 2)) / 2

theorem penningMagnetronFreq_def (B₀ L : ℝ) :
    penningMagnetronFreq B₀ L =
      (penningCyclotronFreq B₀ -
        Real.sqrt (penningCyclotronFreq B₀ ^ 2 - 2 * penningAxialFreq L ^ 2)) / 2 := by rfl

/-- Exact sum relation `ω_+ + ω_- = ω_c` for the Penning trap radial eigenfrequencies. -/
theorem penningModifiedCyclotronFreq_add_penningMagnetronFreq (B₀ L : ℝ) :
    penningModifiedCyclotronFreq B₀ L + penningMagnetronFreq B₀ L =
      penningCyclotronFreq B₀ := by
  rw [penningModifiedCyclotronFreq_def, penningMagnetronFreq_def]; ring

/-- Exact product relation `ω_+ * ω_- = ω_z² / 2` under the radial confinement condition
`2 ω_z² ≤ ω_c²`. -/
theorem penningModifiedCyclotronFreq_mul_penningMagnetronFreq {B₀ L : ℝ}
    (hstab : 2 * penningAxialFreq L ^ 2 ≤ penningCyclotronFreq B₀ ^ 2) :
    penningModifiedCyclotronFreq B₀ L * penningMagnetronFreq B₀ L =
      penningAxialFreq L ^ 2 / 2 := by
  rw [penningModifiedCyclotronFreq_def, penningMagnetronFreq_def]
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hstab)
  nlinarith

/-- Explicit rational evaluation `ω_+ * ω_- = 15 / L` for `0 < L` and `60 / L ≤ B₀²`. -/
theorem penningModifiedCyclotronFreq_mul_penningMagnetronFreq_eq_div {B₀ L : ℝ}
    (hL : 0 < L) (hstab : 60 / L ≤ B₀ ^ 2) :
    penningModifiedCyclotronFreq B₀ L * penningMagnetronFreq B₀ L = 15 / L := by
  have hax : penningAxialFreq L ^ 2 = 30 / L := Real.sq_sqrt (div_pos (by norm_num) hL).le
  have hstab' : 2 * penningAxialFreq L ^ 2 ≤ penningCyclotronFreq B₀ ^ 2 := by
    rw [hax, penningCyclotronFreq_def, sq_abs]
    have h60 : 2 * (30 / L) = 60 / L := by ring
    linarith
  rw [penningModifiedCyclotronFreq_mul_penningMagnetronFreq hstab', hax]; ring

/-- Tight rational enclosures for the three Penning trap frequencies at the paper's benchmark
parameters `B₀ = 5, L = 25` (`ω_- ∈ (0.12, 0.125)`, `ω_z ∈ (1.095, 1.1)`,
`ω_+ ∈ (4.875, 4.88)`, corresponding to the rounded values `0.125`, `1.1`, `4.875` in
`parapif.tex`, line 597). -/
theorem penning_freq_enclosures :
    (3 / 25 : ℝ) < penningMagnetronFreq 5 25 ∧ penningMagnetronFreq 5 25 < 1 / 8 ∧
      (219 / 200 : ℝ) < penningAxialFreq 25 ∧ penningAxialFreq 25 < 11 / 10 ∧
      (39 / 8 : ℝ) < penningModifiedCyclotronFreq 5 25 ∧
      penningModifiedCyclotronFreq 5 25 < 122 / 25 := by
  have hax_sq : penningAxialFreq 25 ^ 2 = 6 / 5 := by
    rw [penningAxialFreq_def, Real.sq_sqrt (by norm_num)]; norm_num
  have hcyc : penningCyclotronFreq 5 = 5 := by rw [penningCyclotronFreq_def]; norm_num
  have hdisc_eq : penningCyclotronFreq 5 ^ 2 - 2 * penningAxialFreq 25 ^ 2 = 113 / 5 := by
    rw [hcyc, hax_sq]; norm_num
  have hdisc_lo : (19 / 4 : ℝ) < Real.sqrt (113 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdisc_hi : Real.sqrt (113 / 5) < 119 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hax_lo : (219 / 200 : ℝ) < penningAxialFreq 25 := by
    rw [penningAxialFreq_def, Real.lt_sqrt (by norm_num)]; norm_num
  have hax_hi : penningAxialFreq 25 < 11 / 10 := by
    rw [penningAxialFreq_def, Real.sqrt_lt' (by norm_num)]; norm_num
  rw [penningMagnetronFreq_def, penningModifiedCyclotronFreq_def, hdisc_eq, hcyc]
  exact ⟨by linarith, by linarith, hax_lo, hax_hi, by linarith, by linarith⟩

/-- Strict three-timescale separation `0 < ω_- < ω_z < ω_+` at the Penning trap benchmark
parameters `B₀ = 5, L = 25` (`parapif.tex`, line 597). -/
theorem penning_freq_scale_separation :
    0 < penningMagnetronFreq 5 25 ∧ penningMagnetronFreq 5 25 < penningAxialFreq 25 ∧
      penningAxialFreq 25 < penningModifiedCyclotronFreq 5 25 := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := penning_freq_enclosures
  exact ⟨by linarith, by linarith, by linarith⟩

end VlasovPoisson

end Papers.arxiv_2407_00485

end
