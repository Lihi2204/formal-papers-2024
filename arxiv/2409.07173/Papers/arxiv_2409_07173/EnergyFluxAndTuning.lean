module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. G. Edge, E. Paul, K. H. Madine, D. J.
   Colquitt, T. A. Starkey, G. J. Chaplain, "Discrete Euler-Bernoulli Beam Lattices with Beyond
   Nearest Connections", arXiv:2409.07173 (v1), https://arxiv.org/abs/2409.07173. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2409_07173.BandGapAndGreen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalised Energy Flux and Algebraic Tuning of Zero Group Velocity Modes

This module formalizes the normalised energy flux `E_Flux` across a unit cell decomposed into
translational and rotational power channels, proves the exact identity relating `E_Flux` to the
group velocity `dω/dk` along any dispersion branch (implying vanishing energy transfer at every
zero group velocity mode), and formalizes the algebraic ZGV tuning polynomial equation for the
rotational inertia `μ`.

## Main declarations

- `Papers.«arxiv-2409.07173».fluxMatrix`: reciprocal-space energy-flux matrix
  `∑_{p ∈ P} p (B_p⁺ e^{i k p} - A_p⁺)`.
- `Papers.«arxiv-2409.07173».energyFluxChannel`, `Papers.«arxiv-2409.07173».energyFlux`:
  translational (`j = 0`) and rotational (`j = 1`) power channels and total normalised energy
  flux `Re[(i ω U)† (∑_{p ∈ P} p (B_p⁺ e^{i k p} - A_p⁺)) U]`.
- `Papers.«arxiv-2409.07173».energyFlux_eq_omega_sq_mul_groupVelocity`: exact identity
  `E_Flux(P, ω(k), k, U(k)) = ω(k)² (dω/dk)(k) (|U₀(k)|² + μ |U₁(k)|²)` along any
  differentiable eigenbranch `G(P, μ, ω(k), k) U(k) = 0`.
- `Papers.«arxiv-2409.07173».energyFlux_eq_zero_of_zgv`: vanishing of total normalised energy
  flux at every ZGV mode (`dω/dk = 0`).
- `Papers.«arxiv-2409.07173».zgvTuningPoly_eq_mu_mul_reduced`: algebraic factorization of the
  squared ZGV tuning equation (Eq. 19) into the nonphysical `μ = 0` root and a quadratic
  polynomial in `μ`, together with the existence of a physical root `μ* ∈ (0.34, 0.35)` for
  `P = {1, 3}`, `k = 0.75 π`.

## Source correspondence

- `ArXiv.tex` (`arXiv:2409.07173v1`), Section III
  (`\label{Sec: Results}`, Eq. (18), `\label{eq:flux}`) and Subsection III.A
  (`\label{Sec: Tuning ZGV}`, Eq. (19), `\label{Eq: Tuned Vg=0 Eq}`).
-/

public section

namespace Papers.arxiv_2409_07173

open Complex Matrix

/-- Reciprocal-space energy-flux matrix `∑_{p ∈ P} p (B_p⁺ e^{i k p} - A_p⁺)`. -/
noncomputable def fluxMatrix (P : Finset ℕ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ p ∈ P, (p : ℂ) •
    (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBPlus p - stiffnessAPlus p)

theorem fluxMatrix_def (P : Finset ℕ) (k : ℝ) :
    fluxMatrix P k =
      ∑ p ∈ P, (p : ℂ) •
        (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBPlus p - stiffnessAPlus p) := by
  rw [fluxMatrix]

/-- Individual degree-of-freedom power channel (`j = 0` translational, `j = 1` rotational) in the
dot product `(i ω U)† · (fluxMatrix P k *ᵥ U)`. -/
noncomputable def energyFluxChannel (P : Finset ℕ) (ω k : ℝ) (U : Fin 2 → ℂ) (j : Fin 2) : ℝ :=
  (star (Complex.I * (ω : ℂ) * U j) * (fluxMatrix P k *ᵥ U) j).re

theorem energyFluxChannel_def (P : Finset ℕ) (ω k : ℝ) (U : Fin 2 → ℂ) (j : Fin 2) :
    energyFluxChannel P ω k U j =
      (star (Complex.I * (ω : ℂ) * U j) * (fluxMatrix P k *ᵥ U) j).re := by
  rw [energyFluxChannel]

/-- Total normalised energy flux
`E_Flux = Re[(i ω U)† · (∑_{p ∈ P} p (B_p⁺ e^{i k p} - A_p⁺)) U]` (Eq. 18). -/
noncomputable def energyFlux (P : Finset ℕ) (ω k : ℝ) (U : Fin 2 → ℂ) : ℝ :=
  energyFluxChannel P ω k U 0 + energyFluxChannel P ω k U 1

theorem energyFlux_def (P : Finset ℕ) (ω k : ℝ) (U : Fin 2 → ℂ) :
    energyFlux P ω k U = energyFluxChannel P ω k U 0 + energyFluxChannel P ω k U 1 := by
  rw [energyFlux]

/-- Wavenumber derivative matrix `∂G/∂k = ∑_{p ∈ P} i p (B_p⁺ e^{i k p} - B_p⁻ e^{-i k p})`. -/
noncomputable def dynamicMatrixDerivK (P : Finset ℕ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ p ∈ P, (Complex.I * (p : ℂ)) •
    (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBPlus p -
      Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBMinus p)

theorem dynamicMatrixDerivK_def (P : Finset ℕ) (k : ℝ) :
    dynamicMatrixDerivK P k =
      ∑ p ∈ P, (Complex.I * (p : ℂ)) •
        (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBPlus p -
          Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBMinus p) := by
  rw [dynamicMatrixDerivK]

private lemma star_quadForm_stiffnessAPlus (p : ℕ) (U : Fin 2 → ℂ) :
    star (∑ i : Fin 2, ∑ j : Fin 2, star (U i) * stiffnessAPlus p i j * U j) =
      ∑ i : Fin 2, ∑ j : Fin 2, star (U i) * stiffnessAPlus p i j * U j := by
  have hH : ∀ i j : Fin 2, star (stiffnessAPlus p i j) = stiffnessAPlus p j i := by
    intro i j
    have h := congr_fun (congr_fun (stiffnessAPlus_conjTranspose p) j) i
    simpa [Matrix.conjTranspose_apply] using h
  simp only [Fin.sum_univ_two, star_add, star_mul, star_star, hH]
  ring

private lemma star_quadForm_stiffnessBPlus (p : ℕ) (k : ℝ) (U : Fin 2 → ℂ) :
    star (∑ i : Fin 2, ∑ j : Fin 2,
      star (U i) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p i j) * U j) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        star (U i) *
          (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBMinus p i j) * U j := by
  have hH : ∀ i j : Fin 2, star (stiffnessBPlus p i j) = stiffnessBMinus p j i := by
    intro i j
    have h := congr_fun (congr_fun (stiffnessBPlus_conjTranspose_eq_stiffnessBMinus p) j) i
    simpa [Matrix.conjTranspose_apply] using h
  have hexp : star (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ))) =
      Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_comm]
  simp only [Fin.sum_univ_two, star_add, star_mul, star_star, hH, hexp]
  ring

private lemma re_neg_I_mul_omega_mul_eq (ω : ℝ) (z : ℂ) :
    (-(Complex.I * (ω : ℂ)) * z).re = -(ω / 2) * (Complex.I * (z - star z)).re := by
  have h1 : (-(Complex.I * (ω : ℂ)) * z).re = ω * z.im := by
    simp [mul_assoc]
  have h2 : (Complex.I * (z - star z)).re = -2 * z.im := by
    simp [sub_eq_add_neg]
    ring
  rw [h1, h2]
  ring

/-- Exact relation between the normalised energy flux `E_Flux` and the quadratic form of the
wavenumber derivative `∂G/∂k`: `E_Flux(P, ω, k, U) = -(ω / 2) Re(U† (∂G/∂k) U)`. -/
theorem energyFlux_eq_neg_half_omega_quadForm (P : Finset ℕ) (ω k : ℝ) (U : Fin 2 → ℂ) :
    energyFlux P ω k U =
      -(ω / 2) *
        (∑ i : Fin 2, ∑ j : Fin 2, star (U i) * dynamicMatrixDerivK P k i j * U j).re := by
  have hsum :
      (∑ i : Fin 2, (fluxMatrix P k *ᵥ U) i * star (U i)) =
        ∑ p ∈ P, (p : ℂ) *
          ((∑ i : Fin 2, ∑ j : Fin 2,
              star (U i) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p i j) *
                U j) -
            (∑ i : Fin 2, ∑ j : Fin 2, star (U i) * stiffnessAPlus p i j * U j)) := by
    rw [fluxMatrix_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Finset.sum_mul, mul_add, add_mul,
      mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc : ∀ (f g : ℕ → ℂ), (∀ p ∈ P, f p = g p) → ∑ p ∈ P, f p = ∑ p ∈ P, g p :=
      fun _ _ h ↦ Finset.sum_congr rfl h
    rw [hc _ _ fun p _ ↦ (by ring : (p : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 0 0) * U 0 * star (U 0) =
        (p : ℂ) * (star (U 0) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 0 0) * U 0)),
      hc _ _ fun p _ ↦ (by ring : (p : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 0 1) * U 1 * star (U 0) =
        (p : ℂ) * (star (U 0) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 0 1) * U 1)),
      hc _ _ fun p _ ↦ (by ring : (p : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 1 0) * U 0 * star (U 1) =
        (p : ℂ) * (star (U 1) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 1 0) * U 0)),
      hc _ _ fun p _ ↦ (by ring : (p : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 1 1) * U 1 * star (U 1) =
        (p : ℂ) * (star (U 1) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 1 1) * U 1)),
      hc _ _ fun p _ ↦ (by ring : (p : ℂ) * stiffnessAPlus p 0 0 * U 0 * star (U 0) =
        (p : ℂ) * (star (U 0) * stiffnessAPlus p 0 0 * U 0)),
      hc _ _ fun p _ ↦ (by ring : (p : ℂ) * stiffnessAPlus p 0 1 * U 1 * star (U 0) =
        (p : ℂ) * (star (U 0) * stiffnessAPlus p 0 1 * U 1)),
      hc _ _ fun p _ ↦ (by ring : (p : ℂ) * stiffnessAPlus p 1 0 * U 0 * star (U 1) =
        (p : ℂ) * (star (U 1) * stiffnessAPlus p 1 0 * U 0)),
      hc _ _ fun p _ ↦ (by ring : (p : ℂ) * stiffnessAPlus p 1 1 * U 1 * star (U 1) =
        (p : ℂ) * (star (U 1) * stiffnessAPlus p 1 1 * U 1))]
  have hflux :
      energyFlux P ω k U =
        (-(Complex.I * (ω : ℂ)) *
          ∑ i : Fin 2, (fluxMatrix P k *ᵥ U) i * star (U i)).re := by
    rw [energyFlux_def, energyFluxChannel_def, energyFluxChannel_def, Fin.sum_univ_two,
      mul_add, Complex.add_re]
    congr 1 <;>
      · simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        congr 1
        ring
  rw [hflux, hsum, Finset.mul_sum, Complex.re_sum]
  have hderiv :
      (∑ i : Fin 2, ∑ j : Fin 2, star (U i) * dynamicMatrixDerivK P k i j * U j) =
        ∑ p ∈ P, (p : ℂ) *
          (Complex.I *
            ((∑ i : Fin 2, ∑ j : Fin 2,
                star (U i) *
                  (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p i j) * U j) -
              star (∑ i : Fin 2, ∑ j : Fin 2,
                star (U i) *
                  (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p i j) *
                    U j))) := by
    have hstarB : ∀ p ∈ P,
        star (∑ i : Fin 2, ∑ j : Fin 2,
          star (U i) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p i j) * U j) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          star (U i) *
            (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBMinus p i j) * U j :=
      fun p _ ↦ star_quadForm_stiffnessBPlus p k U
    rw [dynamicMatrixDerivK_def]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Fin.sum_univ_two] at hstarB ⊢
    have hstarB_sum :
        (∑ x ∈ P, (x : ℂ) * (Complex.I *
          star (star (U 0) * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBPlus x 0 0) * U 0 +
            star (U 0) * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBPlus x 0 1) * U 1 +
            (star (U 1) * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBPlus x 1 0) * U 0 +
            star (U 1) * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBPlus x 1 1) * U 1)))) =
        ∑ x ∈ P, (x : ℂ) * (Complex.I *
          (star (U 0) * (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBMinus x 0 0) * U 0 +
            star (U 0) * (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBMinus x 0 1) * U 1 +
            (star (U 1) * (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBMinus x 1 0) * U 0 +
            star (U 1) * (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
              stiffnessBMinus x 1 1) * U 1))) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hstarB p hp]
    simp only [mul_sub, sub_mul, mul_add, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] at hstarB_sum ⊢
    rw [hstarB_sum]
    have hc : ∀ (f g : ℕ → ℂ), (∀ p ∈ P, f p = g p) → ∑ p ∈ P, f p = ∑ p ∈ P, g p :=
      fun _ _ h ↦ Finset.sum_congr rfl h
    rw [hc _ _ fun p _ ↦ (by ring : star (U 0) * (Complex.I * (p : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p 0 0)) * U 0 =
        (p : ℂ) * (Complex.I * (star (U 0) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 0 0) * U 0))),
      hc _ _ fun p _ ↦ (by ring : star (U 0) * (Complex.I * (p : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p 0 1)) * U 1 =
        (p : ℂ) * (Complex.I * (star (U 0) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 0 1) * U 1))),
      hc _ _ fun p _ ↦ (by ring : star (U 1) * (Complex.I * (p : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p 1 0)) * U 0 =
        (p : ℂ) * (Complex.I * (star (U 1) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 1 0) * U 0))),
      hc _ _ fun p _ ↦ (by ring : star (U 1) * (Complex.I * (p : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p 1 1)) * U 1 =
        (p : ℂ) * (Complex.I * (star (U 1) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBPlus p 1 1) * U 1))),
      hc _ _ fun p _ ↦ (by ring : star (U 0) * (Complex.I * (p : ℂ) *
          (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBMinus p 0 0)) * U 0 =
        (p : ℂ) * (Complex.I * (star (U 0) * (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBMinus p 0 0) * U 0))),
      hc _ _ fun p _ ↦ (by ring : star (U 0) * (Complex.I * (p : ℂ) *
          (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBMinus p 0 1)) * U 1 =
        (p : ℂ) * (Complex.I * (star (U 0) * (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBMinus p 0 1) * U 1))),
      hc _ _ fun p _ ↦ (by ring : star (U 1) * (Complex.I * (p : ℂ) *
          (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBMinus p 1 0)) * U 0 =
        (p : ℂ) * (Complex.I * (star (U 1) * (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBMinus p 1 0) * U 0))),
      hc _ _ fun p _ ↦ (by ring : star (U 1) * (Complex.I * (p : ℂ) *
          (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBMinus p 1 1)) * U 1 =
        (p : ℂ) * (Complex.I * (star (U 1) * (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) *
          stiffnessBMinus p 1 1) * U 1)))]
    abel
  rw [hderiv, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set A : ℂ := ∑ i : Fin 2, ∑ j : Fin 2, star (U i) * stiffnessAPlus p i j * U j
  set B : ℂ := ∑ i : Fin 2, ∑ j : Fin 2,
    star (U i) * (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * stiffnessBPlus p i j) * U j
  have hA : star A = A := star_quadForm_stiffnessAPlus p U
  have hAim : A.im = 0 := by
    have := congr_arg Complex.im hA
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre1 : (-(Complex.I * (ω : ℂ)) * ((p : ℂ) * (B - A))).re =
      (p : ℝ) * (-(Complex.I * (ω : ℂ)) * B).re := by
    have hsplit : -(Complex.I * (ω : ℂ)) * ((p : ℂ) * (B - A)) =
        (p : ℂ) * (-(Complex.I * (ω : ℂ)) * B) - (p : ℂ) * (-(Complex.I * (ω : ℂ)) * A) := by
      ring
    have hreB : ((p : ℂ) * (-(Complex.I * (ω : ℂ)) * B)).re =
        (p : ℝ) * (-(Complex.I * (ω : ℂ)) * B).re := Complex.re_ofReal_mul _ _
    have hreA : ((p : ℂ) * (-(Complex.I * (ω : ℂ)) * A)).re =
        (p : ℝ) * (-(Complex.I * (ω : ℂ)) * A).re := Complex.re_ofReal_mul _ _
    rw [hsplit, Complex.sub_re, hreB, hreA]
    have hA0 : (-(Complex.I * (ω : ℂ)) * A).re = 0 := by
      simp [hAim]
    rw [hA0, mul_zero, sub_zero]
  have hre2 : ((p : ℂ) * (Complex.I * (B - star B))).re =
      (p : ℝ) * (Complex.I * (B - star B)).re := Complex.re_ofReal_mul _ _
  rw [hre1, hre2, re_neg_I_mul_omega_mul_eq ω B]
  ring

private lemma hasDerivAt_dynamicMatrix_entry (P : Finset ℕ) (μ : ℝ)
    {ω : ℝ → ℝ} {ω' k : ℝ} (hω : HasDerivAt ω ω' k) (i j : Fin 2) :
    HasDerivAt (fun x : ℝ ↦ dynamicMatrix P μ (ω x) x i j)
      (((2 * (ω k : ℂ) * (ω' : ℂ)) • inertiaMatrix μ + dynamicMatrixDerivK P k) i j) k := by
  have hωc : HasDerivAt (fun x : ℝ ↦ ((ω x : ℝ) : ℂ)) (ω' : ℂ) k :=
    HasDerivAt.ofReal_comp hω
  have hω2 : HasDerivAt (fun x : ℝ ↦ ((ω x : ℝ) : ℂ) ^ 2)
      (2 * (ω k : ℂ) * (ω' : ℂ)) k := by
    convert hωc.fun_mul hωc using 1
    · ext x
      ring
    · ring
  have hin : HasDerivAt (fun x : ℝ ↦ ((ω x : ℝ) : ℂ) ^ 2 * inertiaMatrix μ i j)
      ((2 * (ω k : ℂ) * (ω' : ℂ)) * inertiaMatrix μ i j) k :=
    hω2.mul_const _
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ p ∈ P,
        (stiffnessAPlus p i j +
          Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) * stiffnessBPlus p i j +
          stiffnessAMinus p i j +
          Complex.exp (-Complex.I * (x : ℂ) * (p : ℂ)) * stiffnessBMinus p i j))
      (dynamicMatrixDerivK P k i j) k := by
    rw [dynamicMatrixDerivK_def]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have hxc : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) k := by
      simpa using (hasDerivAt_id k).ofReal_comp
    have hp1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (p : ℂ))
        (Complex.I * (p : ℂ)) k := by
      have := (hxc.const_mul Complex.I).mul_const (p : ℂ)
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    have hp2 : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ) * (p : ℂ))
        (-(Complex.I * (p : ℂ))) k := by
      have := (hxc.const_mul (-Complex.I)).mul_const (p : ℂ)
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    have he1 : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) * (Complex.I * (p : ℂ))) k :=
      hp1.cexp
    have he2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (p : ℂ)))
        (Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) * (-(Complex.I * (p : ℂ)))) k :=
      hp2.cexp
    have hterm := (((hasDerivAt_const k (stiffnessAPlus p i j)).fun_add
      (he1.mul_const (stiffnessBPlus p i j))).fun_add
      (hasDerivAt_const k (stiffnessAMinus p i j))).fun_add
      (he2.mul_const (stiffnessBMinus p i j))
    convert hterm using 1
    ring
  have htot := hin.fun_add hsum
  convert htot using 1
  · ext x
    rw [dynamicMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exact Energy-Flux / Group-Velocity Theorem: along any differentiable dispersion branch
`ω(k)` with differentiable Bloch eigenvector `U(k)` satisfying `G(P, μ, ω(k), k) U(k) = 0`, the
total normalised energy flux equals `ω(k)² (dω/dk)(k) (‖U₀(k)‖² + μ ‖U₁(k)‖²)`. -/
theorem energyFlux_eq_omega_sq_mul_groupVelocity (P : Finset ℕ) (μ : ℝ)
    {ω : ℝ → ℝ} {ω' k : ℝ} (hω : HasDerivAt ω ω' k)
    {U : ℝ → Fin 2 → ℂ} {U' : Fin 2 → ℂ} (hU : ∀ j : Fin 2, HasDerivAt (fun x ↦ U x j) (U' j) k)
    (heig : ∀ x : ℝ, dynamicMatrix P μ (ω x) x *ᵥ U x = 0) :
    energyFlux P (ω k) k (U k) =
      (ω k) ^ 2 * ω' * (Complex.normSq (U k 0) + μ * Complex.normSq (U k 1)) := by
  have hstarU : ∀ i : Fin 2, HasDerivAt (fun x : ℝ ↦ star (U x i)) (star (U' i)) k := by
    intro i
    have hre : HasDerivAt (fun x : ℝ ↦ (U x i).re) (U' i).re k :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt k (hU i)
    have him : HasDerivAt (fun x : ℝ ↦ (U x i).im) (U' i).im k :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt k (hU i)
    convert (hre.ofReal_comp).fun_sub ((him.ofReal_comp).mul_const Complex.I) using 1
    · ext x
      apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
  have hquad_zero : (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      star (U x i) * dynamicMatrix P μ (ω x) x i j * U x j) = fun _ ↦ 0 := by
    ext x
    have h0 : (dynamicMatrix P μ (ω x) x *ᵥ U x) 0 = 0 := congr_fun (heig x) 0
    have h1 : (dynamicMatrix P μ (ω x) x *ᵥ U x) 1 = 0 := congr_fun (heig x) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    simp only [Fin.sum_univ_two]
    calc
      star (U x 0) * dynamicMatrix P μ (ω x) x 0 0 * U x 0 +
          star (U x 0) * dynamicMatrix P μ (ω x) x 0 1 * U x 1 +
          (star (U x 1) * dynamicMatrix P μ (ω x) x 1 0 * U x 0 +
            star (U x 1) * dynamicMatrix P μ (ω x) x 1 1 * U x 1)
        = star (U x 0) * (dynamicMatrix P μ (ω x) x 0 0 * U x 0 +
            dynamicMatrix P μ (ω x) x 0 1 * U x 1) +
          star (U x 1) * (dynamicMatrix P μ (ω x) x 1 0 * U x 0 +
            dynamicMatrix P μ (ω x) x 1 1 * U x 1) := by ring
      _ = 0 := by rw [h0, h1, mul_zero, mul_zero, add_zero]
  have hd : HasDerivAt
      (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, star (U x i) * dynamicMatrix P μ (ω x) x i j * U x j)
      (∑ i : Fin 2, ∑ j : Fin 2,
        ((star (U' i) * dynamicMatrix P μ (ω k) k i j +
            star (U k i) *
              (((2 * (ω k : ℂ) * (ω' : ℂ)) • inertiaMatrix μ + dynamicMatrixDerivK P k) i j)) *
          U k j +
          (star (U k i) * dynamicMatrix P μ (ω k) k i j) * U' j)) k := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact ((hstarU i).fun_mul (hasDerivAt_dynamicMatrix_entry P μ hω i j)).fun_mul (hU j)
  rw [hquad_zero] at hd
  have hderiv0 :
      (∑ i : Fin 2, ∑ j : Fin 2,
        ((star (U' i) * dynamicMatrix P μ (ω k) k i j +
            star (U k i) *
              (((2 * (ω k : ℂ) * (ω' : ℂ)) • inertiaMatrix μ + dynamicMatrixDerivK P k) i j)) *
          U k j +
          (star (U k i) * dynamicMatrix P μ (ω k) k i j) * U' j)) = 0 :=
    ((hasDerivAt_const k (0 : ℂ)).unique hd).symm
  have hk0 : (dynamicMatrix P μ (ω k) k *ᵥ U k) 0 = 0 := congr_fun (heig k) 0
  have hk1 : (dynamicMatrix P μ (ω k) k *ᵥ U k) 1 = 0 := congr_fun (heig k) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hk0 hk1
  have hH := dynamicMatrix_isHermitian P μ (ω k) k
  have hH01 : dynamicMatrix P μ (ω k) k 1 0 = star (dynamicMatrix P μ (ω k) k 0 1) := by
    have h := congr_fun (congr_fun hH.eq 1) 0
    rw [Matrix.conjTranspose_apply] at h
    exact h.symm
  have hH00 : dynamicMatrix P μ (ω k) k 0 0 = star (dynamicMatrix P μ (ω k) k 0 0) := by
    have h := congr_fun (congr_fun hH.eq 0) 0
    rw [Matrix.conjTranspose_apply] at h
    exact h.symm
  have hH11 : dynamicMatrix P μ (ω k) k 1 1 = star (dynamicMatrix P μ (ω k) k 1 1) := by
    have h := congr_fun (congr_fun hH.eq 1) 1
    rw [Matrix.conjTranspose_apply] at h
    exact h.symm
  have hk0_star : star (U k 0) * dynamicMatrix P μ (ω k) k 0 0 +
      star (U k 1) * dynamicMatrix P μ (ω k) k 1 0 = 0 := by
    have := congr_arg star hk0
    simp only [star_add, star_mul, star_zero] at this
    rw [← hH00, ← hH01] at this
    simpa [mul_comm] using this
  have hk1_star : star (U k 0) * dynamicMatrix P μ (ω k) k 0 1 +
      star (U k 1) * dynamicMatrix P μ (ω k) k 1 1 = 0 := by
    have := congr_arg star hk1
    simp only [star_add, star_mul, star_zero] at this
    have hH10 : dynamicMatrix P μ (ω k) k 0 1 = star (dynamicMatrix P μ (ω k) k 1 0) := by
      rw [hH01, star_star]
    rw [← hH10, ← hH11] at this
    simpa [mul_comm] using this
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    inertiaMatrix_apply, ↓reduceIte, one_ne_zero, mul_one, mul_zero] at hderiv0
  have hhf :
      2 * (ω k : ℂ) * (ω' : ℂ) *
          (star (U k 0) * U k 0 + (μ : ℂ) * (star (U k 1) * U k 1)) +
        (∑ i : Fin 2, ∑ j : Fin 2, star (U k i) * dynamicMatrixDerivK P k i j * U k j) = 0 := by
    simp only [Fin.sum_univ_two]
    linear_combination hderiv0 - star (U' 0) * hk0 - star (U' 1) * hk1 -
      hk0_star * U' 0 - hk1_star * U' 1
  have hre_hhf := congr_arg Complex.re hhf
  simp only [Complex.add_re, Complex.zero_re] at hre_hhf
  have hnorm0 : star (U k 0) * U k 0 = (Complex.normSq (U k 0) : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj (U k 0)
  have hnorm1 : star (U k 1) * U k 1 = (Complex.normSq (U k 1) : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj (U k 1)
  rw [hnorm0, hnorm1] at hre_hhf
  have hre_term :
      (2 * (ω k : ℂ) * (ω' : ℂ) *
        ((Complex.normSq (U k 0) : ℂ) + (μ : ℂ) * (Complex.normSq (U k 1) : ℂ))).re =
      2 * ω k * ω' * (Complex.normSq (U k 0) + μ * Complex.normSq (U k 1)) := by
    have : 2 * (ω k : ℂ) * (ω' : ℂ) *
        ((Complex.normSq (U k 0) : ℂ) + (μ : ℂ) * (Complex.normSq (U k 1) : ℂ)) =
        ((2 * ω k * ω' * (Complex.normSq (U k 0) + μ * Complex.normSq (U k 1)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  rw [hre_term] at hre_hhf
  rw [energyFlux_eq_neg_half_omega_quadForm]
  linear_combination -(ω k / 2) * hre_hhf

/-- At every Zero Group Velocity (ZGV) point (`ω' = 0`), the total normalised energy flux
vanishes identically (`E_Flux = 0`). -/
theorem energyFlux_eq_zero_of_zgv (P : Finset ℕ) (μ : ℝ)
    {ω : ℝ → ℝ} {k : ℝ} (hω : HasDerivAt ω 0 k)
    {U : ℝ → Fin 2 → ℂ} {U' : Fin 2 → ℂ} (hU : ∀ j : Fin 2, HasDerivAt (fun x ↦ U x j) (U' j) k)
    (heig : ∀ x : ℝ, dynamicMatrix P μ (ω x) x *ᵥ U x = 0) :
    energyFlux P (ω k) k (U k) = 0 := by
  rw [energyFlux_eq_omega_sq_mul_groupVelocity P μ hω hU heig]
  ring

/-- Polynomial in `μ` obtained by squaring the analytical ZGV condition (Eq. 19,
`\label{Eq: Tuned Vg=0 Eq}`), where `A₀ = 24 α`, `A₁ = 24 α'`, `B₀ = β`, `B₁ = β'`,
`C₀ = -4 γ² = 4 γ̃²`, and `C₁ = -4 (γ²)' = 4 (γ̃²)'`. -/
def zgvTuningPoly (A₀ A₁ B₀ B₁ C₀ C₁ μ : ℝ) : ℝ :=
  4 * (A₁ * μ + B₁) ^ 2 * ((A₀ * μ - B₀) ^ 2 + C₀ * μ) -
    (2 * (A₀ * μ - B₀) * (A₁ * μ - B₁) + C₁ * μ) ^ 2

theorem zgvTuningPoly_def (A₀ A₁ B₀ B₁ C₀ C₁ μ : ℝ) :
    zgvTuningPoly A₀ A₁ B₀ B₁ C₀ C₁ μ =
      4 * (A₁ * μ + B₁) ^ 2 * ((A₀ * μ - B₀) ^ 2 + C₀ * μ) -
        (2 * (A₀ * μ - B₀) * (A₁ * μ - B₁) + C₁ * μ) ^ 2 := by
  rw [zgvTuningPoly]

/-- Reduced quadratic polynomial in `μ` obtained after factoring out the nonphysical `μ = 0` root
from `zgvTuningPoly`. -/
def zgvTuningReducedPoly (A₀ A₁ B₀ B₁ C₀ C₁ μ : ℝ) : ℝ :=
  16 * A₁ * B₁ * (A₀ * μ - B₀) ^ 2 + 4 * C₀ * (A₁ * μ + B₁) ^ 2 -
    4 * C₁ * (A₀ * μ - B₀) * (A₁ * μ - B₁) - C₁ ^ 2 * μ

/-- Algebraic reduction of Eq. (19): the `μ⁴` and constant terms cancel identically, factoring
`zgvTuningPoly` as `μ * zgvTuningReducedPoly`. -/
theorem zgvTuningPoly_eq_mu_mul_reduced (A₀ A₁ B₀ B₁ C₀ C₁ μ : ℝ) :
    zgvTuningPoly A₀ A₁ B₀ B₁ C₀ C₁ μ =
      μ * zgvTuningReducedPoly A₀ A₁ B₀ B₁ C₀ C₁ μ := by
  rw [zgvTuningPoly_def, zgvTuningReducedPoly]
  ring

private lemma cos_three_fourths_pi : Real.cos (3 / 4 * Real.pi) = -Real.sqrt 2 / 2 := by
  have h : (3 / 4 : ℝ) * Real.pi = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

private lemma sin_three_fourths_pi : Real.sin (3 / 4 * Real.pi) = Real.sqrt 2 / 2 := by
  have h : (3 / 4 : ℝ) * Real.pi = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma cos_nine_fourths_pi : Real.cos (3 / 4 * Real.pi * 3) = Real.sqrt 2 / 2 := by
  have h : (3 / 4 : ℝ) * Real.pi * 3 = Real.pi / 4 + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi, Real.cos_pi_div_four]

private lemma sin_nine_fourths_pi : Real.sin (3 / 4 * Real.pi * 3) = Real.sqrt 2 / 2 := by
  have h : (3 / 4 : ℝ) * Real.pi * 3 = Real.pi / 4 + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi, Real.sin_pi_div_four]

private lemma hasDerivAt_mul_p (p : ℕ) (k : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (p : ℝ)) (p : ℝ) k := by
  simpa using (hasDerivAt_id k).mul_const (p : ℝ)

private lemma deriv_latticeAlpha (P : Finset ℕ) (k : ℝ) :
    deriv (latticeAlpha P) k = ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2 * Real.sin (k * (p : ℝ)) := by
  have hd : HasDerivAt (latticeAlpha P)
      (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2 * Real.sin (k * (p : ℝ))) k := by
    have hfun : latticeAlpha P =
        fun x ↦ ∑ p ∈ P, (p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (x * (p : ℝ))) := by
      ext x
      exact latticeAlpha_def P x
    rw [hfun]
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have hsub := (hasDerivAt_const k (1 : ℝ)).fun_sub (hasDerivAt_mul_p p k).cos
    convert hsub.const_mul ((p : ℝ)⁻¹ ^ 3) using 1
    by_cases hp : p = 0
    · simp [hp]
    · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      field_simp
      ring
  exact hd.deriv

private lemma deriv_latticeBeta (P : Finset ℕ) (k : ℝ) :
    deriv (latticeBeta P) k = ∑ p ∈ P, (-4 : ℝ) * Real.sin (k * (p : ℝ)) := by
  have hd : HasDerivAt (latticeBeta P)
      (∑ p ∈ P, (-4 : ℝ) * Real.sin (k * (p : ℝ))) k := by
    have hfun : latticeBeta P =
        fun x ↦ ∑ p ∈ P, (p : ℝ)⁻¹ * (8 + 4 * Real.cos (x * (p : ℝ))) := by
      ext x
      exact latticeBeta_def P x
    rw [hfun]
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have hadd := (hasDerivAt_const k (8 : ℝ)).fun_add ((hasDerivAt_mul_p p k).cos.const_mul 4)
    convert hadd.const_mul ((p : ℝ)⁻¹) using 1
    by_cases hp : p = 0
    · simp [hp]
    · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      field_simp
      ring
  exact hd.deriv

private lemma deriv_latticeGammaReal (P : Finset ℕ) (k : ℝ) :
    deriv (latticeGammaReal P) k = ∑ p ∈ P, 12 * (p : ℝ)⁻¹ * Real.cos (k * (p : ℝ)) := by
  have hd : HasDerivAt (latticeGammaReal P)
      (∑ p ∈ P, 12 * (p : ℝ)⁻¹ * Real.cos (k * (p : ℝ))) k := by
    have hfun : latticeGammaReal P =
        fun x ↦ ∑ p ∈ P, 12 * (p : ℝ)⁻¹ ^ 2 * Real.sin (x * (p : ℝ)) := by
      ext x
      exact latticeGammaReal_def P x
    rw [hfun]
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have hterm := (hasDerivAt_mul_p p k).sin.const_mul (12 * (p : ℝ)⁻¹ ^ 2)
    convert hterm using 1
    by_cases hp : p = 0
    · simp [hp]
    · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      field_simp
  exact hd.deriv

private lemma differentiableAt_latticeGammaReal (P : Finset ℕ) (k : ℝ) :
    DifferentiableAt ℝ (latticeGammaReal P) k := by
  have hfun : latticeGammaReal P =
      fun x ↦ ∑ p ∈ P, 12 * (p : ℝ)⁻¹ ^ 2 * Real.sin (x * (p : ℝ)) := by
    ext x
    exact latticeGammaReal_def P x
  rw [hfun]
  fun_prop

private lemma deriv_latticeGammaReal_sq (P : Finset ℕ) (k : ℝ) :
    deriv (fun x ↦ (latticeGammaReal P x) ^ 2) k =
      2 * latticeGammaReal P k * deriv (latticeGammaReal P) k := by
  have h1 := (differentiableAt_latticeGammaReal P k).hasDerivAt
  have h2 : HasDerivAt (fun x ↦ (latticeGammaReal P x) ^ 2)
      (2 * latticeGammaReal P k * deriv (latticeGammaReal P) k) k := by
    convert h1.fun_mul h1 using 1
    · ext x
      exact sq _
    · ring
  exact h2.deriv

private lemma benchmark_p3_alpha_eq :
    24 * latticeAlpha ({1, 3} : Finset ℕ) (3 / 4 * Real.pi) =
      224 / 9 + (104 / 9) * Real.sqrt 2 := by
  have hne : (1 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  rw [latticeAlpha_def, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [cos_three_fourths_pi, cos_nine_fourths_pi]
  ring

private lemma benchmark_p3_alpha_deriv_eq :
    24 * deriv (latticeAlpha ({1, 3} : Finset ℕ)) (3 / 4 * Real.pi) =
      (40 / 3) * Real.sqrt 2 := by
  have hne : (1 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  rw [deriv_latticeAlpha, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [sin_three_fourths_pi, sin_nine_fourths_pi]
  ring

private lemma benchmark_p3_beta_eq :
    latticeBeta ({1, 3} : Finset ℕ) (3 / 4 * Real.pi) =
      32 / 3 - (4 / 3) * Real.sqrt 2 := by
  have hne : (1 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  rw [latticeBeta_def, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [cos_three_fourths_pi, cos_nine_fourths_pi]
  ring

private lemma benchmark_p3_beta_deriv_eq :
    deriv (latticeBeta ({1, 3} : Finset ℕ)) (3 / 4 * Real.pi) =
      -4 * Real.sqrt 2 := by
  have hne : (1 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  rw [deriv_latticeBeta, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [sin_three_fourths_pi, sin_nine_fourths_pi]
  ring

private lemma benchmark_p3_gamma_sq_eq :
    4 * (latticeGammaReal ({1, 3} : Finset ℕ) (3 / 4 * Real.pi)) ^ 2 = 3200 / 9 := by
  have hne : (1 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  have hγ : latticeGammaReal ({1, 3} : Finset ℕ) (3 / 4 * Real.pi) =
      (20 / 3) * Real.sqrt 2 := by
    rw [latticeGammaReal_def, Finset.sum_insert hne, Finset.sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [sin_three_fourths_pi, sin_nine_fourths_pi]
    ring
  rw [hγ]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1600 / 9) * hs2

private lemma benchmark_p3_gamma_sq_deriv_eq :
    4 * deriv (fun x ↦ (latticeGammaReal ({1, 3} : Finset ℕ) x) ^ 2) (3 / 4 * Real.pi) =
      -1280 / 3 := by
  have hne : (1 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  have hγ : latticeGammaReal ({1, 3} : Finset ℕ) (3 / 4 * Real.pi) =
      (20 / 3) * Real.sqrt 2 := by
    rw [latticeGammaReal_def, Finset.sum_insert hne, Finset.sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [sin_three_fourths_pi, sin_nine_fourths_pi]
    ring
  have hγ' : deriv (latticeGammaReal ({1, 3} : Finset ℕ)) (3 / 4 * Real.pi) =
      -4 * Real.sqrt 2 := by
    rw [deriv_latticeGammaReal, Finset.sum_insert hne, Finset.sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [cos_three_fourths_pi, cos_nine_fourths_pi]
    ring
  rw [deriv_latticeGammaReal_sq, hγ, hγ']
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(640 / 3) * hs2

/-- Benchmark ZGV tuning for `P = {1, 3}` at `k = 0.75 π` (Fig. 5, `ArXiv.tex:325, 340–349`):
there exists a positive physical root `μ* ∈ (0.34, 0.35)` of `zgvTuningReducedPoly` evaluated at
the exact lattice sums `24 α`, `24 α'`, `β`, `β'`, `4 γ̃²`, `4 (γ̃²)'` (matching the reported
tuned rotational inertia `μ ≈ 0.34`). -/
theorem exists_benchmark_p3_zgv_tuning_root :
    let P : Finset ℕ := {1, 3}
    let k : ℝ := 3 / 4 * Real.pi
    let A₀ := 24 * latticeAlpha P k
    let A₁ := 24 * deriv (latticeAlpha P) k
    let B₀ := latticeBeta P k
    let B₁ := deriv (latticeBeta P) k
    let C₀ := 4 * (latticeGammaReal P k) ^ 2
    let C₁ := 4 * deriv (fun x ↦ (latticeGammaReal P x) ^ 2) k
    ∃ μ : ℝ, (34 / 100 : ℝ) < μ ∧ μ < (35 / 100 : ℝ) ∧
      zgvTuningReducedPoly A₀ A₁ B₀ B₁ C₀ C₁ μ = 0 := by
  intro P k A₀ A₁ B₀ B₁ C₀ C₁
  have hA₀ : A₀ = 224 / 9 + (104 / 9) * Real.sqrt 2 := benchmark_p3_alpha_eq
  have hA₁ : A₁ = (40 / 3) * Real.sqrt 2 := benchmark_p3_alpha_deriv_eq
  have hB₀ : B₀ = 32 / 3 - (4 / 3) * Real.sqrt 2 := benchmark_p3_beta_eq
  have hB₁ : B₁ = -4 * Real.sqrt 2 := benchmark_p3_beta_deriv_eq
  have hC₀ : C₀ = 3200 / 9 := benchmark_p3_gamma_sq_eq
  have hC₁ : C₁ = -1280 / 3 := benchmark_p3_gamma_sq_deriv_eq
  rw [hA₀, hA₁, hB₀, hB₁, hC₀, hC₁]
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pow4 : s2 ^ 4 = 4 := by
    linear_combination (s2 ^ 2 + 2) * hs2_sq
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lo : (14142 / 10000 : ℝ) < s2 := by nlinarith
  have hs2_hi : s2 < (14143 / 10000 : ℝ) := by nlinarith
  have h_at_lo :
      zgvTuningReducedPoly (224 / 9 + (104 / 9) * s2) ((40 / 3) * s2)
        (32 / 3 - (4 / 3) * s2) (-4 * s2) (3200 / 9) (-1280 / 3) (34 / 100) < 0 := by
    have hval :
        zgvTuningReducedPoly (224 / 9 + (104 / 9) * s2) ((40 / 3) * s2)
          (32 / 3 - (4 / 3) * s2) (-4 * s2) (3200 / 9) (-1280 / 3) (34 / 100) =
        -(107577344 / 10125) + (227540992 / 30375) * s2 := by
      dsimp only [zgvTuningReducedPoly]
      linear_combination
        ((259555328 / 10125 + 1435500544 / 30375) + (601358336 / 30375) * s2) * hs2_sq +
          (-717750272 / 30375) * hs2_pow4
    linarith
  have h_at_hi :
      0 < zgvTuningReducedPoly (224 / 9 + (104 / 9) * s2) ((40 / 3) * s2)
        (32 / 3 - (4 / 3) * s2) (-4 * s2) (3200 / 9) (-1280 / 3) (35 / 100) := by
    have hval :
        zgvTuningReducedPoly (224 / 9 + (104 / 9) * s2) ((40 / 3) * s2)
          (32 / 3 - (4 / 3) * s2) (-4 * s2) (3200 / 9) (-1280 / 3) (35 / 100) =
        -(3485696 / 405) + (8470528 / 1215) * s2 := by
      dsimp only [zgvTuningReducedPoly]
      linear_combination
        ((11159552 / 405 + 59969536 / 1215) + (21807104 / 1215) * s2) * hs2_sq +
          (-29984768 / 1215) * hs2_pow4
    linarith
  have hcont : Continuous (fun μ ↦
      zgvTuningReducedPoly (224 / 9 + (104 / 9) * s2) ((40 / 3) * s2)
        (32 / 3 - (4 / 3) * s2) (-4 * s2) (3200 / 9) (-1280 / 3) μ) := by
    unfold zgvTuningReducedPoly
    fun_prop
  have hivt := intermediate_value_Icc (by norm_num : (34 / 100 : ℝ) ≤ 35 / 100)
    hcont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc
      (zgvTuningReducedPoly (224 / 9 + (104 / 9) * s2) ((40 / 3) * s2)
        (32 / 3 - (4 / 3) * s2) (-4 * s2) (3200 / 9) (-1280 / 3) (34 / 100))
      (zgvTuningReducedPoly (224 / 9 + (104 / 9) * s2) ((40 / 3) * s2)
        (32 / 3 - (4 / 3) * s2) (-4 * s2) (3200 / 9) (-1280 / 3) (35 / 100)) :=
    ⟨h_at_lo.le, h_at_hi.le⟩
  rcases hivt h0_mem with ⟨μ, ⟨hlo, hhi⟩, hμ0⟩
  refine ⟨μ, ?_, ?_, hμ0⟩
  · refine lt_of_le_of_ne hlo ?_
    rintro rfl
    linarith
  · refine lt_of_le_of_ne hhi ?_
    rintro rfl
    linarith

end Papers.arxiv_2409_07173
