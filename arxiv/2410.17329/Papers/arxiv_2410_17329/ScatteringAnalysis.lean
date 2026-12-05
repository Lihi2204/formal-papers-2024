module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan. M. Lawrie, Gregor. Tanner,
   Gregory. J. Chaplain, "A Non-diffracting Resonant Angular Filter", arXiv:2410.17329 (v1),
   https://arxiv.org/abs/2410.17329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17329.ScatteringReduction

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scattering Analysis, Resonance Filtering, and Acoustic Grating Realization

This module formalizes Section 3 (`\label{sec: Scattering Analysis}`) and Section 4
(`\label{sec: Environment}`) of Lawrie, Tanner, and Chaplain (`arXiv:2410.17329v1`).

## Main declarations

- `resonantWaveNumber`, `resonantQuasiMomentum`: discrete resonance wavenumbers
  $k^{(p)} = p\pi / \ell_\mu$ and tangential Bloch momenta $\kappa_y^{(q)} = q\pi / (\mu\ell)$.
- `leadTransmission_eq_zero_of_resonant_ne`, `leadTransmission_eq_one_iff_cos_eq`,
  `leadTransmission_eq_one_iff_parity`: exact analysis of `\eqref{Transmission}`,
  `\eqref{condition 1}`, and `\eqref{condition 2}`, together with the parity correction
  $p \equiv q \pmod{2}$ (`(-1)^p = (-1)^q`) to `\eqref{Binary Transmission}`.
- `dirichlet_bond_solution_of_off_resonance`, `off_resonance_standing_wave_decoupling`:
  Dirichlet boundary conditions `\eqref{Dirichlet Boundary Conditions 1}` ($\psi_{m,d}(0) =
  \psi_{m,u}(0) = 0$) and decoupled standing waves when $\Omega \neq 0$ at $k\ell_\mu = p\pi$.
- `tendsto_leadTransmission_resonant_same_parity`,
  `tendsto_leadTransmission_resonant_opposite_parity`, `resonant_same_parity_kn_solution`,
  `resonant_same_parity_bond_vertex_values`: resonant limit $\lim_{k \to p\pi/\ell_\mu} t_\mu(k)$
  (= $1$ for $p \equiv q \pmod{2}$, $0$ for $p \not\equiv q \pmod{2}$), exact direct solution at
  $\Omega = 0$ giving $b_l^{\mathrm{out}} = b_r^{\mathrm{in}}$, $b_r^{\mathrm{out}} =
  b_l^{\mathrm{in}}$, and $y$-periodic vertex amplitudes `\eqref{Dirichlet Boundary Conditions 2}`,
  plus `errata_eq_binary_transmission_parity_counterexample`.
- `gratingDiffractionOrderMomenta`, `gratingOrder_sub_resonant_ne_zero`,
  `resonant_frequency_scaling`, and Figure 1(b) / Section 4 joint non-vacuity theorems at
  $\mu = 4$, $\ell_\mu = 3\pi$, $\ell = 1$, $k = 1$.

## Source correspondence

- `main.tex` (`\label{sec: Scattering Analysis}`,
  `\label{sec: Environment}`, `arXiv:2410.17329v1`):
  - `\eqref{Binary Transmission}` (with parity repair): `resonantWaveNumber`,
    `resonantQuasiMomentum`, `leadTransmission_eq_zero_of_resonant_ne`,
    `tendsto_leadTransmission_resonant_same_parity`,
    `tendsto_leadTransmission_resonant_opposite_parity`,
    `errata_eq_binary_transmission_parity_counterexample`.
  - `\eqref{Dirichlet Boundary Conditions 1}`: `dirichlet_bond_solution_of_off_resonance`,
    `off_resonance_standing_wave_decoupling`.
  - `\eqref{condition 1}`--`\eqref{condition 2}`: `leadTransmission_eq_one_iff_cos_eq`,
    `leadTransmission_eq_one_iff_parity`.
  - `\eqref{Dirichlet Boundary Conditions 2}`: `resonant_same_parity_kn_solution`,
    `resonant_same_parity_bond_vertex_values`.
  - Section 4 acoustic scaling & non-diffractive grating: `resonant_frequency_scaling`,
    `gratingOrder_sub_resonant_ne_zero`, `example_mu4_three_pi_off_resonance`,
    `example_mu4_three_pi_on_resonance`.
-/

@[expose] public section

namespace Papers.arxiv_2410_17329

open Complex Matrix Filter Topology

/-! ### 1. Resonant Wavenumbers, Tangential Modes, and Cosine Condition -/

/-- Discrete longitudinal resonance wavenumber $p\pi / \ell_\mu$ corresponding to the
half-wavelength condition $k\ell_\mu = p\pi$. -/
noncomputable def resonantWaveNumber (ℓμ : ℝ) (p : ℤ) : ℝ :=
  (p : ℝ) * Real.pi / ℓμ

lemma resonantWaveNumber_def (ℓμ : ℝ) (p : ℤ) :
    resonantWaveNumber ℓμ p = (p : ℝ) * Real.pi / ℓμ := rfl

@[simp]
lemma resonantWaveNumber_mul (p : ℤ) {ℓμ : ℝ} (hℓμ : ℓμ ≠ 0) :
    resonantWaveNumber ℓμ p * ℓμ = (p : ℝ) * Real.pi := by
  rw [resonantWaveNumber_def, div_mul_cancel₀ _ hℓμ]

/-- Discrete tangential filter wavenumber $\kappa_y^{(q)} = q\pi / (\mu\ell)$. -/
noncomputable def resonantQuasiMomentum (μ : ℕ) (ℓ : ℝ) (q : ℤ) : ℝ :=
  (q : ℝ) * Real.pi / ((μ : ℝ) * ℓ)

lemma resonantQuasiMomentum_def (μ : ℕ) (ℓ : ℝ) (q : ℤ) :
    resonantQuasiMomentum μ ℓ q = (q : ℝ) * Real.pi / ((μ : ℝ) * ℓ) := rfl

@[simp]
lemma resonantQuasiMomentum_mul {μ : ℕ} {ℓ : ℝ} (hμ : μ ≠ 0) (hℓ : ℓ ≠ 0) (q : ℤ) :
    resonantQuasiMomentum μ ℓ q * (μ : ℝ) * ℓ = (q : ℝ) * Real.pi := by
  have hμℓ : (μ : ℝ) * ℓ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hμ) hℓ
  rw [resonantQuasiMomentum_def, mul_assoc, div_mul_cancel₀ _ hμℓ]

private lemma cos_int_mul_pi_eq (n : ℤ) : Real.cos ((n : ℝ) * Real.pi) = (-1 : ℝ) ^ n := by
  simpa [mul_comm] using Real.cos_int_mul_pi n

private lemma sin_int_mul_pi_eq (n : ℤ) : Real.sin ((n : ℝ) * Real.pi) = 0 := by
  simpa [mul_comm] using Real.sin_int_mul_pi n

private lemma exp_I_int_mul_pi_eq (n : ℤ) :
    exp (I * (((n : ℝ) * Real.pi : ℝ) : ℂ)) = ((-1 : ℂ) ^ n) := by
  have h1 : I * (((n : ℝ) * Real.pi : ℝ) : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) * I := by ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_int_mul_pi_eq, sin_int_mul_pi_eq]
  push_cast
  simp

private lemma exp_neg_I_int_mul_pi_eq (n : ℤ) :
    exp (-I * (((n : ℝ) * Real.pi : ℝ) : ℂ)) = ((-1 : ℂ) ^ n) := by
  have h1 : -I * (((n : ℝ) * Real.pi : ℝ) : ℂ) = ((((-n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_int_mul_pi_eq, sin_int_mul_pi_eq]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hinv : ((-1 : ℂ) ^ (-n)) = (-1 : ℂ) ^ n := by
    rw [zpow_neg]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_zpow]
      norm_num
    exact inv_eq_of_mul_eq_one_left hsq
  simpa using hinv

/-- Equivalence between `(-1 : ℝ) ^ p = (-1 : ℝ) ^ q` and parity congruence `Even (p - q)`. -/
lemma neg_one_zpow_eq_iff_even_sub (p q : ℤ) :
    ((-1 : ℝ) ^ p = (-1 : ℝ) ^ q) ↔ Even (p - q) := by
  have hinv : (-1 : ℝ) ^ q ≠ 0 := zpow_ne_zero q (by norm_num)
  rw [← sub_eq_zero]
  constructor
  · intro h
    have hdiv : (-1 : ℝ) ^ (p - q) = 1 := by
      rw [zpow_sub₀ (by norm_num), sub_eq_zero.mp h, div_self hinv]
    by_contra hodd
    have hneg : (-1 : ℝ) ^ (p - q) = -1 := (Int.not_even_iff_odd.mp hodd).neg_one_zpow
    linarith [hdiv, hneg]
  · intro hev
    have h1 : (-1 : ℝ) ^ (p - q) = 1 := hev.neg_one_zpow
    rw [zpow_sub₀ (by norm_num), div_eq_one_iff_eq hinv] at h1
    linarith

/-- Whenever $\sin(k\ell_\mu) \neq 0$, the interface transmission coefficient satisfies
$t_\mu = 1 \iff \cos(k\ell_\mu) = \cos(\kappa_y\mu\ell)$
(`\eqref{condition 1}`--`\eqref{condition 2}`). -/
theorem leadTransmission_eq_one_iff_cos_eq {μ : ℕ} {ℓ ℓμ κy k : ℝ}
    (hsin : Real.sin (k * ℓμ) ≠ 0) :
    leadTransmission μ ℓ ℓμ κy k = 1 ↔
      Real.cos (k * ℓμ) = Real.cos (κy * (μ : ℝ) * ℓ) := by
  set b : ℂ := I * (Real.sin (k * ℓμ) : ℂ)
  set a : ℂ := (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ)
  have hD : a + b ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have ha_im : a.im = 0 := by
      change ((Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ)).im = 0
      rw [← Complex.ofReal_sub, Complex.ofReal_im]
    have hb_im : b.im = Real.sin (k * ℓμ) := by
      change (I * (Real.sin (k * ℓμ) : ℂ)).im = Real.sin (k * ℓμ)
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.add_im, ha_im, hb_im, zero_add, Complex.zero_im] at him
    exact hsin him
  rw [leadTransmission_def]
  change b / (a + b) = 1 ↔ _
  rw [div_eq_one_iff_eq hD]
  constructor
  · intro h
    have ha0 : a = 0 := by linear_combination -h
    have ha_real : Real.cos (κy * (μ : ℝ) * ℓ) - Real.cos (k * ℓμ) = 0 := by
      dsimp [a] at ha0
      rw [← Complex.ofReal_sub] at ha0
      exact Complex.ofReal_eq_zero.mp ha0
    linarith
  · intro hcos
    have ha0 : a = 0 := by
      dsimp [a]
      rw [hcos, sub_self]
    rw [ha0, zero_add]

/-! ### 2. Off-Resonance Behavior and Dirichlet Boundary Conditions -/

/-- At a longitudinal half-wavelength condition $k\ell_\mu = p\pi$, if $\cos(\kappa_y\mu\ell)
\neq (-1)^p$, then the resonance denominator $\Omega \neq 0$ and the lead transmission vanishes:
$t_\mu = 0$ and $\mathbf{S}_\mu = -I_2$. -/
theorem leadTransmission_eq_zero_of_resonant_ne {μ : ℕ} {ℓ ℓμ κy k : ℝ} {p : ℤ}
    (hk : k * ℓμ = (p : ℝ) * Real.pi)
    (hcos : Real.cos (κy * (μ : ℝ) * ℓ) ≠ (-1 : ℝ) ^ p) :
    resonanceDenom μ ℓ ℓμ κy k ≠ 0 ∧
      leadTransmission μ ℓ ℓμ κy k = 0 ∧
      interfaceScatteringMatrix μ ℓ ℓμ κy k = -1 := by
  have hsin0 : Real.sin (k * ℓμ) = 0 := by rw [hk, sin_int_mul_pi_eq]
  have hcos_k : Real.cos (k * ℓμ) = (-1 : ℝ) ^ p := by rw [hk, cos_int_mul_pi_eq]
  have hsub : Real.cos (κy * (μ : ℝ) * ℓ) - Real.cos (k * ℓμ) ≠ 0 := by
    rw [hcos_k]; exact sub_ne_zero.mpr hcos
  have hD : (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
      I * (Real.sin (k * ℓμ) : ℂ) ≠ 0 := by
    rw [hsin0]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, ne_eq]
    rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero]
    exact hsub
  have hΩ : resonanceDenom μ ℓ ℓμ κy k ≠ 0 := (resonanceDenom_ne_zero_iff μ ℓ ℓμ κy k).mpr hD
  have ht : leadTransmission μ ℓ ℓμ κy k = 0 := by
    rw [leadTransmission_def, hsin0]
    simp
  have hS : interfaceScatteringMatrix μ ℓ ℓμ κy k = -1 := by
    ext i j
    rw [interfaceScatteringMatrix_apply, ht]
    cases i <;> cases j <;> simp [Matrix.neg_apply]
  exact ⟨hΩ, ht, hS⟩

/-- Off-resonance Dirichlet boundary conditions (`\eqref{Dirichlet Boundary Conditions 1}`):
whenever $k\ell_\mu = p\pi$ and $\cos(\kappa_y\mu\ell) \neq (-1)^p$, any solution of the
Kirchhoff--Neumann vertex conditions and BNN Bloch bond propagation satisfies
$b_d^{\mathrm{in}} + b_d^{\mathrm{out}} = 0$ and $b_u^{\mathrm{in}} + b_u^{\mathrm{out}} = 0$,
and hence $\psi_{m,d}(0) = \psi_{m,u}(0) = 0$ and $\psi_{m,l}(0) = \psi_{m,r}(0) = 0$ for all
$m \in \mathbb{Z}$. -/
theorem dirichlet_bond_solution_of_off_resonance {μ : ℕ} {ℓ ℓμ κy k : ℝ} {p : ℤ}
    (hk : k * ℓμ = (p : ℝ) * Real.pi)
    (hcos : Real.cos (κy * (μ : ℝ) * ℓ) ≠ (-1 : ℝ) ^ p)
    {bOut bIn : EdgeDir → ℂ}
    (hvert : bOut = vertexScatteringMatrix *ᵥ bIn)
    (hbloch : bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut) :
    bOut .l = -bIn .l ∧
    bOut .r = -bIn .r ∧
    (∀ m : ℤ, edgeWave ℓ κy k (bOut .d) (bIn .d) m 0 = 0 ∧
      edgeWave ℓ κy k (bOut .u) (bIn .u) m 0 = 0 ∧
      edgeWave ℓ κy k (bOut .l) (bIn .l) m 0 = 0 ∧
      edgeWave ℓ κy k (bOut .r) (bIn .r) m 0 = 0) := by
  obtain ⟨hΩ, -, hS⟩ := leadTransmission_eq_zero_of_resonant_ne hk hcos
  obtain ⟨-, hlead, -⟩ := (bnn_elimination_scattering hΩ bOut bIn).mp ⟨hvert, hbloch⟩
  rw [hS, Matrix.neg_mulVec, Matrix.one_mulVec] at hlead
  have hl : bOut .l = -bIn .l := by simpa [leadBlock_l] using congr_fun hlead .l
  have hr : bOut .r = -bIn .r := by simpa [leadBlock_r] using congr_fun hlead .r
  have hcont : ∀ e e' : EdgeDir, bOut e + bIn e = bOut e' + bIn e' := by
    have h := (isKirchhoffNeumann_iff_mulVec (ℓ := ℓ) (κy := κy) (k := 1)
      one_ne_zero bOut bIn).mpr hvert |>.1
    intro e e'
    simpa [edgeWave_zero] using h e e'
  have hlsum : bOut .l + bIn .l = 0 := by rw [hl]; ring
  have hdsum : bOut .d + bIn .d = 0 := (hcont .d .l).trans hlsum
  have husum : bOut .u + bIn .u = 0 := (hcont .u .l).trans hlsum
  have hrsum : bOut .r + bIn .r = 0 := (hcont .r .l).trans hlsum
  refine ⟨hl, hr, fun m ↦ ?_⟩
  simp only [edgeWave_zero, hlsum, hdsum, husum, hrsum, mul_zero, and_self]

/-- Explicit decoupled standing-wave formula inside every BNN bond at off-resonance:
$\psi_{m,u}(z) = 2 i \, b_u^{\mathrm{out}} e^{i\kappa_y m\ell} \sin(kz)$, vanishing at $z = 0$
and $z = \ell_\mu$ while satisfying the 1D Helmholtz equation. -/
theorem off_resonance_standing_wave_decoupling {μ : ℕ} {ℓ ℓμ κy k : ℝ} {p : ℤ}
    (hk : k * ℓμ = (p : ℝ) * Real.pi)
    (hcos : Real.cos (κy * (μ : ℝ) * ℓ) ≠ (-1 : ℝ) ^ p)
    {bOut bIn : EdgeDir → ℂ}
    (hvert : bOut = vertexScatteringMatrix *ᵥ bIn)
    (hbloch : bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut)
    (m : ℤ) (z : ℝ) :
    edgeWave ℓ κy k (bOut .u) (bIn .u) m z =
      2 * I * (Real.sin (k * z) : ℂ) * bOut .u * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) ∧
    edgeWave ℓ κy k (bOut .d) (bIn .d) m z =
      2 * I * (Real.sin (k * z) : ℂ) * bOut .d * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) := by
  obtain ⟨-, -, hzero⟩ :=
    dirichlet_bond_solution_of_off_resonance hk hcos hvert hbloch
  have hd0 : bIn .d = -bOut .d := by
    have h := (hzero 0).1
    simp only [edgeWave_zero, Int.cast_zero, mul_zero, zero_mul, exp_zero, one_mul] at h
    linear_combination h
  have hu0 : bIn .u = -bOut .u := by
    have h := (hzero 0).2.1
    simp only [edgeWave_zero, Int.cast_zero, mul_zero, zero_mul, exp_zero, one_mul] at h
    linear_combination h
  have h2sin : exp (I * (k : ℂ) * (z : ℂ)) - exp (-I * (k : ℂ) * (z : ℂ)) =
      2 * I * (Real.sin (k * z) : ℂ) := by
    have h1 : I * (k : ℂ) * (z : ℂ) = ((k * z : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : -I * (k : ℂ) * (z : ℂ) = (((-(k * z) : ℝ) : ℂ) * I) := by push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  constructor
  · rw [edgeWave_def, hu0]
    calc
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
          (bOut .u * exp (I * (k : ℂ) * (z : ℂ)) +
            -bOut .u * exp (-I * (k : ℂ) * (z : ℂ)))
        = (exp (I * (k : ℂ) * (z : ℂ)) - exp (-I * (k : ℂ) * (z : ℂ))) * bOut .u *
            exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) := by ring
      _ = 2 * I * (Real.sin (k * z) : ℂ) * bOut .u *
            exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) := by rw [h2sin]
  · rw [edgeWave_def, hd0]
    calc
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
          (bOut .d * exp (I * (k : ℂ) * (z : ℂ)) +
            -bOut .d * exp (-I * (k : ℂ) * (z : ℂ)))
        = (exp (I * (k : ℂ) * (z : ℂ)) - exp (-I * (k : ℂ) * (z : ℂ))) * bOut .d *
            exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) := by ring
      _ = 2 * I * (Real.sin (k * z) : ℂ) * bOut .d *
            exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) := by rw [h2sin]

/-! ### 3. Resonant Parity Analysis, Limit as $k\ell_\mu \to p\pi$, and Periodic Regime -/

/-- Exact cosine resonance parity characterization at $k\ell_\mu = p\pi$ and
$\kappa_y = q\pi / (\mu\ell)$: $\cos(k\ell_\mu) = \cos(\kappa_y\mu\ell)$ holds if and only if
$p$ and $q$ have the same parity (`Even (p - q)`). -/
theorem leadTransmission_eq_one_iff_parity {μ : ℕ} {ℓ ℓμ : ℝ} (hμ : μ ≠ 0) (hℓ : ℓ ≠ 0)
    (hℓμ : ℓμ ≠ 0) (p q : ℤ) :
    Real.cos (resonantWaveNumber ℓμ p * ℓμ) =
      Real.cos (resonantQuasiMomentum μ ℓ q * (μ : ℝ) * ℓ) ↔ Even (p - q) := by
  rw [resonantWaveNumber_mul p hℓμ, resonantQuasiMomentum_mul hμ hℓ q,
    cos_int_mul_pi_eq, cos_int_mul_pi_eq, neg_one_zpow_eq_iff_even_sub]

/-- Resonant limit for same-parity pairs (`Even (p - q)`): as $k \to p\pi / \ell_\mu$ along the
punctured neighbourhood $k \neq p\pi / \ell_\mu$, the lead transmission coefficient satisfies
$t_\mu(k) \to 1$ (and hence $T = |t_\mu|^2 \to 1$, $R = |t_\mu - 1|^2 \to 0$). -/
theorem tendsto_leadTransmission_resonant_same_parity {μ : ℕ} {ℓ ℓμ : ℝ}
    (hμ : μ ≠ 0) (hℓ : ℓ ≠ 0) (hℓμ : 0 < ℓμ) {p q : ℤ} (hpq : Even (p - q)) :
    Tendsto (fun k : ℝ ↦ leadTransmission μ ℓ ℓμ (resonantQuasiMomentum μ ℓ q) k)
      (𝓝[≠] resonantWaveNumber ℓμ p) (𝓝 1) := by
  set k₀ : ℝ := resonantWaveNumber ℓμ p
  set κ₀ : ℝ := resonantQuasiMomentum μ ℓ q
  have hℓμ_ne : ℓμ ≠ 0 := hℓμ.ne'
  have hk₀_mul : k₀ * ℓμ = (p : ℝ) * Real.pi := resonantWaveNumber_mul p hℓμ_ne
  have hcos_eq : Real.cos (κ₀ * (μ : ℝ) * ℓ) = (-1 : ℝ) ^ p := by
    rw [resonantQuasiMomentum_mul hμ hℓ q, cos_int_mul_pi_eq]
    exact ((neg_one_zpow_eq_iff_even_sub p q).mpr hpq).symm
  have hcos_k₀ : Real.cos (k₀ * ℓμ) = (-1 : ℝ) ^ p := by rw [hk₀_mul, cos_int_mul_pi_eq]
  have hsin_k₀ : Real.sin (k₀ * ℓμ) = 0 := by rw [hk₀_mul, sin_int_mul_pi_eq]
  let g : ℝ → ℂ := fun k ↦ I * (Real.sin (k * ℓμ) : ℂ)
  let h : ℝ → ℂ := fun k ↦
    ((Real.cos (κ₀ * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ)) +
      I * (Real.sin (k * ℓμ) : ℂ)
  have hmul : HasDerivAt (fun k : ℝ ↦ k * ℓμ) ℓμ k₀ := by
    simpa using (hasDerivAt_id k₀).mul_const ℓμ
  have hg_deriv : HasDerivAt g (I * ((((-1 : ℝ) ^ p * ℓμ : ℝ) : ℂ))) k₀ := by
    have hsin : HasDerivAt (fun k : ℝ ↦ Real.sin (k * ℓμ)) ((-1 : ℝ) ^ p * ℓμ) k₀ := by
      have hc := Real.hasDerivAt_sin (k₀ * ℓμ) |>.comp k₀ hmul
      simpa [Function.comp_def, hcos_k₀] using hc
    have hc : HasDerivAt (fun k : ℝ ↦ (Real.sin (k * ℓμ) : ℂ))
        ((((-1 : ℝ) ^ p * ℓμ : ℝ) : ℂ)) k₀ := hsin.ofReal_comp
    simpa [g] using hc.const_mul I
  have hh_deriv : HasDerivAt h (I * ((((-1 : ℝ) ^ p * ℓμ : ℝ) : ℂ))) k₀ := by
    have hcos : HasDerivAt (fun k : ℝ ↦ Real.cos (k * ℓμ)) 0 k₀ := by
      have hc := Real.hasDerivAt_cos (k₀ * ℓμ) |>.comp k₀ hmul
      simpa [Function.comp_def, hsin_k₀] using hc
    have hsub_r : HasDerivAt (fun k : ℝ ↦ Real.cos (κ₀ * (μ : ℝ) * ℓ) - Real.cos (k * ℓμ))
        (0 : ℝ) k₀ := by
      have hs := (hasDerivAt_const k₀ (Real.cos (κ₀ * (μ : ℝ) * ℓ))).sub hcos
      simpa [Pi.sub_def] using hs
    have hsub_c : HasDerivAt
        (fun k : ℝ ↦ ((Real.cos (κ₀ * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ))) 0 k₀ := by
      convert hsub_r.ofReal_comp using 1
      simp [Complex.ofReal_sub]
    convert hsub_c.add hg_deriv using 1
    simp
  have hg0 : g k₀ = 0 := by
    dsimp [g]
    rw [hsin_k₀]
    simp
  have hh0 : h k₀ = 0 := by
    dsimp [h]
    rw [hcos_eq, hcos_k₀, hsin_k₀]
    simp
  have hg_slope : Tendsto (fun k : ℝ ↦ (k - k₀)⁻¹ • g k)
      (𝓝[≠] k₀) (𝓝 (I * ((((-1 : ℝ) ^ p * ℓμ : ℝ) : ℂ)))) := by
    have hs := hg_deriv.tendsto_slope
    have hfun : (fun k : ℝ ↦ (k - k₀)⁻¹ • g k) = slope g k₀ := by
      ext k
      simp [slope_def_module, hg0]
    rwa [hfun]
  have hh_slope : Tendsto (fun k : ℝ ↦ (k - k₀)⁻¹ • h k)
      (𝓝[≠] k₀) (𝓝 (I * ((((-1 : ℝ) ^ p * ℓμ : ℝ) : ℂ)))) := by
    have hs := hh_deriv.tendsto_slope
    have hfun : (fun k : ℝ ↦ (k - k₀)⁻¹ • h k) = slope h k₀ := by
      ext k
      simp [slope_def_module, hh0]
    rwa [hfun]
  have hlim_ne : I * ((((-1 : ℝ) ^ p * ℓμ : ℝ) : ℂ)) ≠ 0 := by
    refine mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    exact mul_ne_zero (zpow_ne_zero p (by norm_num)) hℓμ_ne
  have hquot := hg_slope.div hh_slope hlim_ne
  rw [div_self hlim_ne] at hquot
  refine hquot.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  refine Eventually.of_forall fun k hk ↦ ?_
  have hksub : (k - k₀ : ℝ) ≠ 0 := sub_ne_zero.mpr hk
  have hksub_c : ((k - k₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hksub
  change (((k - k₀)⁻¹ • g k) / ((k - k₀)⁻¹ • h k)) = leadTransmission μ ℓ ℓμ κ₀ k
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
    mul_div_mul_left _ _ (inv_ne_zero hksub_c)]
  rfl

/-- Resonant limit and direct value for opposite-parity pairs (`¬ Even (p - q)`): both at
$k = p\pi / \ell_\mu$ and in the limit $k' \to p\pi / \ell_\mu$, we have $t_\mu = 0$ (not $1$),
correcting the parity omission in `\eqref{Binary Transmission}`. -/
theorem tendsto_leadTransmission_resonant_opposite_parity {μ : ℕ} {ℓ ℓμ : ℝ}
    (hμ : μ ≠ 0) (hℓ : ℓ ≠ 0) (hℓμ : 0 < ℓμ) {p q : ℤ} (hpq : ¬ Even (p - q)) :
    leadTransmission μ ℓ ℓμ (resonantQuasiMomentum μ ℓ q) (resonantWaveNumber ℓμ p) = 0 ∧
    Tendsto (fun k : ℝ ↦ leadTransmission μ ℓ ℓμ (resonantQuasiMomentum μ ℓ q) k)
      (𝓝 (resonantWaveNumber ℓμ p)) (𝓝 0) := by
  set k₀ : ℝ := resonantWaveNumber ℓμ p
  set κ₀ : ℝ := resonantQuasiMomentum μ ℓ q
  have hℓμ_ne : ℓμ ≠ 0 := hℓμ.ne'
  have hk₀_mul : k₀ * ℓμ = (p : ℝ) * Real.pi := resonantWaveNumber_mul p hℓμ_ne
  have hcos_ne : Real.cos (κ₀ * (μ : ℝ) * ℓ) ≠ (-1 : ℝ) ^ p := by
    rw [resonantQuasiMomentum_mul hμ hℓ q, cos_int_mul_pi_eq]
    intro h
    exact hpq ((neg_one_zpow_eq_iff_even_sub p q).mp h.symm)
  obtain ⟨-, ht0, -⟩ := leadTransmission_eq_zero_of_resonant_ne hk₀_mul hcos_ne
  have hsin0 : Real.sin (k₀ * ℓμ) = 0 := by rw [hk₀_mul, sin_int_mul_pi_eq]
  have hcos_k₀ : Real.cos (k₀ * ℓμ) = (-1 : ℝ) ^ p := by rw [hk₀_mul, cos_int_mul_pi_eq]
  have hD0 : (Real.cos (κ₀ * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k₀ * ℓμ) : ℂ) +
      I * (Real.sin (k₀ * ℓμ) : ℂ) ≠ 0 := by
    rw [hsin0, hcos_k₀]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, ne_eq]
    rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero]
    exact sub_ne_zero.mpr hcos_ne
  have hcont_num : ContinuousAt (fun k : ℝ ↦ I * (Real.sin (k * ℓμ) : ℂ)) k₀ := by
    fun_prop
  have hcont_den : ContinuousAt
      (fun k : ℝ ↦ (Real.cos (κ₀ * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
        I * (Real.sin (k * ℓμ) : ℂ)) k₀ := by
    fun_prop
  have ht_cont : ContinuousAt (fun k : ℝ ↦ leadTransmission μ ℓ ℓμ κ₀ k) k₀ :=
    hcont_num.div hcont_den hD0
  refine ⟨ht0, ?_⟩
  rw [← ht0]
  exact ht_cont.tendsto

/-- Direct counterexample to the literal parity-unrestricted statement of
`\eqref{Binary Transmission}`: for $\mu = 4$, $\ell = 1$, $\ell_\mu = 3\pi$, $k = 1$ ($p = 3$ odd),
and $\kappa_y = 0$ ($q = 0$ even), all standing assumptions hold ($\mu > 1$, $\ell > 0$,
$\ell_\mu > 0$, $k > 0$, $k\ell_\mu = 3\pi$, $\kappa_y = \kappa_y^{(0)}$), yet $t_\mu = 0$ and
$\mathbf{S}_\mu = -I_2$ rather than $t_\mu = 1$. -/
theorem errata_eq_binary_transmission_parity_counterexample :
    let μ : ℕ := 4
    let ℓ : ℝ := 1
    let ℓμ : ℝ := 3 * Real.pi
    let p : ℤ := 3
    let q : ℤ := 0
    let k : ℝ := resonantWaveNumber ℓμ p
    let κy : ℝ := resonantQuasiMomentum μ ℓ q
    μ > 1 ∧ 0 < ℓ ∧ 0 < ℓμ ∧ 0 < k ∧
      k * ℓμ = (p : ℝ) * Real.pi ∧
      κy = (q : ℝ) * Real.pi / ((μ : ℝ) * ℓ) ∧
      leadTransmission μ ℓ ℓμ κy k = 0 ∧
      interfaceScatteringMatrix μ ℓ ℓμ κy k = -1 ∧
      Tendsto (fun k' : ℝ ↦ leadTransmission μ ℓ ℓμ κy k') (𝓝 k) (𝓝 0) := by
  have hℓμ_pos : 0 < 3 * Real.pi := by positivity
  have hk_eq : resonantWaveNumber (3 * Real.pi) 3 = 1 := by
    rw [resonantWaveNumber_def]
    push_cast
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hodd : ¬ Even ((3 : ℤ) - 0) := by decide
  obtain ⟨ht0, htend⟩ := tendsto_leadTransmission_resonant_opposite_parity
    (μ := 4) (ℓ := 1) (ℓμ := 3 * Real.pi) (by decide) one_ne_zero hℓμ_pos (p := 3) (q := 0) hodd
  have hcos_ne : Real.cos (resonantQuasiMomentum 4 1 0 * (4 : ℕ) * 1) ≠ (-1 : ℝ) ^ (3 : ℤ) := by
    rw [resonantQuasiMomentum_mul (by decide) one_ne_zero 0]
    norm_num
  have hmul : resonantWaveNumber (3 * Real.pi) 3 * (3 * Real.pi) = ((3 : ℤ) : ℝ) * Real.pi :=
    resonantWaveNumber_mul 3 hℓμ_pos.ne'
  obtain ⟨-, -, hS⟩ := leadTransmission_eq_zero_of_resonant_ne hmul hcos_ne
  refine ⟨by decide, one_pos, hℓμ_pos, by rw [hk_eq]; exact one_pos, hmul, rfl, ht0, hS, htend⟩

/-- Exact solution of the Kirchhoff--Neumann + Bloch boundary-value problem directly at a
same-parity resonance ($k\ell_\mu = p\pi$, $\kappa_y = q\pi/(\mu\ell)$, `Even (p - q)`), where
$\Omega = 0$: the coupled linear system does not constrain $b_d^{\mathrm{in}} - b_u^{\mathrm{in}}$,
forces complete unitary lead transmission $b_l^{\mathrm{out}} = b_r^{\mathrm{in}}$ and
$b_r^{\mathrm{out}} = b_l^{\mathrm{in}}$, and yields the $y$-periodic vertex values
`\eqref{Dirichlet Boundary Conditions 2}`. -/
theorem resonant_same_parity_kn_solution {μ : ℕ} {ℓ ℓμ : ℝ}
    (hμ : μ ≠ 0) (hℓ : ℓ ≠ 0) (hℓμ : ℓμ ≠ 0) {p q : ℤ} (hpq : Even (p - q))
    (bOut bIn : EdgeDir → ℂ) :
    let k : ℝ := resonantWaveNumber ℓμ p
    let κy : ℝ := resonantQuasiMomentum μ ℓ q
    (bOut = vertexScatteringMatrix *ᵥ bIn ∧
      bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut) ↔
    (bOut .l = bIn .r ∧
      bOut .r = bIn .l ∧
      bIn .u = (-1 : ℂ) ^ (p + q) * bOut .d ∧
      bIn .d = (-1 : ℂ) ^ (p + q) * bOut .u ∧
      bOut .d + bIn .d = bIn .l + bIn .r ∧
      bOut .u + bIn .u = bIn .l + bIn .r) := by
  set k : ℝ := resonantWaveNumber ℓμ p
  set κy : ℝ := resonantQuasiMomentum μ ℓ q
  have hk_mul : k * ℓμ = (p : ℝ) * Real.pi := resonantWaveNumber_mul p hℓμ
  have hκ_mul : κy * (μ : ℝ) * ℓ = (q : ℝ) * Real.pi := resonantQuasiMomentum_mul hμ hℓ q
  have hexp_k : exp (I * (k : ℂ) * (ℓμ : ℂ)) = (-1 : ℂ) ^ p := by
    have h1 : I * (k : ℂ) * (ℓμ : ℂ) = I * (((p : ℝ) * Real.pi : ℝ) : ℂ) := by
      have hk' : (k : ℂ) * (ℓμ : ℂ) = (((p : ℝ) * Real.pi : ℝ) : ℂ) := by
        exact_mod_cast hk_mul
      rw [mul_assoc, hk']
    rw [h1, exp_I_int_mul_pi_eq]
  have hexp_κp : exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) = (-1 : ℂ) ^ q := by
    have h1 : I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ) = I * (((q : ℝ) * Real.pi : ℝ) : ℂ) := by
      have hκ' : ((κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) = (((q : ℝ) * Real.pi : ℝ) : ℂ) := by
        exact_mod_cast hκ_mul
      calc I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)
        _ = I * ((κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) := by ring
        _ = I * (((q : ℝ) * Real.pi : ℝ) : ℂ) := by rw [hκ']
    rw [h1, exp_I_int_mul_pi_eq]
  have hexp_κm : exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) = (-1 : ℂ) ^ q := by
    have h1 : -I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ) = -I * (((q : ℝ) * Real.pi : ℝ) : ℂ) := by
      have hκ' : ((κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) = (((q : ℝ) * Real.pi : ℝ) : ℂ) := by
        exact_mod_cast hκ_mul
      calc -I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)
        _ = -I * ((κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) := by ring
        _ = -I * (((q : ℝ) * Real.pi : ℝ) : ℂ) := by rw [hκ']
    rw [h1, exp_neg_I_int_mul_pi_eq]
  have hsgn_eq : (-1 : ℂ) ^ (p + q) = 1 := by
    have hev : Even (p + q) := by
      have h2q : Even (2 * q) := even_two_mul q
      have hsum := hpq.add h2q
      have heq : (p - q) + 2 * q = p + q := by ring
      rwa [heq] at hsum
    exact hev.neg_one_zpow
  have hpq_sign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ q = (-1 : ℂ) ^ (p + q) := by
    rw [← zpow_add₀ (by norm_num)]
  have hbloch_eq : bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut ↔
      bIn .d = (-1 : ℂ) ^ (p + q) * bOut .u ∧ bIn .u = (-1 : ℂ) ^ (p + q) * bOut .d := by
    constructor
    · intro h
      have hl := congr_fun h .l
      have hr := congr_fun h .r
      simp only [bondBlock_l, bondBlock_r, bondBlochMatrix_ll, bondBlochMatrix_lr,
        bondBlochMatrix_rl, bondBlochMatrix_rr, Matrix.mulVec, dotProduct, sum_leadDir,
        zero_mul, zero_add, add_zero] at hl hr
      rw [hexp_k, hexp_κm, hpq_sign] at hl
      rw [hexp_k, hexp_κp, hpq_sign] at hr
      exact ⟨hl, hr⟩
    · rintro ⟨hd, hu⟩
      ext s; cases s
      · simp only [bondBlock_l, bondBlock_r, bondBlochMatrix_ll, bondBlochMatrix_lr,
          Matrix.mulVec, dotProduct, sum_leadDir, zero_mul, zero_add]
        rw [hexp_k, hexp_κm, hpq_sign]
        exact hd
      · simp only [bondBlock_l, bondBlock_r, bondBlochMatrix_rl, bondBlochMatrix_rr,
          Matrix.mulVec, dotProduct, sum_leadDir, zero_mul, add_zero]
        rw [hexp_k, hexp_κp, hpq_sign]
        exact hu
  dsimp only
  rw [vertexScattering_block_iff]
  rw [hbloch_eq]
  constructor
  · rintro ⟨⟨hlead, hbond⟩, hd, hu⟩
    have h1l := congr_fun hlead .l
    have h1r := congr_fun hlead .r
    have h2l := congr_fun hbond .l
    have h2r := congr_fun hbond .r
    simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
      diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_leadDir,
      reduceCtorEq, ↓reduceIte] at h1l h1r h2l h2r
    rw [hsgn_eq, one_mul] at hd hu
    have hsum : bOut .d + bOut .u = bIn .l + bIn .r := by
      linear_combination h2l + h2r
    have hdu : bIn .d + bIn .u = bIn .l + bIn .r := by
      rw [hd, hu, add_comm]
      exact hsum
    have hbout_l : bOut .l = bIn .r := by
      have hsub : bOut .l - bIn .r = 0 := by
        linear_combination h1l + (1 / 2 : ℂ) * hdu
      exact sub_eq_zero.mp hsub
    have hbout_r : bOut .r = bIn .l := by
      have hsub : bOut .r - bIn .l = 0 := by
        linear_combination h1r + (1 / 2 : ℂ) * hdu
      exact sub_eq_zero.mp hsub
    have hbd_sum : bOut .d + bIn .d = bIn .l + bIn .r := by
      calc bOut .d + bIn .d
        _ = (1 / 2 * bIn .l + 1 / 2 * bIn .r + (-(1 / 2) * bIn .d + 1 / 2 * bIn .u)) + bIn .d :=
          by rw [h2l]
        _ = (1 / 2 : ℂ) * (bIn .l + bIn .r) + (1 / 2 : ℂ) * (bIn .d + bIn .u) := by ring
        _ = bIn .l + bIn .r := by rw [hdu]; ring
    have hbu_sum : bOut .u + bIn .u = bIn .l + bIn .r := by
      calc bOut .u + bIn .u
        _ = (1 / 2 * bIn .l + 1 / 2 * bIn .r + (1 / 2 * bIn .d + -(1 / 2) * bIn .u)) + bIn .u :=
          by rw [h2r]
        _ = (1 / 2 : ℂ) * (bIn .l + bIn .r) + (1 / 2 : ℂ) * (bIn .d + bIn .u) := by ring
        _ = bIn .l + bIn .r := by rw [hdu]; ring
    refine ⟨hbout_l, hbout_r, ?_, ?_, hbd_sum, hbu_sum⟩
    · rw [hsgn_eq, one_mul]; exact hu
    · rw [hsgn_eq, one_mul]; exact hd
  · rintro ⟨hbout_l, hbout_r, hu, hd, hbd_sum, hbu_sum⟩
    rw [hsgn_eq, one_mul] at hu hd
    have hdu : bIn .d + bIn .u = bIn .l + bIn .r := by
      have hsum : bOut .d + bOut .u = bIn .d + bIn .u := by rw [hd, hu]; ring
      linear_combination (1 / 2 : ℂ) * hbd_sum + (1 / 2 : ℂ) * hbu_sum - (1 / 2 : ℂ) * hsum
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ext s; cases s
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_leadDir,
          reduceCtorEq, ↓reduceIte]
        rw [hbout_l]
        linear_combination -(1 / 2 : ℂ) * hdu
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_leadDir,
          reduceCtorEq, ↓reduceIte]
        rw [hbout_r]
        linear_combination -(1 / 2 : ℂ) * hdu
    · ext s; cases s
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_leadDir,
          reduceCtorEq, ↓reduceIte]
        linear_combination hbd_sum - (1 / 2 : ℂ) * hdu
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_leadDir,
          reduceCtorEq, ↓reduceIte]
        linear_combination hbu_sum - (1 / 2 : ℂ) * hdu
    · rw [hsgn_eq, one_mul]; exact hd
    · rw [hsgn_eq, one_mul]; exact hu

/-- Periodic vertex wave amplitudes on resonance (`\eqref{Dirichlet Boundary Conditions 2}`):
$\psi_{m,d}(0) = \psi_{m,u}(0) = e^{i\kappa_y m\ell}(b_l^{\mathrm{in}} + b_r^{\mathrm{in}})$
for every vertex $m \in \mathbb{Z}$. -/
theorem resonant_same_parity_bond_vertex_values {μ : ℕ} {ℓ ℓμ : ℝ}
    (hμ : μ ≠ 0) (hℓ : ℓ ≠ 0) (hℓμ : ℓμ ≠ 0) {p q : ℤ} (hpq : Even (p - q))
    {bOut bIn : EdgeDir → ℂ}
    (hvert : bOut = vertexScatteringMatrix *ᵥ bIn)
    (hbloch : bondBlock bIn =
      bondBlochMatrix μ ℓ ℓμ (resonantQuasiMomentum μ ℓ q) (resonantWaveNumber ℓμ p) *ᵥ
        bondBlock bOut)
    (m : ℤ) :
    let κy : ℝ := resonantQuasiMomentum μ ℓ q
    let k : ℝ := resonantWaveNumber ℓμ p
    edgeWave ℓ κy k (bOut .d) (bIn .d) m 0 =
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * (bIn .l + bIn .r) ∧
    edgeWave ℓ κy k (bOut .u) (bIn .u) m 0 =
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * (bIn .l + bIn .r) := by
  obtain ⟨-, -, -, -, hbd, hbu⟩ :=
    (resonant_same_parity_kn_solution hμ hℓ hℓμ hpq bOut bIn).mp ⟨hvert, hbloch⟩
  simp only [edgeWave_zero, hbd, hbu, and_self]

/-! ### 4. Section 4 Frequency Scaling, Non-Diffractive Grating Regime, and Realizations -/

/-- Exact linear scaling of the longitudinal resonance wavenumbers under uniform length rescaling
$(ℓ', ℓ_\mu') = (\lambda ℓ, \lambda ℓ_\mu)$:
$k^{(p)}(\lambda \ell_\mu) = k^{(p)}(\ell_\mu)/\lambda$. -/
theorem resonant_frequency_scaling {ℓμ lam : ℝ} (p : ℤ) :
    resonantWaveNumber (lam * ℓμ) p = resonantWaveNumber ℓμ p / lam := by
  rw [resonantWaveNumber_def, resonantWaveNumber_def, div_div, mul_comm lam ℓμ]

/-- Higher-order grating diffraction tangential wavenumbers $\kappa_y + 2\pi n / \ell$ for
diffraction order $n \in \mathbb{Z}$. -/
noncomputable def gratingDiffractionOrderMomenta (ℓ κy : ℝ) (n : ℤ) : ℝ :=
  κy + 2 * (n : ℝ) * Real.pi / ℓ

lemma gratingDiffractionOrderMomenta_def (ℓ κy : ℝ) (n : ℤ) :
    gratingDiffractionOrderMomenta ℓ κy n = κy + 2 * (n : ℝ) * Real.pi / ℓ := rfl

/-- Non-diffractive grating separation (`\label{sec: Environment}`): for $k < \pi / \ell$
(below the first Wood/Rayleigh diffraction threshold so every nonzero diffraction order $n \neq 0$
with $|\kappa_y| \le k$ is evanescent, i.e., $|\kappa_y + 2\pi n/\ell| > k$), each
$\kappa_y^{(q)}$ satisfies $|\kappa_y^{(q)} + 2\pi n/\ell| > k$ whenever
$|\kappa_y^{(q)}| \le k$. -/
theorem gratingOrder_evanescent_of_subwavelength {ℓ k κy : ℝ} (hℓ : 0 < ℓ)
    (hsub : k < Real.pi / ℓ) (hκ : |κy| ≤ k) {n : ℤ} (hn : n ≠ 0) :
    k < |gratingDiffractionOrderMomenta ℓ κy n| := by
  rw [gratingDiffractionOrderMomenta_def]
  have h1abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hpos2 : 0 ≤ 2 * Real.pi / ℓ := by positivity
  have hstep : 2 * Real.pi / ℓ ≤ |2 * (n : ℝ) * Real.pi / ℓ| := by
    rw [show 2 * (n : ℝ) * Real.pi / ℓ = (n : ℝ) * (2 * Real.pi / ℓ) by ring,
      abs_mul, abs_of_nonneg hpos2]
    nlinarith
  have htri : |2 * (n : ℝ) * Real.pi / ℓ| - |κy| ≤ |κy + 2 * (n : ℝ) * Real.pi / ℓ| := by
    have h := abs_sub_abs_le_abs_sub (2 * (n : ℝ) * Real.pi / ℓ) (-κy)
    simpa [sub_neg_eq_add, add_comm] using h
  have h2pi : 2 * Real.pi / ℓ = 2 * (Real.pi / ℓ) := by ring
  linarith

/-- Non-diffractive separation from higher grating orders (`\kappa_y^{(q)}`): for any $n \neq 0$,
any resonant tangential wavevector $\kappa_y^{(q)}$ is strictly separated from its nonzero grating
orders $\kappa_y^{(q)} + 2\pi n / \ell$. -/
theorem gratingOrder_sub_resonant_ne_zero (μ : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℤ) {n : ℤ}
    (hn : n ≠ 0) :
    gratingDiffractionOrderMomenta ℓ (resonantQuasiMomentum μ ℓ q) n ≠
      resonantQuasiMomentum μ ℓ q := by
  rw [gratingDiffractionOrderMomenta_def]
  have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hdiff : 2 * (n : ℝ) * Real.pi / ℓ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn_r) Real.pi_ne_zero) hℓ.ne'
  intro heq
  apply hdiff
  linarith

/-- Joint non-vacuity and Figure 1(b)(i) / Section 4 realization (off resonance): for
$\mu = 4$, $\ell = 1$, $\ell_\mu = 3\pi$, $k = 1$, and $\kappa_y = 1/2$, the metric graph
`bnnFilterGraph 4 (3π)` has vertex degree $4$ everywhere, `filterField` satisfies the Helmholtz ODE
on every edge, Kirchhoff--Neumann vertex conditions and Bloch propagation hold jointly for nonzero
incident amplitude $(b_l^{\mathrm{in}}, b_r^{\mathrm{in}}) = (1, 0)$, giving $\mathbf{S}_4 \in U(2)$
with $t_4 \neq 1$, $R > 0$, and $T + R = 1$. -/
theorem example_mu4_three_pi_off_resonance :
    let μ : ℕ := 4
    let ℓ : ℝ := 1
    let ℓμ : ℝ := 3 * Real.pi
    let k : ℝ := 1
    let κy : ℝ := 1 / 2
    let hℓμ : 0 < ℓμ := by positivity
    (∀ m : ℤ, (bnnFilterGraph μ ℓμ hℓμ).vertexDegree m = 4) ∧
    resonanceDenom μ ℓ ℓμ κy k ≠ 0 ∧
    leadTransmission μ ℓ ℓμ κy k ≠ 1 ∧
    ‖leadTransmission μ ℓ ℓμ κy k‖ ^ 2 + ‖leadTransmission μ ℓ ℓμ κy k - 1‖ ^ 2 = 1 ∧
    interfaceScatteringMatrix μ ℓ ℓμ κy k ∈ Matrix.unitaryGroup LeadDir ℂ ∧
    ∃ bOut bIn : EdgeDir → ℂ,
      bIn .l = 1 ∧ bIn .r = 0 ∧
      IsKirchhoffNeumann ℓ κy k bOut bIn ∧
      bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut ∧
      leadBlock bOut = interfaceScatteringMatrix μ ℓ ℓμ κy k *ᵥ leadBlock bIn ∧
      (∀ e z, deriv (deriv (edgeWave ℓ κy k (bOut e) (bIn e) 0)) z +
        ((k : ℂ) ^ 2) * edgeWave ℓ κy k (bOut e) (bIn e) 0 z = 0) := by
  have hℓμ : 0 < 3 * Real.pi := by positivity
  have hcos_ne : Real.cos ((1 / 2 : ℝ) * (4 : ℕ) * 1) ≠ (-1 : ℝ) ^ (3 : ℤ) := by
    have h2 : (1 / 2 : ℝ) * (4 : ℕ) * 1 = 2 := by norm_num
    rw [h2]
    have hcos_lt : -1 < Real.cos 2 := by
      have h2pi : 2 < Real.pi := by linarith [Real.pi_gt_three]
      have hm := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt (by positivity : 0 < (2 : ℝ)))
        (le_refl Real.pi) h2pi
      simpa [Real.cos_pi] using hm
    norm_num; linarith
  have hk_mul : (1 : ℝ) * (3 * Real.pi) = ((3 : ℤ) : ℝ) * Real.pi := by norm_num
  obtain ⟨hΩ, ht0, -⟩ := leadTransmission_eq_zero_of_resonant_ne hk_mul hcos_ne
  let bInLead : LeadDir → ℂ := fun | .l => 1 | .r => 0
  let bInBond : LeadDir → ℂ := leadToBondCoupling 4 1 (3 * Real.pi) (1 / 2) 1 *ᵥ bInLead
  let bIn : EdgeDir → ℂ := assembleBlocks bInLead bInBond
  let bOutLead : LeadDir → ℂ := interfaceScatteringMatrix 4 1 (3 * Real.pi) (1 / 2) 1 *ᵥ bInLead
  let bOutBond : LeadDir → ℂ :=
    offDiagBlockMatrix *ᵥ bInLead + diagBlockMatrix *ᵥ bInBond
  let bOut : EdgeDir → ℂ := assembleBlocks bOutLead bOutBond
  have helim : bOut = vertexScatteringMatrix *ᵥ bIn ∧
      bondBlock bIn = bondBlochMatrix 4 1 (3 * Real.pi) (1 / 2) 1 *ᵥ bondBlock bOut := by
    refine (bnn_elimination_scattering hΩ bOut bIn).mpr ⟨?_, ?_, ?_⟩
    · simp [bIn, bInBond]
    · simp [bOut, bIn, bOutLead]
    · simp [bOut, bIn, bOutBond, bInBond]
  have hne1 : leadTransmission 4 1 (3 * Real.pi) (1 / 2) 1 ≠ 1 := by
    rw [ht0]; norm_num
  refine ⟨fun m ↦ bnnFilterGraph_vertexDegree 4 (3 * Real.pi) hℓμ m, hΩ, hne1,
    transmittance_add_reflectance_eq_one hΩ,
    interfaceScatteringMatrix_mem_unitaryGroup hΩ, bOut, bIn, rfl, rfl,
    (isKirchhoffNeumann_iff_mulVec one_ne_zero bOut bIn).mpr helim.1, helim.2,
    by simp [bOut, bIn, bOutLead], fun e z ↦ edgeWave_helmholtz 1 (1 / 2) 1 (bOut e) (bIn e) 0 z⟩

/-- Joint non-vacuity and Figure 1(b)(ii) / Section 4 realization (on resonance): for
$\mu = 4$, $\ell = 1$, $\ell_\mu = 3\pi$, $k = 1$ ($p = 3$), and $\kappa_y = \pi/4$ ($q = 1$),
$p$ and $q$ share odd parity (`Even (3 - 1)`), so $t_4(k') \to 1$ as $k' \to 1$ ($k' \neq 1$),
and for incident wave $(b_l^{\mathrm{in}}, b_r^{\mathrm{in}}) = (1, 0)$ there exists a genuine
Kirchhoff--Neumann + Bloch edge solution achieving full transmission $b_r^{\mathrm{out}} = 1$,
$b_l^{\mathrm{out}} = 0$ and the $y$-periodic vertex amplitude
$\psi_{m,d}(0) = \psi_{m,u}(0) = e^{i(\pi/4)m}$. -/
theorem example_mu4_three_pi_on_resonance :
    let μ : ℕ := 4
    let ℓ : ℝ := 1
    let ℓμ : ℝ := 3 * Real.pi
    let k : ℝ := 1
    let κy : ℝ := Real.pi / 4
    let hℓμ : 0 < ℓμ := by positivity
    (∀ m : ℤ, (bnnFilterGraph μ ℓμ hℓμ).vertexDegree m = 4) ∧
    Tendsto (fun k' : ℝ ↦ leadTransmission μ ℓ ℓμ κy k') (𝓝[≠] k) (𝓝 1) ∧
    ∃ bOut bIn : EdgeDir → ℂ,
      bIn .l = 1 ∧ bIn .r = 0 ∧
      bOut .l = 0 ∧ bOut .r = 1 ∧
      IsKirchhoffNeumann ℓ κy k bOut bIn ∧
      bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut ∧
      (∀ m : ℤ,
        edgeWave ℓ κy k (bOut .d) (bIn .d) m 0 =
          exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) ∧
        edgeWave ℓ κy k (bOut .u) (bIn .u) m 0 =
          exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ))) ∧
      (∀ e z, deriv (deriv (edgeWave ℓ κy k (bOut e) (bIn e) 0)) z +
        ((k : ℂ) ^ 2) * edgeWave ℓ κy k (bOut e) (bIn e) 0 z = 0) := by
  have hℓμ : 0 < 3 * Real.pi := by positivity
  have hk_res : resonantWaveNumber (3 * Real.pi) 3 = 1 := by
    rw [resonantWaveNumber_def]; push_cast
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hκ_res : resonantQuasiMomentum 4 1 1 = Real.pi / 4 := by
    rw [resonantQuasiMomentum_def]; push_cast; ring
  have hpq : Even ((3 : ℤ) - 1) := by decide
  have htend : Tendsto (fun k' : ℝ ↦ leadTransmission 4 1 (3 * Real.pi) (Real.pi / 4) k')
      (𝓝[≠] 1) (𝓝 1) := by
    simpa [hk_res, hκ_res] using
      tendsto_leadTransmission_resonant_same_parity (μ := 4) (ℓ := 1) (ℓμ := 3 * Real.pi)
        (by decide) one_ne_zero hℓμ hpq
  let bIn : EdgeDir → ℂ := fun
    | .l => 1
    | .r => 0
    | .d => 1
    | .u => 0
  let bOut : EdgeDir → ℂ := fun
    | .l => 0
    | .r => 1
    | .d => 0
    | .u => 1
  have hev_add : (-1 : ℂ) ^ ((3 : ℤ) + 1) = 1 := by norm_num
  have hsol : bOut = vertexScatteringMatrix *ᵥ bIn ∧
      bondBlock bIn = bondBlochMatrix 4 1 (3 * Real.pi) (Real.pi / 4) 1 *ᵥ bondBlock bOut := by
    have hsol' : bOut = vertexScatteringMatrix *ᵥ bIn ∧
        bondBlock bIn = bondBlochMatrix 4 1 (3 * Real.pi)
          (resonantQuasiMomentum 4 1 1) (resonantWaveNumber (3 * Real.pi) 3) *ᵥ
          bondBlock bOut := by
      refine (resonant_same_parity_kn_solution (μ := 4) (ℓ := 1) (ℓμ := 3 * Real.pi)
        (by decide) one_ne_zero hℓμ.ne' hpq bOut bIn).mpr ?_
      simp [bIn, bOut]
      norm_num
    simpa [hk_res, hκ_res] using hsol'
  have hverts := resonant_same_parity_bond_vertex_values (μ := 4) (ℓ := 1) (ℓμ := 3 * Real.pi)
    (by decide) one_ne_zero hℓμ.ne' hpq
    hsol.1 (by simpa [hk_res, hκ_res] using hsol.2)
  refine ⟨fun m ↦ bnnFilterGraph_vertexDegree 4 (3 * Real.pi) hℓμ m, htend, bOut, bIn,
    rfl, rfl, rfl, rfl, (isKirchhoffNeumann_iff_mulVec one_ne_zero bOut bIn).mpr hsol.1,
    hsol.2, fun m ↦ ?_, fun e z ↦ edgeWave_helmholtz 1 (Real.pi / 4) 1 (bOut e) (bIn e) 0 z⟩
  have hm := hverts m
  simpa [hk_res, hκ_res, bIn] using hm

end Papers.arxiv_2410_17329
