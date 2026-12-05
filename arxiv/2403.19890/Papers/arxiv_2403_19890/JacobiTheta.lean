module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd Jacobi Theta Function and Chiral TBG-2 Bloch Factor

This module constructs the triangular lattice parameter `ω = e^{2π i / 3}`, the associated nome
`q = e^{2π i ω}`, the odd Jacobi theta function `θ₁(z, ω)` via `TauCeti.qTheta`, and the explicit
meromorphic Bloch factor `F_k(r)` appearing in the proof of Theorem 1 (`thm:tbg-2`, equation
`eq:identity`) for magic-angle chiral twisted bilayer graphene (TBG-2).

## Main declarations

- `Papers.arxiv_2403_19890.omega`, `Papers.arxiv_2403_19890.qOmega`: the primitive cube root
  of unity `ω = e^{2π i / 3}` and nome `q = e^{2π i ω}` with `‖q‖ = e^{-π √3} < 1`.
- `Papers.arxiv_2403_19890.real_add_mul_omega_eq_zero_iff`,
  `Papers.arxiv_2403_19890.norm_real_add_mul_omega_ge`: `ℝ`-linear independence and sharp norm
  lower bound for `a + b ω`.
- `Papers.arxiv_2403_19890.theta1`: odd Jacobi theta function `θ₁(z, ω)`, with oddness
  (`theta1_neg`), lattice quasi-periodicity (`theta1_add_one`, `theta1_add_omega`,
  `theta1_add_int`), exact zero locus `ℤ + ℤ ω` (`theta1_eq_zero_iff`), holomorphy
  (`differentiable_theta1`), and simple zero at `0` (`hasDerivAt_theta1_zero`,
  `deriv_theta1_zero_ne_zero`, `tendsto_theta1_div_id`).
- `Papers.arxiv_2403_19890.rCoord`, `Papers.arxiv_2403_19890.kCoord`,
  `Papers.arxiv_2403_19890.tbgFactor`: real-space and momentum-space lattice coordinates and the
  chiral TBG-2 Bloch factor `F_k(r)`, including exact correspondence with `eq:identity`
  (`tbgFactor_exponent_eq`, `tbgFactor_eq_paper_formula`), zero location
  `r = (4π / (3√3)) (k₂, -k₁)ᵀ` (`rCoord_zero_location`), unit-cell periodicity
  (`tbgFactor_periodic_left`, `tbgFactor_periodic_right`), reflection symmetry `F_{-k}(-r) = F_k(r)`
  (`tbgFactor_neg`), exact zeros (`tbgFactor_zero_iff`), and reciprocal-lattice shift law
  (`tbgFactor_shift_k`).

## Source correspondence

Formalizes the analytic identities for `θ` and `F_k(r)` in Section 5.1 (proof of Theorem 1,
`thm:tbg-2`, equation `eq:identity`, and reflection/zero properties) of `arXiv:2403.19890v1`.

## Formalization Notes

None in the theta-function and Bloch-factor identities formalized in this module.
-/

public section

namespace Papers.arxiv_2403_19890

section TriangularLattice

/-- The primitive cube root of unity `ω = e^{2π i / 3}` defining the triangular moiré lattice. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Unfolding lemma for `omega`. -/
theorem omega_def : omega = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl

private theorem omega_eq_exp_ofReal_mul_I :
    omega = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [omega_def]
  congr 1
  push_cast
  ring

/-- The real part of `ω = e^{2π i / 3}` is `-1 / 2`. -/
theorem omega_re : omega.re = -(1 / 2 : ℝ) := by
  rw [omega_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The imaginary part of `ω = e^{2π i / 3}` is `√3 / 2`. -/
theorem omega_im : omega.im = Real.sqrt 3 / 2 := by
  rw [omega_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_im,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The lattice parameter `ω` lies in the upper half-plane. -/
theorem omega_im_pos : 0 < omega.im := by
  rw [omega_im]
  positivity

/-- `ω` satisfies the cyclotomic equation `ω² + ω + 1 = 0`. -/
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, sq, Complex.mul_re,
      omega_re, omega_im]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, sq, Complex.mul_im,
      omega_re, omega_im]
    ring

/-- `ω` is a cube root of unity: `ω³ = 1`. -/
theorem omega_pow_three : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq_add_omega_add_one

/-- `ω` satisfies `ω * conj ω = 1`. -/
theorem omega_mul_conj : omega * star omega = 1 := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, omega_re, omega_im]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_im, omega_re, omega_im]
    ring

/-- `ω` has unit modulus: `‖ω‖ = 1`. -/
theorem norm_omega : ‖omega‖ = 1 := by
  rw [omega_eq_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

/-- `ω` is nonzero. -/
theorem omega_ne_zero : omega ≠ 0 := by
  rw [omega_def]
  exact Complex.exp_ne_zero _

/-- The nome `q = e^{2π i ω}` associated with `ω = e^{2π i / 3}`. -/
noncomputable def qOmega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * omega)

/-- Unfolding lemma for `qOmega`. -/
theorem qOmega_def : qOmega = Complex.exp (2 * Real.pi * Complex.I * omega) := by rfl

/-- The modulus of the nome `q = e^{2π i ω}` is `e^{-π √3}`. -/
theorem norm_qOmega : ‖qOmega‖ = Real.exp (-Real.pi * Real.sqrt 3) := by
  rw [qOmega_def, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, omega_re, omega_im]
  ring

/-- The nome `q = e^{2π i ω}` lies strictly inside the open unit disk. -/
theorem norm_qOmega_lt_one : ‖qOmega‖ < 1 := by
  rw [norm_qOmega, Real.exp_lt_one_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt 3 := by positivity
  nlinarith

/-- The nome `q = e^{2π i ω}` is nonzero. -/
theorem qOmega_ne_zero : qOmega ≠ 0 := by
  rw [qOmega_def]
  exact Complex.exp_ne_zero _

/-- Real linear independence of `1` and `ω` in `ℂ`. -/
theorem real_add_mul_omega_eq_zero_iff (a b : ℝ) :
    (a : ℂ) + (b : ℂ) * omega = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.zero_im, omega_im] at him
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.zero_re, omega_re] at hre
    have hsq : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hb : b = 0 := (mul_eq_zero.mp (by linarith : b * (Real.sqrt 3 / 2) = 0)).resolve_right hsq
    exact ⟨by subst hb; linarith, hb⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Sharp lower bound `(√3 / 2) * max |a| |b| ≤ ‖a + b ω‖` for all `a, b : ℝ`. -/
theorem norm_real_add_mul_omega_ge (a b : ℝ) :
    (Real.sqrt 3 / 2) * max |a| |b| ≤ ‖(a : ℂ) + (b : ℂ) * omega‖ := by
  have hnorm_sq : ‖(a : ℂ) + (b : ℂ) * omega‖ ^ 2 = a ^ 2 - a * b + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, omega_re, omega_im]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hsq_le : ((Real.sqrt 3 / 2) * max |a| |b|) ^ 2 ≤ ‖(a : ℂ) + (b : ℂ) * omega‖ ^ 2 := by
    rw [hnorm_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    have hmax : (max |a| |b|) ^ 2 = max (a ^ 2) (b ^ 2) := by
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h, max_eq_right (sq_le_sq.mpr h), sq_abs]
      · rw [max_eq_left h, max_eq_left (sq_le_sq.mpr h), sq_abs]
    rw [hmax]
    rcases le_total (a ^ 2) (b ^ 2) with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (a - b / 2)]
    · rw [max_eq_left h]; nlinarith [sq_nonneg (b - a / 2)]
  have hnonneg : 0 ≤ (Real.sqrt 3 / 2) * max |a| |b| := by positivity
  nlinarith [sq_nonneg (‖(a : ℂ) + (b : ℂ) * omega‖ - (Real.sqrt 3 / 2) * max |a| |b|),
    norm_nonneg ((a : ℂ) + (b : ℂ) * omega)]

end TriangularLattice

section OddJacobiTheta

/-- Inversion identity for the `q`-theta product: `θ_q(w⁻¹) = -w⁻¹ θ_q(w)` for `‖q‖ < 1` and
`w ≠ 0`. -/
theorem qTheta_inv {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    TauCeti.qTheta q w⁻¹ = -w⁻¹ * TauCeti.qTheta q w := by
  have h1 : 1 - w⁻¹ = -w⁻¹ * (1 - w) := by field_simp; ring
  rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w⁻¹, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w,
    inv_inv, h1, mul_assoc, mul_comm (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹))]

/-- The odd Jacobi theta function `θ₁(z, ω)` (normalized up to a nonzero `z`-independent constant)
defined via `TauCeti.qTheta` at nome `q = e^{2π i ω}`. -/
noncomputable def theta1 (z : ℂ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * z) *
    TauCeti.qTheta qOmega (Complex.exp (2 * Real.pi * Complex.I * z))

/-- Unfolding lemma for `theta1`. -/
theorem theta1_def (z : ℂ) :
    theta1 z = Complex.exp (-Real.pi * Complex.I * z) *
      TauCeti.qTheta qOmega (Complex.exp (2 * Real.pi * Complex.I * z)) := by rfl

/-- The odd Jacobi theta function vanishes at `0`. -/
@[simp]
theorem theta1_zero : theta1 0 = 0 := by
  simp [theta1_def]

/-- Oddness of `θ₁`: `θ₁(-z) = -θ₁(z)`. -/
theorem theta1_neg (z : ℂ) : theta1 (-z) = -theta1 z := by
  rw [theta1_def, theta1_def]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * -z) =
      (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hpref : Complex.exp (-Real.pi * Complex.I * -z) *
      -(Complex.exp (2 * Real.pi * Complex.I * z))⁻¹ =
      -Complex.exp (-Real.pi * Complex.I * z) := by
    rw [mul_neg, ← Complex.exp_neg, ← Complex.exp_add]; congr 2; ring
  rw [hexp, qTheta_inv norm_qOmega_lt_one (Complex.exp_ne_zero _)]
  linear_combination TauCeti.qTheta qOmega (Complex.exp (2 * Real.pi * Complex.I * z)) * hpref

/-- Anti-periodicity of `θ₁` under real unit shifts: `θ₁(z + 1) = -θ₁(z)`. -/
theorem theta1_add_one (z : ℂ) : theta1 (z + 1) = -theta1 z := by
  rw [theta1_def, theta1_def]
  have h1 : Complex.exp (-Real.pi * Complex.I * (z + 1)) =
      -Complex.exp (-Real.pi * Complex.I * z) := by
    rw [show -Real.pi * Complex.I * (z + 1) = -Real.pi * Complex.I * z + -(Real.pi * Complex.I)
      by ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (z + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [show 2 * Real.pi * Complex.I * (z + 1) =
      2 * Real.pi * Complex.I * z + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h1, h2, neg_mul]

/-- Anti-periodicity of `θ₁` under negative real unit shifts: `θ₁(z - 1) = -θ₁(z)`. -/
theorem theta1_sub_one (z : ℂ) : theta1 (z - 1) = -theta1 z := by
  have h := theta1_add_one (z - 1)
  rw [sub_add_cancel] at h
  linear_combination h

/-- Quasi-periodicity of `θ₁` under shifts by `ω`:
`θ₁(z + ω) = -e^{-π i (2z + ω)} θ₁(z)`. -/
theorem theta1_add_omega (z : ℂ) :
    theta1 (z + omega) = -Complex.exp (-Real.pi * Complex.I * (2 * z + omega)) * theta1 z := by
  rw [theta1_def, theta1_def]
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (z + omega)) =
      qOmega * Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [qOmega_def, ← Complex.exp_add]; congr 1; ring
  have hpref : Complex.exp (-Real.pi * Complex.I * (z + omega)) *
      -(Complex.exp (2 * Real.pi * Complex.I * z))⁻¹ =
      -Complex.exp (-Real.pi * Complex.I * (2 * z + omega)) *
        Complex.exp (-Real.pi * Complex.I * z) := by
    rw [mul_neg, neg_mul (Complex.exp _), ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  rw [h2, TauCeti.qTheta_mul_left norm_qOmega_lt_one qOmega_ne_zero (Complex.exp_ne_zero _)]
  linear_combination TauCeti.qTheta qOmega (Complex.exp (2 * Real.pi * Complex.I * z)) * hpref

/-- Quasi-periodicity of `θ₁` under shifts by `-ω`:
`θ₁(z - ω) = -e^{π i (2z - ω)} θ₁(z)`. -/
theorem theta1_sub_omega (z : ℂ) :
    theta1 (z - omega) = -Complex.exp (Real.pi * Complex.I * (2 * z - omega)) * theta1 z := by
  have h := theta1_add_omega (z - omega)
  rw [sub_add_cancel] at h
  have hmul : -Complex.exp (Real.pi * Complex.I * (2 * z - omega)) *
      -Complex.exp (-Real.pi * Complex.I * (2 * (z - omega) + omega)) = 1 := by
    rw [neg_mul_neg, ← Complex.exp_add,
      show Real.pi * Complex.I * (2 * z - omega) +
        -Real.pi * Complex.I * (2 * (z - omega) + omega) = 0 by ring, Complex.exp_zero]
  rw [← one_mul (theta1 (z - omega)), ← hmul, mul_assoc, ← h]

private theorem theta1_add_int_one (z : ℂ) (m : ℤ) :
    theta1 (z + (m : ℂ)) = (-1 : ℂ) ^ m * theta1 z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, theta1_add_one, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    rw [← add_sub_assoc, theta1_sub_one, ih, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    norm_num

private theorem theta1_add_int_omega (z : ℂ) (n : ℤ) :
    theta1 (z + (n : ℂ) * omega) =
      (-1 : ℂ) ^ n *
        Complex.exp (-Real.pi * Complex.I * (2 * (n : ℂ) * z + (n : ℂ) ^ 2 * omega)) *
        theta1 z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + ((k : ℂ) + 1) * omega = (z + (k : ℂ) * omega) + omega by ring,
      theta1_add_omega, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hexp : Complex.exp (-Real.pi * Complex.I * (2 * (z + (k : ℂ) * omega) + omega)) *
        Complex.exp (-Real.pi * Complex.I * (2 * (k : ℂ) * z + (k : ℂ) ^ 2 * omega)) =
        Complex.exp (-Real.pi * Complex.I *
          (2 * ((k : ℂ) + 1) * z + ((k : ℂ) + 1) ^ 2 * omega)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -((-1 : ℂ) ^ (k : ℤ) * theta1 z) * hexp
  | pred k ih =>
    push_cast at ih ⊢
    rw [show z + (-(k : ℂ) - 1) * omega = (z + -(k : ℂ) * omega) - omega by ring,
      theta1_sub_omega, ih, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show (-1 : ℂ)⁻¹ = -1 by norm_num]
    have hexp : Complex.exp (Real.pi * Complex.I * (2 * (z + -(k : ℂ) * omega) - omega)) *
        Complex.exp (-Real.pi * Complex.I * (2 * -(k : ℂ) * z + (-(k : ℂ)) ^ 2 * omega)) =
        Complex.exp (-Real.pi * Complex.I *
          (2 * (-(k : ℂ) - 1) * z + (-(k : ℂ) - 1) ^ 2 * omega)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -((-1 : ℂ) ^ (-(k : ℤ)) * theta1 z) * hexp

/-- General lattice quasi-periodicity of `θ₁` under shifts by `m + n ω` (`m, n ∈ ℤ`). -/
theorem theta1_add_int (z : ℂ) (m n : ℤ) :
    theta1 (z + (m : ℂ) + (n : ℂ) * omega) =
      (-1 : ℂ) ^ (m + n) *
        Complex.exp (-Real.pi * Complex.I * (2 * (n : ℂ) * z + (n : ℂ) ^ 2 * omega)) *
        theta1 z := by
  rw [add_right_comm, theta1_add_int_one, theta1_add_int_omega,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  ring

/-- The zero locus of `θ₁` in `ℂ` is precisely the triangular lattice `ℤ + ℤ ω`. -/
theorem theta1_eq_zero_iff (z : ℂ) :
    theta1 z = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * omega := by
  constructor
  · intro hz
    rw [theta1_def] at hz
    have hq : TauCeti.qTheta qOmega (Complex.exp (2 * Real.pi * Complex.I * z)) = 0 :=
      (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
    have hex : ∃ n : ℤ, Complex.exp (2 * Real.pi * Complex.I * z) = qOmega ^ n := by
      by_contra h
      push Not at h
      exact TauCeti.qTheta_ne_zero norm_qOmega_lt_one h hq
    obtain ⟨n, hn⟩ := hex
    rw [qOmega_def, ← Complex.exp_int_mul] at hn
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hn
    refine ⟨m, n, ?_⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    apply mul_left_cancel₀ h2piI
    linear_combination hm
  · rintro ⟨m, n, rfl⟩
    have h := theta1_add_int 0 m n
    simp only [zero_add, theta1_zero, mul_zero] at h
    exact h

/-- For real lattice coordinates `(t₁, t₂) ∈ ℝ²`, `θ₁(t₁ + t₂ ω) = 0` iff `(t₁, t₂) ∈ ℤ²`. -/
theorem theta1_real_eq_zero_iff (t₁ t₂ : ℝ) :
    theta1 ((t₁ : ℂ) + (t₂ : ℂ) * omega) = 0 ↔ ∃ m n : ℤ, t₁ = m ∧ t₂ = n := by
  rw [theta1_eq_zero_iff]
  constructor
  · rintro ⟨m, n, h⟩
    have h0 : ((t₁ - m : ℝ) : ℂ) + ((t₂ - n : ℝ) : ℂ) * omega = 0 := by
      push_cast; linear_combination h
    obtain ⟨h1, h2⟩ := (real_add_mul_omega_eq_zero_iff (t₁ - m) (t₂ - n)).mp h0
    exact ⟨m, n, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · rintro ⟨m, n, rfl, rfl⟩
    exact ⟨m, n, by push_cast; rfl⟩

/-- `θ₁` is entire on `ℂ`. -/
theorem differentiable_theta1 : Differentiable ℂ theta1 := by
  have h1 : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-Real.pi * Complex.I * z) := by fun_prop
  exact h1.mul (TauCeti.differentiable_qTheta_exp norm_qOmega_lt_one)

/-- `θ₁` is continuous on `ℂ`. -/
theorem continuous_theta1 : Continuous theta1 :=
  differentiable_theta1.continuous

/-- The derivative of `θ₁` at `0` is `-2π i (∏_{n ≥ 1} (1 - qⁿ))²`. -/
theorem hasDerivAt_theta1_zero :
    HasDerivAt theta1 (-(2 * Real.pi * Complex.I) * (∏' n : ℕ, (1 - qOmega ^ (n + 1))) ^ 2) 0 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Real.pi * Complex.I * z))
      (-Real.pi * Complex.I) 0 := by
    simpa [id] using ((hasDerivAt_id (0 : ℂ)).const_mul (-Real.pi * Complex.I)).cexp
  have hmul := h1.mul (TauCeti.hasDerivAt_qTheta_exp_zero norm_qOmega_lt_one)
  convert hmul using 1
  · funext z; rfl
  · simp

/-- `θ₁` has a simple zero at `0`: `θ₁'(0) ≠ 0`. -/
theorem deriv_theta1_zero_ne_zero : deriv theta1 0 ≠ 0 := by
  rw [hasDerivAt_theta1_zero.deriv]
  refine mul_ne_zero ?_ (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero norm_qOmega_lt_one))
  exact neg_ne_zero.mpr <|
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero

/-- Limit of the difference quotient `θ₁(z) / z → θ₁'(0)` as `z → 0` in `ℂ \ {0}`. -/
theorem tendsto_theta1_div_id :
    Filter.Tendsto (fun z : ℂ ↦ theta1 z / z) (nhdsWithin 0 {0}ᶜ) (nhds (deriv theta1 0)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (differentiable_theta1 0).hasDerivAt
  refine h.congr fun z ↦ ?_
  simp [theta1_zero, div_eq_inv_mul]

/-- Limit `z / θ₁(z) → θ₁'(0)⁻¹` as `z → 0` in `ℂ \ {0}`. -/
theorem tendsto_id_div_theta1 :
    Filter.Tendsto (fun z : ℂ ↦ z / theta1 z) (nhdsWithin 0 {0}ᶜ) (nhds (deriv theta1 0)⁻¹) := by
  refine (tendsto_theta1_div_id.inv₀ deriv_theta1_zero_ne_zero).congr fun z ↦ ?_
  rw [inv_div]

end OddJacobiTheta

section ChiralTBG2Factor

/-- Complex real-space coordinate `z = x₁ + i x₂ = (4π i ω / 3)(t₁ + t₂ ω)` associated with
unit-cell lattice coordinates `(t₁, t₂) ∈ ℝ²`. -/
noncomputable def rCoord (t₁ t₂ : ℝ) : ℂ :=
  (4 * Real.pi * Complex.I * omega / 3) * ((t₁ : ℂ) + (t₂ : ℂ) * omega)

/-- Unfolding lemma for `rCoord`. -/
theorem rCoord_def (t₁ t₂ : ℝ) :
    rCoord t₁ t₂ = (4 * Real.pi * Complex.I * omega / 3) * ((t₁ : ℂ) + (t₂ : ℂ) * omega) := by rfl

/-- Complex momentum coordinate `k = k₁ + i k₂ = √3 ω (κ₁ + κ₂ ω)` associated with
reciprocal-lattice coordinates `(κ₁, κ₂) ∈ ℝ²`. -/
noncomputable def kCoord (κ₁ κ₂ : ℝ) : ℂ :=
  (Real.sqrt 3 * omega) * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega)

/-- Unfolding lemma for `kCoord`. -/
theorem kCoord_def (κ₁ κ₂ : ℝ) :
    kCoord κ₁ κ₂ = (Real.sqrt 3 * omega) * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) := by rfl

/-- Real part of `rCoord t₁ t₂`: `x₁ = (2π √3 / 3) (t₂ - t₁)`. -/
theorem rCoord_re (t₁ t₂ : ℝ) :
    (rCoord t₁ t₂).re = 2 * Real.pi * Real.sqrt 3 / 3 * (t₂ - t₁) := by
  rw [rCoord_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, omega_re, omega_im]
  ring

/-- Imaginary part of `rCoord t₁ t₂`: `x₂ = -(2π / 3) (t₁ + t₂)`. -/
theorem rCoord_im (t₁ t₂ : ℝ) :
    (rCoord t₁ t₂).im = -(2 * Real.pi / 3) * (t₁ + t₂) := by
  rw [rCoord_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, omega_re, omega_im]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Real-space theta argument identity: `3 (x₁ + i x₂) / (4π i ω) = t₁ + t₂ ω`. -/
theorem rCoord_theta_arg (t₁ t₂ : ℝ) :
    3 * rCoord t₁ t₂ / (4 * Real.pi * Complex.I * omega) = (t₁ : ℂ) + (t₂ : ℂ) * omega := by
  rw [rCoord_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hω : omega ≠ 0 := omega_ne_zero
  field_simp

/-- Momentum-space theta argument identity: `(k₁ + i k₂) / (√3 ω) = κ₁ + κ₂ ω`. -/
theorem kCoord_theta_arg (κ₁ κ₂ : ℝ) :
    kCoord κ₁ κ₂ / (Real.sqrt 3 * omega) = (κ₁ : ℂ) + (κ₂ : ℂ) * omega := by
  rw [kCoord_def]
  have hsq : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hω : omega ≠ 0 := omega_ne_zero
  field_simp

/-- Exponent identity `(k / 2) * (-i (1 + ω) x₁ + (ω - 1) x₂) = 2π i (κ₁ + κ₂ ω) t₂`. -/
theorem tbgFactor_exponent_eq (κ₁ κ₂ t₁ t₂ : ℝ) :
    (kCoord κ₁ κ₂ / 2) *
      (-Complex.I * (1 + omega) * ((rCoord t₁ t₂).re : ℂ) +
        (omega - 1) * ((rCoord t₁ t₂).im : ℂ)) =
      2 * Real.pi * Complex.I * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) * (t₂ : ℂ) := by
  have hlin : -Complex.I * (1 + omega) * ((rCoord t₁ t₂).re : ℂ) +
      (omega - 1) * ((rCoord t₁ t₂).im : ℂ) =
      ((4 * Real.pi * Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I * omega ^ 2 * (t₂ : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sq,
        omega_re, omega_im, rCoord_re, rCoord_im]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sq,
        omega_re, omega_im, rCoord_re, rCoord_im]
      ring_nf
      rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]
      ring
  rw [hlin, kCoord_def]
  have hsqC : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  push_cast
  calc (Real.sqrt 3 * omega * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) / 2) *
        (4 * Real.pi * Real.sqrt 3 / 3 * Complex.I * omega ^ 2 * (t₂ : ℂ))
      = 2 * Real.pi * Complex.I * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) / 3) *
          omega ^ 3 * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) * (t₂ : ℂ) := by ring
    _ = 2 * Real.pi * Complex.I * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) * (t₂ : ℂ) := by
        rw [hsqC, omega_pow_three]; ring

/-- Exact zero-location identity: setting `(t₁, t₂) = (-κ₁, -κ₂)` gives
`r = (4π / (3√3)) (k₂, -k₁)ᵀ`. -/
theorem rCoord_zero_location (κ₁ κ₂ : ℝ) :
    rCoord (-κ₁) (-κ₂) =
      (((4 * Real.pi / (3 * Real.sqrt 3)) * (kCoord κ₁ κ₂).im : ℝ) : ℂ) +
        (((4 * Real.pi / (3 * Real.sqrt 3)) * -(kCoord κ₁ κ₂).re : ℝ) : ℂ) * Complex.I := by
  have hrel : rCoord (-κ₁) (-κ₂) =
      -(((4 * Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I) * kCoord κ₁ κ₂ := by
    rw [rCoord_def, kCoord_def]
    have hsq : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp
    ring
  rw [hrel]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re]
    ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    ring

/-- The explicit chiral TBG-2 Bloch factor `F_k(r)` in unit-cell and reciprocal-lattice
coordinates `(κ₁, κ₂, t₁, t₂)`. -/
noncomputable def tbgFactor (κ₁ κ₂ t₁ t₂ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) * (t₂ : ℂ)) *
    (theta1 (((t₁ : ℂ) + (t₂ : ℂ) * omega) + ((κ₁ : ℂ) + (κ₂ : ℂ) * omega)) /
      theta1 ((t₁ : ℂ) + (t₂ : ℂ) * omega))

/-- Unfolding lemma for `tbgFactor`. -/
theorem tbgFactor_def (κ₁ κ₂ t₁ t₂ : ℝ) :
    tbgFactor κ₁ κ₂ t₁ t₂ =
      Complex.exp (2 * Real.pi * Complex.I * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) * (t₂ : ℂ)) *
        (theta1 (((t₁ : ℂ) + (t₂ : ℂ) * omega) + ((κ₁ : ℂ) + (κ₂ : ℂ) * omega)) /
          theta1 ((t₁ : ℂ) + (t₂ : ℂ) * omega)) := by rfl

/-- Explicit Cartesian-coordinate expression for the chiral TBG-2 Bloch factor `F_k(r)`. -/
theorem tbgFactor_eq_paper_formula (κ₁ κ₂ t₁ t₂ : ℝ) :
    tbgFactor κ₁ κ₂ t₁ t₂ =
      Complex.exp ((kCoord κ₁ κ₂ / 2) *
        (-Complex.I * (1 + omega) * ((rCoord t₁ t₂).re : ℂ) +
          (omega - 1) * ((rCoord t₁ t₂).im : ℂ))) *
        (theta1 (3 * rCoord t₁ t₂ / (4 * Real.pi * Complex.I * omega) +
            kCoord κ₁ κ₂ / (Real.sqrt 3 * omega)) /
          theta1 (3 * rCoord t₁ t₂ / (4 * Real.pi * Complex.I * omega))) := by
  rw [tbgFactor_def, tbgFactor_exponent_eq, rCoord_theta_arg, kCoord_theta_arg]

/-- Unit-cell periodicity of `F_k(r)` under arbitrary integer shifts
`(t₁, t₂) ↦ (t₁ + m, t₂ + n)`. -/
theorem tbgFactor_periodic_int (κ₁ κ₂ t₁ t₂ : ℝ) (m n : ℤ) :
    tbgFactor κ₁ κ₂ (t₁ + m) (t₂ + n) = tbgFactor κ₁ κ₂ t₁ t₂ := by
  rw [tbgFactor_def, tbgFactor_def]
  push_cast
  set ζ : ℂ := (t₁ : ℂ) + (t₂ : ℂ) * omega
  set κ : ℂ := (κ₁ : ℂ) + (κ₂ : ℂ) * omega
  have hnum : ((t₁ : ℂ) + (m : ℂ) + ((t₂ : ℂ) + (n : ℂ)) * omega) + κ =
      (ζ + κ) + (m : ℂ) + (n : ℂ) * omega := by simp only [ζ]; ring
  have hden : (t₁ : ℂ) + (m : ℂ) + ((t₂ : ℂ) + (n : ℂ)) * omega =
      ζ + (m : ℂ) + (n : ℂ) * omega := by simp only [ζ]; ring
  rw [hnum, hden, theta1_add_int (ζ + κ) m n, theta1_add_int ζ m n]
  set c : ℂ := (-1 : ℂ) ^ (m + n) *
    Complex.exp (-Real.pi * Complex.I * (2 * (n : ℂ) * ζ + (n : ℂ) ^ 2 * omega))
  have hc : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
  have hfac : (-1 : ℂ) ^ (m + n) *
      Complex.exp (-Real.pi * Complex.I * (2 * (n : ℂ) * (ζ + κ) + (n : ℂ) ^ 2 * omega)) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * κ) * c := by
    simp only [c]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  rw [hfac, mul_assoc (Complex.exp _), mul_div_assoc, mul_div_mul_left _ _ hc,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Unit-cell periodicity of `F_k(r)` in the first lattice coordinate: `t₁ ↦ t₁ + 1`. -/
theorem tbgFactor_periodic_left (κ₁ κ₂ t₁ t₂ : ℝ) :
    tbgFactor κ₁ κ₂ (t₁ + 1) t₂ = tbgFactor κ₁ κ₂ t₁ t₂ := by
  simpa using tbgFactor_periodic_int κ₁ κ₂ t₁ t₂ 1 0

/-- Unit-cell periodicity of `F_k(r)` in the second lattice coordinate: `t₂ ↦ t₂ + 1`. -/
theorem tbgFactor_periodic_right (κ₁ κ₂ t₁ t₂ : ℝ) :
    tbgFactor κ₁ κ₂ t₁ (t₂ + 1) = tbgFactor κ₁ κ₂ t₁ t₂ := by
  simpa using tbgFactor_periodic_int κ₁ κ₂ t₁ t₂ 0 1

/-- Reflection symmetry of the chiral TBG-2 factor: `F_{-k}(-r) = F_k(r)`. -/
theorem tbgFactor_neg (κ₁ κ₂ t₁ t₂ : ℝ) :
    tbgFactor (-κ₁) (-κ₂) (-t₁) (-t₂) = tbgFactor κ₁ κ₂ t₁ t₂ := by
  rw [tbgFactor_def, tbgFactor_def]
  push_cast
  have hexp : 2 * Real.pi * Complex.I * (-(κ₁ : ℂ) + -(κ₂ : ℂ) * omega) * -(t₂ : ℂ) =
      2 * Real.pi * Complex.I * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) * (t₂ : ℂ) := by ring
  have hnum : -(t₁ : ℂ) + -(t₂ : ℂ) * omega + (-(κ₁ : ℂ) + -(κ₂ : ℂ) * omega) =
      -(((t₁ : ℂ) + (t₂ : ℂ) * omega) + ((κ₁ : ℂ) + (κ₂ : ℂ) * omega)) := by ring
  have hden : -(t₁ : ℂ) + -(t₂ : ℂ) * omega = -((t₁ : ℂ) + (t₂ : ℂ) * omega) := by ring
  rw [hexp, hnum, hden, theta1_neg, theta1_neg, neg_div_neg_eq]

/-- At zero momentum, `F_0(r) = 1` away from the lattice `ℤ²`. -/
theorem tbgFactor_zero_k {t₁ t₂ : ℝ} (ht : ¬∃ m n : ℤ, t₁ = m ∧ t₂ = n) :
    tbgFactor 0 0 t₁ t₂ = 1 := by
  rw [tbgFactor_def]
  have hden : theta1 ((t₁ : ℂ) + (t₂ : ℂ) * omega) ≠ 0 := by
    rwa [ne_eq, theta1_real_eq_zero_iff]
  simp [div_self hden]

/-- Exact zero locus of `F_k(r)` away from the pole lattice `ℤ²`:
`F_k(t₁, t₂) = 0` iff `(t₁ + κ₁, t₂ + κ₂) ∈ ℤ²`. -/
theorem tbgFactor_zero_iff {κ₁ κ₂ t₁ t₂ : ℝ} (ht : ¬∃ m n : ℤ, t₁ = m ∧ t₂ = n) :
    tbgFactor κ₁ κ₂ t₁ t₂ = 0 ↔ ∃ m n : ℤ, t₁ + κ₁ = m ∧ t₂ + κ₂ = n := by
  rw [tbgFactor_def]
  have hden : theta1 ((t₁ : ℂ) + (t₂ : ℂ) * omega) ≠ 0 := by
    rwa [ne_eq, theta1_real_eq_zero_iff]
  rw [mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), div_eq_zero_iff, or_iff_left hden]
  have hsum : ((t₁ : ℂ) + (t₂ : ℂ) * omega) + ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) =
      ((t₁ + κ₁ : ℝ) : ℂ) + ((t₂ + κ₂ : ℝ) : ℂ) * omega := by push_cast; ring
  rw [hsum, theta1_real_eq_zero_iff]

/-- Continuity of `(t₁, t₂) ↦ F_k(t₁, t₂)` at every point `(t₁, t₂) ∉ ℤ²`. -/
theorem continuousAt_tbgFactor {κ₁ κ₂ t₁ t₂ : ℝ} (ht : ¬∃ m n : ℤ, t₁ = m ∧ t₂ = n) :
    ContinuousAt (fun p : ℝ × ℝ ↦ tbgFactor κ₁ κ₂ p.1 p.2) (t₁, t₂) := by
  have hden : theta1 ((t₁ : ℂ) + (t₂ : ℂ) * omega) ≠ 0 := by
    rwa [ne_eq, theta1_real_eq_zero_iff]
  have hζ : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * omega := by fun_prop
  have hexp : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) * (p.2 : ℂ)) := by
    fun_prop
  exact hexp.continuousAt.mul
    ((continuous_theta1.comp (hζ.add continuous_const)).continuousAt.div
      (continuous_theta1.comp hζ).continuousAt hden)

/-- The `r`-independent scalar prefactor arising when shifting momentum `κ ↦ κ + (m, n)` in
`tbgFactor`. -/
noncomputable def tbgShiftConst (κ₁ κ₂ : ℝ) (m n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (m + n) *
    Complex.exp (-Real.pi * Complex.I *
      (2 * (n : ℂ) * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) + (n : ℂ) ^ 2 * omega))

/-- Unfolding lemma for `tbgShiftConst`. -/
theorem tbgShiftConst_def (κ₁ κ₂ : ℝ) (m n : ℤ) :
    tbgShiftConst κ₁ κ₂ m n =
      (-1 : ℂ) ^ (m + n) *
        Complex.exp (-Real.pi * Complex.I *
          (2 * (n : ℂ) * ((κ₁ : ℂ) + (κ₂ : ℂ) * omega) + (n : ℂ) ^ 2 * omega)) := by rfl

/-- The reciprocal-lattice shift prefactor `tbgShiftConst κ₁ κ₂ m n` is always nonzero. -/
theorem tbgShiftConst_ne_zero (κ₁ κ₂ : ℝ) (m n : ℤ) :
    tbgShiftConst κ₁ κ₂ m n ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

/-- Reciprocal-lattice shift law for `F_k(r)`: shifting `(κ₁, κ₂) ↦ (κ₁ + m, κ₂ + n)` multiplies
`F_k(r)` by a nonzero `r`-independent scalar `tbgShiftConst κ₁ κ₂ m n` times the plane wave
`e^{2π i (m t₂ - n t₁)}`. -/
theorem tbgFactor_shift_k (κ₁ κ₂ t₁ t₂ : ℝ) (m n : ℤ) :
    tbgFactor (κ₁ + m) (κ₂ + n) t₁ t₂ =
      tbgShiftConst κ₁ κ₂ m n *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (t₂ : ℂ) - (n : ℂ) * (t₁ : ℂ))) *
        tbgFactor κ₁ κ₂ t₁ t₂ := by
  rw [tbgFactor_def, tbgFactor_def, tbgShiftConst_def]
  push_cast
  set ζ : ℂ := (t₁ : ℂ) + (t₂ : ℂ) * omega
  set κ : ℂ := (κ₁ : ℂ) + (κ₂ : ℂ) * omega
  rw [show ζ + (((κ₁ : ℂ) + (m : ℂ)) + ((κ₂ : ℂ) + (n : ℂ)) * omega) =
      (ζ + κ) + (m : ℂ) + (n : ℂ) * omega by simp only [κ]; ring,
    theta1_add_int (ζ + κ) m n]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I *
          (((κ₁ : ℂ) + (m : ℂ)) + ((κ₂ : ℂ) + (n : ℂ)) * omega) * (t₂ : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (2 * (n : ℂ) * (ζ + κ) + (n : ℂ) ^ 2 * omega)) =
      Complex.exp (-Real.pi * Complex.I * (2 * (n : ℂ) * κ + (n : ℂ) ^ 2 * omega)) *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (t₂ : ℂ) - (n : ℂ) * (t₁ : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * κ * (t₂ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [ζ, κ]
    ring
  linear_combination ((-1 : ℂ) ^ (m + n) * (theta1 (ζ + κ) / theta1 ζ)) * hexp

end ChiralTBG2Factor

end Papers.arxiv_2403_19890
