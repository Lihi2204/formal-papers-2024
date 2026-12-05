/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Vankov Iliev, "On the Protection
   Against Noise for Measurement-Based Quantum Computation", arXiv:2412.11903 (v1),
   https://arxiv.org/abs/2412.11903. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2412_11903.Noise
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

/-!
# Special Self-Adjoint Operators in the Coordinate Planes $x = 0$, $y = 0$, and $z = 0$

This module formalizes Section 4 (`\label{15}`, *"Special Types of Self-Adjoined Operators with
Spectre $\{1,-1\}$"*) of Valentin Vankov Iliev, *"On the Protection Against Noise for
Measurement-Based Quantum Computation"* (`arXiv:2412.11903v1`).

## Main definitions and results

* `planeXZeroGate`: Bloch gates $A_{\mu, \pi/2}$ with direction in the coordinate plane $x = 0$
  (Subsection 4.1, `\label{15.1}`), specializing to $\sigma_3$ at $\mu = 0$ and $\sigma_2$ at
  $\mu = \pi/2$, together with the complete characterization of informational independence for
  $\mu, \nu \in [0, \pi]$.
* `planeYZeroGate`: Bloch gates $A_{\mu, 0}$ with direction in the coordinate plane $y = 0$
  (Subsection 4.2, `\label{15.5}`), specializing to $\sigma_3$ at $\mu = 0$, $\sigma_1$ at
  $\mu = \pi/2$, and $H$ at $\mu = \pi/4$, together with the complete characterization of
  informational independence for $\mu, \nu \in [0, \pi]$ and the singlet specialization
  $s = t = 1$ (Remark 4.2.1, `\label{15.5.1}`).
* `planeZZeroGate`: Bloch gates $A_{\pi/2, \eta}$ with direction in the coordinate plane $z = 0$
  (Subsection 4.3, `\label{15.10}`), specializing to $\sigma_1$ at $\eta = 0$ and $\sigma_2$ at
  $\eta = \pi/2$, together with the complete characterization of informational independence for
  $\eta, \zeta \in [0, 2\pi]$.
-/

namespace Papers.arxiv_2412_11903

open Complex Matrix

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Trigonometric reduction lemmas for $\frac{1}{2}\mathrm{tr}_t^2 \alpha = \frac{1}{4}$ -/

/-- Unified reduction: for every $t \in \mathbb{Z}_2$ and $\alpha \in \mathbb{R}$,
$\frac{1}{2}\mathrm{tr}_t^2\alpha = \frac{1}{4}$ if and only if $\cos(2\alpha) = 0$. -/
lemma half_trigIdx_sq_eq_quarter_iff (t : ZMod 2) (α : ℝ) :
    (1 / 2 : ℝ) * trigIdx t α ^ 2 = 1 / 4 ↔ Real.cos (2 * α) = 0 := by
  rcases zmod_two_cases t with rfl | rfl
  · simp only [trigIdx_zero]
    rw [Real.cos_two_mul]
    constructor <;> intro h <;> linarith
  · simp only [trigIdx_one]
    have hcos : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
      rw [Real.cos_two_mul']
      linear_combination Real.cos_sq_add_sin_sq α
    rw [hcos]
    constructor <;> intro h <;> linarith

/-- Zeros of $\cos(\mu + \nu)$ for $\mu, \nu \in [0, \pi]$. -/
lemma cos_add_eq_zero_iff_of_mem_Icc {μ ν : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) Real.pi) (hν : ν ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.cos (μ + ν) = 0 ↔ μ + ν = Real.pi / 2 ∨ μ + ν = 3 * Real.pi / 2 := by
  rw [Real.cos_eq_zero_iff]
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  constructor
  · rintro ⟨k, hk⟩
    have hlo : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * (Real.pi / 2) := by linarith [hμ.1, hν.1]
    have hhi : (2 * (k : ℝ) + 1) * (Real.pi / 2) ≤ 4 * (Real.pi / 2) := by linarith [hμ.2, hν.2]
    have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := nonneg_of_mul_nonneg_left hlo hpi
    have hk4 : 2 * (k : ℝ) + 1 ≤ 4 := le_of_mul_le_mul_right hhi hpi
    have hk_int0 : (0 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hk0
    have hk_int4 : 2 * k + 1 ≤ (4 : ℤ) := by exact_mod_cast hk4
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · refine ⟨0, ?_⟩; linarith
    · refine ⟨1, ?_⟩; linarith

/-- Zeros of $\cos(\mu - \nu)$ for $\mu, \nu \in [0, \pi]$. -/
lemma cos_sub_eq_zero_iff_of_mem_Icc {μ ν : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) Real.pi) (hν : ν ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.cos (μ - ν) = 0 ↔ |μ - ν| = Real.pi / 2 := by
  rw [Real.cos_eq_zero_iff, abs_eq (half_pos Real.pi_pos).le]
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  constructor
  · rintro ⟨k, hk⟩
    have hlo : (-2 : ℝ) * (Real.pi / 2) ≤ (2 * (k : ℝ) + 1) * (Real.pi / 2) := by
      linarith [hμ.1, hν.2]
    have hhi : (2 * (k : ℝ) + 1) * (Real.pi / 2) ≤ 2 * (Real.pi / 2) := by
      linarith [hμ.2, hν.1]
    have hk_lo : (-2 : ℝ) ≤ 2 * (k : ℝ) + 1 := le_of_mul_le_mul_right hlo hpi
    have hk_hi : 2 * (k : ℝ) + 1 ≤ 2 := le_of_mul_le_mul_right hhi hpi
    have hk_int_lo : (-2 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hk_lo
    have hk_int_hi : 2 * k + 1 ≤ (2 : ℤ) := by exact_mod_cast hk_hi
    have hk_cases : k = -1 ∨ k = 0 := by omega
    rcases hk_cases with rfl | rfl
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · refine ⟨0, ?_⟩; linarith
    · refine ⟨-1, ?_⟩; linarith

/-- Zeros of $\cos(\eta + \zeta)$ for $\eta, \zeta \in [0, 2\pi]$. -/
lemma cos_add_eq_zero_iff_of_mem_Icc_two_pi {η ζ : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hζ : ζ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    Real.cos (η + ζ) = 0 ↔
      η + ζ = Real.pi / 2 ∨ η + ζ = 3 * Real.pi / 2 ∨
        η + ζ = 5 * Real.pi / 2 ∨ η + ζ = 7 * Real.pi / 2 := by
  rw [Real.cos_eq_zero_iff]
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  constructor
  · rintro ⟨k, hk⟩
    have hlo : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * (Real.pi / 2) := by linarith [hη.1, hζ.1]
    have hhi : (2 * (k : ℝ) + 1) * (Real.pi / 2) ≤ 8 * (Real.pi / 2) := by linarith [hη.2, hζ.2]
    have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := nonneg_of_mul_nonneg_left hlo hpi
    have hk8 : 2 * (k : ℝ) + 1 ≤ 8 := le_of_mul_le_mul_right hhi hpi
    have hk_int0 : (0 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hk0
    have hk_int8 : 2 * k + 1 ≤ (8 : ℤ) := by exact_mod_cast hk8
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith
  · rintro (h | h | h | h)
    · refine ⟨0, ?_⟩; linarith
    · refine ⟨1, ?_⟩; linarith
    · refine ⟨2, ?_⟩; linarith
    · refine ⟨3, ?_⟩; linarith

/-- Zeros of $\cos(\eta - \zeta)$ for $\eta, \zeta \in [0, 2\pi]$. -/
lemma cos_sub_eq_zero_iff_of_mem_Icc_two_pi {η ζ : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hζ : ζ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    Real.cos (η - ζ) = 0 ↔ |η - ζ| = Real.pi / 2 ∨ |η - ζ| = 3 * Real.pi / 2 := by
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  rw [Real.cos_eq_zero_iff, abs_eq hpi.le, abs_eq (by linarith : (0 : ℝ) ≤ 3 * Real.pi / 2)]
  constructor
  · rintro ⟨k, hk⟩
    have hlo : (-4 : ℝ) * (Real.pi / 2) ≤ (2 * (k : ℝ) + 1) * (Real.pi / 2) := by
      linarith [hη.1, hζ.2]
    have hhi : (2 * (k : ℝ) + 1) * (Real.pi / 2) ≤ 4 * (Real.pi / 2) := by
      linarith [hη.2, hζ.1]
    have hk_lo : (-4 : ℝ) ≤ 2 * (k : ℝ) + 1 := le_of_mul_le_mul_right hlo hpi
    have hk_hi : 2 * (k : ℝ) + 1 ≤ 4 := le_of_mul_le_mul_right hhi hpi
    have hk_int_lo : (-4 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hk_lo
    have hk_int_hi : 2 * k + 1 ≤ (4 : ℤ) := by exact_mod_cast hk_hi
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · right; right; linarith
    · left; right; linarith
    · left; left; linarith
    · right; left; linarith
  · rintro ((h | h) | (h | h))
    · refine ⟨0, ?_⟩; linarith
    · refine ⟨-1, ?_⟩; linarith
    · refine ⟨1, ?_⟩; linarith
    · refine ⟨-2, ?_⟩; linarith

/-! ### Subsection 4.1 (`\label{15.1}`): Operators with Direction in Coordinate Plane $x = 0$ -/

/-- Self-adjoint operator $A_{\mu, \frac{\pi}{2}}$ with Bloch direction in the coordinate plane
$x = 0$ (Subsection 4.1, `\label{15.1}`):
$$A_{\mu, \frac{\pi}{2}} = \begin{pmatrix} \cos\mu & -\mathrm{i}\sin\mu \\
\mathrm{i}\sin\mu & -\cos\mu \end{pmatrix}.$$ -/
noncomputable def planeXZeroGate (μ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  blochGate μ (Real.pi / 2)

@[simp]
lemma planeXZeroGate_apply_zero_zero (μ : ℝ) :
    planeXZeroGate μ 0 0 = (Real.cos μ : ℂ) :=
  blochGate_apply_zero_zero μ (Real.pi / 2)

@[simp]
lemma planeXZeroGate_apply_zero_one (μ : ℝ) :
    planeXZeroGate μ 0 1 = -Complex.I * (Real.sin μ : ℂ) := by
  rw [planeXZeroGate, blochGate_apply_zero_one]
  have hexp : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [neg_mul, Complex.exp_neg, mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hexp]

@[simp]
lemma planeXZeroGate_apply_one_zero (μ : ℝ) :
    planeXZeroGate μ 1 0 = Complex.I * (Real.sin μ : ℂ) := by
  rw [planeXZeroGate, blochGate_apply_one_zero]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  rw [hexp]

@[simp]
lemma planeXZeroGate_apply_one_one (μ : ℝ) :
    planeXZeroGate μ 1 1 = -(Real.cos μ : ℂ) :=
  blochGate_apply_one_one μ (Real.pi / 2)

/-- Specialization $A_{0, \frac{\pi}{2}} = \sigma_3$ (Subsection 4.1, `\label{15.1}`). -/
theorem planeXZeroGate_zero : planeXZeroGate 0 = pauli3 := by
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    simp [pauli3]

/-- Specialization $A_{\frac{\pi}{2}, \frac{\pi}{2}} = \sigma_2$ (Subsection 4.1, `\label{15.1}`).
-/
theorem planeXZeroGate_pi_div_two : planeXZeroGate (Real.pi / 2) = pauli2 := by
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    simp [pauli2]

/-- **Subsection 4.1 (`\label{15.1}`)**: For observables in the coordinate plane $x = 0$
($\eta = \zeta = \frac{\pi}{2}$), informational independence on $\psi_{s,t}$ is equivalent to
$\frac{1}{2}\mathrm{tr}_t^2\frac{\mu + (-1)^s\nu}{2} = \frac{1}{4}$. -/
theorem isInformationallyIndependent_planeXZero_iff_trig
    (μ ν : ℝ) (s t : ZMod 2) :
    IsInformationallyIndependent μ (Real.pi / 2) ν (Real.pi / 2) s t ↔
      (1 / 2 : ℝ) * trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 = 1 / 4 := by
  rw [isInformationallyIndependent_iff_trig_first]
  have hvanish :
      trigIdx t ((Real.pi / 2 + spinEigenvalue t * (Real.pi / 2)) / 2) = 0 := by
    rcases zmod_two_cases t with rfl | rfl
    · simp only [trigIdx_zero, spinEigenvalue_zero, one_mul]
      have harg : (Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 := by ring
      rw [harg, Real.cos_pi_div_two]
    · simp only [trigIdx_one, spinEigenvalue_one, neg_mul, one_mul, add_neg_cancel, zero_div,
        Real.sin_zero]
  rw [hvanish]
  ring_nf

/-- **Subsection 4.1 (`\label{15.1}`)**: Complete solution for $\mu, \nu \in [0, \pi]$ in the
coordinate plane $x = 0$:
* for $\psi = \psi_{0,t}$ ($t \in \mathbb{Z}_2$), informational independence holds iff
  $\mu + \nu = \frac{\pi}{2}$ or $\mu + \nu = \frac{3\pi}{2}$;
* for $\psi = \psi_{1,t}$ ($t \in \mathbb{Z}_2$), informational independence holds iff
  $|\mu - \nu| = \frac{\pi}{2}$. -/
theorem isInformationallyIndependent_planeXZero_iff
    {μ ν : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) Real.pi) (hν : ν ∈ Set.Icc (0 : ℝ) Real.pi)
    (s t : ZMod 2) :
    IsInformationallyIndependent μ (Real.pi / 2) ν (Real.pi / 2) s t ↔
      (s = 0 ∧ (μ + ν = Real.pi / 2 ∨ μ + ν = 3 * Real.pi / 2)) ∨
      (s = 1 ∧ |μ - ν| = Real.pi / 2) := by
  rw [isInformationallyIndependent_planeXZero_iff_trig, half_trigIdx_sq_eq_quarter_iff]
  have hmul : 2 * ((μ + spinEigenvalue s * ν) / 2) = μ + spinEigenvalue s * ν := by ring
  rw [hmul]
  rcases zmod_two_cases s with rfl | rfl
  · simp only [spinEigenvalue_zero, one_mul, zero_ne_one, false_and, or_false, true_and]
    exact cos_add_eq_zero_iff_of_mem_Icc hμ hν
  · simp only [spinEigenvalue_one, neg_mul, one_mul, ← sub_eq_add_neg, one_ne_zero, false_and,
      false_or, true_and]
    exact cos_sub_eq_zero_iff_of_mem_Icc hμ hν

/-! ### Subsection 4.2 (`\label{15.5}`): Operators with Direction in Coordinate Plane $y = 0$ -/

/-- Self-adjoint operator $A_{\mu, 0}$ with Bloch direction in the coordinate plane $y = 0$
(Subsection 4.2, `\label{15.5}`):
$$A_{\mu, 0} = \begin{pmatrix} \cos\mu & \sin\mu \\ \sin\mu & -\cos\mu \end{pmatrix}.$$ -/
noncomputable def planeYZeroGate (μ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  blochGate μ 0

@[simp]
lemma planeYZeroGate_apply_zero_zero (μ : ℝ) :
    planeYZeroGate μ 0 0 = (Real.cos μ : ℂ) :=
  blochGate_apply_zero_zero μ 0

@[simp]
lemma planeYZeroGate_apply_zero_one (μ : ℝ) :
    planeYZeroGate μ 0 1 = (Real.sin μ : ℂ) := by
  simp [planeYZeroGate, blochGate_apply_zero_one]

@[simp]
lemma planeYZeroGate_apply_one_zero (μ : ℝ) :
    planeYZeroGate μ 1 0 = (Real.sin μ : ℂ) := by
  simp [planeYZeroGate, blochGate_apply_one_zero]

@[simp]
lemma planeYZeroGate_apply_one_one (μ : ℝ) :
    planeYZeroGate μ 1 1 = -(Real.cos μ : ℂ) :=
  blochGate_apply_one_one μ 0

/-- Specialization $A_{0, 0} = \sigma_3$ (Subsection 4.2, `\label{15.5}`). -/
theorem planeYZeroGate_zero : planeYZeroGate 0 = pauli3 := by
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    simp [pauli3]

/-- Specialization $A_{\frac{\pi}{2}, 0} = \sigma_1$ (Subsection 4.2, `\label{15.5}`). -/
theorem planeYZeroGate_pi_div_two : planeYZeroGate (Real.pi / 2) = pauli1 := by
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    simp [pauli1]

/-- Specialization $A_{\frac{\pi}{4}, 0} = H$ (the Hadamard matrix; Subsection 4.2,
`\label{15.5}`). -/
theorem planeYZeroGate_pi_div_four : planeYZeroGate (Real.pi / 4) = hadamardMat := by
  have hsqrt : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  all_goals
    simp [planeYZeroGate_apply_zero_zero, planeYZeroGate_apply_zero_one,
      planeYZeroGate_apply_one_zero, planeYZeroGate_apply_one_one,
      Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt, hadamardMat]

/-- **Subsection 4.2 (`\label{15.5}`)**: For observables in the coordinate plane $y = 0$
($\eta = \zeta = 0$), informational independence on $\psi_{s,t}$ is equivalent to
$\frac{1}{2}\mathrm{tr}_t^2\frac{\mu + (-1)^{s+t+1}\nu}{2} = \frac{1}{4}$. -/
theorem isInformationallyIndependent_planeYZero_iff_trig
    (μ ν : ℝ) (s t : ZMod 2) :
    IsInformationallyIndependent μ 0 ν 0 s t ↔
      (1 / 2 : ℝ) * trigIdx t ((μ + spinEigenvalue (s + t + 1) * ν) / 2) ^ 2 = 1 / 4 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases t with rfl | rfl
  · rw [isInformationallyIndependent_iff_trig_second]
    simp only [add_zero, zero_add, trigIdx_one, mul_zero, zero_div, Real.sin_zero]
    ring_nf
  · rw [isInformationallyIndependent_iff_trig_first]
    have hs : s + 1 + 1 = s := by rw [add_assoc, h11, add_zero]
    rw [hs]
    simp only [trigIdx_one, mul_zero, add_zero, zero_div, Real.sin_zero]
    ring_nf

/-- **Subsection 4.2 (`\label{15.5}`)**: Complete solution for $\mu, \nu \in [0, \pi]$ in the
coordinate plane $y = 0$:
* for $\psi = \psi_{s, s+1}$ ($s \in \mathbb{Z}_2$), informational independence holds iff
  $\mu + \nu = \frac{\pi}{2}$ or $\mu + \nu = \frac{3\pi}{2}$;
* for $\psi = \psi_{s, s}$ ($s \in \mathbb{Z}_2$), informational independence holds iff
  $|\mu - \nu| = \frac{\pi}{2}$. -/
theorem isInformationallyIndependent_planeYZero_iff
    {μ ν : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) Real.pi) (hν : ν ∈ Set.Icc (0 : ℝ) Real.pi)
    (s t : ZMod 2) :
    IsInformationallyIndependent μ 0 ν 0 s t ↔
      (t = s + 1 ∧ (μ + ν = Real.pi / 2 ∨ μ + ν = 3 * Real.pi / 2)) ∨
      (t = s ∧ |μ - ν| = Real.pi / 2) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [isInformationallyIndependent_planeYZero_iff_trig, half_trigIdx_sq_eq_quarter_iff]
  have hmul :
      2 * ((μ + spinEigenvalue (s + t + 1) * ν) / 2) = μ + spinEigenvalue (s + t + 1) * ν := by
    ring
  rw [hmul]
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  · simp only [add_zero, zero_add, spinEigenvalue_one, neg_mul, one_mul, ← sub_eq_add_neg,
      zero_ne_one, false_and, false_or, true_and]
    exact cos_sub_eq_zero_iff_of_mem_Icc hμ hν
  · simp only [zero_add, h11, spinEigenvalue_zero, one_mul, one_ne_zero, false_and, or_false,
      true_and]
    exact cos_add_eq_zero_iff_of_mem_Icc hμ hν
  · simp only [add_zero, h11, spinEigenvalue_zero, one_mul, zero_ne_one, false_and, or_false,
      true_and]
    exact cos_add_eq_zero_iff_of_mem_Icc hμ hν
  · have h3 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 1 + 1 := by decide
    rw [h3]
    simp only [spinEigenvalue_one, neg_mul, one_mul, ← sub_eq_add_neg, h10,
      false_and, false_or, true_and]
    exact cos_sub_eq_zero_iff_of_mem_Icc hμ hν

/-- **Remark 4.2.1 (`\label{15.5.1}`)**: Specializing Subsection 4.2 to the singlet state
$\psi_{1,1}$, measurements of $A_{\mu, 0}$ and $A_{\nu, 0}$ ($\mu, \nu \in [0, \pi]$) are
informationally independent if and only if $|\mu - \nu| = \frac{\pi}{2}$. -/
theorem isInformationallyIndependent_planeYZero_singlet_iff
    {μ ν : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) Real.pi) (hν : ν ∈ Set.Icc (0 : ℝ) Real.pi) :
    IsInformationallyIndependent μ 0 ν 0 1 1 ↔ |μ - ν| = Real.pi / 2 := by
  rw [isInformationallyIndependent_planeYZero_iff hμ hν 1 1]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h11]

/-! ### Subsection 4.3 (`\label{15.10}`): Operators with Direction in Coordinate Plane $z = 0$ -/

/-- Self-adjoint operator $A_{\frac{\pi}{2}, \eta}$ with Bloch direction in the coordinate plane
$z = 0$ (Subsection 4.3, `\label{15.10}`):
$$A_{\frac{\pi}{2}, \eta} = \begin{pmatrix} 0 & e^{-\mathrm{i}\eta} \\
e^{\mathrm{i}\eta} & 0 \end{pmatrix}.$$ -/
noncomputable def planeZZeroGate (η : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  blochGate (Real.pi / 2) η

@[simp]
lemma planeZZeroGate_apply_zero_zero (η : ℝ) :
    planeZZeroGate η 0 0 = 0 := by
  simp [planeZZeroGate, blochGate_apply_zero_zero]

@[simp]
lemma planeZZeroGate_apply_zero_one (η : ℝ) :
    planeZZeroGate η 0 1 = Complex.exp (-Complex.I * (η : ℂ)) := by
  simp [planeZZeroGate, blochGate_apply_zero_one]

@[simp]
lemma planeZZeroGate_apply_one_zero (η : ℝ) :
    planeZZeroGate η 1 0 = Complex.exp (Complex.I * (η : ℂ)) := by
  simp [planeZZeroGate, blochGate_apply_one_zero]

@[simp]
lemma planeZZeroGate_apply_one_one (η : ℝ) :
    planeZZeroGate η 1 1 = 0 := by
  simp [planeZZeroGate, blochGate_apply_one_one]

/-- Specialization $A_{\frac{\pi}{2}, 0} = \sigma_1$ (Subsection 4.3, `\label{15.10}`). -/
theorem planeZZeroGate_zero : planeZZeroGate 0 = pauli1 := by
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    simp [pauli1]

/-- Specialization $A_{\frac{\pi}{2}, \frac{\pi}{2}} = \sigma_2$ (Subsection 4.3, `\label{15.10}`).
-/
theorem planeZZeroGate_pi_div_two : planeZZeroGate (Real.pi / 2) = pauli2 := by
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  all_goals
    simp only [planeZZeroGate_apply_zero_zero, planeZZeroGate_apply_zero_one,
      planeZZeroGate_apply_one_zero, planeZZeroGate_apply_one_one, pauli2, Matrix.of_apply]
  · rw [neg_mul, Complex.exp_neg, hexp, inv_I]
  · exact hexp

/-- **Subsection 4.3 (`\label{15.10}`)**: For observables in the coordinate plane $z = 0$
($\mu = \nu = \frac{\pi}{2}$), informational independence on $\psi_{s,t}$ is equivalent to
$\frac{1}{2}\mathrm{tr}_s^2\frac{\eta + (-1)^t\zeta}{2} = \frac{1}{4}$. -/
theorem isInformationallyIndependent_planeZZero_iff_trig
    (η ζ : ℝ) (s t : ZMod 2) :
    IsInformationallyIndependent (Real.pi / 2) η (Real.pi / 2) ζ s t ↔
      (1 / 2 : ℝ) * trigIdx s ((η + spinEigenvalue t * ζ) / 2) ^ 2 = 1 / 4 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [isInformationallyIndependent_iff_trig_first]
  have hP : trigProd ((Real.pi / 2) / 2) ((Real.pi / 2) / 2) = 1 / 4 := by
    have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [harg, trigProd, trigIdx_zero, trigIdx_one, Real.cos_pi_div_four, Real.sin_pi_div_four]
    calc
      Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
      _ = 2 ^ 2 / 16 := by rw [h2]
      _ = 1 / 4 := by norm_num
  rw [hP]
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  all_goals
    simp only [h11, add_zero, zero_add, spinEigenvalue_zero, spinEigenvalue_one, trigIdx_zero,
      trigIdx_one, one_mul, neg_mul]
  · have harg : (Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two]
    ring_nf
  · have harg : (Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 := by ring
    have hpyth := Real.cos_sq_add_sin_sq ((η + -ζ) / 2)
    rw [harg, Real.sin_pi_div_two]
    constructor <;> intro h <;> linarith
  · have harg : (Real.pi / 2 + -(Real.pi / 2)) / 2 = 0 := by ring
    have hpyth := Real.cos_sq_add_sin_sq ((η + ζ) / 2)
    rw [harg, Real.cos_zero]
    constructor <;> intro h <;> linarith
  · have harg : (Real.pi / 2 + -(Real.pi / 2)) / 2 = 0 := by ring
    rw [harg, Real.sin_zero]
    ring_nf

/-- **Subsection 4.3 (`\label{15.10}`)**: Complete solution for $\eta, \zeta \in [0, 2\pi]$ in the
coordinate plane $z = 0$:
* for $\psi = \psi_{s, 0}$ ($s \in \mathbb{Z}_2$), informational independence holds iff
  $\eta + \zeta \in \{\frac{\pi}{2}, \frac{3\pi}{2}, \frac{5\pi}{2}, \frac{7\pi}{2}\}$;
* for $\psi = \psi_{s, 1}$ ($s \in \mathbb{Z}_2$), informational independence holds iff
  $|\eta - \zeta| = \frac{\pi}{2}$ or $|\eta - \zeta| = \frac{3\pi}{2}$. -/
theorem isInformationallyIndependent_planeZZero_iff
    {η ζ : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hζ : ζ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (s t : ZMod 2) :
    IsInformationallyIndependent (Real.pi / 2) η (Real.pi / 2) ζ s t ↔
      (t = 0 ∧ (η + ζ = Real.pi / 2 ∨ η + ζ = 3 * Real.pi / 2 ∨
        η + ζ = 5 * Real.pi / 2 ∨ η + ζ = 7 * Real.pi / 2)) ∨
      (t = 1 ∧ (|η - ζ| = Real.pi / 2 ∨ |η - ζ| = 3 * Real.pi / 2)) := by
  rw [isInformationallyIndependent_planeZZero_iff_trig, half_trigIdx_sq_eq_quarter_iff]
  have hmul : 2 * ((η + spinEigenvalue t * ζ) / 2) = η + spinEigenvalue t * ζ := by ring
  rw [hmul]
  rcases zmod_two_cases t with rfl | rfl
  · simp only [spinEigenvalue_zero, one_mul, zero_ne_one, false_and, or_false, true_and]
    exact cos_add_eq_zero_iff_of_mem_Icc_two_pi hη hζ
  · simp only [spinEigenvalue_one, neg_mul, one_mul, ← sub_eq_add_neg, one_ne_zero, false_and,
      false_or, true_and]
    exact cos_sub_eq_zero_iff_of_mem_Icc_two_pi hη hζ

/-! ### Concrete Pauli-pair witnesses of informational independence -/

/-- Measuring $\sigma_3 = A_{0,0}$ and $\sigma_1 = A_{\frac{\pi}{2}, 0}$ on any Bell state
$\psi_{s,t}$ yields informationally independent outcomes. -/
theorem isInformationallyIndependent_pauli3_pauli1 (s t : ZMod 2) :
    IsInformationallyIndependent 0 0 (Real.pi / 2) 0 s t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨(half_pos Real.pi_pos).le, half_le_self Real.pi_pos.le⟩
  rw [isInformationallyIndependent_planeYZero_iff h0 hpi2 s t]
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  · right; refine ⟨rfl, ?_⟩; simp [abs_of_pos (half_pos Real.pi_pos)]
  · left; refine ⟨rfl, ?_⟩; left; ring
  · left; refine ⟨by decide, ?_⟩; left; ring
  · right; refine ⟨rfl, ?_⟩; simp [abs_of_pos (half_pos Real.pi_pos)]

/-- Measuring $\sigma_3 = A_{0, \frac{\pi}{2}}$ and $\sigma_2 = A_{\frac{\pi}{2}, \frac{\pi}{2}}$
on any Bell state $\psi_{s,t}$ yields informationally independent outcomes. -/
theorem isInformationallyIndependent_pauli3_pauli2 (s t : ZMod 2) :
    IsInformationallyIndependent 0 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) s t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨(half_pos Real.pi_pos).le, half_le_self Real.pi_pos.le⟩
  rw [isInformationallyIndependent_planeXZero_iff h0 hpi2 s t]
  rcases zmod_two_cases s with rfl | rfl
  · left; refine ⟨rfl, ?_⟩; left; ring
  · right; refine ⟨rfl, ?_⟩; simp [abs_of_pos (half_pos Real.pi_pos)]

/-- Measuring $\sigma_1 = A_{\frac{\pi}{2}, 0}$ and $\sigma_2 = A_{\frac{\pi}{2}, \frac{\pi}{2}}$
on any Bell state $\psi_{s,t}$ yields informationally independent outcomes. -/
theorem isInformationallyIndependent_pauli1_pauli2 (s t : ZMod 2) :
    IsInformationallyIndependent (Real.pi / 2) 0 (Real.pi / 2) (Real.pi / 2) s t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩
  rw [isInformationallyIndependent_planeZZero_iff h0 hpi2 s t]
  rcases zmod_two_cases t with rfl | rfl
  · left; refine ⟨rfl, ?_⟩; left; ring
  · right; refine ⟨rfl, ?_⟩; left; simp [abs_of_pos (half_pos Real.pi_pos)]

end Papers.arxiv_2412_11903
