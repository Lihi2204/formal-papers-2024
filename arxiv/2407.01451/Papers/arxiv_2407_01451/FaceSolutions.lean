module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v1), https://arxiv.org/abs/2407.01451v1, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.RBMAnsatz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Face Stabilizer Solutions for the FRRBM

This module formalizes Section 5 and Appendix A (`\label{sec:appendix for face terms}`,
Equations (27)–(37), and Figure 9 `\label{fig:face_0}`) of Penghua Chen, Bowen Yan, and
Shawn X. Cui, *Representing arbitrary ground states of the toric code by a restricted Boltzmann
machine* (`arXiv:2407.01451v1`).

## Main declarations

- `singleFaceFactor`, `singleFaceFactor_def`: single-face hidden-neuron weight factor
  $\Gamma_f = 2\cosh(b_f + \sum_{j=1}^4 w_{f,j} \sigma_j^z)$ around a plaquette (Figure 9).
- `cosh_eq_zero_iff`: characterization of complex zeros of $\cosh$ as odd integer multiples of
  $\frac{\pi}{2} i$.
- `IsFaceStabilizerParams`, `isFaceStabilizerParams_def`,
  `isFaceStabilizerParams_iff_singleFaceFactor`: single-face stabilizer criterion encoding all
  16 plaquette constraints (Equations (34)–(37)), requiring vanishing on the 8 odd-parity spin
  configurations ($\prod_{j=1}^4 \sigma_j^z = -1$) and non-vanishing on the 8 even-parity
  configurations ($\prod_{j=1}^4 \sigma_j^z = +1$).
- `isFaceStabilizerParams_iff`, `isFaceStabilizerParams_iff_fin`: complete analytical
  classification of valid face weights $(b_f, w_{f,1\dots 4}) \in \mathbb{C}^5$:
  $b_f = k_b \frac{\pi}{2} i$ and $w_{f,j} = (2 m_j + 1) \frac{\pi}{4} i$ with
  $k_b + m_0 + m_1 + m_2 + m_3$ even.
- `isFaceStabilizerParams_zero_iff`, `isFaceStabilizerParams_zero_iff_mod_pi_I`: specialization to
  the $b_f = 0$ gauge, showing $w_{f,j} \equiv \frac{\pi}{4} i$ or $\frac{3\pi}{4} i
  \pmod{\pi i}$ with an even number of weights in each residue class.
- `IsFaceStabilizerCosParams`, `isFaceStabilizerParams_iff_cos`,
  `isFaceStabilizerCosParams_iff`, `isFaceStabilizerCosParams_zero_iff`: rescaled cosine
  formulation $(b, w_j) = (b_f / i, w_{f,j} / i)$.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation

public section

/-- Single-face hidden-neuron weight factor
$2\cosh(b_f + w_{f,1}\sigma_0^z + w_{f,2}\sigma_1^z + w_{f,3}\sigma_2^z + w_{f,4}\sigma_3^z)$
associated with a face-type hidden neuron (Figure 9 and Equations (29), (33)). -/
noncomputable def singleFaceFactor (bf : ℂ) (wf : Fin 4 → ℂ) (s0 s1 s2 s3 : Bool) : ℂ :=
  2 * Complex.cosh
    (bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
      wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ))

/-- Definitional expansion of `singleFaceFactor`. -/
lemma singleFaceFactor_def (bf : ℂ) (wf : Fin 4 → ℂ) (s0 s1 s2 s3 : Bool) :
    singleFaceFactor bf wf s0 s1 s2 s3 =
      2 * Complex.cosh
        (bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
          wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ)) := by
  unfold singleFaceFactor
  rfl

/-- `singleFaceFactor` vanishes iff the underlying hyperbolic cosine vanishes. -/
lemma singleFaceFactor_eq_zero_iff (bf : ℂ) (wf : Fin 4 → ℂ) (s0 s1 s2 s3 : Bool) :
    singleFaceFactor bf wf s0 s1 s2 s3 = 0 ↔
      Complex.cosh
        (bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
          wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ)) = 0 := by
  rw [singleFaceFactor_def, mul_eq_zero]
  norm_num

/-- Complex zeros of `Complex.cosh` are precisely the odd integer multiples of $\frac{\pi}{2}i$. -/
theorem cosh_eq_zero_iff {z : ℂ} :
    Complex.cosh z = 0 ↔ ∃ k : ℤ, z = (2 * (k : ℂ) + 1) * (Real.pi / 2 : ℂ) * Complex.I := by
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m - 1, ?_⟩
    have hz : z = (z * Complex.I) * (-Complex.I) := by
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    rw [hz, hm]
    push_cast
    ring
  · rintro ⟨k, hk⟩
    refine ⟨-k - 1, ?_⟩
    rw [hk]
    calc
      (2 * (k : ℂ) + 1) * (Real.pi / 2 : ℂ) * Complex.I * Complex.I
        = (2 * (k : ℂ) + 1) * (Real.pi / 2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (2 * (k : ℂ) + 1) * (Real.pi / 2 : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = (2 * ((-k - 1 : ℤ) : ℂ) + 1) * (Real.pi : ℂ) / 2 := by push_cast; ring

/-- Single-face stabilizer criterion (Equations (34)–(37)): the face hyperbolic cosine vanishes
precisely on the 8 odd-parity plaquette spin configurations
($\sigma_0\sigma_1\sigma_2\sigma_3 = -1$) and is non-zero on the 8 even-parity configurations
($\sigma_0\sigma_1\sigma_2\sigma_3 = +1$). -/
def IsFaceStabilizerParams (bf : ℂ) (wf : Fin 4 → ℂ) : Prop :=
  ∀ s0 s1 s2 s3 : Bool,
    Complex.cosh
      (bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
        wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ)) = 0 ↔
      bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1

/-- Definitional expansion of `IsFaceStabilizerParams`. -/
lemma isFaceStabilizerParams_def (bf : ℂ) (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams bf wf ↔
      ∀ s0 s1 s2 s3 : Bool,
        Complex.cosh
          (bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
            wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ)) = 0 ↔
          bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1 :=
  Iff.rfl

/-- Equivalent formulation of `IsFaceStabilizerParams` in terms of `singleFaceFactor`. -/
theorem isFaceStabilizerParams_iff_singleFaceFactor (bf : ℂ) (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams bf wf ↔
      ∀ s0 s1 s2 s3 : Bool,
        singleFaceFactor bf wf s0 s1 s2 s3 = 0 ↔
          bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1 := by
  simp only [isFaceStabilizerParams_def, singleFaceFactor_eq_zero_iff]

/-- On any odd-parity plaquette configuration, `IsFaceStabilizerParams` forces `cosh` to vanish. -/
lemma isFaceStabilizerParams_odd_eq_zero {bf : ℂ} {wf : Fin 4 → ℂ}
    (h : IsFaceStabilizerParams bf wf) {s0 s1 s2 s3 : Bool}
    (hodd : bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1) :
    Complex.cosh
      (bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
        wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ)) = 0 :=
  (h s0 s1 s2 s3).mpr hodd

/-- On any even-parity plaquette configuration, `IsFaceStabilizerParams` forces `cosh` to be
non-zero. -/
lemma isFaceStabilizerParams_even_ne_zero {bf : ℂ} {wf : Fin 4 → ℂ}
    (h : IsFaceStabilizerParams bf wf) {s0 s1 s2 s3 : Bool}
    (heven : bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = 1) :
    Complex.cosh
      (bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
        wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ)) ≠ 0 := by
  intro hzero
  have hodd := (h s0 s1 s2 s3).mp hzero
  linarith

/-- First displayed odd-parity equation in Appendix A (Equation (34)):
$\cosh(b_f - w_{f,1} + w_{f,2} + w_{f,3} + w_{f,4}) = 0$. -/
lemma isFaceStabilizerParams_eq_A8_odd1 {bf : ℂ} {wf : Fin 4 → ℂ}
    (h : IsFaceStabilizerParams bf wf) :
    Complex.cosh (bf - wf 0 + wf 1 + wf 2 + wf 3) = 0 := by
  have h0 := isFaceStabilizerParams_odd_eq_zero h (s0 := true) (s1 := false) (s2 := false)
    (s3 := false) (by simp [bitSpin_true, bitSpin_false])
  simpa [bitSpin_true, bitSpin_false, sub_eq_add_neg, add_assoc] using h0

/-- Second displayed odd-parity equation in Appendix A (Equation (35)):
$\cosh(b_f + w_{f,1} - w_{f,2} - w_{f,3} - w_{f,4}) = 0$. -/
lemma isFaceStabilizerParams_eq_A8_odd2 {bf : ℂ} {wf : Fin 4 → ℂ}
    (h : IsFaceStabilizerParams bf wf) :
    Complex.cosh (bf + wf 0 - wf 1 - wf 2 - wf 3) = 0 := by
  have h0 := isFaceStabilizerParams_odd_eq_zero h (s0 := false) (s1 := true) (s2 := true)
    (s3 := true) (by simp [bitSpin_true, bitSpin_false])
  simpa [bitSpin_true, bitSpin_false, sub_eq_add_neg, add_assoc] using h0

/-- First displayed even-parity inequation in Appendix A (Equation (36)):
$\cosh(b_f - w_{f,1} - w_{f,2} + w_{f,3} + w_{f,4}) \neq 0$. -/
lemma isFaceStabilizerParams_eq_A8_even1 {bf : ℂ} {wf : Fin 4 → ℂ}
    (h : IsFaceStabilizerParams bf wf) :
    Complex.cosh (bf - wf 0 - wf 1 + wf 2 + wf 3) ≠ 0 := by
  have h0 := isFaceStabilizerParams_even_ne_zero h (s0 := true) (s1 := true) (s2 := false)
    (s3 := false) (by simp [bitSpin_true, bitSpin_false])
  simpa [bitSpin_true, bitSpin_false, sub_eq_add_neg, add_assoc] using h0

/-- Second displayed even-parity inequation in Appendix A (Equation (37)):
$\cosh(b_f - w_{f,1} - w_{f,2} - w_{f,3} - w_{f,4}) \neq 0$. -/
lemma isFaceStabilizerParams_eq_A8_even2 {bf : ℂ} {wf : Fin 4 → ℂ}
    (h : IsFaceStabilizerParams bf wf) :
    Complex.cosh (bf - wf 0 - wf 1 - wf 2 - wf 3) ≠ 0 := by
  have h0 := isFaceStabilizerParams_even_ne_zero h (s0 := true) (s1 := true) (s2 := true)
    (s3 := true) (by simp [bitSpin_true])
  simpa [bitSpin_true, sub_eq_add_neg, add_assoc] using h0

/-- Binary indicator $0, 1 \in \mathbb{Z}$ for a Boolean spin (`false ↦ 0`, `true ↦ 1`). -/
def boolZeroOne (b : Bool) : ℤ :=
  if b then 1 else 0

@[simp]
lemma boolZeroOne_false : boolZeroOne false = 0 := by
  unfold boolZeroOne
  rfl

@[simp]
lemma boolZeroOne_true : boolZeroOne true = 1 := by
  unfold boolZeroOne
  rfl

private noncomputable def quarterPiI : ℂ :=
  (Real.pi / 4 : ℂ) * Complex.I

private lemma quarterPiI_ne_zero : quarterPiI ≠ 0 := by
  unfold quarterPiI
  refine mul_ne_zero ?_ Complex.I_ne_zero
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

private lemma halfPiI_eq_two_mul_quarterPiI :
    (Real.pi / 2 : ℂ) * Complex.I = 2 * quarterPiI := by
  unfold quarterPiI
  ring

private lemma bitSpin_cast_eq_one_sub_two_boolZeroOne (b : Bool) :
    (bitSpin b : ℂ) = 1 - 2 * (boolZeroOne b : ℂ) := by
  cases b
  · simp [bitSpin_false]
  · simp [bitSpin_true]; ring

private lemma parity_boolZeroOne (s0 s1 s2 s3 : Bool) :
    (bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1 ↔
      ¬Even (boolZeroOne s0 + boolZeroOne s1 + boolZeroOne s2 + boolZeroOne s3)) := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;>
    simp [bitSpin_false, bitSpin_true, Int.even_iff] <;> norm_num

private lemma boolZeroOne_cases (b : Bool) : boolZeroOne b = 0 ∨ boolZeroOne b = 1 := by
  cases b <;> simp

/-- **Complete Classification of Face Stabilizer Weights (Section 5 and Appendix A)**:
a parameter tuple $(b_f, w_{f,0}, w_{f,1}, w_{f,2}, w_{f,3}) \in \mathbb{C}^5$ satisfies all 16
single-face stabilizer conditions if and only if there exist integers $k_b, m_0, m_1, m_2, m_3
\in \mathbb{Z}$ such that
- $b_f = k_b \frac{\pi}{2} i$,
- $w_{f,j} = (2 m_j + 1) \frac{\pi}{4} i$ for each $j \in \{0, 1, 2, 3\}$, and
- $k_b + m_0 + m_1 + m_2 + m_3$ is even. -/
theorem isFaceStabilizerParams_iff (bf : ℂ) (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams bf wf ↔
      ∃ (kb m0 m1 m2 m3 : ℤ),
        bf = (kb : ℂ) * (Real.pi / 2 : ℂ) * Complex.I ∧
        wf 0 = ((2 * m0 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        wf 1 = ((2 * m1 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        wf 2 = ((2 * m2 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        wf 3 = ((2 * m3 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        Even (kb + m0 + m1 + m2 + m3) := by
  constructor
  · intro h
    have hextract : ∀ s0 s1 s2 s3 : Bool,
        bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1 →
        ∃ k : ℤ,
          2 * (bf / ((Real.pi / 2 : ℂ) * Complex.I)) +
            (wf 0 / quarterPiI) * (bitSpin s0 : ℂ) +
            (wf 1 / quarterPiI) * (bitSpin s1 : ℂ) +
            (wf 2 / quarterPiI) * (bitSpin s2 : ℂ) +
            (wf 3 / quarterPiI) * (bitSpin s3 : ℂ) = ((4 * k + 2 : ℤ) : ℂ) := by
      intro s0 s1 s2 s3 hodd
      obtain ⟨k, hk⟩ := cosh_eq_zero_iff.mp ((h s0 s1 s2 s3).mpr hodd)
      refine ⟨k, ?_⟩
      have hq : quarterPiI ≠ 0 := quarterPiI_ne_zero
      have hh : (Real.pi / 2 : ℂ) * Complex.I ≠ 0 := by
        rw [halfPiI_eq_two_mul_quarterPiI]
        exact mul_ne_zero (by norm_num) hq
      have hmul :
          (2 * (bf / ((Real.pi / 2 : ℂ) * Complex.I)) +
            (wf 0 / quarterPiI) * (bitSpin s0 : ℂ) +
            (wf 1 / quarterPiI) * (bitSpin s1 : ℂ) +
            (wf 2 / quarterPiI) * (bitSpin s2 : ℂ) +
            (wf 3 / quarterPiI) * (bitSpin s3 : ℂ)) * quarterPiI =
          ((4 * k + 2 : ℤ) : ℂ) * quarterPiI := by
        calc
          (2 * (bf / ((Real.pi / 2 : ℂ) * Complex.I)) +
            (wf 0 / quarterPiI) * (bitSpin s0 : ℂ) +
            (wf 1 / quarterPiI) * (bitSpin s1 : ℂ) +
            (wf 2 / quarterPiI) * (bitSpin s2 : ℂ) +
            (wf 3 / quarterPiI) * (bitSpin s3 : ℂ)) * quarterPiI
            = bf * (2 * quarterPiI / ((Real.pi / 2 : ℂ) * Complex.I)) +
              (wf 0 * (quarterPiI / quarterPiI)) * (bitSpin s0 : ℂ) +
              (wf 1 * (quarterPiI / quarterPiI)) * (bitSpin s1 : ℂ) +
              (wf 2 * (quarterPiI / quarterPiI)) * (bitSpin s2 : ℂ) +
              (wf 3 * (quarterPiI / quarterPiI)) * (bitSpin s3 : ℂ) := by ring
          _ = bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
              wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ) := by
              rw [← halfPiI_eq_two_mul_quarterPiI, div_self hh, div_self hq]
              ring
          _ = (2 * (k : ℂ) + 1) * (Real.pi / 2 : ℂ) * Complex.I := hk
          _ = ((4 * k + 2 : ℤ) : ℂ) * quarterPiI := by
              unfold quarterPiI
              push_cast
              ring
      exact mul_right_cancel₀ hq hmul
    obtain ⟨a0, ha0⟩ := hextract true false false false (by simp [bitSpin_true, bitSpin_false])
    obtain ⟨a1, ha1⟩ := hextract false true false false (by simp [bitSpin_true, bitSpin_false])
    obtain ⟨a2, ha2⟩ := hextract false false true false (by simp [bitSpin_true, bitSpin_false])
    obtain ⟨a3, ha3⟩ := hextract false false false true (by simp [bitSpin_true, bitSpin_false])
    obtain ⟨c0, hc0⟩ := hextract false true true true (by simp [bitSpin_true, bitSpin_false])
    simp only [bitSpin_true, bitSpin_false, Complex.ofReal_neg, Complex.ofReal_one,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat] at ha0 ha1 ha2 ha3 hc0
    set β : ℂ := bf / ((Real.pi / 2 : ℂ) * Complex.I)
    set ω0 : ℂ := wf 0 / quarterPiI
    set ω1 : ℂ := wf 1 / quarterPiI
    set ω2 : ℂ := wf 2 / quarterPiI
    set ω3 : ℂ := wf 3 / quarterPiI
    set kb : ℤ := a0 + c0 + 1
    have hβ : β = (kb : ℂ) := by
      have hsum : (2 * β + ω0 * -1 + ω1 * 1 + ω2 * 1 + ω3 * 1) +
          (2 * β + ω0 * 1 + ω1 * -1 + ω2 * -1 + ω3 * -1) =
          (4 * (a0 : ℂ) + 2) + (4 * (c0 : ℂ) + 2) := by
        rw [ha0, hc0]
      have h4 : 4 * β = 4 * ((kb : ℂ)) := by
        dsimp only [kb]
        push_cast
        linear_combination hsum
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
    set d1 : ℤ := a0 - a1
    set d2 : ℤ := a0 - a2
    set d3 : ℤ := a0 - a3
    have hω1 : ω1 = ω0 + ((2 * d1 : ℤ) : ℂ) := by
      have hdiff : (2 * β + ω0 * -1 + ω1 * 1 + ω2 * 1 + ω3 * 1) -
          (2 * β + ω0 * 1 + ω1 * -1 + ω2 * 1 + ω3 * 1) =
          (4 * (a0 : ℂ) + 2) - (4 * (a1 : ℂ) + 2) := by
        rw [ha0, ha1]
      have h2 : 2 * ω1 = 2 * (ω0 + ((2 * d1 : ℤ) : ℂ)) := by
        dsimp only [d1]
        push_cast
        linear_combination hdiff
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    have hω2 : ω2 = ω0 + ((2 * d2 : ℤ) : ℂ) := by
      have hdiff : (2 * β + ω0 * -1 + ω1 * 1 + ω2 * 1 + ω3 * 1) -
          (2 * β + ω0 * 1 + ω1 * 1 + ω2 * -1 + ω3 * 1) =
          (4 * (a0 : ℂ) + 2) - (4 * (a2 : ℂ) + 2) := by
        rw [ha0, ha2]
      have h2 : 2 * ω2 = 2 * (ω0 + ((2 * d2 : ℤ) : ℂ)) := by
        dsimp only [d2]
        push_cast
        linear_combination hdiff
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    have hω3 : ω3 = ω0 + ((2 * d3 : ℤ) : ℂ) := by
      have hdiff : (2 * β + ω0 * -1 + ω1 * 1 + ω2 * 1 + ω3 * 1) -
          (2 * β + ω0 * 1 + ω1 * 1 + ω2 * 1 + ω3 * -1) =
          (4 * (a0 : ℂ) + 2) - (4 * (a3 : ℂ) + 2) := by
        rw [ha0, ha3]
      have h2 : 2 * ω3 = 2 * (ω0 + ((2 * d3 : ℤ) : ℂ)) := by
        dsimp only [d3]
        push_cast
        linear_combination hdiff
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    set n0 : ℤ := 2 * a0 + 1 - kb - d1 - d2 - d3
    have hω0 : ω0 = (n0 : ℂ) := by
      have hsub := ha0
      rw [hβ, hω1, hω2, hω3] at hsub
      have h2 : 2 * ω0 = 2 * (n0 : ℂ) := by
        dsimp only [n0]
        push_cast at hsub ⊢
        linear_combination hsub
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    have hbf : bf = (kb : ℂ) * (Real.pi / 2 : ℂ) * Complex.I := by
      have hh : (Real.pi / 2 : ℂ) * Complex.I ≠ 0 := by
        rw [halfPiI_eq_two_mul_quarterPiI]
        exact mul_ne_zero (by norm_num) quarterPiI_ne_zero
      have hdiv : bf / ((Real.pi / 2 : ℂ) * Complex.I) = (kb : ℂ) := hβ
      calc
        bf = (bf / ((Real.pi / 2 : ℂ) * Complex.I)) * ((Real.pi / 2 : ℂ) * Complex.I) :=
          (div_mul_cancel₀ bf hh).symm
        _ = (kb : ℂ) * (Real.pi / 2 : ℂ) * Complex.I := by rw [hdiv]; ring
    have hwf0_int : wf 0 = (n0 : ℂ) * quarterPiI := by
      calc
        wf 0 = (wf 0 / quarterPiI) * quarterPiI := (div_mul_cancel₀ (wf 0) quarterPiI_ne_zero).symm
        _ = (n0 : ℂ) * quarterPiI := by rw [show wf 0 / quarterPiI = ω0 from rfl, hω0]
    have hwf1_int : wf 1 = ((n0 + 2 * d1 : ℤ) : ℂ) * quarterPiI := by
      calc
        wf 1 = (wf 1 / quarterPiI) * quarterPiI := (div_mul_cancel₀ (wf 1) quarterPiI_ne_zero).symm
        _ = (ω0 + ((2 * d1 : ℤ) : ℂ)) * quarterPiI := by
          rw [show wf 1 / quarterPiI = ω1 from rfl, hω1]
        _ = ((n0 + 2 * d1 : ℤ) : ℂ) * quarterPiI := by rw [hω0]; push_cast; ring
    have hwf2_int : wf 2 = ((n0 + 2 * d2 : ℤ) : ℂ) * quarterPiI := by
      calc
        wf 2 = (wf 2 / quarterPiI) * quarterPiI := (div_mul_cancel₀ (wf 2) quarterPiI_ne_zero).symm
        _ = (ω0 + ((2 * d2 : ℤ) : ℂ)) * quarterPiI := by
          rw [show wf 2 / quarterPiI = ω2 from rfl, hω2]
        _ = ((n0 + 2 * d2 : ℤ) : ℂ) * quarterPiI := by rw [hω0]; push_cast; ring
    have hwf3_int : wf 3 = ((n0 + 2 * d3 : ℤ) : ℂ) * quarterPiI := by
      calc
        wf 3 = (wf 3 / quarterPiI) * quarterPiI := (div_mul_cancel₀ (wf 3) quarterPiI_ne_zero).symm
        _ = (ω0 + ((2 * d3 : ℤ) : ℂ)) * quarterPiI := by
          rw [show wf 3 / quarterPiI = ω3 from rfl, hω3]
        _ = ((n0 + 2 * d3 : ℤ) : ℂ) * quarterPiI := by rw [hω0]; push_cast; ring
    have hn0_odd : ¬Even n0 := by
      intro hn0_even
      obtain ⟨r, hr⟩ := hn0_even
      have heven_all : Complex.cosh
          (bf + wf 0 * (bitSpin false : ℂ) + wf 1 * (bitSpin false : ℂ) +
            wf 2 * (bitSpin false : ℂ) + wf 3 * (bitSpin false : ℂ)) ≠ 0 :=
        isFaceStabilizerParams_even_ne_zero h (by simp [bitSpin_false])
      apply heven_all
      rw [cosh_eq_zero_iff]
      refine ⟨a0 + r, ?_⟩
      simp only [bitSpin_false, Complex.ofReal_one, mul_one]
      rw [hbf, hwf0_int, hwf1_int, hwf2_int, hwf3_int]
      have hn0_def : n0 = 2 * a0 + 1 - kb - d1 - d2 - d3 := rfl
      have hlin : (2 * kb + 4 * n0 + 2 * d1 + 2 * d2 + 2 * d3 : ℤ) =
          2 * (2 * (a0 + r) + 1) := by linarith [hn0_def, hr]
      have hlinc : ((2 * kb + 4 * n0 + 2 * d1 + 2 * d2 + 2 * d3 : ℤ) : ℂ) =
          ((2 * (2 * (a0 + r) + 1) : ℤ) : ℂ) := congr_arg Int.cast hlin
      unfold quarterPiI at hlinc ⊢
      push_cast at hlinc ⊢
      linear_combination hlinc * ((Real.pi / 4 : ℂ) * Complex.I)
    obtain ⟨m0, hm0⟩ : ∃ m0 : ℤ, n0 = 2 * m0 + 1 := by
      rw [Int.even_iff] at hn0_odd
      refine ⟨(n0 - 1) / 2, ?_⟩
      omega
    refine ⟨kb, m0, m0 + d1, m0 + d2, m0 + d3, hbf, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hwf0_int, hm0, quarterPiI]; push_cast; ring
    · rw [hwf1_int, hm0, quarterPiI]; push_cast; ring
    · rw [hwf2_int, hm0, quarterPiI]; push_cast; ring
    · rw [hwf3_int, hm0, quarterPiI]; push_cast; ring
    · rw [Int.even_iff]
      have hn0_def : n0 = 2 * a0 + 1 - kb - d1 - d2 - d3 := rfl
      omega
  · rintro ⟨kb, m0, m1, m2, m3, hbf, hwf0, hwf1, hwf2, hwf3, heven⟩
    intro s0 s1 s2 s3
    rw [cosh_eq_zero_iff, parity_boolZeroOne]
    have hq : quarterPiI ≠ 0 := quarterPiI_ne_zero
    set N : ℤ := 2 * kb + (2 * m0 + 1) * (1 - 2 * boolZeroOne s0) +
      (2 * m1 + 1) * (1 - 2 * boolZeroOne s1) +
      (2 * m2 + 1) * (1 - 2 * boolZeroOne s2) +
      (2 * m3 + 1) * (1 - 2 * boolZeroOne s3)
    have harg :
        bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
          wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ) = (N : ℂ) * quarterPiI := by
      rw [hbf, hwf0, hwf1, hwf2, hwf3,
        bitSpin_cast_eq_one_sub_two_boolZeroOne s0,
        bitSpin_cast_eq_one_sub_two_boolZeroOne s1,
        bitSpin_cast_eq_one_sub_two_boolZeroOne s2,
        bitSpin_cast_eq_one_sub_two_boolZeroOne s3]
      dsimp only [N]
      unfold quarterPiI
      push_cast
      ring
    have hN_mod : N % 4 = if Even (boolZeroOne s0 + boolZeroOne s1 +
        boolZeroOne s2 + boolZeroOne s3) then 0 else 2 := by
      split_ifs with hev_s
      · simp only [Int.even_iff] at heven hev_s
        have hb0 := boolZeroOne_cases s0
        have hb1 := boolZeroOne_cases s1
        have hb2 := boolZeroOne_cases s2
        have hb3 := boolZeroOne_cases s3
        rcases hb0 with hb0 | hb0 <;> rcases hb1 with hb1 | hb1 <;>
          rcases hb2 with hb2 | hb2 <;> rcases hb3 with hb3 | hb3 <;>
          simp only [N, hb0, hb1, hb2, hb3] at heven hev_s ⊢ <;> omega
      · simp only [Int.even_iff] at heven hev_s
        have hb0 := boolZeroOne_cases s0
        have hb1 := boolZeroOne_cases s1
        have hb2 := boolZeroOne_cases s2
        have hb3 := boolZeroOne_cases s3
        rcases hb0 with hb0 | hb0 <;> rcases hb1 with hb1 | hb1 <;>
          rcases hb2 with hb2 | hb2 <;> rcases hb3 with hb3 | hb3 <;>
          simp only [N, hb0, hb1, hb2, hb3] at heven hev_s ⊢ <;> omega
    rw [harg]
    constructor
    · rintro ⟨k, hk⟩
      have hmul : (N : ℂ) * quarterPiI = ((4 * k + 2 : ℤ) : ℂ) * quarterPiI := by
        rw [hk]
        unfold quarterPiI
        push_cast
        ring
      have hint : N = 4 * k + 2 := Int.cast_injective (mul_right_cancel₀ hq hmul)
      intro h_ev
      simp only [h_ev, ↓reduceIte] at hN_mod
      omega
    · intro hnot_even
      simp only [hnot_even, ↓reduceIte] at hN_mod
      refine ⟨(N - 2) / 4, ?_⟩
      have hN : N = 4 * ((N - 2) / 4) + 2 := by omega
      have hNc : (N : ℂ) = ((4 * ((N - 2) / 4) + 2 : ℤ) : ℂ) := congr_arg Int.cast hN
      rw [hNc]
      unfold quarterPiI
      push_cast
      ring

/-- Indexed form of `isFaceStabilizerParams_iff` using `m : Fin 4 → ℤ`. -/
theorem isFaceStabilizerParams_iff_fin (bf : ℂ) (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams bf wf ↔
      ∃ (kb : ℤ) (m : Fin 4 → ℤ),
        bf = (kb : ℂ) * (Real.pi / 2 : ℂ) * Complex.I ∧
        (∀ j : Fin 4, wf j = ((2 * m j + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I) ∧
        Even (kb + m 0 + m 1 + m 2 + m 3) := by
  rw [isFaceStabilizerParams_iff]
  constructor
  · rintro ⟨kb, m0, m1, m2, m3, hbf, h0, h1, h2, h3, heven⟩
    refine ⟨kb, ![m0, m1, m2, m3], hbf, ?_, heven⟩
    intro j
    fin_cases j <;> simp [h0, h1, h2, h3]
  · rintro ⟨kb, m, hbf, hwf, heven⟩
    exact ⟨kb, m 0, m 1, m 2, m 3, hbf, hwf 0, hwf 1, hwf 2, hwf 3, heven⟩

/-- **Specialization to the $b_f = 0$ Gauge (Section 5 and Appendix A)**:
for $b_f = 0$, `IsFaceStabilizerParams 0 wf` holds if and only if there exist integers
$m_0, m_1, m_2, m_3 \in \mathbb{Z}$ with $w_{f,j} = (2 m_j + 1)\frac{\pi}{4} i$ and
$m_0 + m_1 + m_2 + m_3$ even. -/
theorem isFaceStabilizerParams_zero_iff (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams 0 wf ↔
      ∃ (m0 m1 m2 m3 : ℤ),
        wf 0 = ((2 * m0 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        wf 1 = ((2 * m1 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        wf 2 = ((2 * m2 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        wf 3 = ((2 * m3 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I ∧
        Even (m0 + m1 + m2 + m3) := by
  rw [isFaceStabilizerParams_iff]
  constructor
  · rintro ⟨kb, m0, m1, m2, m3, hbf, h0, h1, h2, h3, heven⟩
    have hh : (Real.pi / 2 : ℂ) * Complex.I ≠ 0 := by
      rw [halfPiI_eq_two_mul_quarterPiI]
      exact mul_ne_zero (by norm_num) quarterPiI_ne_zero
    have hkb0 : (kb : ℂ) = (0 : ℤ) := by
      apply mul_right_cancel₀ hh
      calc
        (kb : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I)
          = (kb : ℂ) * (Real.pi / 2 : ℂ) * Complex.I := by ring
        _ = 0 := hbf.symm
        _ = ((0 : ℤ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) := by simp
    have hkb : kb = 0 := Int.cast_injective hkb0
    subst hkb
    simp only [zero_add] at heven
    exact ⟨m0, m1, m2, m3, h0, h1, h2, h3, heven⟩
  · rintro ⟨m0, m1, m2, m3, h0, h1, h2, h3, heven⟩
    refine ⟨0, m0, m1, m2, m3, by simp, h0, h1, h2, h3, ?_⟩
    simpa using heven

private lemma two_mul_add_one_quarterPiI_mod_pi_I (m : ℤ) :
    ((2 * m + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I =
      ((if decide (m % 2 ≠ 0) then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) +
        ((m / 2 : ℤ) : ℂ) * Real.pi) * Complex.I := by
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod with hm | hm
  · have hm' : m = 2 * (m / 2) := by omega
    have hmc : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) := by
      exact_mod_cast hm'
    simp only [hm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    rw [hmc]
    ring
  · have hm' : m = 2 * (m / 2) + 1 := by omega
    have hmc : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) + 1 := by
      exact_mod_cast hm'
    simp only [hm, ne_eq, one_ne_zero, not_false_eq_true, decide_true, ↓reduceIte,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    rw [hmc]
    ring

/-- Residue-class formulation of `isFaceStabilizerParams_zero_iff` matching Section 5:
in the $b_f = 0$ gauge, each $w_{f,j}$ lies in $\{\frac{\pi}{4} i, \frac{3\pi}{4} i\}
\pmod{\pi i}$ (parameterized by $c_j \in \{\mathrm{false}, \mathrm{true}\}$ and
$n_j \in \mathbb{Z}$) with an even number of weights in each residue class. -/
theorem isFaceStabilizerParams_zero_iff_mod_pi_I (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams 0 wf ↔
      ∃ (c0 c1 c2 c3 : Bool) (n0 n1 n2 n3 : ℤ),
        wf 0 = ((if c0 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n0 : ℂ) * Real.pi) *
          Complex.I ∧
        wf 1 = ((if c1 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n1 : ℂ) * Real.pi) *
          Complex.I ∧
        wf 2 = ((if c2 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n2 : ℂ) * Real.pi) *
          Complex.I ∧
        wf 3 = ((if c3 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n3 : ℂ) * Real.pi) *
          Complex.I ∧
        Even (boolZeroOne c0 + boolZeroOne c1 + boolZeroOne c2 + boolZeroOne c3) := by
  rw [isFaceStabilizerParams_zero_iff]
  constructor
  · rintro ⟨m0, m1, m2, m3, h0, h1, h2, h3, heven⟩
    refine ⟨decide (m0 % 2 ≠ 0), decide (m1 % 2 ≠ 0), decide (m2 % 2 ≠ 0), decide (m3 % 2 ≠ 0),
      m0 / 2, m1 / 2, m2 / 2, m3 / 2,
      h0.trans (two_mul_add_one_quarterPiI_mod_pi_I m0),
      h1.trans (two_mul_add_one_quarterPiI_mod_pi_I m1),
      h2.trans (two_mul_add_one_quarterPiI_mod_pi_I m2),
      h3.trans (two_mul_add_one_quarterPiI_mod_pi_I m3), ?_⟩
    rw [Int.even_iff] at heven ⊢
    have h0m : m0 % 2 = 0 ∨ m0 % 2 = 1 := by omega
    have h1m : m1 % 2 = 0 ∨ m1 % 2 = 1 := by omega
    have h2m : m2 % 2 = 0 ∨ m2 % 2 = 1 := by omega
    have h3m : m3 % 2 = 0 ∨ m3 % 2 = 1 := by omega
    rcases h0m with h0m | h0m <;> rcases h1m with h1m | h1m <;>
      rcases h2m with h2m | h2m <;> rcases h3m with h3m | h3m <;>
      simp [boolZeroOne, h0m, h1m, h2m, h3m] at heven ⊢ <;> omega
  · rintro ⟨c0, c1, c2, c3, n0, n1, n2, n3, h0, h1, h2, h3, heven⟩
    refine ⟨2 * n0 + boolZeroOne c0, 2 * n1 + boolZeroOne c1,
      2 * n2 + boolZeroOne c2, 2 * n3 + boolZeroOne c3, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0]; cases c0 <;> simp [boolZeroOne] <;> ring
    · rw [h1]; cases c1 <;> simp [boolZeroOne] <;> ring
    · rw [h2]; cases c2 <;> simp [boolZeroOne] <;> ring
    · rw [h3]; cases c3 <;> simp [boolZeroOne] <;> ring
    · rw [Int.even_iff] at heven ⊢
      omega

/-- Deng–Das Sarma–Li's isotropic face parameters $(b_f, w_{f,j}) = (0, \frac{\pi}{4} i)$ satisfy
`IsFaceStabilizerParams`. -/
theorem dengIsotropicParams_isFaceStabilizerParams :
    IsFaceStabilizerParams dengIsotropicParams.bf dengIsotropicParams.wf := by
  rw [dengIsotropicParams_bf, isFaceStabilizerParams_zero_iff]
  refine ⟨0, 0, 0, 0, ?_, ?_, ?_, ?_, by simp⟩ <;>
    simp [dengIsotropicParams_wf]

/-- Rescaled cosine single-face stabilizer criterion for $(b, w_j) = (b_f / i, w_{f,j} / i)$,
replacing $\cosh$ with $\cos$ (cf. Appendix A–B rescaling convention). -/
def IsFaceStabilizerCosParams (b : ℂ) (w : Fin 4 → ℂ) : Prop :=
  ∀ s0 s1 s2 s3 : Bool,
    Complex.cos
      (b + w 0 * (bitSpin s0 : ℂ) + w 1 * (bitSpin s1 : ℂ) +
        w 2 * (bitSpin s2 : ℂ) + w 3 * (bitSpin s3 : ℂ)) = 0 ↔
      bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1

/-- Definitional expansion of `IsFaceStabilizerCosParams`. -/
lemma isFaceStabilizerCosParams_def (b : ℂ) (w : Fin 4 → ℂ) :
    IsFaceStabilizerCosParams b w ↔
      ∀ s0 s1 s2 s3 : Bool,
        Complex.cos
          (b + w 0 * (bitSpin s0 : ℂ) + w 1 * (bitSpin s1 : ℂ) +
            w 2 * (bitSpin s2 : ℂ) + w 3 * (bitSpin s3 : ℂ)) = 0 ↔
          bitSpin s0 * bitSpin s1 * bitSpin s2 * bitSpin s3 = -1 :=
  Iff.rfl

/-- Equivalence between `IsFaceStabilizerParams bf wf` and the rescaled cosine criterion
`IsFaceStabilizerCosParams (bf / I) (fun j ↦ wf j / I)`. -/
theorem isFaceStabilizerParams_iff_cos (bf : ℂ) (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams bf wf ↔
      IsFaceStabilizerCosParams (bf / Complex.I) (fun j ↦ wf j / Complex.I) := by
  simp only [isFaceStabilizerParams_def, isFaceStabilizerCosParams_def]
  refine forall_congr' fun s0 ↦ forall_congr' fun s1 ↦ forall_congr' fun s2 ↦
    forall_congr' fun s3 ↦ ?_
  have harg :
      (bf / Complex.I + (wf 0 / Complex.I) * (bitSpin s0 : ℂ) +
        (wf 1 / Complex.I) * (bitSpin s1 : ℂ) +
        (wf 2 / Complex.I) * (bitSpin s2 : ℂ) +
        (wf 3 / Complex.I) * (bitSpin s3 : ℂ)) * Complex.I =
      bf + wf 0 * (bitSpin s0 : ℂ) + wf 1 * (bitSpin s1 : ℂ) +
        wf 2 * (bitSpin s2 : ℂ) + wf 3 * (bitSpin s3 : ℂ) := by
    field_simp [Complex.I_ne_zero]
  rw [← Complex.cosh_mul_I, harg]

/-- Equivalence between `IsFaceStabilizerCosParams b w` and
`IsFaceStabilizerParams (b * I) (fun j ↦ w j * I)`. -/
theorem isFaceStabilizerCosParams_iff_mul_I (b : ℂ) (w : Fin 4 → ℂ) :
    IsFaceStabilizerCosParams b w ↔
      IsFaceStabilizerParams (b * Complex.I) (fun j ↦ w j * Complex.I) := by
  rw [isFaceStabilizerParams_iff_cos]
  have hb : b * Complex.I / Complex.I = b := mul_div_cancel_right₀ b Complex.I_ne_zero
  have hw : (fun j : Fin 4 ↦ w j * Complex.I / Complex.I) = w := by
    ext j
    exact mul_div_cancel_right₀ (w j) Complex.I_ne_zero
  rw [hb, hw]

/-- Complete classification of rescaled cosine face parameters $(b, w_0, w_1, w_2, w_3) \in
\mathbb{C}^5$: $b = k_b \frac{\pi}{2}$ and $w_j = (2 m_j + 1) \frac{\pi}{4}$ with
$k_b + m_0 + m_1 + m_2 + m_3$ even. -/
theorem isFaceStabilizerCosParams_iff (b : ℂ) (w : Fin 4 → ℂ) :
    IsFaceStabilizerCosParams b w ↔
      ∃ (kb m0 m1 m2 m3 : ℤ),
        b = (kb : ℂ) * (Real.pi / 2 : ℂ) ∧
        w 0 = ((2 * m0 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        w 1 = ((2 * m1 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        w 2 = ((2 * m2 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        w 3 = ((2 * m3 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        Even (kb + m0 + m1 + m2 + m3) := by
  rw [isFaceStabilizerCosParams_iff_mul_I, isFaceStabilizerParams_iff]
  constructor
  · rintro ⟨kb, m0, m1, m2, m3, hb, h0, h1, h2, h3, heven⟩
    refine ⟨kb, m0, m1, m2, m3, ?_, ?_, ?_, ?_, ?_, heven⟩
    · exact mul_right_cancel₀ Complex.I_ne_zero hb
    · exact mul_right_cancel₀ Complex.I_ne_zero h0
    · exact mul_right_cancel₀ Complex.I_ne_zero h1
    · exact mul_right_cancel₀ Complex.I_ne_zero h2
    · exact mul_right_cancel₀ Complex.I_ne_zero h3
  · rintro ⟨kb, m0, m1, m2, m3, hb, h0, h1, h2, h3, heven⟩
    refine ⟨kb, m0, m1, m2, m3, ?_, ?_, ?_, ?_, ?_, heven⟩
    · rw [hb]
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [h3]

/-- Specialization of `isFaceStabilizerCosParams_iff` to $b = 0$:
$w_j = (2 m_j + 1) \frac{\pi}{4}$ with $m_0 + m_1 + m_2 + m_3$ even. -/
theorem isFaceStabilizerCosParams_zero_iff (w : Fin 4 → ℂ) :
    IsFaceStabilizerCosParams 0 w ↔
      ∃ (m0 m1 m2 m3 : ℤ),
        w 0 = ((2 * m0 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        w 1 = ((2 * m1 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        w 2 = ((2 * m2 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        w 3 = ((2 * m3 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        Even (m0 + m1 + m2 + m3) := by
  rw [isFaceStabilizerCosParams_iff_mul_I, zero_mul, isFaceStabilizerParams_zero_iff]
  constructor
  · rintro ⟨m0, m1, m2, m3, h0, h1, h2, h3, heven⟩
    exact ⟨m0, m1, m2, m3,
      mul_right_cancel₀ Complex.I_ne_zero h0,
      mul_right_cancel₀ Complex.I_ne_zero h1,
      mul_right_cancel₀ Complex.I_ne_zero h2,
      mul_right_cancel₀ Complex.I_ne_zero h3, heven⟩
  · rintro ⟨m0, m1, m2, m3, h0, h1, h2, h3, heven⟩
    exact ⟨m0, m1, m2, m3,
      by rw [h0], by rw [h1], by rw [h2], by rw [h3], heven⟩

/-- Evaluation of the lattice face factor `gammaFace W Lx Ly f S` in terms of `singleFaceFactor`. -/
lemma gammaFace_eq_singleFaceFactor (W : FRRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaFace W Lx Ly f S =
      singleFaceFactor W.bf W.wf
        (S (edgeEquiv Lx Ly (faceEdge1 f))) (S (edgeEquiv Lx Ly (faceEdge2 f)))
        (S (edgeEquiv Lx Ly (faceEdge3 f))) (S (edgeEquiv Lx Ly (faceEdge4 f))) := by
  rw [gammaFace_def, singleFaceFactor_def, spinAtC_def, spinAtC_def, spinAtC_def, spinAtC_def,
    spinAt_def, spinAt_def, spinAt_def, spinAt_def]

/-- Any FRRBM parameter set satisfying `IsFaceStabilizerParams W.bf W.wf` obeys every face
stabilizer equation $B_f |\Psi_{\mathrm{FRRBM}}\rangle = |\Psi_{\mathrm{FRRBM}}\rangle$ on any
torus. -/
theorem faceOp_frrbmState_eq_self (W : FRRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hface : IsFaceStabilizerParams W.bf W.wf) (f : Fin Lx × Fin Ly) :
    faceOp f (frrbmState W Lx Ly) = frrbmState W Lx Ly := by
  refine (faceOp_frrbmState_eq_self_iff W Lx Ly).mpr (fun S hS g ↦ ?_) f
  rw [frrbmWave_def] at hS
  have hprod : (∏ f' : Fin Lx × Fin Ly, gammaFace W Lx Ly f' S) ≠ 0 :=
    fun hz ↦ hS (by rw [hz, mul_zero])
  have hg : gammaFace W Lx Ly g S ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod) g (Finset.mem_univ g)
  rw [gammaFace_eq_singleFaceFactor, ne_eq, singleFaceFactor_eq_zero_iff, hface] at hg
  rw [faceFlux_def, spinAt_def, spinAt_def, spinAt_def, spinAt_def]
  cases h1 : S (edgeEquiv Lx Ly (faceEdge1 g)) <;>
    cases h2 : S (edgeEquiv Lx Ly (faceEdge2 g)) <;>
    cases h3 : S (edgeEquiv Lx Ly (faceEdge3 g)) <;>
    cases h4 : S (edgeEquiv Lx Ly (faceEdge4 g)) <;>
    simp_all [bitSpin_false, bitSpin_true]

end

end Papers.arxiv_2407_01451
