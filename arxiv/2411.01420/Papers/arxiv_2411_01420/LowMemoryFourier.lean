module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_01420.Algorithm1Channel
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Appendix A Low-Memory Register, Binomial State $|\psi_p\rangle$, and Discrete Fourier Basis

Formalizes the signed integer ancilla register `Fin (2 * N)`, the normalized binomial initial
state $|\psi_p\rangle$, the hypergeometric noise distribution backed by
`TauCeti.Probability.hypergeometricWeight`, the centered discrete Fourier matrix $F$, the cyclic
shift operator $Q$ and Hermitian generator $T$ satisfying $\exp(-i T) = Q$, and the exact
Fourier-basis probability distribution $f(l) = (2\cos(\pi l / (2N)))^{4p} / (2\binom{4p}{2p} N)$
from Appendix A (`main.tex:656-740`) of Pulkit Sinha, *Dimension Independent and Computationally
Efficient Shadow Tomography* (`arXiv:2411.01420`).

## Main definitions

- `centeredInt`, `algo2Estimate`: signed coordinates $x \in [-N, N - 1]$ on `Fin (2 * N)` and
  Algorithm 2 estimator $\mu / n$ (`main.tex:658,679,719`).
- `hyperNoisePMF`: symmetric hypergeometric noise PMF backed by
  `TauCeti.Probability.hypergeometricWeight (4 * p) (2 * p) (2 * p)` (`main.tex:686-692`).
- `psiP`, `psiPMat`: normalized binomial ancilla state $|\psi_p\rangle$ (`main.tex:662`).
- `fourierMat`, `shiftOp`, `genTEigenval`, `genT`: discrete Fourier matrix $F$, cyclic shift $Q$,
  and generator $T$ (`main.tex:668-671,728-730`).
- `fourierProb`, `fourierPMF`, `fourierPiPMF`: exact Fourier-basis probability law
  (`main.tex:734-740`).

## Main results

- `sum_choose_sq`, `norm_sq_psiP`, `trace_psiPMat`: Vandermonde normalization of $|\psi_p\rangle$.
- `fourierMat_mem_unitaryGroup`, `exp_neg_I_genT_eq_shiftOp`: unitarity of $F$ and $\exp(-iT) = Q$.
- `fourier_conj_mulVec_psiP`, `sum_fourierProb`, `fourierProb_zero_eq_zero`, `fourierProb_symm`:
  exact Fourier transform of $|\psi_p\rangle$ and symmetry of $f(l)$.
-/

public section

noncomputable section

open Cslib.Quantum Matrix TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder

namespace Papers.arxiv_2411_01420

/-! ### Signed Register Coordinates, Hypergeometric Noise, and $|\psi_p\rangle$ -/

section LowMemoryRegister

/-- Signed integer coordinate $x \in [-N, N - 1] \cap \mathbb{Z}$ corresponding to computational
basis index `x : Fin (2 * N)` (`main.tex:658`). -/
def centeredInt (N : ℕ) (x : Fin (2 * N)) : ℤ :=
  (x.1 : ℤ) - (N : ℤ)

theorem centeredInt_eq (N : ℕ) (x : Fin (2 * N)) :
    centeredInt N x = (x.1 : ℤ) - (N : ℤ) := by
  rw [centeredInt]

theorem abs_centeredInt_le (N : ℕ) (x : Fin (2 * N)) :
    |centeredInt N x| ≤ (N : ℤ) := by
  rw [centeredInt, abs_le]
  omega

/-- Classical post-processing estimator of Algorithm 2: $\mu / n$ (`main.tex:679,719`). -/
def algo2Estimate (n N : ℕ) (μ : Fin (2 * N)) : ℝ :=
  (centeredInt N μ : ℝ) / (n : ℝ)

theorem algo2Estimate_eq (n N : ℕ) (μ : Fin (2 * N)) :
    algo2Estimate n N μ = (centeredInt N μ : ℝ) / (n : ℝ) := by
  rw [algo2Estimate]

/-- Exact hypergeometric noise PMF on `Fin (2 * p + 1)` representing $p + S \in \{0, \dots, 2p\}$
(`main.tex:686-692`), defined directly via `TauCeti.Probability.hypergeometricWeight`. -/
def hyperNoisePMF (p : ℕ) : PMF (Fin (2 * p + 1)) :=
  PMF.ofFintype
    (fun y ↦ hypergeometricWeight (4 * p) (2 * p) (2 * p) y.1)
    (by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ hypergeometricWeight (4 * p) (2 * p) (2 * p) k)]
      exact sum_hypergeometricWeight (by omega) (by omega))

theorem hyperNoisePMF_apply (p : ℕ) (y : Fin (2 * p + 1)) :
    hyperNoisePMF p y = hypergeometricWeight (4 * p) (2 * p) (2 * p) y.1 := by
  rw [hyperNoisePMF, PMF.ofFintype_apply]

theorem hyperNoisePMF_toReal (p : ℕ) (y : Fin (2 * p + 1)) :
    (hyperNoisePMF p y).toReal =
      ((Nat.choose (2 * p) y.1 : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) := by
  have hy : y.1 ≤ 2 * p := Nat.lt_succ_iff.mp y.2
  rw [hyperNoisePMF_apply, hypergeometricWeight_of_le hy]
  have hsub : 4 * p - 2 * p = 2 * p := by omega
  rw [hsub, Nat.choose_symm hy, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, sq]

/-- Vandermonde identity $\sum_{i=0}^{2p} \binom{2p}{i}^2 = \binom{4p}{2p}$
(`main.tex:688`). -/
theorem sum_choose_sq (p : ℕ) :
    ∑ i ∈ Finset.range (2 * p + 1), (Nat.choose (2 * p) i) ^ 2 = Nat.choose (4 * p) (2 * p) := by
  have hsum := sum_hypergeometricWeight (N := 4 * p) (K := 2 * p) (n := 2 * p) (by omega) (by omega)
  have hpos : 0 < Nat.choose (4 * p) (2 * p) := Nat.choose_pos (by omega)
  have hne0 : ((Nat.choose (4 * p) (2 * p) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hneT : ((Nat.choose (4 * p) (2 * p) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hterm : ∀ i ∈ Finset.range (2 * p + 1),
      hypergeometricWeight (4 * p) (2 * p) (2 * p) i =
        (((Nat.choose (2 * p) i) ^ 2 : ℕ) : ℝ≥0∞) *
          ((Nat.choose (4 * p) (2 * p) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro i hi
    have hi_le : i ≤ 2 * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hypergeometricWeight_of_le hi_le, div_eq_mul_inv]
    have hsub : 4 * p - 2 * p = 2 * p := by omega
    rw [hsub, Nat.choose_symm hi_le, Nat.cast_pow, sq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv,
    ENNReal.div_eq_one_iff hne0 hneT] at hsum
  have hcast : ((∑ i ∈ Finset.range (2 * p + 1), (Nat.choose (2 * p) i) ^ 2 : ℕ) : ℝ≥0∞) =
      ((Nat.choose (4 * p) (2 * p) : ℕ) : ℝ≥0∞) := by
    simpa [Nat.cast_sum] using hsum
  exact Nat.cast_injective hcast

/-- Initial binomial ancilla state vector $|\psi_p\rangle$ on `Fin (2 * N)` (`main.tex:662`). -/
def psiP (N p : ℕ) (x : Fin (2 * N)) : ℂ :=
  if N - p ≤ x.1 then
    (((Nat.choose (2 * p) (x.1 - (N - p)) : ℝ) /
      Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ) : ℝ) : ℂ)
  else 0

theorem psiP_apply (N p : ℕ) (x : Fin (2 * N)) :
    psiP N p x =
      if N - p ≤ x.1 then
        (((Nat.choose (2 * p) (x.1 - (N - p)) : ℝ) /
          Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ) : ℝ) : ℂ)
      else 0 := by
  rw [psiP]

/-- Normalization of $|\psi_p\rangle$: $\sum_{x \in R} |\langle x | \psi_p \rangle|^2 = 1$
whenever `p < N` (`main.tex:686-689`). -/
theorem norm_sq_psiP {N p : ℕ} (hpN : p < N) :
    ∑ x : Fin (2 * N), ‖psiP N p x‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < (Nat.choose (4 * p) (2 * p) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsq : ∀ x : Fin (2 * N), ‖psiP N p x‖ ^ 2 =
      if N - p ≤ x.1 ∧ x.1 ≤ N + p then
        ((Nat.choose (2 * p) (x.1 - (N - p)) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)
      else 0 := fun x ↦ by
    rw [psiP_apply]
    by_cases h1 : N - p ≤ x.1
    · simp only [h1, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hpos.le, true_and]
      by_cases h2 : x.1 ≤ N + p
      · simp [h2]
      · have hgt : 2 * p < x.1 - (N - p) := by omega
        simp [h2, Nat.choose_eq_zero_of_lt hgt]
    · simp [h1]
  simp_rw [hsq]
  rw [← Finset.sum_filter]
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) ↦ N - p ≤ x.1 ∧ x.1 ≤ N + p),
        ((Nat.choose (2 * p) (x.1 - (N - p)) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) =
      ∑ i ∈ Finset.range (2 * p + 1),
        ((Nat.choose (2 * p) i : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) := by
    refine Finset.sum_bij (fun x _ ↦ x.1 - (N - p)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h₁ := (Finset.mem_filter.mp hx₁).2
      have h₂ := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    · intro i hi
      have hi_lt : i < 2 * p + 1 := Finset.mem_range.mp hi
      refine ⟨⟨N - p + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_div]
  have hsumR : (∑ i ∈ Finset.range (2 * p + 1), (Nat.choose (2 * p) i : ℝ) ^ 2) =
      (Nat.choose (4 * p) (2 * p) : ℝ) := by
    exact_mod_cast sum_choose_sq p
  rw [hsumR, div_self hpos.ne']

/-- Density matrix $|\psi_p\rangle\langle\psi_p|$ on `Fin (2 * N)`. -/
def psiPMat (N p : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun x y ↦ psiP N p x * star (psiP N p y)

theorem psiPMat_apply (N p : ℕ) (x y : Fin (2 * N)) :
    psiPMat N p x y = psiP N p x * star (psiP N p y) := by
  rw [psiPMat, Matrix.of_apply]

theorem posSemidef_psiPMat (N p : ℕ) : (psiPMat N p).PosSemidef := by
  let A : Matrix Unit (Fin (2 * N)) ℂ := Matrix.of fun _ x ↦ star (psiP N p x)
  have h : psiPMat N p = Aᴴ * A := by
    ext x y
    simp [psiPMat, A, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self A

theorem trace_psiPMat {N p : ℕ} (hpN : p < N) : (psiPMat N p).trace = 1 := by
  rw [Matrix.trace]
  have hdiag : ∀ x : Fin (2 * N), psiPMat N p x x = ((‖psiP N p x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [psiPMat_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [Matrix.diag_apply, hdiag, ← Complex.ofReal_sum, norm_sq_psiP hpN, Complex.ofReal_one]

end LowMemoryRegister

/-! ### Discrete Fourier Matrix, Cyclic Shift $Q$, Generator $T$, and Fourier Law -/

section FourierAndGenerator

/-- Key orthogonality sum for the centered discrete Fourier transform on `Fin (2 * N)`. -/
private lemma sum_fourier_phase {N : ℕ} (hN : 0 < N) (d : ℤ) :
    (∑ k : Fin (2 * N),
      Complex.exp (Complex.I * Real.pi * (d : ℂ) * (centeredInt N k : ℂ) / (N : ℂ))) =
      if (2 * (N : ℤ)) ∣ d then (2 * (N : ℂ)) else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ω : ℂ := Complex.exp (Complex.I * Real.pi * (d : ℂ) / (N : ℂ))
  have hterm : ∀ k : Fin (2 * N),
      Complex.exp (Complex.I * Real.pi * (d : ℂ) * (centeredInt N k : ℂ) / (N : ℂ)) =
        Complex.exp (-(Complex.I * Real.pi * (d : ℂ))) * ω ^ k.1 := fun k ↦ by
    rw [centeredInt_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    field_simp [hN_ne]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hdvd : (2 * (N : ℤ)) ∣ d
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      have harg : Complex.I * Real.pi * ((2 * (N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [show ω = Complex.exp (Complex.I * Real.pi * ((2 * (N : ℤ) * q : ℤ) : ℂ) / (N : ℂ))
        from rfl, harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    have hpref : Complex.exp (-(Complex.I * Real.pi * ((2 * (N : ℤ) * q : ℤ) : ℂ))) = 1 := by
      have harg : -(Complex.I * Real.pi * ((2 * (N : ℤ) * q : ℤ) : ℂ)) =
          ((-(N : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-(N : ℤ) * q)
    rw [hpref, one_mul]
    simp [hω1]
  · simp only [hdvd, ↓reduceIte]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [show ω = Complex.exp (Complex.I * Real.pi * (d : ℂ) / (N : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hd_eq : (d : ℂ) = ((2 * (N : ℤ) * q : ℤ) : ℂ) := by
        have hmul := congrArg (fun z : ℂ ↦ z * (N : ℂ)) hq
        simp only [div_mul_cancel₀ _ hN_ne] at hmul
        have hfac : Complex.I * (Real.pi : ℂ) * ((d : ℂ) - ((2 * (N : ℤ) * q : ℤ) : ℂ)) = 0 := by
          push_cast
          linear_combination hmul
        have hne : Complex.I * (Real.pi : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hpi_ne
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
      have hd_int : d = 2 * (N : ℤ) * q := Int.cast_injective hd_eq
      exact hdvd ⟨q, hd_int⟩
    have hpow : ω ^ (2 * N) = 1 := by
      rw [show ω = Complex.exp (Complex.I * Real.pi * (d : ℂ) / (N : ℂ)) from rfl,
        ← Complex.exp_nat_mul]
      have harg : ((2 * N : ℕ) : ℂ) * (Complex.I * Real.pi * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hsum0 : (∑ k : Fin (2 * N), ω ^ k.1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k), geom_sum_eq hω_ne, hpow, sub_self, zero_div]
    rw [hsum0, mul_zero]

/-- Centered discrete Fourier matrix $F$ on `Fin (2 * N)` (`main.tex:728,735`):
column $l$ is the Fourier eigenstate $|f_l\rangle$ with amplitude
$(2N)^{-1/2} \exp(i \pi (l - N)(x - N) / N)$. -/
def fourierMat (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun x l ↦
    (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) * (centeredInt N x : ℂ) / (N : ℂ))

theorem fourierMat_apply (N : ℕ) (x l : Fin (2 * N)) :
    fourierMat N x l =
      (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
          (centeredInt N x : ℂ) / (N : ℂ)) := by
  rw [fourierMat, Matrix.of_apply]

theorem fourierMat_mem_unitaryGroup {N : ℕ} (hN : 0 < N) :
    fourierMat N ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMat_apply, Matrix.one_apply]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N_ne : (2 * (N : ℂ)) ≠ 0 := by
    have : (2 * (N : ℝ)) ≠ 0 := h2N_pos.ne'
    exact_mod_cast this
  have hprod : ∀ x : Fin (2 * N),
      star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (centeredInt N l₁ : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) *
        ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (centeredInt N l₂ : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) =
      ((2 * (N : ℂ))⁻¹) *
        Complex.exp (Complex.I * Real.pi * ((centeredInt N l₂ - centeredInt N l₁ : ℤ) : ℂ) *
          (centeredInt N x : ℂ) / (N : ℂ)) := fun x ↦ by
    have hconj_exp :
        star (Complex.exp (Complex.I * Real.pi * (centeredInt N l₁ : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) =
          Complex.exp (-(Complex.I * Real.pi * (centeredInt N l₁ : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_natCast]
      ring
    have hsqrt : star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ)) = (2 * (N : ℂ))⁻¹ := by
      have hreal : (Real.sqrt (2 * (N : ℝ)))⁻¹ * (Real.sqrt (2 * (N : ℝ)))⁻¹ =
          (2 * (N : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt h2N_pos.le]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hreal]
      push_cast; rfl
    rw [star_mul, hconj_exp]
    calc
      Complex.exp (-(Complex.I * Real.pi * (centeredInt N l₁ : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) *
          star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (centeredInt N l₂ : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ)))
        = (star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ))) *
            (Complex.exp (-(Complex.I * Real.pi * (centeredInt N l₁ : ℂ) *
              (centeredInt N x : ℂ) / (N : ℂ))) *
            Complex.exp (Complex.I * Real.pi * (centeredInt N l₂ : ℂ) *
              (centeredInt N x : ℂ) / (N : ℂ))) := by ring
      _ = (2 * (N : ℂ))⁻¹ *
            Complex.exp (Complex.I * Real.pi * ((centeredInt N l₂ - centeredInt N l₁ : ℤ) : ℂ) *
              (centeredInt N x : ℂ) / (N : ℂ)) := by
            rw [hsqrt, ← Complex.exp_add]
            congr 2
            push_cast
            ring
  simp_rw [hprod, ← Finset.mul_sum, sum_fourier_phase hN]
  have hdvd_iff : (2 * (N : ℤ)) ∣ (centeredInt N l₂ - centeredInt N l₁) ↔ l₁ = l₂ := by
    rw [centeredInt_eq, centeredInt_eq]
    constructor
    · rintro ⟨q, hq⟩
      have hl1 : (l₁.1 : ℤ) < 2 * (N : ℤ) := by exact_mod_cast l₁.2
      have hl2 : (l₂.1 : ℤ) < 2 * (N : ℤ) := by exact_mod_cast l₂.2
      have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have hq0 : q = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : q ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ q := by omega
          nlinarith
      subst hq0
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨0, by ring⟩
  by_cases h : l₁ = l₂
  · subst h
    simp only [sub_self, dvd_zero, ↓reduceIte]
    exact inv_mul_cancel₀ h2N_ne
  · have hd : ¬ (2 * (N : ℤ)) ∣ (centeredInt N l₂ - centeredInt N l₁) := mt hdvd_iff.mp h
    simp only [hd, h, ↓reduceIte, mul_zero]

/-- Cyclic increment operator $Q |x\rangle = |x + 1 \pmod{2N}\rangle$ (`main.tex:668`). -/
def shiftOp (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun y x ↦ if y.1 = (x.1 + 1) % (2 * N) then 1 else 0

theorem shiftOp_apply (N : ℕ) (y x : Fin (2 * N)) :
    shiftOp N y x = if y.1 = (x.1 + 1) % (2 * N) then 1 else 0 := by
  rw [shiftOp, Matrix.of_apply]

theorem shiftOp_pow_apply {N : ℕ} (hN : 0 < N) (s : ℕ) (y x : Fin (2 * N)) :
    ((shiftOp N) ^ s) y x = if y.1 = (x.1 + s) % (2 * N) then 1 else 0 := by
  induction s generalizing y x with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt x.2]
    by_cases h : y = x
    · subst h; simp
    · have hne : y.1 ≠ x.1 := fun heq ↦ h (Fin.ext heq)
      simp [h, hne]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]
    let z0 : Fin (2 * N) := ⟨(x.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single z0]
    · rw [ih y z0, shiftOp_apply]
      have hmod : (z0.1 + s) % (2 * N) = (x.1 + (s + 1)) % (2 * N) := by
        simp only [z0, Nat.mod_add_mod, add_assoc, add_comm 1 s]
      simp [z0, hmod]
    · intro z _ hz
      rw [shiftOp_apply]
      have hne : z.1 ≠ (x.1 + 1) % (2 * N) := fun heq ↦ hz (Fin.ext heq)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Eigenvalue $\pi (l - N) / N$ of the Hermitian shift generator $T$ (`main.tex:670,730`). -/
def genTEigenval (N : ℕ) (l : Fin (2 * N)) : ℝ :=
  Real.pi * (centeredInt N l : ℝ) / (N : ℝ)

theorem genTEigenval_eq (N : ℕ) (l : Fin (2 * N)) :
    genTEigenval N l = Real.pi * (centeredInt N l : ℝ) / (N : ℝ) := by
  rw [genTEigenval]

/-- Hermitian generator $T = F \, \mathrm{diag}(\pi (l - N) / N) \, F^\dagger$ satisfying
$\exp(-i T) = Q$ (`main.tex:670,730`). -/
def genT (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  fourierMat N * Matrix.diagonal (fun l ↦ (genTEigenval N l : ℂ)) * (fourierMat N)ᴴ

theorem genT_eq (N : ℕ) :
    genT N = fourierMat N * Matrix.diagonal (fun l ↦ (genTEigenval N l : ℂ)) * (fourierMat N)ᴴ := by
  rw [genT]

theorem genT_isHermitian (N : ℕ) : (genT N).IsHermitian := by
  rw [Matrix.IsHermitian, genT, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext l₁ l₂
  by_cases h : l₁ = l₂ <;> simp [h]

/-- Exact generator identity $\exp(-i T) = Q$ (`main.tex:670`). -/
theorem exp_neg_I_genT_eq_shiftOp {N : ℕ} (hN : 0 < N) :
    NormedSpace.exp (-Complex.I • genT N) = shiftOp N := by
  have hF := fourierMat_mem_unitaryGroup hN
  have hF_mul : fourierMat N * (fourierMat N)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hF
  have hF_unit : IsUnit (fourierMat N) := isUnit_iff_exists_inv.mpr ⟨(fourierMat N)ᴴ, hF_mul⟩
  have hF_inv : (fourierMat N)⁻¹ = (fourierMat N)ᴴ := Matrix.inv_eq_right_inv hF_mul
  have hsmul : -Complex.I • genT N =
      fourierMat N * Matrix.diagonal (fun l ↦ -Complex.I * (genTEigenval N l : ℂ)) *
        (fourierMat N)⁻¹ := by
    rw [hF_inv, genT, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext l₁ l₂
    by_cases h : l₁ = l₂ <;> simp [h]
  rw [hsmul, Matrix.exp_conj _ _ hF_unit, hF_inv, Matrix.exp_diagonal]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N_ne : (2 * (N : ℂ)) ≠ 0 := by
    have : (2 * (N : ℝ)) ≠ 0 := h2N_pos.ne'
    exact_mod_cast this
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext y x
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, fourierMat_apply,
    shiftOp_apply, Pi.exp_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ l : Fin (2 * N),
      (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N y : ℂ) / (N : ℂ)) *
        NormedSpace.exp (-Complex.I * (genTEigenval N l : ℂ)) *
        star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) =
      (2 * (N : ℂ))⁻¹ *
        Complex.exp (Complex.I * Real.pi * ((centeredInt N y - centeredInt N x - 1 : ℤ) : ℂ) *
          (centeredInt N l : ℂ) / (N : ℂ)) := fun l ↦ by
    have hexp_eq : NormedSpace.exp (-Complex.I * (genTEigenval N l : ℂ)) =
        Complex.exp (-Complex.I * (genTEigenval N l : ℂ)) := (Complex.exp_eq_exp_ℂ).symm ▸ rfl
    have hconj_exp :
        star (Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) =
          Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_natCast]
      ring
    have hsqrt : ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ)) *
        star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ)) = (2 * (N : ℂ))⁻¹ := by
      have hreal : (Real.sqrt (2 * (N : ℝ)))⁻¹ * (Real.sqrt (2 * (N : ℝ)))⁻¹ =
          (2 * (N : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt h2N_pos.le]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hreal]
      push_cast; rfl
    rw [hexp_eq, star_mul, hconj_exp]
    calc
      (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N y : ℂ) / (N : ℂ)) *
        Complex.exp (-Complex.I * (genTEigenval N l : ℂ)) *
        (Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) *
          star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ)))
        = ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
            star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
              (centeredInt N y : ℂ) / (N : ℂ)) *
            Complex.exp (-Complex.I * (genTEigenval N l : ℂ)) *
            Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
              (centeredInt N x : ℂ) / (N : ℂ)))) := by ring
      _ = (2 * (N : ℂ))⁻¹ *
            Complex.exp (Complex.I * Real.pi * ((centeredInt N y - centeredInt N x - 1 : ℤ) : ℂ) *
              (centeredInt N l : ℂ) / (N : ℂ)) := by
            rw [hsqrt, ← Complex.exp_add, ← Complex.exp_add, genTEigenval_eq]
            congr 2
            push_cast
            field_simp [hN_ne]
            ring
  simp_rw [hterm, ← Finset.mul_sum, sum_fourier_phase hN]
  have hdvd_iff : (2 * (N : ℤ)) ∣ (centeredInt N y - centeredInt N x - 1) ↔
      y.1 = (x.1 + 1) % (2 * N) := by
    rw [centeredInt_eq, centeredInt_eq]
    have hx_lt : (x.1 : ℤ) < 2 * (N : ℤ) := by exact_mod_cast x.2
    have hy_lt : (y.1 : ℤ) < 2 * (N : ℤ) := by exact_mod_cast y.2
    have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    by_cases hx : x.1 + 1 < 2 * N
    · rw [Nat.mod_eq_of_lt hx]
      constructor
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : q ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ q := by omega
            nlinarith
        subst hq0; omega
      · intro hy; exact ⟨0, by omega⟩
    · have hx_eq : x.1 + 1 = 2 * N := by omega
      rw [hx_eq, Nat.mod_self]
      constructor
      · rintro ⟨q, hq⟩
        have hq1 : q = -1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : q ≤ -2 := by omega
            nlinarith
          · have : 0 ≤ q := by omega
            nlinarith
        subst hq1; omega
      · intro hy; exact ⟨-1, by omega⟩
  by_cases h : y.1 = (x.1 + 1) % (2 * N)
  · have hd : (2 * (N : ℤ)) ∣ (centeredInt N y - centeredInt N x - 1) := hdvd_iff.mpr h
    simp only [hd, h, ↓reduceIte]
    exact inv_mul_cancel₀ h2N_ne
  · have hd : ¬ (2 * (N : ℤ)) ∣ (centeredInt N y - centeredInt N x - 1) := mt hdvd_iff.mp h
    simp only [hd, h, ↓reduceIte, mul_zero]

/-- Exact Fourier transform amplitudes of $|\psi_p\rangle$ (`main.tex:734-738`):
$\langle f_l | \psi_p \rangle = \frac{(2 \cos(\pi l / (2N)))^{2p}}{\sqrt{2 \binom{4p}{2p} N}}$. -/
theorem fourier_conj_mulVec_psiP {N p : ℕ} (hpN : p < N) (l : Fin (2 * N)) :
    ((fourierMat N)ᴴ *ᵥ psiP N p) l =
      (((2 * Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (2 * p) /
        Real.sqrt (2 * (N : ℝ) * (Nat.choose (4 * p) (2 * p) : ℝ)) : ℝ) : ℂ) := by
  have hN : 0 < N := by omega
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (Nat.choose (4 * p) (2 * p) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, fourierMat_apply, psiP_apply]
  have hfilt : ∀ x : Fin (2 * N),
      star ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ))) *
        (if N - p ≤ x.1 then
          (((Nat.choose (2 * p) (x.1 - (N - p)) : ℝ) /
            Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ) : ℝ) : ℂ)
        else 0) =
      if N - p ≤ x.1 ∧ x.1 ≤ N + p then
        (((Real.sqrt (2 * (N : ℝ) * (Nat.choose (4 * p) (2 * p) : ℝ)))⁻¹ : ℝ) : ℂ) *
          ((Nat.choose (2 * p) (x.1 - (N - p)) : ℂ) *
            Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
              (centeredInt N x : ℂ) / (N : ℂ))))
      else 0 := fun x ↦ by
    by_cases h1 : N - p ≤ x.1
    · by_cases h2 : x.1 ≤ N + p
      · simp only [h1, h2, and_self, ↓reduceIte, star_mul]
        have hconj_exp :
            star (Complex.exp (Complex.I * Real.pi * (centeredInt N l : ℂ) *
                (centeredInt N x : ℂ) / (N : ℂ))) =
              Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
                (centeredInt N x : ℂ) / (N : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast,
            map_natCast]
          ring
        have hsqrt : (Real.sqrt (2 * (N : ℝ)))⁻¹ * (Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ))⁻¹ =
            (Real.sqrt (2 * (N : ℝ) * (Nat.choose (4 * p) (2 * p) : ℝ)))⁻¹ := by
          rw [← mul_inv, Real.sqrt_mul h2N_pos.le]
        rw [hconj_exp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div,
          Complex.ofReal_natCast, div_eq_mul_inv]
        have hsqrtC : (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
            ((Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ) : ℂ))⁻¹ =
            (((Real.sqrt (2 * (N : ℝ) * (Nat.choose (4 * p) (2 * p) : ℝ)))⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsqrt]
        calc
          Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
                (centeredInt N x : ℂ) / (N : ℂ))) *
              (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
            ((Nat.choose (2 * p) (x.1 - (N - p)) : ℂ) *
              ((Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ) : ℂ))⁻¹)
            = ((((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) *
                ((Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ) : ℂ))⁻¹) *
              ((Nat.choose (2 * p) (x.1 - (N - p)) : ℂ) *
                Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
                  (centeredInt N x : ℂ) / (N : ℂ)))) := by ring
          _ = _ := by rw [hsqrtC, div_eq_mul_inv]
      · have hgt : 2 * p < x.1 - (N - p) := by omega
        simp [h1, h2, Nat.choose_eq_zero_of_lt hgt]
    · simp [h1]
  simp_rw [hfilt]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  set θ : ℝ := Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))
  set z : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hbij : (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) ↦ N - p ≤ x.1 ∧ x.1 ≤ N + p),
        (Nat.choose (2 * p) (x.1 - (N - p)) : ℂ) *
          Complex.exp (-(Complex.I * Real.pi * (centeredInt N l : ℂ) *
            (centeredInt N x : ℂ) / (N : ℂ)))) =
      ∑ i ∈ Finset.range (2 * p + 1),
        z ^ i * w ^ (2 * p - i) * (Nat.choose (2 * p) i : ℂ) := by
    refine Finset.sum_bij (fun x _ ↦ x.1 - (N - p)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h₁ := (Finset.mem_filter.mp hx₁).2
      have h₂ := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    · intro i hi
      have hi_lt : i < 2 * p + 1 := Finset.mem_range.mp hi
      refine ⟨⟨N - p + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hhi : x.1 - (N - p) ≤ 2 * p := by omega
      have hcx : (centeredInt N x : ℂ) = ((x.1 - (N - p) : ℕ) : ℂ) - (p : ℂ) := by
        rw [centeredInt_eq]
        have hz : (x.1 : ℤ) - (N : ℤ) = ((x.1 - (N - p) : ℕ) : ℤ) - (p : ℤ) := by omega
        exact_mod_cast hz
      rw [show z = Complex.exp (-(Complex.I * (θ : ℂ))) from rfl,
        show w = Complex.exp (Complex.I * (θ : ℂ)) from rfl,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        mul_comm _ (Nat.choose _ _ : ℂ)]
      congr 2
      rw [hcx, show (θ : ℂ) = Real.pi * (centeredInt N l : ℂ) / (2 * (N : ℂ)) by
        simp [θ], Nat.cast_sub hhi]
      push_cast
      field_simp [hN_ne]
      ring
  rw [hbij, ← add_pow z w (2 * p)]
  have hzw : z + w = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show z = Complex.exp (-(Complex.I * (θ : ℂ))) from rfl,
      show w = Complex.exp (Complex.I * (θ : ℂ)) from rfl,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    rw [h1, h2]
    ring
  rw [hzw]
  push_cast
  ring

/-- Exact Fourier-basis probability $f(l) = \frac{(2 \cos(\pi l / (2N)))^{4p}}{2 \binom{4p}{2p} N}$
(`main.tex:740`). -/
def fourierProb (N p : ℕ) (l : Fin (2 * N)) : ℝ :=
  (2 * Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (4 * p) /
    (2 * (N : ℝ) * (Nat.choose (4 * p) (2 * p) : ℝ))

theorem fourierProb_eq (N p : ℕ) (l : Fin (2 * N)) :
    fourierProb N p l =
      (2 * Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (4 * p) /
        (2 * (N : ℝ) * (Nat.choose (4 * p) (2 * p) : ℝ)) := by
  rw [fourierProb]

theorem fourierProb_eq_norm_sq {N p : ℕ} (hpN : p < N) (l : Fin (2 * N)) :
    fourierProb N p l = ‖((fourierMat N)ᴴ *ᵥ psiP N p) l‖ ^ 2 := by
  have hN : 0 < N := by omega
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (Nat.choose (4 * p) (2 * p) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [fourier_conj_mulVec_psiP hpN l, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (mul_nonneg h2N_pos.le hch_pos.le), ← pow_mul, show 2 * p * 2 = 4 * p by ring,
    fourierProb_eq]

theorem fourierProb_nonneg (N p : ℕ) (l : Fin (2 * N)) : 0 ≤ fourierProb N p l := by
  rw [fourierProb_eq]
  have hpow : 0 ≤ (2 * Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (4 * p) := by
    rw [show 4 * p = 2 * (2 * p) by ring, pow_mul]
    positivity
  exact div_nonneg hpow (by positivity)

/-- `fourierProb N p` is a genuine probability distribution on `Fin (2 * N)` (`main.tex:740`). -/
theorem sum_fourierProb {N p : ℕ} (hpN : p < N) :
    ∑ l : Fin (2 * N), fourierProb N p l = 1 := by
  have hN : 0 < N := by omega
  have hF := fourierMat_mem_unitaryGroup hN
  have hF_mul : fourierMat N * (fourierMat N)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hF
  have hC : ((∑ l : Fin (2 * N), fourierProb N p l : ℝ) : ℂ) = 1 := by
    simp_rw [fourierProb_eq_norm_sq hpN]
    have hnorm : ∀ l : Fin (2 * N),
        ((‖((fourierMat N)ᴴ *ᵥ psiP N p) l‖ ^ 2 : ℝ) : ℂ) =
          star (((fourierMat N)ᴴ *ᵥ psiP N p) l) * ((fourierMat N)ᴴ *ᵥ psiP N p) l := fun l ↦ by
      rw [Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    have hdot : (∑ l : Fin (2 * N),
          star (((fourierMat N)ᴴ *ᵥ psiP N p) l) * ((fourierMat N)ᴴ *ᵥ psiP N p) l) =
        ∑ x : Fin (2 * N), star (psiP N p x) * psiP N p x := by
      have hexp : ∀ l : Fin (2 * N),
          star (((fourierMat N)ᴴ *ᵥ psiP N p) l) * ((fourierMat N)ᴴ *ᵥ psiP N p) l =
          ∑ x : Fin (2 * N), ∑ y : Fin (2 * N),
            star (psiP N p x) * psiP N p y * (fourierMat N x l * (fourierMat N)ᴴ l y) := fun l ↦ by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.conjTranspose_apply,
          star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner : ∀ y : Fin (2 * N),
          (∑ l : Fin (2 * N),
            star (psiP N p x) * psiP N p y * (fourierMat N x l * (fourierMat N)ᴴ l y)) =
          if x = y then star (psiP N p x) * psiP N p x else 0 := fun y ↦ by
        rw [← Finset.mul_sum, ← Matrix.mul_apply, hF_mul, Matrix.one_apply]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      simp_rw [hinner]
      simp
    rw [hdot]
    have h2 : ∀ x : Fin (2 * N), star (psiP N p x) * psiP N p x = ((‖psiP N p x‖ ^ 2 : ℝ) : ℂ) :=
      fun x ↦ by
        rw [Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
    simp_rw [h2, ← Complex.ofReal_sum, norm_sq_psiP hpN, Complex.ofReal_one]
  exact_mod_cast hC

/-- At index `0` (`centeredInt = -N`), `cos(-π/2) = 0`, so `fourierProb N p 0 = 0` for `p ≥ 1`. -/
theorem fourierProb_zero_eq_zero {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    fourierProb N p ⟨0, by omega⟩ = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [fourierProb_eq, centeredInt_eq]
  dsimp only
  have harg : Real.pi * (((0 : ℕ) : ℤ) - (N : ℤ) : ℝ) / (2 * (N : ℝ)) = -(Real.pi / 2) := by
    push_cast; field_simp [hN_ne]; ring
  have hcast : ((((0 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) = (((0 : ℕ) : ℤ) - (N : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_pow (by omega), zero_div]

/-- Exact reflection symmetry of `fourierProb N p` about `0` for `1 ≤ l < 2 * N`:
`centeredInt N (2*N - l) = -centeredInt N l` with identical probability. -/
theorem fourierProb_symm {N p : ℕ} (l : Fin (2 * N)) (hl : 0 < l.1) :
    fourierProb N p ⟨2 * N - l.1, by omega⟩ = fourierProb N p l := by
  rw [fourierProb_eq, fourierProb_eq, centeredInt_eq, centeredInt_eq]
  dsimp only
  have hneg : (((((2 * N - l.1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) =
      -(((((l.1 : ℤ) - (N : ℤ)) : ℤ) : ℝ)) := by
    have hz : ((2 * N - l.1 : ℕ) : ℤ) - (N : ℤ) = -((l.1 : ℤ) - (N : ℤ)) := by omega
    exact_mod_cast hz
  rw [hneg, mul_neg, neg_div, Real.cos_neg]

/-- Single-round Fourier-outcome PMF on `Fin (2 * N)` (`main.tex:740`). -/
def fourierPMF {N p : ℕ} (hpN : p < N) : PMF (Fin (2 * N)) :=
  PMF.ofFintype
    (fun l ↦ ENNReal.ofReal (fourierProb N p l))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ fourierProb_nonneg N p l),
        sum_fourierProb hpN, ENNReal.ofReal_one])

theorem fourierPMF_apply {N p : ℕ} (hpN : p < N) (l : Fin (2 * N)) :
    fourierPMF hpN l = ENNReal.ofReal (fourierProb N p l) := by
  rw [fourierPMF, PMF.ofFintype_apply]

theorem fourierPMF_toReal {N p : ℕ} (hpN : p < N) (l : Fin (2 * N)) :
    (fourierPMF hpN l).toReal = fourierProb N p l := by
  rw [fourierPMF_apply, ENNReal.toReal_ofReal (fourierProb_nonneg N p l)]

/-- Product PMF of `t` independent Fourier outcomes `Fin t → Fin (2 * N)`. -/
def fourierPiPMF {N p : ℕ} (hpN : p < N) (t : ℕ) : PMF (Fin t → Fin (2 * N)) :=
  PMF.ofFintype
    (fun x ↦ ∏ j : Fin t, fourierPMF hpN (x j))
    (by
      have h := Fintype.prod_sum (fun (_ : Fin t) (l : Fin (2 * N)) ↦ fourierPMF hpN l)
      rw [← h]
      exact Finset.prod_eq_one fun _ _ ↦ by
        simpa [tsum_fintype] using (fourierPMF hpN).tsum_coe)

theorem fourierPiPMF_apply {N p : ℕ} (hpN : p < N) (t : ℕ) (x : Fin t → Fin (2 * N)) :
    fourierPiPMF hpN t x = ∏ j : Fin t, fourierPMF hpN (x j) := by
  rw [fourierPiPMF, PMF.ofFintype_apply]

theorem fourierPiPMF_toReal {N p : ℕ} (hpN : p < N) (t : ℕ) (x : Fin t → Fin (2 * N)) :
    (fourierPiPMF hpN t x).toReal = ∏ j : Fin t, fourierProb N p (x j) := by
  rw [fourierPiPMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ fourierPMF_toReal hpN (x j)

end FourierAndGenerator

end Papers.arxiv_2411_01420
