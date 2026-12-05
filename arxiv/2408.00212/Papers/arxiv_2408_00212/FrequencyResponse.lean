module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koya Sakakibara, "Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis", arXiv:2408.00212 (2024-07-31), https://arxiv.org/abs/2408.00212v1. Original
paper copyright (c) 2024 Koya Sakakibara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_00212/README.md. -/

public import Papers.arxiv_2408_00212.ConditionNumber
public import Papers.arxiv_2408_00212.DiskHarmonicFourier

/-!
# Frequency Response Functions and Mode-Wise Error Bounds for DSM-QR

This module formalizes Lemma 4.3, equations `(4.22)`–`(4.27)`, and
Lemma 4.4 of Koya Sakakibara, *Well-conditioned dipole-type method of
fundamental solutions: derivation and its mathematical analysis* (`arXiv:2408.00212`,
`main.tex`).

## Main declarations

- `dsmPhi`, `dsmPhi_def`, `dsmPhi_eq_one_of_dvd`, `dsmPhi_eq_of_mod_pos`,
  `dsmPhi_eq_of_mod_neg`, `dsmPhi_neg`: Lemma 4.3.
- `hasSum_dsmApprox_fourier`, `dsmModeError`, `dsmModeError_def`, `dsmModeError_nonneg`,
  `norm_sub_dsmPhi_le_dsmModeError`, `dsmModeError_neg`: Fourier series expansion `(4.25)` of
  `u^{(N)}` and mode-wise boundary error `(4.27)`.
- `dsmModeError_le_two`, `dsmModeError_zero`, `dsmModeError_le_two_mul_pow`,
  `diskSupNorm_sub_dsmApprox_le_tsum`: Lemma 4.4 and maximum-principle mode
  bound `(4.26)`.

## Source correspondence

- Section 4.3 (`\label{lem:phi}`, lines 755–820, eqs. `(4.22)`–`(4.24)`): `dsmPhi`,
  `dsmPhi_eq_one_of_dvd`, `dsmPhi_eq_of_mod_pos`, `dsmPhi_eq_of_mod_neg`, `dsmPhi_neg`.
- Section 4.3 (lines 822–891, eqs. `(4.25)`–`(4.27)`):
  `hasSum_dsmApprox_fourier`, `dsmModeError`, `diskSupNorm_sub_dsmApprox_le_tsum`,
  `dsmModeError_le_two`, `dsmModeError_zero`, `dsmModeError_le_two_mul_pow`.

## Formalization Notes

None.
-/


@[expose] public section

namespace Papers.arxiv_2408_00212

open Complex Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Frequency response functions `φ_n^{(N)}` (Lemma 4.3) -/

section FrequencyResponse

/-- Frequency response function `φ_n^{(N)}(s, θ)` from Lemma 4.3:
`φ_n^{(N)}(s, θ) = ∑_k ([GᵀG]_{kk})⁻¹ (∑_j ψ_k(1, θ_j) exp(I n θ_j)) ψ_k(s, θ)`. -/
noncomputable def dsmPhi (ρ R : ℝ) (N : ℕ) (n : ℤ) (s θ : ℝ) : ℂ :=
  ∑ k : Fin N,
    (((dsmGramDiag ρ R N k)⁻¹ : ℝ) : ℂ) *
      (∑ j : Fin N,
        ((dsmBasisPolar ρ R N k 1 (collocAngle N j) : ℝ) : ℂ) *
          Complex.exp (Complex.I * n * collocAngle N j)) *
      ((dsmBasisPolar ρ R N k s θ : ℝ) : ℂ)

/-- Unfolding identity for `dsmPhi`. -/
theorem dsmPhi_def (ρ R : ℝ) (N : ℕ) (n : ℤ) (s θ : ℝ) :
    dsmPhi ρ R N n s θ =
      ∑ k : Fin N,
        (((dsmGramDiag ρ R N k)⁻¹ : ℝ) : ℂ) *
          (∑ j : Fin N,
            ((dsmBasisPolar ρ R N k 1 (collocAngle N j) : ℝ) : ℂ) *
              Complex.exp (Complex.I * n * collocAngle N j)) *
          ((dsmBasisPolar ρ R N k s θ : ℝ) : ℂ) :=
  rfl

private lemma sum_exp_collocAngle {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ j : Fin N, Complex.exp (Complex.I * m * collocAngle N j) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * m * collocAngle N j) =
        Complex.exp (2 * Real.pi * Complex.I * m * ((j : ℕ) + 1 : ℝ) / N) := by
    intro j
    rw [collocAngle_def]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  exact sum_exp_two_pi_mul_I_div N hN m

private lemma ofReal_cos_mul_exp_add (a : ℝ) (n : ℤ) (θ : ℝ) :
    ((Real.cos (a * θ) : ℝ) : ℂ) * Complex.exp (Complex.I * n * θ) =
      (Complex.exp (Complex.I * (n + a) * θ) + Complex.exp (Complex.I * (n - a) * θ)) / 2 := by
  have hcos : ((Real.cos (a * θ) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * a * θ) + Complex.exp (-(Complex.I * a * θ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp (↑(a * θ) * Complex.I) = Complex.exp (Complex.I * ↑a * ↑θ) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-↑(a * θ) * Complex.I) = Complex.exp (-(Complex.I * ↑a * ↑θ)) := by
      congr 1; push_cast; ring
    rw [h1, h2]
  rw [hcos, add_div, add_mul]
  simp only [div_mul_eq_mul_div, ← Complex.exp_add]
  have e1 : Complex.I * ↑a * ↑θ + Complex.I * ↑n * ↑θ = Complex.I * (↑n + ↑a) * ↑θ := by ring
  have e2 : -(Complex.I * ↑a * ↑θ) + Complex.I * ↑n * ↑θ = Complex.I * (↑n - ↑a) * ↑θ := by ring
  rw [e1, e2]
  ring

private lemma ofReal_sin_mul_exp_add (a : ℝ) (n : ℤ) (θ : ℝ) :
    ((Real.sin (a * θ) : ℝ) : ℂ) * Complex.exp (Complex.I * n * θ) =
      (Complex.exp (Complex.I * (n + a) * θ) - Complex.exp (Complex.I * (n - a) * θ)) /
        (2 * Complex.I) := by
  have hsin : ((Real.sin (a * θ) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * a * θ) - Complex.exp (-(Complex.I * a * θ))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (↑(a * θ) * Complex.I) = Complex.exp (Complex.I * ↑a * ↑θ) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-↑(a * θ) * Complex.I) = Complex.exp (-(Complex.I * ↑a * ↑θ)) := by
      congr 1; push_cast; ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    calc
      Complex.I ^ 2 * (Complex.exp (-(Complex.I * ↑a * ↑θ)) - Complex.exp (Complex.I * ↑a * ↑θ))
        = (-1) * (Complex.exp (-(Complex.I * ↑a * ↑θ)) - Complex.exp (Complex.I * ↑a * ↑θ)) := by
          rw [Complex.I_sq]
      _ = Complex.exp (Complex.I * ↑a * ↑θ) - Complex.exp (-(Complex.I * ↑a * ↑θ)) := by ring
  rw [hsin, sub_div, sub_mul]
  simp only [div_mul_eq_mul_div, ← Complex.exp_add]
  have e1 : Complex.I * ↑a * ↑θ + Complex.I * ↑n * ↑θ = Complex.I * (↑n + ↑a) * ↑θ := by ring
  have e2 : -(Complex.I * ↑a * ↑θ) + Complex.I * ↑n * ↑θ = Complex.I * (↑n - ↑a) * ↑θ := by ring
  rw [e1, e2]
  ring

private lemma dvd_add_refl_iff {N m : ℕ} (hmN : m ≤ N) (n : ℤ) :
    (N : ℤ) ∣ n + ((N - m : ℕ) : ℤ) ↔ (N : ℤ) ∣ n - (m : ℤ) := by
  have heq : n + ((N - m : ℕ) : ℤ) = (N : ℤ) + (n - (m : ℤ)) := by omega
  rw [heq]
  exact dvd_add_self_left

private lemma dvd_sub_refl_iff {N m : ℕ} (hmN : m ≤ N) (n : ℤ) :
    (N : ℤ) ∣ n - ((N - m : ℕ) : ℤ) ↔ (N : ℤ) ∣ n + (m : ℤ) := by
  have heq : n - ((N - m : ℕ) : ℤ) = (n + (m : ℤ)) - (N : ℤ) := by omega
  rw [heq]
  exact dvd_sub_self_right

private lemma not_dvd_both_add_sub {N m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m < N) (n : ℤ) :
    ¬ ((N : ℤ) ∣ n + (m : ℤ) ∧ (N : ℤ) ∣ n - (m : ℤ)) := by
  rintro ⟨h1, h2⟩
  have hd : (N : ℤ) ∣ (n + (m : ℤ)) - (n - (m : ℤ)) := dvd_sub h1 h2
  have heq : (n + (m : ℤ)) - (n - (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [heq] at hd
  rcases hd with ⟨q, hq⟩
  have hN_pos : (0 : ℤ) < N := by omega
  have hq_pos : 0 < q := by nlinarith
  nlinarith

/-- Inner exponential sum `(4.22)` for `k = 0`. -/
private lemma inner_sum_zero {N : ℕ} (hN : 0 < N) (ρ R : ℝ) (n : ℤ) :
    (∑ j : Fin N,
      ((dsmBasisPolar ρ R N ⟨0, hN⟩ 1 (collocAngle N j) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * collocAngle N j)) =
      if (N : ℤ) ∣ n then ((Real.sqrt N : ℝ) : ℂ) * (N : ℂ) else 0 := by
  have hterm : ∀ j : Fin N,
      ((dsmBasisPolar ρ R N ⟨0, hN⟩ 1 (collocAngle N j) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * collocAngle N j) =
      ((Real.sqrt N : ℝ) : ℂ) * Complex.exp (Complex.I * n * collocAngle N j) := by
    intro j
    simp [dsmBasisPolar_def]
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_collocAngle hN n]
  split_ifs <;> simp

/-- Inner exponential sum `(4.23)` for odd basis index `k = 2m - 1` (`1 ≤ m ≤ (N-1)/2`). -/
private lemma inner_sum_sin {N : ℕ} (hN : Odd N) (ρ R : ℝ) {m : ℕ} (hm1 : 1 ≤ m)
    (hmN : 2 * m + 1 ≤ N) (n : ℤ) :
    (∑ j : Fin N,
      (((Real.sqrt ((N : ℝ) / 2) *
          (Real.sin ((m : ℝ) * collocAngle N j) -
            (ρ / R) ^ (N - 2 * m) * Real.sin (((N - m : ℕ) : ℝ) * collocAngle N j))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * collocAngle N j)) =
      let κ := (ρ / R) ^ (N - 2 * m)
      let c := Complex.I * ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) * ((N : ℂ) / 2) * (1 + (κ : ℂ))
      if (N : ℤ) ∣ n - (m : ℤ) then c
      else if (N : ℤ) ∣ n + (m : ℤ) then -c
      else 0 := by
  have hN_pos : 0 < N := hN.pos
  have hm_le : m ≤ N := by omega
  have hboth := not_dvd_both_add_sub hm1 (by omega : 2 * m < N) n
  have hterm : ∀ j : Fin N,
      (((Real.sqrt ((N : ℝ) / 2) *
          (Real.sin ((m : ℝ) * collocAngle N j) -
            (ρ / R) ^ (N - 2 * m) * Real.sin (((N - m : ℕ) : ℝ) * collocAngle N j))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * collocAngle N j) =
      ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * ((n + (m : ℤ) : ℤ) : ℂ) * collocAngle N j) -
            Complex.exp (Complex.I * ((n - (m : ℤ) : ℤ) : ℂ) * collocAngle N j)) / (2 * Complex.I) -
          (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * ((n + ((N - m : ℕ) : ℤ) : ℤ) : ℂ) * collocAngle N j) -
              Complex.exp (Complex.I * ((n - ((N - m : ℕ) : ℤ) : ℤ) : ℂ) * collocAngle N j)) /
              (2 * Complex.I))) := by
    intro j
    have h1 := ofReal_sin_mul_exp_add (m : ℝ) n (collocAngle N j)
    have h2 := ofReal_sin_mul_exp_add ((N - m : ℕ) : ℝ) n (collocAngle N j)
    simp only [mul_assoc] at h1 h2
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, mul_assoc, sub_mul, h1, h2]
    push_cast
    ring_nf
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, sum_exp_collocAngle hN_pos]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  by_cases hsub : (N : ℤ) ∣ n - (m : ℤ)
  · have hadd : ¬ (N : ℤ) ∣ n + (m : ℤ) := fun h ↦ hboth ⟨h, hsub⟩
    simp only [dvd_add_refl_iff hm_le, dvd_sub_refl_iff hm_le, hsub, ↓reduceIte, hadd]
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  · by_cases hadd : (N : ℤ) ∣ n + (m : ℤ)
    · simp only [dvd_add_refl_iff hm_le, dvd_sub_refl_iff hm_le, hsub, ↓reduceIte, hadd]
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    · simp [dvd_add_refl_iff hm_le, dvd_sub_refl_iff hm_le, hsub, hadd]

/-- Inner exponential sum `(4.24)` for even basis index `k = 2m` (`1 ≤ m ≤ (N-1)/2`). -/
private lemma inner_sum_cos {N : ℕ} (hN : Odd N) (ρ R : ℝ) {m : ℕ} (hm1 : 1 ≤ m)
    (hmN : 2 * m + 1 ≤ N) (n : ℤ) :
    (∑ j : Fin N,
      (((Real.sqrt ((N : ℝ) / 2) *
          (Real.cos ((m : ℝ) * collocAngle N j) +
            (ρ / R) ^ (N - 2 * m) * Real.cos (((N - m : ℕ) : ℝ) * collocAngle N j))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * collocAngle N j)) =
      let κ := (ρ / R) ^ (N - 2 * m)
      let c := ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) * ((N : ℂ) / 2) * (1 + (κ : ℂ))
      if (N : ℤ) ∣ n - (m : ℤ) ∨ (N : ℤ) ∣ n + (m : ℤ) then c else 0 := by
  have hN_pos : 0 < N := hN.pos
  have hm_le : m ≤ N := by omega
  have hboth := not_dvd_both_add_sub hm1 (by omega : 2 * m < N) n
  have hterm : ∀ j : Fin N,
      (((Real.sqrt ((N : ℝ) / 2) *
          (Real.cos ((m : ℝ) * collocAngle N j) +
            (ρ / R) ^ (N - 2 * m) * Real.cos (((N - m : ℕ) : ℝ) * collocAngle N j))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * collocAngle N j) =
      ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * ((n + (m : ℤ) : ℤ) : ℂ) * collocAngle N j) +
            Complex.exp (Complex.I * ((n - (m : ℤ) : ℤ) : ℂ) * collocAngle N j)) / 2 +
          (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * ((n + ((N - m : ℕ) : ℤ) : ℤ) : ℂ) * collocAngle N j) +
              Complex.exp (Complex.I * ((n - ((N - m : ℕ) : ℤ) : ℤ) : ℂ) * collocAngle N j)) /
              2)) := by
    intro j
    have h1 := ofReal_cos_mul_exp_add (m : ℝ) n (collocAngle N j)
    have h2 := ofReal_cos_mul_exp_add ((N - m : ℕ) : ℝ) n (collocAngle N j)
    simp only [mul_assoc] at h1 h2
    simp only [Complex.ofReal_mul, Complex.ofReal_add, mul_assoc, add_mul, h1, h2]
    push_cast
    ring_nf
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_div, Finset.sum_add_distrib, ← Finset.sum_div, sum_exp_collocAngle hN_pos]
  by_cases hsub : (N : ℤ) ∣ n - (m : ℤ)
  · have hadd : ¬ (N : ℤ) ∣ n + (m : ℤ) := fun h ↦ hboth ⟨h, hsub⟩
    simp only [dvd_add_refl_iff hm_le, dvd_sub_refl_iff hm_le, hsub, ↓reduceIte, hadd, true_or]
    ring
  · by_cases hadd : (N : ℤ) ∣ n + (m : ℤ)
    · simp only [dvd_add_refl_iff hm_le, dvd_sub_refl_iff hm_le, hsub, ↓reduceIte, hadd, or_true]
      ring
    · simp [dvd_add_refl_iff hm_le, dvd_sub_refl_iff hm_le, hsub, hadd]

private lemma mode_pair_formula (ρ R : ℝ) (N m : ℕ) (s θ : ℝ) :
    let κ := (ρ / R) ^ (N - 2 * m)
    let w : ℂ := (s : ℂ) * Complex.exp (Complex.I * θ)
    (True ∧
      (let sinTerm : ℂ := ((s ^ m * Real.sin (m * θ) -
          κ * s ^ (N - m) * Real.sin (((N - m : ℕ) : ℝ) * θ) : ℝ) : ℂ)
       let cosTerm : ℂ := ((s ^ m * Real.cos (m * θ) +
          κ * s ^ (N - m) * Real.cos (((N - m : ℕ) : ℝ) * θ) : ℝ) : ℂ)
       cosTerm + Complex.I * sinTerm = w ^ m + (κ : ℂ) * star w ^ (N - m) ∧
       cosTerm - Complex.I * sinTerm = star w ^ m + (κ : ℂ) * w ^ (N - m))) := by
  dsimp only
  have hw_pow : ∀ p : ℕ,
      ((s : ℂ) * Complex.exp (Complex.I * θ)) ^ p =
        ((s ^ p : ℝ) : ℂ) *
          (((Real.cos ((p : ℝ) * θ) : ℝ) : ℂ) +
            ((Real.sin ((p : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [mul_pow, ← Complex.exp_nat_mul]
    have harg : (p : ℂ) * (Complex.I * (θ : ℂ)) = (((p : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_pow]
  have hw_star : ∀ p : ℕ,
      star ((s : ℂ) * Complex.exp (Complex.I * θ)) ^ p =
        ((s ^ p : ℝ) : ℂ) *
          (((Real.cos ((p : ℝ) * θ) : ℝ) : ℂ) -
            ((Real.sin ((p : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [← star_pow, hw_pow p, Complex.star_def, map_mul, Complex.conj_ofReal, map_add,
      Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  refine ⟨trivial, ?_, ?_⟩
  · rw [hw_pow m, hw_star (N - m)]
    push_cast
    ring
  · rw [hw_star m, hw_pow (N - m)]
    push_cast
    ring

private lemma dsmPhi_sum_pairs {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {K : ℕ}
    (n : ℤ) (s θ : ℝ) :
    let N := 2 * K + 1
    dsmPhi ρ R N n s θ =
      (if (N : ℤ) ∣ n then 1 else 0) +
      ∑ i : Fin K,
        let m := i.val + 1
        let κ := (ρ / R) ^ (N - 2 * m)
        let w : ℂ := (s : ℂ) * Complex.exp (Complex.I * θ)
        if (N : ℤ) ∣ n - (m : ℤ) then
          ((1 + κ)⁻¹ : ℂ) * (w ^ m + (κ : ℂ) * star w ^ (N - m))
        else if (N : ℤ) ∣ n + (m : ℤ) then
          ((1 + κ)⁻¹ : ℂ) * (star w ^ m + (κ : ℂ) * w ^ (N - m))
        else 0 := by
  dsimp only
  have hrange_pair : ∀ (K₀ : ℕ) (f : ℕ → ℂ),
      ∑ p ∈ Finset.range (2 * K₀), f p =
        ∑ i ∈ Finset.range K₀, (f (2 * i) + f (2 * i + 1)) := by
    intro K₀
    induction K₀ with
    | zero => intro f; simp
    | succ K' ih =>
      intro f
      rw [show 2 * (K' + 1) = (2 * K' + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih f, Finset.sum_range_succ]
      ring
  have hpair_sum : ∀ (K₀ : ℕ) (f : Fin (2 * K₀) → ℂ),
      ∑ p : Fin (2 * K₀), f p =
        ∑ i : Fin K₀,
          (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
    intro K₀ f
    have h1 : ∑ p : Fin (2 * K₀), f p =
        ∑ p ∈ Finset.range (2 * K₀), if hp : p < 2 * K₀ then f ⟨p, hp⟩ else 0 := by
      simpa using
        Fin.sum_univ_eq_sum_range (fun p ↦ if hp : p < 2 * K₀ then f ⟨p, hp⟩ else 0) (2 * K₀)
    have h2 : ∑ i : Fin K₀, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) =
        ∑ i ∈ Finset.range K₀,
          if hi : i < K₀ then
            f ⟨2 * i, by omega⟩ + f ⟨2 * i + 1, by omega⟩
          else 0 := by
      simpa using Fin.sum_univ_eq_sum_range (fun i ↦
        if hi : i < K₀ then
          f ⟨2 * i, by omega⟩ + f ⟨2 * i + 1, by omega⟩
        else 0) K₀
    rw [h1, h2, hrange_pair K₀]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < K₀ := Finset.mem_range.mp hi
    simp [hi', show 2 * i < 2 * K₀ by omega, show 2 * i + 1 < 2 * K₀ by omega]
  set N := 2 * K + 1
  have hN : Odd N := ⟨K, rfl⟩
  have hN_pos : 0 < N := hN.pos
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  rw [dsmPhi_def, Fin.sum_univ_succ]
  congr 1
  · rw [show (0 : Fin N) = ⟨0, hN_pos⟩ from rfl, dsmGramDiag_zero hN_pos, inner_sum_zero hN_pos]
    simp only [dsmBasisPolar_def, ↓reduceIte]
    split_ifs
    · push_cast
      have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
      calc
        ((N : ℂ) ^ 2)⁻¹ * (((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)) * ((Real.sqrt N : ℝ) : ℂ)
          = ((N : ℂ) ^ 2)⁻¹ * (((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)) := by
            ring
        _ = 1 := by rw [hsq]; field_simp [hN_ne]
    · simp
  · rw [hpair_sum K]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set m := i.val + 1
    have hm1 : 1 ≤ m := by omega
    have hmN : 2 * m + 1 ≤ N := by omega
    let k₁ : Fin N := (⟨2 * i.val, by omega⟩ : Fin (2 * K)).succ
    let k₂ : Fin N := (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K)).succ
    have hk₁_val : k₁.val = 2 * m - 1 := by dsimp [k₁, m]; omega
    have hk₂_val : k₂.val = 2 * m := by dsimp [k₂, m]; omega
    have hk₁_0 : k₁.val ≠ 0 := by omega
    have hk₂_0 : k₂.val ≠ 0 := by omega
    have hk₁_odd : ¬ k₁.val % 2 = 0 := by omega
    have hk₂_even : k₂.val % 2 = 0 := by omega
    have hk₁_div : (k₁.val + 1) / 2 = m := by omega
    have hk₂_div : (k₂.val + 1) / 2 = m := by omega
    have hdiag₁ : dsmGramDiag ρ R N k₁ =
        (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2 * m)) ^ 2 := by
      rw [dsmGramDiag_def, ite_eq_right (fun h ↦ absurd h hk₁_0), hk₁_div]
    have hdiag₂ : dsmGramDiag ρ R N k₂ =
        (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2 * m)) ^ 2 := by
      rw [dsmGramDiag_def, ite_eq_right (fun h ↦ absurd h hk₂_0), hk₂_div]
    have hbasis₁ : ∀ s' θ', dsmBasisPolar ρ R N k₁ s' θ' =
        Real.sqrt ((N : ℝ) / 2) *
          (s' ^ m * Real.sin (m * θ') -
            (ρ / R) ^ (N - 2 * m) * s' ^ (N - m) * Real.sin (((N - m : ℕ) : ℝ) * θ')) := by
      intro s' θ'
      rw [dsmBasisPolar_def]
      simp only [hk₁_0, ↓reduceIte, hk₁_odd, hk₁_div]
    have hbasis₂ : ∀ s' θ', dsmBasisPolar ρ R N k₂ s' θ' =
        Real.sqrt ((N : ℝ) / 2) *
          (s' ^ m * Real.cos (m * θ') +
            (ρ / R) ^ (N - 2 * m) * s' ^ (N - m) * Real.cos (((N - m : ℕ) : ℝ) * θ')) := by
      intro s' θ'
      rw [dsmBasisPolar_def]
      simp only [hk₂_0, ↓reduceIte, hk₂_even, hk₂_div]
    have hsum₁ : (∑ j : Fin N,
        ((dsmBasisPolar ρ R N k₁ 1 (collocAngle N j) : ℝ) : ℂ) *
          Complex.exp (Complex.I * n * collocAngle N j)) =
        let κ := (ρ / R) ^ (N - 2 * m)
        let c := Complex.I * ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) * ((N : ℂ) / 2) * (1 + (κ : ℂ))
        if (N : ℤ) ∣ n - (m : ℤ) then c
        else if (N : ℤ) ∣ n + (m : ℤ) then -c
        else 0 := by
      have h1 : ∀ j : Fin N, dsmBasisPolar ρ R N k₁ 1 (collocAngle N j) =
          Real.sqrt ((N : ℝ) / 2) *
            (Real.sin ((m : ℝ) * collocAngle N j) -
              (ρ / R) ^ (N - 2 * m) * Real.sin (((N - m : ℕ) : ℝ) * collocAngle N j)) := by
        intro j; rw [hbasis₁]; simp
      simp_rw [h1]
      exact inner_sum_sin hN ρ R hm1 hmN n
    have hsum₂ : (∑ j : Fin N,
        ((dsmBasisPolar ρ R N k₂ 1 (collocAngle N j) : ℝ) : ℂ) *
          Complex.exp (Complex.I * n * collocAngle N j)) =
        let κ := (ρ / R) ^ (N - 2 * m)
        let c := ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) * ((N : ℂ) / 2) * (1 + (κ : ℂ))
        if (N : ℤ) ∣ n - (m : ℤ) ∨ (N : ℤ) ∣ n + (m : ℤ) then c else 0 := by
      have h2 : ∀ j : Fin N, dsmBasisPolar ρ R N k₂ 1 (collocAngle N j) =
          Real.sqrt ((N : ℝ) / 2) *
            (Real.cos ((m : ℝ) * collocAngle N j) +
              (ρ / R) ^ (N - 2 * m) * Real.cos (((N - m : ℕ) : ℝ) * collocAngle N j)) := by
        intro j; rw [hbasis₂]; simp
      simp_rw [h2]
      exact inner_sum_cos hN ρ R hm1 hmN n
    change (((dsmGramDiag ρ R N k₁)⁻¹ : ℝ) : ℂ) * _ * _ +
      (((dsmGramDiag ρ R N k₂)⁻¹ : ℝ) : ℂ) * _ * _ = _
    rw [hdiag₁, hdiag₂, hsum₁, hsum₂, hbasis₁ s θ, hbasis₂ s θ]
    dsimp only
    have hκ : 0 < (ρ / R) ^ (N - 2 * m) := pow_pos (div_pos hρ hR) _
    have h1κ : (1 + (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < 1 + (ρ / R) ^ (N - 2 * m) by linarith).ne'
    have hsq_half : ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) = (N : ℂ) / 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; ring
    obtain ⟨_, hpos_pair, hneg_pair⟩ := mode_pair_formula ρ R N m s θ
    by_cases hsub : (N : ℤ) ∣ n - (m : ℤ)
    · simp only [hsub, ↓reduceIte, true_or]
      calc
        _ = ((((N : ℂ) ^ 2 / 4 * (1 + (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ)) ^ 2)⁻¹) *
              (((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ)) *
              ((N : ℂ) / 2) * (1 + (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ))) *
            ((((s ^ m * Real.cos (m * θ) +
                (ρ / R) ^ (N - 2 * m) * s ^ (N - m) *
                  Real.cos (((N - m : ℕ) : ℝ) * θ) : ℝ) : ℂ)) +
              Complex.I * ((s ^ m * Real.sin (m * θ) -
                (ρ / R) ^ (N - 2 * m) * s ^ (N - m) *
                  Real.sin (((N - m : ℕ) : ℝ) * θ) : ℝ) : ℂ)) := by
            push_cast; ring
        _ = ((1 + (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ))⁻¹) *
              (((s : ℂ) * Complex.exp (Complex.I * θ)) ^ m +
                (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ) *
                  star ((s : ℂ) * Complex.exp (Complex.I * θ)) ^ (N - m)) := by
            rw [hsq_half, hpos_pair]
            field_simp [hN_ne, h1κ]
            ring
    · by_cases hadd : (N : ℤ) ∣ n + (m : ℤ)
      · simp only [hsub, ↓reduceIte, hadd, or_true]
        calc
          _ = ((((N : ℂ) ^ 2 / 4 * (1 + (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ)) ^ 2)⁻¹) *
                (((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt ((N : ℝ) / 2) : ℝ) : ℂ)) *
                ((N : ℂ) / 2) * (1 + (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ))) *
              ((((s ^ m * Real.cos (m * θ) +
                  (ρ / R) ^ (N - 2 * m) * s ^ (N - m) *
                    Real.cos (((N - m : ℕ) : ℝ) * θ) : ℝ) : ℂ)) -
                Complex.I * ((s ^ m * Real.sin (m * θ) -
                  (ρ / R) ^ (N - 2 * m) * s ^ (N - m) *
                    Real.sin (((N - m : ℕ) : ℝ) * θ) : ℝ) : ℂ)) := by
              push_cast; ring
          _ = ((1 + (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ))⁻¹) *
                (star ((s : ℂ) * Complex.exp (Complex.I * θ)) ^ m +
                  (((ρ / R) ^ (N - 2 * m) : ℝ) : ℂ) *
                    ((s : ℂ) * Complex.exp (Complex.I * θ)) ^ (N - m)) := by
              rw [hsq_half, hneg_pair]
              field_simp [hN_ne, h1κ]
              ring
      · simp [hsub, hadd]

/-- **Lemma 4.3 (`\label{lem:phi}`, case `n ≡ 0 (mod N)`)**: For `0 < ρ`, `0 < R`, and odd `N`,
`φ_n^{(N)}(s, θ) = 1` whenever `N ∣ n`. -/
theorem dsmPhi_eq_one_of_dvd {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N)
    {n : ℤ} (hdvd : (N : ℤ) ∣ n) (s θ : ℝ) :
    dsmPhi ρ R N n s θ = 1 := by
  rcases hN with ⟨K, rfl⟩
  rw [dsmPhi_sum_pairs hρ hR n s θ]
  simp only [hdvd, ↓reduceIte]
  have hzero : ∀ i : Fin K,
      (let m := i.val + 1
       let κ := (ρ / R) ^ ((2 * K + 1) - 2 * m)
       let w : ℂ := (s : ℂ) * Complex.exp (Complex.I * θ)
       if ((2 * K + 1 : ℕ) : ℤ) ∣ n - (m : ℤ) then
         ((1 + κ)⁻¹ : ℂ) * (w ^ m + (κ : ℂ) * star w ^ ((2 * K + 1) - m))
       else if ((2 * K + 1 : ℕ) : ℤ) ∣ n + (m : ℤ) then
         ((1 + κ)⁻¹ : ℂ) * (star w ^ m + (κ : ℂ) * w ^ ((2 * K + 1) - m))
       else 0) = 0 := by
    intro i
    dsimp only
    have hm1 : 1 ≤ i.val + 1 := by omega
    have hmN : i.val + 1 < 2 * K + 1 := by omega
    have hnsub : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n - ((i.val + 1 : ℕ) : ℤ) := by
      intro h
      have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) := by
        simpa using dvd_sub hdvd h
      rcases hd with ⟨q, hq⟩
      have hpos : (0 : ℤ) < 2 * K + 1 := by omega
      push_cast at hq hpos
      have hq_pos : 0 < q := by nlinarith
      nlinarith
    have hnadd : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n + ((i.val + 1 : ℕ) : ℤ) := by
      intro h
      have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) := by
        simpa using dvd_sub h hdvd
      rcases hd with ⟨q, hq⟩
      have hpos : (0 : ℤ) < 2 * K + 1 := by omega
      push_cast at hq hpos
      have hq_pos : 0 < q := by nlinarith
      nlinarith
    rw [ite_eq_right (fun h ↦ absurd h hnsub), ite_eq_right (fun h ↦ absurd h hnadd)]
  rw [Finset.sum_eq_zero fun i _ ↦ hzero i, add_zero]

/-- **Lemma 4.3 (`\label{lem:phi}`, case `n ≡ m (mod N)` with `1 ≤ m ≤ (N-1)/2`)**:
`φ_n^{(N)}(s, θ) = (1 + κ^{N - 2m})⁻¹ (w^m + κ^{N - 2m} w̄^{N - m})`. -/
theorem dsmPhi_eq_of_mod_pos {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N)
    {n : ℤ} {m : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m + 1 ≤ N)
    (hdvd : (N : ℤ) ∣ n - (m : ℤ)) (s θ : ℝ) :
    let κ := (ρ / R) ^ (N - 2 * m)
    let w : ℂ := (s : ℂ) * Complex.exp (Complex.I * θ)
    dsmPhi ρ R N n s θ = ((1 + κ)⁻¹ : ℂ) * (w ^ m + (κ : ℂ) * star w ^ (N - m)) := by
  rcases hN with ⟨K, rfl⟩
  rw [dsmPhi_sum_pairs hρ hR n s θ]
  dsimp only
  have hndvd_n : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n := by
    intro h0
    have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ (m : ℤ) := by simpa using dvd_sub h0 hdvd
    rcases hd with ⟨q, hq⟩
    have hpos : (0 : ℤ) < 2 * K + 1 := by omega
    push_cast at hq hpos
    have hq_pos : 0 < q := by nlinarith
    nlinarith
  rw [ite_eq_right (fun h ↦ absurd h hndvd_n), zero_add]
  let i₀ : Fin K := ⟨m - 1, by omega⟩
  refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h) |>.trans ?_
  · intro i _ hi
    have hi_lt : i.val < K := i.isLt
    have hmi : i.val + 1 ≠ m := fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
    have hnsub : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n - ((i.val + 1 : ℕ) : ℤ) := by
      intro h
      have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) - (m : ℤ) := by
        have heq : ((i.val + 1 : ℕ) : ℤ) - (m : ℤ) =
            (n - (m : ℤ)) - (n - ((i.val + 1 : ℕ) : ℤ)) := by ring
        rw [heq]; exact dvd_sub hdvd h
      rcases hd with ⟨q, hq⟩
      have hpos : (0 : ℤ) < 2 * K + 1 := by omega
      push_cast at hq hpos
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · nlinarith
      · omega
      · nlinarith
    have hnadd : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n + ((i.val + 1 : ℕ) : ℤ) := by
      intro h
      have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) + (m : ℤ) := by
        have heq : ((i.val + 1 : ℕ) : ℤ) + (m : ℤ) =
            (n + ((i.val + 1 : ℕ) : ℤ)) - (n - (m : ℤ)) := by ring
        rw [heq]; exact dvd_sub h hdvd
      rcases hd with ⟨q, hq⟩
      have hpos : (0 : ℤ) < 2 * K + 1 := by omega
      push_cast at hq hpos
      have hq_pos : 0 < q := by nlinarith
      nlinarith
    rw [ite_eq_right (fun h ↦ absurd h hnsub), ite_eq_right (fun h ↦ absurd h hnadd)]
  · have hi₀_m : i₀.val + 1 = m := by dsimp [i₀]; omega
    simp only [hi₀_m, hdvd, ↓reduceIte]

/-- **Lemma 4.3 (`\label{lem:phi}`, case `n ≡ -m (mod N)` with `1 ≤ m ≤ (N-1)/2`)**:
`φ_n^{(N)}(s, θ) = (1 + κ^{N - 2m})⁻¹ (w̄^m + κ^{N - 2m} w^{N - m})`. -/
theorem dsmPhi_eq_of_mod_neg {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N)
    {n : ℤ} {m : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m + 1 ≤ N)
    (hdvd : (N : ℤ) ∣ n + (m : ℤ)) (s θ : ℝ) :
    let κ := (ρ / R) ^ (N - 2 * m)
    let w : ℂ := (s : ℂ) * Complex.exp (Complex.I * θ)
    dsmPhi ρ R N n s θ = ((1 + κ)⁻¹ : ℂ) * (star w ^ m + (κ : ℂ) * w ^ (N - m)) := by
  have hboth := not_dvd_both_add_sub hm1 (by omega : 2 * m < N) n
  rcases hN with ⟨K, rfl⟩
  rw [dsmPhi_sum_pairs hρ hR n s θ]
  dsimp only
  have hndvd_n : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n := by
    intro h0
    have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ (m : ℤ) := by simpa using dvd_sub hdvd h0
    rcases hd with ⟨q, hq⟩
    have hpos : (0 : ℤ) < 2 * K + 1 := by omega
    push_cast at hq hpos
    have hq_pos : 0 < q := by nlinarith
    nlinarith
  rw [ite_eq_right (fun h ↦ absurd h hndvd_n), zero_add]
  let i₀ : Fin K := ⟨m - 1, by omega⟩
  refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h) |>.trans ?_
  · intro i _ hi
    have hi_lt : i.val < K := i.isLt
    have hmi : i.val + 1 ≠ m := fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
    have hnsub : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n - ((i.val + 1 : ℕ) : ℤ) := by
      intro h
      have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) + (m : ℤ) := by
        have heq : ((i.val + 1 : ℕ) : ℤ) + (m : ℤ) =
            (n + (m : ℤ)) - (n - ((i.val + 1 : ℕ) : ℤ)) := by ring
        rw [heq]; exact dvd_sub hdvd h
      rcases hd with ⟨q, hq⟩
      have hpos : (0 : ℤ) < 2 * K + 1 := by omega
      push_cast at hq hpos
      have hq_pos : 0 < q := by nlinarith
      nlinarith
    have hnadd : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n + ((i.val + 1 : ℕ) : ℤ) := by
      intro h
      have hd : ((2 * K + 1 : ℕ) : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) - (m : ℤ) := by
        have heq : ((i.val + 1 : ℕ) : ℤ) - (m : ℤ) =
            (n + ((i.val + 1 : ℕ) : ℤ)) - (n + (m : ℤ)) := by ring
        rw [heq]; exact dvd_sub h hdvd
      rcases hd with ⟨q, hq⟩
      have hpos : (0 : ℤ) < 2 * K + 1 := by omega
      push_cast at hq hpos
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · nlinarith
      · omega
      · nlinarith
    rw [ite_eq_right (fun h ↦ absurd h hnsub), ite_eq_right (fun h ↦ absurd h hnadd)]
  · have hi₀_m : i₀.val + 1 = m := by dsimp [i₀]; omega
    have hnsub₀ : ¬ ((2 * K + 1 : ℕ) : ℤ) ∣ n - (m : ℤ) := fun h ↦ hboth ⟨hdvd, h⟩
    simp only [hi₀_m, ite_eq_right (fun h ↦ absurd h hnsub₀), hdvd, ↓reduceIte]

/-- Conjugate symmetry `φ_{-n}^{(N)}(s, θ) = star (φ_n^{(N)}(s, θ))` (used in Theorem 1.3). -/
theorem dsmPhi_neg (ρ R : ℝ) (N : ℕ) (n : ℤ) (s θ : ℝ) :
    dsmPhi ρ R N (-n) s θ = star (dsmPhi ρ R N n s θ) := by
  simp only [dsmPhi_def, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_conj]
  congr 2
  push_cast
  simp [Complex.conj_I]

/-- Every integer mode `n : ℤ` falls into one of the three residue classes `N ∣ n`,
`N ∣ n - m`, or `N ∣ n + m` for some `1 ≤ m` with `2 * m + 1 ≤ N` when `Odd N`. -/
private lemma exists_residue_mod_odd {N : ℕ} (hN : Odd N) (n : ℤ) :
    (N : ℤ) ∣ n ∨
      ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ N ∧ ((N : ℤ) ∣ n - (m : ℤ) ∨ (N : ℤ) ∣ n + (m : ℤ)) := by
  rcases hN with ⟨K, rfl⟩
  have hN_pos : (0 : ℤ) < ((2 * K + 1 : ℕ) : ℤ) := by omega
  set r : ℤ := n % ((2 * K + 1 : ℕ) : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg n hN_pos.ne'
  have hrN : r < ((2 * K + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos n hN_pos
  have hdiv_eq := Int.mul_ediv_add_emod n ((2 * K + 1 : ℕ) : ℤ)
  have hmod : ((2 * K + 1 : ℕ) : ℤ) ∣ n - r := ⟨n / ((2 * K + 1 : ℕ) : ℤ), by omega⟩
  by_cases hr_eq0 : r = 0
  · left
    simpa [hr_eq0] using hmod
  · by_cases hr_le : r ≤ K
    · right
      refine ⟨r.toNat, by omega, by omega, Or.inl ?_⟩
      have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
      rw [hcast]
      exact hmod
    · right
      let m : ℕ := (2 * K + 1) - r.toNat
      have hm1 : 1 ≤ m := by omega
      have hmN : 2 * m + 1 ≤ 2 * K + 1 := by omega
      refine ⟨m, hm1, hmN, Or.inr ?_⟩
      have hcast : (m : ℤ) = ((2 * K + 1 : ℕ) : ℤ) - r := by omega
      have heq : n + (m : ℤ) = (n - r) + ((2 * K + 1 : ℕ) : ℤ) := by omega
      rw [heq]
      exact dvd_add_self_right.mpr hmod

/-! ### 2. Fourier expansion of `u^{(N)}` and mode-wise sup-norm bound (eqs. `(4.25)`–`(4.26)`) -/

/-- **Equation `(4.25)`**: Polar-coordinate Fourier series expansion
`u^{(N)}(r exp(i θ)) = ∑_{n ∈ ℤ} f_n φ_n^{(N)}(r / ρ, θ)` for the DSM-QR approximate solution
with collocation coefficients `dsmCollocCoeffs ρ R N f`. -/
theorem hasSum_dsmApprox_fourier {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) (N : ℕ)
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖))
    (r θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n * dsmPhi ρ R N n (r / ρ) θ)
      ((dsmApprox ρ R N (dsmCollocCoeffs ρ R N f)
        ((r : ℂ) * Complex.exp (Complex.I * θ)) : ℝ) : ℂ) := by
  let u₀ := diskHarmonicSeries ρ f
  have hu₀_harm : HarmonicOnNhd u₀ (Metric.ball 0 ρ) := harmonicOnNhd_diskHarmonicSeries hρ hc
  have hu₀_cont : ContinuousOn u₀ (Metric.closedBall 0 ρ) := continuousOn_diskHarmonicSeries hρ hc
  have hu₀_bdry : Set.EqOn u₀ f (Metric.sphere 0 ρ) := eqOn_sphere_diskHarmonicSeries hρ hf hc
  have hj_sum : ∀ j : Fin N,
      HasSum
        (fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n *
          Complex.exp (Complex.I * n * collocAngle N j))
        ((f (dsmCollocPt ρ N j) : ℝ) : ℂ) := by
    intro j
    have h := hasSum_fourier_of_dirichlet hρ hf hc hu₀_harm hu₀_cont hu₀_bdry
      ⟨hρ.le, le_rfl⟩ (collocAngle N j)
    have hpt : (ρ : ℂ) * Complex.exp (Complex.I * collocAngle N j) = dsmCollocPt ρ N j := by
      simp [dsmCollocPt_def, collocAngle_def]
    have hmem : dsmCollocPt ρ N j ∈ Metric.sphere (0 : ℂ) ρ := by
      rw [← hpt, Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hpt, hu₀_bdry hmem] at h
    simpa [div_self hρ.ne'] using h
  have hterm_sum :
      HasSum
        (fun n : ℤ ↦ ∑ k : Fin N, ∑ j : Fin N,
          (((dsmGramDiag ρ R N k)⁻¹ : ℝ) : ℂ) *
            ((dsmBasisPolar ρ R N k 1 (collocAngle N j) : ℝ) : ℂ) *
            ((dsmBasisPolar ρ R N k (r / ρ) θ : ℝ) : ℂ) *
            (diskBoundaryFourierCoeff ρ f n * Complex.exp (Complex.I * n * collocAngle N j)))
        (∑ k : Fin N, ∑ j : Fin N,
          (((dsmGramDiag ρ R N k)⁻¹ : ℝ) : ℂ) *
            ((dsmBasisPolar ρ R N k 1 (collocAngle N j) : ℝ) : ℂ) *
            ((dsmBasisPolar ρ R N k (r / ρ) θ : ℝ) : ℂ) *
            ((f (dsmCollocPt ρ N j) : ℝ) : ℂ)) := by
    refine hasSum_sum fun k _ ↦ hasSum_sum fun j _ ↦ ?_
    exact (hj_sum j).mul_left _
  have hfn_eq :
      (fun n : ℤ ↦ ∑ k : Fin N, ∑ j : Fin N,
        (((dsmGramDiag ρ R N k)⁻¹ : ℝ) : ℂ) *
          ((dsmBasisPolar ρ R N k 1 (collocAngle N j) : ℝ) : ℂ) *
          ((dsmBasisPolar ρ R N k (r / ρ) θ : ℝ) : ℂ) *
          (diskBoundaryFourierCoeff ρ f n * Complex.exp (Complex.I * n * collocAngle N j))) =
      fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n * dsmPhi ρ R N n (r / ρ) θ := by
    ext n
    simp only [dsmPhi_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htarget_eq :
      (∑ k : Fin N, ∑ j : Fin N,
        (((dsmGramDiag ρ R N k)⁻¹ : ℝ) : ℂ) *
          ((dsmBasisPolar ρ R N k 1 (collocAngle N j) : ℝ) : ℂ) *
          ((dsmBasisPolar ρ R N k (r / ρ) θ : ℝ) : ℂ) *
          ((f (dsmCollocPt ρ N j) : ℝ) : ℂ)) =
      ((dsmApprox ρ R N (dsmCollocCoeffs ρ R N f)
        ((r : ℂ) * Complex.exp (Complex.I * θ)) : ℝ) : ℂ) := by
    rw [dsmApprox_polar hρ.ne' R N (dsmCollocCoeffs ρ R N f) r θ, dsmCollocCoeffs_def]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfn_eq, htarget_eq] at hterm_sum
  exact hterm_sum

/-- Mode-wise boundary error `g_n^{(N)} = sup_{θ ∈ ℝ} |exp(I n θ) - φ_n^{(N)}(1, θ)|` from
equation `(4.27)`. -/
noncomputable def dsmModeError (ρ R : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  sSup (Set.range fun θ : ℝ ↦ ‖Complex.exp (Complex.I * n * θ) - dsmPhi ρ R N n 1 θ‖)

/-- Unfolding identity for `dsmModeError`. -/
theorem dsmModeError_def (ρ R : ℝ) (N : ℕ) (n : ℤ) :
    dsmModeError ρ R N n =
      sSup (Set.range fun θ : ℝ ↦ ‖Complex.exp (Complex.I * n * θ) - dsmPhi ρ R N n 1 θ‖) :=
  rfl

private lemma norm_sub_dsmPhi_le_two {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} (hN : Odd N)
    (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * n * θ) - dsmPhi ρ R N n 1 θ‖ ≤ 2 := by
  have hR : 0 < R := hρ.trans hρR
  have hexp1 : ‖Complex.exp (Complex.I * n * θ)‖ = 1 := by
    have harg : (Complex.I * (n : ℂ) * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [Complex.norm_exp, harg, Real.exp_zero]
  have hphi1 : ‖dsmPhi ρ R N n 1 θ‖ ≤ 1 := by
    rcases exists_residue_mod_odd hN n with hdvd | ⟨m, hm1, hmN, hsub | hadd⟩
    · rw [dsmPhi_eq_one_of_dvd hρ hR hN hdvd 1 θ]
      simp
    · rw [dsmPhi_eq_of_mod_pos hρ hR hN hm1 hmN hsub 1 θ]
      set κ := (ρ / R) ^ (N - 2 * m)
      have hκ_nonneg : 0 ≤ κ := pow_nonneg (div_nonneg hρ.le hR.le) _
      have hw1 : ‖((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)‖ = 1 := by
        have harg : (Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
        simp [Complex.norm_exp, harg]
      have hcoef : ‖(1 + (κ : ℂ))⁻¹‖ = (1 + κ)⁻¹ := by
        have hcast : (1 + (κ : ℂ))⁻¹ = (((1 + κ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc
        ‖(1 + (κ : ℂ))⁻¹ * ((((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ m +
            (κ : ℂ) * star (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ (N - m))‖
          ≤ ‖(1 + (κ : ℂ))⁻¹‖ *
              (‖(((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ +
                ‖(κ : ℂ) * star (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ (N - m)‖) := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ = (1 + κ)⁻¹ * (1 + κ) := by
            simp only [hcoef, norm_mul, norm_pow, norm_star, hw1, one_pow, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ_nonneg]
        _ = 1 := inv_mul_cancel₀ (by linarith)
    · rw [dsmPhi_eq_of_mod_neg hρ hR hN hm1 hmN hadd 1 θ]
      set κ := (ρ / R) ^ (N - 2 * m)
      have hκ_nonneg : 0 ≤ κ := pow_nonneg (div_nonneg hρ.le hR.le) _
      have hw1 : ‖((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)‖ = 1 := by
        have harg : (Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
        simp [Complex.norm_exp, harg]
      have hcoef : ‖(1 + (κ : ℂ))⁻¹‖ = (1 + κ)⁻¹ := by
        have hcast : (1 + (κ : ℂ))⁻¹ = (((1 + κ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc
        ‖(1 + (κ : ℂ))⁻¹ * (star (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ m +
            (κ : ℂ) * (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ (N - m))‖
          ≤ ‖(1 + (κ : ℂ))⁻¹‖ *
              (‖star (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ +
                ‖(κ : ℂ) * (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) ^ (N - m)‖) := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ = (1 + κ)⁻¹ * (1 + κ) := by
            simp only [hcoef, norm_mul, norm_pow, norm_star, hw1, one_pow, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ_nonneg]
        _ = 1 := inv_mul_cancel₀ (by linarith)
  calc
    ‖Complex.exp (Complex.I * n * θ) - dsmPhi ρ R N n 1 θ‖
      ≤ ‖Complex.exp (Complex.I * n * θ)‖ + ‖dsmPhi ρ R N n 1 θ‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hexp1.le hphi1
    _ = 2 := by norm_num

private lemma bddAbove_modeError_range {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} (hN : Odd N)
    (n : ℤ) :
    BddAbove (Set.range fun θ : ℝ ↦ ‖Complex.exp (Complex.I * n * θ) - dsmPhi ρ R N n 1 θ‖) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact norm_sub_dsmPhi_le_two hρ hρR hN n θ

/-- `dsmModeError ρ R N n` is nonnegative. -/
theorem dsmModeError_nonneg (ρ R : ℝ) (N : ℕ) (n : ℤ) : 0 ≤ dsmModeError ρ R N n :=
  Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _)

/-- Pointwise bound `‖exp(I n θ) - φ_n^{(N)}(1, θ)‖ ≤ dsmModeError ρ R N n`. -/
theorem norm_sub_dsmPhi_le_dsmModeError {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} (hN : Odd N)
    (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * n * θ) - dsmPhi ρ R N n 1 θ‖ ≤ dsmModeError ρ R N n :=
  le_csSup (bddAbove_modeError_range hρ hρR hN n) ⟨θ, rfl⟩

/-- Symmetry `dsmModeError ρ R N (-n) = dsmModeError ρ R N n`. -/
theorem dsmModeError_neg (ρ R : ℝ) (N : ℕ) (n : ℤ) :
    dsmModeError ρ R N (-n) = dsmModeError ρ R N n := by
  rw [dsmModeError_def, dsmModeError_def]
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨θ, ?_⟩
    have hexp : Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * θ) =
        star (Complex.exp (Complex.I * (n : ℂ) * θ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; push_cast; simp [Complex.conj_I]
    rw [hexp, dsmPhi_neg, ← star_sub, norm_star]
  · rintro ⟨θ, rfl⟩
    refine ⟨θ, ?_⟩
    have hexp : Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * θ) =
        star (Complex.exp (Complex.I * (n : ℂ) * θ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; push_cast; simp [Complex.conj_I]
    rw [hexp, dsmPhi_neg, ← star_sub, norm_star]

/-! ### 3. Local and global mode-error estimates (Lemma 4.4) -/

/-- **Lemma 4.4(i)**: Global bound `g_n^{(N)} ≤ 2` for all `n : ℤ`. -/
theorem dsmModeError_le_two {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} (hN : Odd N) (n : ℤ) :
    dsmModeError ρ R N n ≤ 2 := by
  rw [dsmModeError_def]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨θ, rfl⟩
  exact norm_sub_dsmPhi_le_two hρ hρR hN n θ

/-- **Lemma 4.4(ii) (`\label{lem:g}`, zero mode)**: `g_0^{(N)} = 0` for all odd `N`. -/
theorem dsmModeError_zero {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N) :
    dsmModeError ρ R N 0 = 0 := by
  refine le_antisymm ?_ (dsmModeError_nonneg ρ R N 0)
  rw [dsmModeError_def]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨θ, rfl⟩
  dsimp only
  rw [dsmPhi_eq_one_of_dvd hρ hR hN (dvd_zero _) 1 θ]
  simp

/-- **Lemma 4.4(ii) (`\label{lem:g}`, low-frequency exponential bound)**: For `0 < ρ`, `0 < R`,
odd `N`, and `1 ≤ n ≤ (N - 1) / 2`, `g_n^{(N)} ≤ 2 * (ρ / R) ^ (N - 2 * n)`. -/
theorem dsmModeError_le_two_mul_pow {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : 2 * n + 1 ≤ N) :
    dsmModeError ρ R N (n : ℤ) ≤ 2 * (ρ / R) ^ (N - 2 * n) := by
  rw [dsmModeError_def]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨θ, rfl⟩
  dsimp only
  rw [dsmPhi_eq_of_mod_pos hρ hR hN hn1 hnN (by simp) 1 θ]
  · set κ := (ρ / R) ^ (N - 2 * n)
    have hκ_nonneg : 0 ≤ κ := pow_nonneg (div_nonneg hρ.le hR.le) _
    have h1κ : 0 < 1 + κ := by linarith
    let w : ℂ := ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)
    have hw_eq : Complex.exp (Complex.I * ((n : ℤ) : ℂ) * θ) = w ^ n := by
      simp only [w, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hw_norm : ‖w‖ = 1 := by
      have harg : (Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
      simp [w, Complex.norm_exp, harg]
    have hdiff : Complex.exp (Complex.I * ((n : ℤ) : ℂ) * θ) -
        ((1 + κ)⁻¹ : ℂ) * (w ^ n + (κ : ℂ) * star w ^ (N - n)) =
        (((κ / (1 + κ) : ℝ) : ℂ)) * (w ^ n - star w ^ (N - n)) := by
      rw [hw_eq]
      have h1κ_c : (1 + (κ : ℂ)) ≠ 0 := by exact_mod_cast h1κ.ne'
      push_cast
      field_simp [h1κ_c]
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hκ_nonneg h1κ.le)]
    calc
      κ / (1 + κ) * ‖w ^ n - star w ^ (N - n)‖
        ≤ κ * (‖w ^ n‖ + ‖star w ^ (N - n)‖) := by
          refine mul_le_mul ?_ (norm_sub_le _ _) (norm_nonneg _) hκ_nonneg
          exact div_le_self hκ_nonneg (by linarith)
      _ = 2 * κ := by
          simp only [norm_pow, norm_star, hw_norm, one_pow]
          ring

/-- **Equation `(4.26)`**: Maximum-principle `L^∞` error bound on `Metric.ball (0 : ℂ) ρ`:
`diskSupNorm ρ (u - u^{(N)}) ≤ ∑' n : ℤ, ‖f_n‖ * g_n^{(N)}`. -/
theorem diskSupNorm_sub_dsmApprox_le_tsum {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ}
    (hN : Odd N) {f u : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖))
    (hu_harm : HarmonicOnNhd u (Metric.ball 0 ρ))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 ρ))
    (hu_bdry : Set.EqOn u f (Metric.sphere 0 ρ)) :
    diskSupNorm ρ (fun z ↦ u z - dsmApprox ρ R N (dsmCollocCoeffs ρ R N f) z) ≤
      ∑' n : ℤ, ‖diskBoundaryFourierCoeff ρ f n‖ * dsmModeError ρ R N n := by
  let uN := dsmApprox ρ R N (dsmCollocCoeffs ρ R N f)
  have hh_harm : HarmonicOnNhd (fun z ↦ u z - uN z) (Metric.ball 0 ρ) := by
    intro z hz
    exact (hu_harm z hz).sub (harmonicOnNhd_dsmApprox hρ.ne' R N _ z (Set.mem_univ z))
  have hh_cont : ContinuousOn (fun z ↦ u z - uN z) (Metric.closedBall 0 ρ) :=
    hu_cont.sub (continuous_dsmApprox ρ R N _).continuousOn
  have hh_cl : HarmonicContOnCl (fun z ↦ u z - uN z) (Metric.ball 0 ρ) :=
    ⟨hh_harm, by simpa only [closure_ball (0 : ℂ) hρ.ne'] using hh_cont⟩
  have hsumm : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖ * dsmModeError ρ R N n) := by
    refine (hc.mul_right 2).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (dsmModeError_nonneg ρ R N n))
      (fun n ↦ mul_le_mul_of_nonneg_left (dsmModeError_le_two hρ hρR hN n) (norm_nonneg _))
  refine diskSupNorm_le_of_harmonicContOnCl hρ hh_cl fun z hz ↦ ?_
  have hz_norm : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz_polar : (ρ : ℂ) * Complex.exp (Complex.I * z.arg) = z := by
    rw [← hz_norm, mul_comm Complex.I (z.arg : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have h1 := hasSum_fourier_of_dirichlet hρ hf hc hu_harm hu_cont hu_bdry
    ⟨hρ.le, le_rfl⟩ z.arg
  have h2 := hasSum_dsmApprox_fourier hρ R N hf hc ρ z.arg
  rw [hz_polar, div_self hρ.ne'] at h1 h2
  have hdiff_sum :
      HasSum
        (fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n *
          (Complex.exp (Complex.I * n * z.arg) - dsmPhi ρ R N n 1 z.arg))
        (((u z - uN z : ℝ) : ℂ)) := by
    have hsub := h1.sub h2
    have hfun : (fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n *
        (Complex.exp (Complex.I * n * z.arg) - dsmPhi ρ R N n 1 z.arg)) =
        fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n *
          (((1 : ℝ) : ℂ) ^ n.natAbs) * Complex.exp (Complex.I * n * z.arg) -
          diskBoundaryFourierCoeff ρ f n * dsmPhi ρ R N n 1 z.arg := by
      ext n; simp [mul_sub]
    rw [hfun]
    simpa [Complex.ofReal_sub] using hsub
  have hnorm_eq : |u z - uN z| =
      ‖∑' n : ℤ, diskBoundaryFourierCoeff ρ f n *
        (Complex.exp (Complex.I * n * z.arg) - dsmPhi ρ R N n 1 z.arg)‖ := by
    rw [hdiff_sum.tsum_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have hterm_summ : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n *
      (Complex.exp (Complex.I * n * z.arg) - dsmPhi ρ R N n 1 z.arg)‖) := by
    refine hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sub_dsmPhi_le_dsmModeError hρ hρR hN n z.arg)
      (norm_nonneg _)
  calc
    ‖∑' n : ℤ, diskBoundaryFourierCoeff ρ f n *
        (Complex.exp (Complex.I * n * z.arg) - dsmPhi ρ R N n 1 z.arg)‖
      ≤ ∑' n : ℤ, ‖diskBoundaryFourierCoeff ρ f n *
          (Complex.exp (Complex.I * n * z.arg) - dsmPhi ρ R N n 1 z.arg)‖ :=
        norm_tsum_le_tsum_norm hterm_summ
    _ ≤ ∑' n : ℤ, ‖diskBoundaryFourierCoeff ρ f n‖ * dsmModeError ρ R N n := by
        refine hterm_summ.tsum_le_tsum (fun n ↦ ?_) hsumm
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sub_dsmPhi_le_dsmModeError hρ hρR hN n z.arg)
          (norm_nonneg _)

end FrequencyResponse

end Papers.arxiv_2408_00212
