/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "3-Heisenberg-Robertson-Schrodinger Uncertainty Principle", arXiv:2412.10396 (v1),
   https://arxiv.org/abs/2412.10396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10396.Defs

/-!
# Classical Hilbert-Space Heisenberg-Robertson and Schrodinger Uncertainty Principles

This module formalizes Section 1 of `HEISENBERG.tex`:
* the variance identity `Δ_h(A) = √(‖Ah‖² - ⟪Ah, h⟫²)` for symmetric/self-adjoint operators,
* Theorem 1.2 (`\label{HRS}`): the Heisenberg-Robertson-Schrodinger uncertainty principle, and
* Theorem 1.1 (`\label{HRT}`): the Heisenberg-Robertson uncertainty principle.

## Main declarations

* `Papers.«arxiv-2412.10396».hilbertUncertainty_sq_eq`: Variance expansion
  `Δ_h(A)^2 = ‖Ah‖^2 - ‖⟪h, Ah⟫‖^2` on unit vectors.
* `Papers.«arxiv-2412.10396».hilbertUncertainty_eq_sqrt`: Variance formula
  `Δ_h(A) = Real.sqrt (‖Ah‖^2 - (⟪Ah, h⟫).re ^ 2)` for symmetric operators.
* `Papers.«arxiv-2412.10396».heisenberg_robertson_schrodinger`: Theorem 1.2 (`\label{HRS}`).
* `Papers.«arxiv-2412.10396».heisenberg_robertson`: Theorem 1.1 (`\label{HRT}`).

## Source correspondence

* `hilbertUncertainty_eq_sqrt`: Inline variance identity in Section 1 of
  `HEISENBERG.tex` (arXiv:2412.10396v1).
* `heisenberg_robertson`: Theorem 1.1 (`\label{HRT}`) in
  `HEISENBERG.tex`.
* `heisenberg_robertson_schrodinger`: Theorem 1.2 (`\label{HRS}`) in
  `HEISENBERG.tex`.
-/

public section

namespace Papers.arxiv_2412_10396

open scoped ComplexConjugate

section HilbertSection1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_proj_perp_self (u h : H) (hh : ‖h‖ = 1) :
    inner ℂ (u - inner ℂ h u • h) (u - inner ℂ h u • h) =
      ((‖u‖ ^ 2 - ‖inner ℂ h u‖ ^ 2 : ℝ) : ℂ) := by
  have hh_inner : inner ℂ h h = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hh]
    norm_num
  have h1 : inner ℂ (u - inner ℂ h u • h) (u - inner ℂ h u • h) =
      inner ℂ u u - inner ℂ h u * inner ℂ u h -
        conj (inner ℂ h u) * inner ℂ h u +
        conj (inner ℂ h u) * inner ℂ h u * inner ℂ h h := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    ring
  have hmul : conj (inner ℂ h u) * inner ℂ h u = ((‖inner ℂ h u‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.conj_mul]
    norm_cast
  rw [h1, hh_inner, ← inner_conj_symm u h, mul_comm (inner ℂ h u), hmul, inner_self_eq_norm_sq_to_K]
  push_cast
  simp only [mul_one]
  abel_nf
  exact add_comm _ _

private lemma inner_proj_perp_cross (u v h : H) (hh : ‖h‖ = 1) :
    inner ℂ (u - inner ℂ h u • h) (v - inner ℂ h v • h) =
      inner ℂ u v - inner ℂ u h * inner ℂ h v := by
  have hh_inner : inner ℂ h h = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hh]
    norm_num
  have h1 : inner ℂ (u - inner ℂ h u • h) (v - inner ℂ h v • h) =
      inner ℂ u v - inner ℂ h v * inner ℂ u h -
        conj (inner ℂ h u) * inner ℂ h v +
        conj (inner ℂ h u) * inner ℂ h v * inner ℂ h h := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    ring
  rw [h1, hh_inner, inner_conj_symm u h]
  ring

/-- Variance expansion `Δ_h(A)^2 = ‖Ah‖^2 - ‖⟪h, Ah⟫‖^2` at a unit vector `h ∈ D(A)`. -/
theorem hilbertUncertainty_sq_eq (A : H →ₗ.[ℂ] H) {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    hilbertUncertainty A h hh ^ 2 = ‖A ⟨h, hh⟩‖ ^ 2 - ‖inner ℂ h (A ⟨h, hh⟩)‖ ^ 2 := by
  rw [hilbertUncertainty_def]
  have hre : (inner ℂ (A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h)
      (A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h)).re =
      ‖A ⟨h, hh⟩‖ ^ 2 - ‖inner ℂ h (A ⟨h, hh⟩)‖ ^ 2 := by
    rw [inner_proj_perp_self (A ⟨h, hh⟩) h hnorm, Complex.ofReal_re]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact hre

private lemma symmetric_inner_self_real {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    inner ℂ h (A ⟨h, hh⟩) = inner ℂ (A ⟨h, hh⟩) h ∧ (inner ℂ (A ⟨h, hh⟩) h).im = 0 := by
  have heq : inner ℂ (A ⟨h, hh⟩) h = inner ℂ h (A ⟨h, hh⟩) := hA ⟨h, hh⟩ ⟨h, hh⟩
  have hconj : conj (inner ℂ (A ⟨h, hh⟩) h) = inner ℂ (A ⟨h, hh⟩) h := by
    rw [inner_conj_symm, heq]
  exact ⟨heq.symm, Complex.conj_eq_iff_im.mp hconj⟩

/-- Variance identity `Δ_h(A) = √(‖Ah‖^2 - (⟪Ah, h⟫).re ^ 2)` for a symmetric operator `A` at a
unit vector `h ∈ D(A)` (Section 1 of `HEISENBERG.tex`). -/
theorem hilbertUncertainty_eq_sqrt {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    hilbertUncertainty A h hh =
      Real.sqrt (‖A ⟨h, hh⟩‖ ^ 2 - (inner ℂ (A ⟨h, hh⟩) h).re ^ 2) := by
  have hsq := hilbertUncertainty_sq_eq A hh hnorm
  obtain ⟨heq, him⟩ := symmetric_inner_self_real hA hh
  have hnorm_re : ‖inner ℂ h (A ⟨h, hh⟩)‖ ^ 2 = (inner ℂ (A ⟨h, hh⟩) h).re ^ 2 := by
    rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
    ring
  rw [hnorm_re] at hsq
  have hnonneg : 0 ≤ hilbertUncertainty A h hh := hilbertUncertainty_nonneg A h hh
  rw [← Real.sqrt_sq hnonneg, hsq]

private lemma symmetric_commutator_anticommutator {A B : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B)
    {h : H} (hhA : h ∈ A.domain) (hhB : h ∈ B.domain)
    (hBhA : B ⟨h, hhB⟩ ∈ A.domain) (hAhB : A ⟨h, hhA⟩ ∈ B.domain) :
    let z := inner ℂ (A ⟨h, hhA⟩) (B ⟨h, hhB⟩)
    let comm := inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ - B ⟨A ⟨h, hhA⟩, hAhB⟩) h
    let anticomm := inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ + B ⟨A ⟨h, hhA⟩, hAhB⟩) h
    comm = ((-2 * z.im : ℝ) : ℂ) * Complex.I ∧
      anticomm = ((2 * z.re : ℝ) : ℂ) := by
  intro z comm anticomm
  have hAB : inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩) h = inner ℂ (B ⟨h, hhB⟩) (A ⟨h, hhA⟩) :=
    hA ⟨B ⟨h, hhB⟩, hBhA⟩ ⟨h, hhA⟩
  have hBA : inner ℂ (B ⟨A ⟨h, hhA⟩, hAhB⟩) h = z :=
    hB ⟨A ⟨h, hhA⟩, hAhB⟩ ⟨h, hhB⟩
  have hBA_conj : inner ℂ (B ⟨h, hhB⟩) (A ⟨h, hhA⟩) = conj z :=
    (inner_conj_symm _ _).symm
  refine ⟨?_, ?_⟩
  · have hc : comm = conj z - z := by
      simp only [comm, inner_sub_left, hAB, hBA, hBA_conj]
    rw [hc]
    apply Complex.ext <;> simp; ring
  · have ha : anticomm = conj z + z := by
      simp only [anticomm, inner_add_left, hAB, hBA, hBA_conj]
    rw [ha]
    apply Complex.ext <;> simp; ring

/-- **Heisenberg-Robertson-Schrodinger Uncertainty Principle** (Theorem 1.2, `\label{HRS}`):
for symmetric (in particular self-adjoint) operators `A, B : H →ₗ.[ℂ] H` and any unit vector
`h ∈ D(AB) ∩ D(BA)`,
`Δ_h(A) Δ_h(B) ≥ ‖⟪Ah, Bh⟫ - ⟪Ah, h⟫ ⟪Bh, h⟫‖` and this lower bound equals
`(1/2) √(‖⟪[A, B]h, h⟫‖^2 + ‖⟪{A, B}h, h⟫ - 2⟪Ah, h⟫⟪Bh, h⟫‖^2)`. -/
theorem heisenberg_robertson_schrodinger {A B : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B)
    {h : H} (hhA : h ∈ A.domain) (hhB : h ∈ B.domain)
    (hBhA : B ⟨h, hhB⟩ ∈ A.domain) (hAhB : A ⟨h, hhA⟩ ∈ B.domain)
    (hnorm : ‖h‖ = 1) :
    let expA := inner ℂ (A ⟨h, hhA⟩) h
    let expB := inner ℂ (B ⟨h, hhB⟩) h
    let cov := inner ℂ (A ⟨h, hhA⟩) (B ⟨h, hhB⟩) - expA * expB
    let comm := inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ - B ⟨A ⟨h, hhA⟩, hAhB⟩) h
    let anticomm := inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ + B ⟨A ⟨h, hhA⟩, hAhB⟩) h
    ‖cov‖ ≤ hilbertUncertainty A h hhA * hilbertUncertainty B h hhB ∧
      ‖cov‖ =
        Real.sqrt (‖comm‖ ^ 2 + ‖anticomm - 2 * expA * expB‖ ^ 2) / 2 := by
  intro expA expB cov comm anticomm
  obtain ⟨heqA, himA⟩ := symmetric_inner_self_real hA hhA
  obtain ⟨heqB, himB⟩ := symmetric_inner_self_real hB hhB
  have hcross : inner ℂ (A ⟨h, hhA⟩ - inner ℂ h (A ⟨h, hhA⟩) • h)
      (B ⟨h, hhB⟩ - inner ℂ h (B ⟨h, hhB⟩) • h) = cov := by
    rw [inner_proj_perp_cross (A ⟨h, hhA⟩) (B ⟨h, hhB⟩) h hnorm, heqB]
  refine ⟨?_, ?_⟩
  · calc
      ‖cov‖ = ‖inner ℂ (A ⟨h, hhA⟩ - inner ℂ h (A ⟨h, hhA⟩) • h)
          (B ⟨h, hhB⟩ - inner ℂ h (B ⟨h, hhB⟩) • h)‖ := by rw [hcross]
      _ ≤ ‖A ⟨h, hhA⟩ - inner ℂ h (A ⟨h, hhA⟩) • h‖ *
          ‖B ⟨h, hhB⟩ - inner ℂ h (B ⟨h, hhB⟩) • h‖ := norm_inner_le_norm _ _
      _ = hilbertUncertainty A h hhA * hilbertUncertainty B h hhB := rfl
  · obtain ⟨hcomm, hanticomm⟩ :=
      symmetric_commutator_anticommutator hA hB hhA hhB hBhA hAhB
    set z := inner ℂ (A ⟨h, hhA⟩) (B ⟨h, hhB⟩)
    have hexpA : expA = (expA.re : ℂ) := Complex.ext rfl himA
    have hexpB : expB = (expB.re : ℂ) := Complex.ext rfl himB
    have hcov_re : cov.re = z.re - expA.re * expB.re := by
      simp only [cov, z]
      rw [hexpA, hexpB]
      simp
    have hcov_im : cov.im = z.im := by
      simp only [cov, z]
      rw [hexpA, hexpB]
      simp
    have hcomm_eq : comm = ((-2 * z.im : ℝ) : ℂ) * Complex.I := hcomm
    have hanti_raw : anticomm = ((2 * z.re : ℝ) : ℂ) := hanticomm
    have hcomm_norm : ‖comm‖ ^ 2 = 4 * z.im ^ 2 := by
      rw [hcomm_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hanti_eq : anticomm - 2 * expA * expB =
        ((2 * (z.re - expA.re * expB.re) : ℝ) : ℂ) := by
      rw [hanti_raw, hexpA, hexpB]
      simp only [Complex.ofReal_re]
      push_cast
      ring
    have hanti_norm : ‖anticomm - 2 * expA * expB‖ ^ 2 =
        4 * (z.re - expA.re * expB.re) ^ 2 := by
      rw [hanti_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hcov_sq : ‖cov‖ ^ 2 = (z.re - expA.re * expB.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hcov_re, hcov_im]
      ring
    have hsum : ‖comm‖ ^ 2 + ‖anticomm - 2 * expA * expB‖ ^ 2 = 4 * ‖cov‖ ^ 2 := by
      rw [hcomm_norm, hanti_norm, hcov_sq]
      ring
    rw [hsum, show 4 * ‖cov‖ ^ 2 = (2 * ‖cov‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _ (by norm_num)]

/-- Self-adjoint specialization of `heisenberg_robertson_schrodinger` (Theorem 1.2) on a
complete complex Hilbert space. -/
theorem heisenberg_robertson_schrodinger_of_isSelfAdjoint [CompleteSpace H]
    {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {h : H} (hhA : h ∈ A.domain) (hhB : h ∈ B.domain)
    (hBhA : B ⟨h, hhB⟩ ∈ A.domain) (hAhB : A ⟨h, hhA⟩ ∈ B.domain)
    (hnorm : ‖h‖ = 1) :
    let expA := inner ℂ (A ⟨h, hhA⟩) h
    let expB := inner ℂ (B ⟨h, hhB⟩) h
    let cov := inner ℂ (A ⟨h, hhA⟩) (B ⟨h, hhB⟩) - expA * expB
    let comm := inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ - B ⟨A ⟨h, hhA⟩, hAhB⟩) h
    let anticomm := inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ + B ⟨A ⟨h, hhA⟩, hAhB⟩) h
    ‖cov‖ ≤ hilbertUncertainty A h hhA * hilbertUncertainty B h hhB ∧
      ‖cov‖ =
        Real.sqrt (‖comm‖ ^ 2 + ‖anticomm - 2 * expA * expB‖ ^ 2) / 2 := by
  have hA' : A.IsFormalAdjoint A := by
    have hadj : A.adjoint = A := hA
    simpa [hadj] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have hB' : B.IsFormalAdjoint B := by
    have hadj : B.adjoint = B := hB
    simpa [hadj] using LinearPMap.adjoint_isFormalAdjoint hB.dense_domain
  exact heisenberg_robertson_schrodinger hA' hB' hhA hhB hBhA hAhB hnorm

/-- **Heisenberg-Robertson Uncertainty Principle** (Theorem 1.1, `\label{HRT}`):
for symmetric (in particular self-adjoint) operators `A, B : H →ₗ.[ℂ] H` and any unit vector
`h ∈ D(AB) ∩ D(BA)`,
`(1/2) (Δ_h(A)^2 + Δ_h(B)^2) ≥ (1/4) (Δ_h(A) + Δ_h(B))^2 ≥ Δ_h(A) Δ_h(B) ≥ (1/2) ‖⟪[A, B]h, h⟫‖`.
-/
theorem heisenberg_robertson {A B : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B)
    {h : H} (hhA : h ∈ A.domain) (hhB : h ∈ B.domain)
    (hBhA : B ⟨h, hhB⟩ ∈ A.domain) (hAhB : A ⟨h, hhA⟩ ∈ B.domain)
    (hnorm : ‖h‖ = 1) :
    let dA := hilbertUncertainty A h hhA
    let dB := hilbertUncertainty B h hhB
    let comm := inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ - B ⟨A ⟨h, hhA⟩, hAhB⟩) h
    (1 / 2 : ℝ) * ‖comm‖ ≤ dA * dB ∧
      dA * dB ≤ (1 / 4 : ℝ) * (dA + dB) ^ 2 ∧
      (1 / 4 : ℝ) * (dA + dB) ^ 2 ≤ (1 / 2 : ℝ) * (dA ^ 2 + dB ^ 2) := by
  intro dA dB comm
  obtain ⟨hcov_le, hcov_eq⟩ :=
    heisenberg_robertson_schrodinger hA hB hhA hhB hBhA hAhB hnorm
  refine ⟨?_, ?_, ?_⟩
  · have hcomm_le : ‖comm‖ ≤ Real.sqrt (‖comm‖ ^ 2 +
        ‖inner ℂ (A ⟨B ⟨h, hhB⟩, hBhA⟩ + B ⟨A ⟨h, hhA⟩, hAhB⟩) h -
          2 * inner ℂ (A ⟨h, hhA⟩) h * inner ℂ (B ⟨h, hhB⟩) h‖ ^ 2) := by
      calc
        ‖comm‖ = Real.sqrt (‖comm‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖comm‖ ^ 2 + _) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    linarith
  · have : 0 ≤ (dA - dB) ^ 2 := sq_nonneg _
    linarith
  · have : 0 ≤ (dA - dB) ^ 2 := sq_nonneg _
    linarith

end HilbertSection1

end Papers.arxiv_2412_10396
