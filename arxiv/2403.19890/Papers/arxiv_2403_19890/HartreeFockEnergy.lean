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

public import Papers.arxiv_2403_19890.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-Filling Lemma, Matrix Trace Identity, and Hartree-Fock Energy Formulas

This module formalizes the half-filling lemma for many-body ground states of frustration-free
flat-band interacting (FBI) Hamiltonians, the matrix trace-commutator identity of Lemma 3.1
(Appendix B), the matrix, momentum-block, and commutator representations of the Hartree-Fock
energy for Slater determinants, and the necessary and sufficient trace and commutator conditions
characterizing Hartree-Fock ground states.

## Main declarations

- `Papers.arxiv_2403_19890.summable_fbiEnergyTerm`,
  `Papers.arxiv_2403_19890.isManyBodyGroundState_iff_forall_densityOp_eq_zero`,
  `Papers.arxiv_2403_19890.densityOp_eq_zero_of_isManyBodyGroundState`,
  `Papers.arxiv_2403_19890.manyBodyGroundState_half_filling`:
  summability of FBI energy terms, ground-state characterization, and Lemma 2.1
  (`prop:half-filling`).
- `Papers.arxiv_2403_19890.re_trace_mul_conjTranspose_mul`,
  `Papers.arxiv_2403_19890.trace_mul_one_sub_proj_mul_conjTranspose_mul_proj`,
  `Papers.arxiv_2403_19890.trace_mul_one_sub_proj_mul_conjTranspose_eq_shifted`,
  `Papers.arxiv_2403_19890.trace_mul_shifted_mul_conjTranspose_mul_shifted`,
  `Papers.arxiv_2403_19890.trace_mul_proj_mul_conjTranspose_sub_add_comm`,
  `Papers.arxiv_2403_19890.trace_mul_hermitian_mul_conjTranspose_eq_norm_sq`,
  `Papers.arxiv_2403_19890.tsum_even_add_neg`:
  Lemma 3.1 (`lem:trace-lemma`, Appendix B), Hermitian-idempotent trace identities, and even-weight
  `ℤ × ℤ` series symmetrization.
- `Papers.arxiv_2403_19890.frobenius_norm_sq_shiftedFormFactor`,
  `Papers.arxiv_2403_19890.frobenius_norm_sq_blockFormFactor`,
  `Papers.arxiv_2403_19890.hfEnergy_eq_matrix_form`,
  `Papers.arxiv_2403_19890.hfEnergy_eq_block_form`,
  `Papers.arxiv_2403_19890.hfEnergy_eq_commutator_form`:
  Frobenius norm identities and Hartree-Fock energy formulas (`eq:hf-energy`, `eq:hf-energy2`,
  `eq:hf-energy-commutator`).
- `Papers.arxiv_2403_19890.isHFGroundState_iff_trace_and_comm`,
  `Papers.arxiv_2403_19890.comm_shiftedFormFactor_iff_block`,
  `Papers.arxiv_2403_19890.trace_shiftedFormFactor_shiftedOneRDM_eq`,
  `Papers.arxiv_2403_19890.comm_formFactor_recip_of_isHFGroundState`:
  necessary and sufficient ground-state conditions (`eq:hf-trace-condition`, `eq:hf-comm-condition`,
  `eq:hf-comm-equation`, `eq:commutator-q0`).

## Source correspondence

Formalizes Section 2 (`prop:half-filling`), Section 3.2 (`eq:hf-energy2`, `eq:hf-energy`,
`lem:trace-lemma`, `eq:hf-energy-commutator`, `eq:hf-trace-condition`, `eq:hf-comm-condition`),
Section 4 (`eq:hf-comm-equation`), Section 5 (`eq:commutator-q0`), and Appendices A and B
(`sec:calc-hf-energy`, `sec:trace-lemma-proof`) of `arXiv:2403.19890v1`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators Matrix.Norms.Frobenius
open QuantumInformation

namespace Papers.arxiv_2403_19890

section MatrixTraceLemma

variable {ι : Type*} [Fintype ι]

private lemma frobenius_norm_sq_eq_trace_conjTranspose_mul (A : Matrix ι ι ℂ) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private lemma frobenius_norm_sq_eq_trace_mul_conjTranspose (A : Matrix ι ι ℂ) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = (A * Aᴴ).trace := by
  rw [frobenius_norm_sq_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]

private lemma frobenius_norm_conjTranspose (A : Matrix ι ι ℂ) : ‖Aᴴ‖ = ‖A‖ := by
  have hsq : ‖Aᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobenius_norm_sq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      frobenius_norm_sq_eq_trace_mul_conjTranspose]
  nlinarith [norm_nonneg A, norm_nonneg Aᴴ]

private lemma trace_conjTranspose_mul_mul_mul (A Q : Matrix ι ι ℂ) :
    (Aᴴ * Q * A * Q).trace = (A * Q * Aᴴ * Q).trace := by
  calc (Aᴴ * Q * A * Q).trace
      = (Aᴴ * (Q * A * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * A * Q * Aᴴ).trace := Matrix.trace_mul_comm Aᴴ (Q * A * Q)
    _ = (Q * (A * Q * Aᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (A * Q * Aᴴ * Q).trace := Matrix.trace_mul_comm Q (A * Q * Aᴴ)

private lemma im_trace_mul_hermitian_mul_conjTranspose_mul_hermitian
    (A : Matrix ι ι ℂ) {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) :
    ((A * Q * Aᴴ * Q).trace).im = 0 := by
  have hconj : star (A * Q * Aᴴ * Q).trace = (A * Q * Aᴴ * Q).trace := by
    rw [← Matrix.trace_conjTranspose]
    have hct : (A * Q * Aᴴ * Q)ᴴ = Q * (A * Q * Aᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ.eq,
        Matrix.mul_assoc]
    rw [hct, Matrix.trace_mul_comm Q (A * Q * Aᴴ)]
  have hstar : (star (A * Q * Aᴴ * Q).trace).im = -((A * Q * Aᴴ * Q).trace).im := by simp
  rw [hconj] at hstar
  linarith

/-- Commutator trace identity for arbitrary complex square matrices `A, B`:
`Re(Tr(A B A† B†)) = (1/2) Re(Tr(A A† B† B + A† A B B†)) - (1/2) ‖[A, B]‖_F^2`. -/
theorem re_trace_mul_conjTranspose_mul (A B : Matrix ι ι ℂ) :
    ((A * B * Aᴴ * Bᴴ).trace).re =
      (1 / 2 : ℝ) * ((A * Aᴴ * Bᴴ * B + Aᴴ * A * B * Bᴴ).trace).re -
        (1 / 2 : ℝ) * ‖A * B - B * A‖ ^ 2 := by
  have hcomm_adj : (A * B - B * A)ᴴ = -(Aᴴ * Bᴴ - Bᴴ * Aᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, neg_sub]
  have hexpand : (A * B - B * A) * (Aᴴ * Bᴴ - Bᴴ * Aᴴ) =
      A * B * Aᴴ * Bᴴ - A * B * Bᴴ * Aᴴ - B * A * Aᴴ * Bᴴ + B * A * Bᴴ * Aᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hnorm_c : ((‖A * B - B * A‖ ^ 2 : ℝ) : ℂ) =
      -((A * B * Aᴴ * Bᴴ).trace + (B * A * Bᴴ * Aᴴ).trace -
        (A * Aᴴ * Bᴴ * B + Aᴴ * A * B * Bᴴ).trace) := by
    rw [frobenius_norm_sq_eq_trace_mul_conjTranspose, hcomm_adj, Matrix.mul_neg,
      Matrix.trace_neg, hexpand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add]
    have ht1 : (A * B * Bᴴ * Aᴴ).trace = (Aᴴ * A * B * Bᴴ).trace := by
      rw [Matrix.trace_mul_comm (A * B * Bᴴ) Aᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have ht2 : (B * A * Aᴴ * Bᴴ).trace = (A * Aᴴ * Bᴴ * B).trace := by
      rw [Matrix.mul_assoc B A Aᴴ, Matrix.mul_assoc B (A * Aᴴ) Bᴴ,
        Matrix.trace_mul_comm B (A * Aᴴ * Bᴴ)]
    rw [ht1, ht2]
    ring
  have hconj_tr : (B * A * Bᴴ * Aᴴ).trace = star (A * B * Aᴴ * Bᴴ).trace := by
    rw [← Matrix.trace_conjTranspose]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hre := congrArg Complex.re hnorm_c
  rw [Complex.ofReal_re, hconj_tr, Complex.neg_re, Complex.sub_re, Complex.add_re,
    Complex.star_def, Complex.conj_re] at hre
  linarith

/-- For a Hermitian matrix `Q` and any matrix `A`, `Tr(A Q) Tr(A† Q) = |Tr(A Q)|^2`. -/
theorem trace_mul_hermitian_mul_conjTranspose_eq_norm_sq
    (A : Matrix ι ι ℂ) {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) :
    (A * Q).trace * (Aᴴ * Q).trace = ((‖(A * Q).trace‖ ^ 2 : ℝ) : ℂ) := by
  have hadj : (Aᴴ * Q).trace = (starRingEnd ℂ) (A * Q).trace := by
    conv_lhs =>
      rw [Matrix.trace_mul_comm Aᴴ Q, ← hQ.eq, ← Matrix.conjTranspose_mul,
        Matrix.trace_conjTranspose, Complex.star_def]
  rw [hadj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section HermitianProjectionCorollaries

variable [DecidableEq ι]

/-- For a Hermitian idempotent `P` and any matrix `A`,
`Tr(A (I - P) A† P) = ‖P A (I - P)‖_F^2`. -/
theorem trace_mul_one_sub_proj_mul_conjTranspose_mul_proj
    (A : Matrix ι ι ℂ) {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hIdem : P * P = P) :
    (A * (1 - P) * Aᴴ * P).trace = ((‖P * A * (1 - P)‖ ^ 2 : ℝ) : ℂ) := by
  have h1mP_H : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]
  have h1mP_idem : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hIdem]
    abel
  rw [frobenius_norm_sq_eq_trace_conjTranspose_mul]
  have hprod : (P * A * (1 - P))ᴴ * (P * A * (1 - P)) =
      (1 - P) * Aᴴ * P * A * (1 - P) := by
    simp only [Matrix.conjTranspose_mul, h1mP_H, hH.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hIdem]
  rw [hprod, Matrix.mul_assoc ((1 - P) * Aᴴ * P) A (1 - P),
    Matrix.trace_mul_comm ((1 - P) * Aᴴ * P) (A * (1 - P)),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc A (1 - P) (1 - P), h1mP_idem]

/-- Expansion of `Tr(A (I - P) A† P)` in terms of `Q = P - (1/2) I`:
`Tr(A (I - P) A† P) = (1/4) Tr(A A†) - Tr(A Q A† Q) + (1/2) (Tr(A A† Q) - Tr(A† A Q))`. -/
theorem trace_mul_one_sub_proj_mul_conjTranspose_eq_shifted
    (A P : Matrix ι ι ℂ) :
    let Q := P - (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)
    (A * (1 - P) * Aᴴ * P).trace =
      (1 / 4 : ℂ) * (A * Aᴴ).trace - (A * Q * Aᴴ * Q).trace +
        (1 / 2 : ℂ) * ((A * Aᴴ * Q).trace - (Aᴴ * A * Q).trace) := by
  intro Q
  have hP : P = Q + (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ) := by simp [Q]
  have h1mP : (1 : Matrix ι ι ℂ) - P = (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ) - Q := by
    ext i j; simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1mP, hP]
  have hexp :
      A * ((1 / 2 : ℂ) • (1 : Matrix ι ι ℂ) - Q) * Aᴴ *
          (Q + (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
        (1 / 4 : ℂ) • (A * Aᴴ) - A * Q * Aᴴ * Q +
          (1 / 2 : ℂ) • (A * Aᴴ * Q - A * Q * Aᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcyc : (A * Q * Aᴴ).trace = (Aᴴ * A * Q).trace := by
    rw [Matrix.trace_mul_comm (A * Q) Aᴴ, Matrix.mul_assoc]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, hcyc, smul_eq_mul, smul_eq_mul]

/-- Shifted-projection trace identity for a Hermitian idempotent `P` and `Q = P - (1/2) I`:
`Tr(A Q A† Q) = (1/4) Tr(A A†) - (1/2) ‖P A - A P‖_F^2`. -/
theorem trace_mul_shifted_mul_conjTranspose_mul_shifted
    (A : Matrix ι ι ℂ) {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hIdem : P * P = P) :
    let Q := P - (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)
    (A * Q * Aᴴ * Q).trace =
      (1 / 4 : ℂ) * (A * Aᴴ).trace - (1 / 2 : ℂ) * ((‖P * A - A * P‖ ^ 2 : ℝ) : ℂ) := by
  intro Q
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    simp [Q]
  have hQsq : Q * Q = (1 / 4 : ℂ) • (1 : Matrix ι ι ℂ) := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, hIdem, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcomm : A * Q - Q * A = -(P * A - A * P) := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  have htr_re := re_trace_mul_conjTranspose_mul A Q
  rw [hQH.eq, hcomm, norm_neg] at htr_re
  have hsum_tr : (A * Aᴴ * Q * Q + Aᴴ * A * Q * Q).trace = (1 / 2 : ℂ) * (A * Aᴴ).trace := by
    rw [Matrix.mul_assoc (A * Aᴴ) Q Q, Matrix.mul_assoc (Aᴴ * A) Q Q, hQsq,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.trace_mul_comm Aᴴ A]
    ring
  rw [hsum_tr] at htr_re
  have hAA_im : ((A * Aᴴ).trace).im = 0 := by
    rw [← frobenius_norm_sq_eq_trace_mul_conjTranspose]; exact Complex.ofReal_im _
  have hAQ_im : ((A * Q * Aᴴ * Q).trace).im = 0 :=
    im_trace_mul_hermitian_mul_conjTranspose_mul_hermitian A hQH
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hAA_im, mul_zero, sub_zero] at htr_re ⊢
    norm_num at htr_re ⊢; linarith
  · simp only [hAQ_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hAA_im, mul_zero]
    norm_num

/-- Hermitian-idempotent symmetrized commutator identity: for any Hermitian idempotent `P` and
matrix `A`, `Tr(A (I - P) A† P) + Tr(A† (I - P) A P) = ‖P A - A P‖_F^2`. -/
theorem trace_mul_proj_mul_conjTranspose_sub_add_comm
    (A : Matrix ι ι ℂ) {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hIdem : P * P = P) :
    (A * (1 - P) * Aᴴ * P).trace + (Aᴴ * (1 - P) * A * P).trace =
      ((‖P * A - A * P‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := trace_mul_one_sub_proj_mul_conjTranspose_eq_shifted A P
  have h2 := trace_mul_one_sub_proj_mul_conjTranspose_eq_shifted Aᴴ P
  rw [Matrix.conjTranspose_conjTranspose] at h2
  have hlem := trace_mul_shifted_mul_conjTranspose_mul_shifted A hH hIdem
  rw [h1, h2, Matrix.trace_mul_comm Aᴴ A, trace_conjTranspose_mul_mul_mul A _, hlem]
  ring

end HermitianProjectionCorollaries

/-- Symmetrization of an absolutely convergent series on `ℤ × ℤ` weighted by an even function
`w(-q') = w(q')`. -/
theorem tsum_even_add_neg {w : (ℤ × ℤ) → ℝ} (hw : ∀ q' : ℤ × ℤ, w (-q') = w q')
    {f : (ℤ × ℤ) → ℂ} (hf : Summable fun q' : ℤ × ℤ ↦ (w q' : ℂ) * f q') :
    ∑' q' : ℤ × ℤ, (w q' : ℂ) * f q' =
      (1 / 2 : ℂ) * ∑' q' : ℤ × ℤ, (w q' : ℂ) * (f q' + f (-q')) := by
  let g : (ℤ × ℤ) → ℂ := fun q' ↦ (w q' : ℂ) * f q'
  have hg_neg : Summable fun q' : ℤ × ℤ ↦ g (-q') := (Equiv.neg (ℤ × ℤ)).summable_iff.mpr hf
  have htsum_neg : ∑' q' : ℤ × ℤ, g (-q') = ∑' q' : ℤ × ℤ, g q' := (Equiv.neg (ℤ × ℤ)).tsum_eq g
  have hcongr : (fun q' : ℤ × ℤ ↦ (w q' : ℂ) * (f q' + f (-q'))) =
      fun q' : ℤ × ℤ ↦ g q' + g (-q') := by
    ext q'; simp only [g, hw q', mul_add]
  rw [hcongr, hf.tsum_add hg_neg, htsum_neg]
  ring

private lemma tsum_real_eq_zero_iff {f : (ℤ × ℤ) → ℝ} (hf : Summable f)
    (h0 : ∀ q' : ℤ × ℤ, 0 ≤ f q') : (∑' q' : ℤ × ℤ, f q') = 0 ↔ ∀ q' : ℤ × ℤ, f q' = 0 :=
  ⟨fun h q' ↦ le_antisymm ((hf.le_tsum q' fun j _ ↦ h0 j).trans h.le) (h0 q'),
    fun h ↦ by simp [h]⟩

end MatrixTraceLemma

section FlatBandHartreeFock

universe u

variable {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma fbiPrefactor_ne_zero (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S) :
    (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  have hnkx : (0 : ℝ) < nkx := Nat.cast_pos.mpr (NeZero.pos nkx)
  have hnky : (0 : ℝ) < nky := Nat.cast_pos.mpr (NeZero.pos nky)
  have harea : 0 < V.omegaArea := V.omegaArea_pos
  have hprod : (0 : ℝ) < ((nkx * nky : ℕ) : ℝ) * V.omegaArea := by push_cast; positivity
  exact Complex.ofReal_ne_zero.mpr (inv_pos.mpr hprod).ne'

/-- Summability of the nonnegative real energy terms `V̂(q') ‖ρ̂(-q') Φ‖^2` for any Fock state
`Φ`. -/
theorem summable_fbiEnergyTerm (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    Summable fun q' : ℤ × ℤ ↦ V.hatV q' * ‖densityOp S (-q') Φ‖ ^ 2 := by
  have hinner := (summable_fbiTerm S V Φ).hasSum.map (innerSL ℂ Φ) (innerSL ℂ Φ).continuous
  have hre := hinner.map Complex.reCLM Complex.reCLM.continuous
  refine hre.summable.congr fun q' ↦ ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, innerSL_apply_apply,
    inner_smul_right, LinearMap.comp_apply]
  rw [← LinearMap.adjoint_inner_left, adjoint_densityOp, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]

/-- A Fock state `Φ` is a zero-energy many-body ground state of the frustration-free FBI
Hamiltonian if and only if `ρ̂(q') Φ = 0` for all `q' ∈ K + Γ*`. -/
theorem isManyBodyGroundState_iff_forall_densityOp_eq_zero
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    IsManyBodyGroundState S V Φ ↔ ∀ q' : ℤ × ℤ, densityOp S q' Φ = 0 := by
  rw [isManyBodyGroundState_iff, inner_fbiHamiltonian_eq_tsum, mul_eq_zero,
    or_iff_right (fbiPrefactor_ne_zero S V), ← Complex.ofReal_tsum, Complex.ofReal_eq_zero,
    tsum_real_eq_zero_iff (summable_fbiEnergyTerm S V Φ)
      (fun q' ↦ mul_nonneg (V.hatV_pos q').le (sq_nonneg _))]
  constructor
  · intro h q'
    have hneg := h (-q')
    rw [neg_neg, mul_eq_zero, or_iff_right (V.hatV_pos (-q')).ne', sq_eq_zero_iff,
      norm_eq_zero] at hneg
    exact hneg
  · intro h q'
    rw [h (-q'), norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Every zero-energy many-body ground state of `Ĥ_FBI` is annihilated by every density operator
`ρ̂(q')`. -/
theorem densityOp_eq_zero_of_isManyBodyGroundState
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {Φ : FermionicFock (ModeIndex M nkx nky)} (hΦ : IsManyBodyGroundState S V Φ)
    (q' : ℤ × ℤ) :
    densityOp S q' Φ = 0 :=
  (isManyBodyGroundState_iff_forall_densityOp_eq_zero S V Φ).mp hΦ q'

/-- Every zero-energy many-body ground state `Φ` of a frustration-free flat-band interacting
Hamiltonian is half-filled, satisfying `N̂ Φ = (M N_k) Φ`. -/
theorem manyBodyGroundState_half_filling
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {Φ : FermionicFock (ModeIndex M nkx nky)} (hΦ : IsManyBodyGroundState S V Φ) :
    fermionNumber Φ = ((M * nkx * nky : ℕ) : ℂ) • Φ := by
  have h0 : densityOp S 0 Φ = 0 := densityOp_eq_zero_of_isManyBodyGroundState S V hΦ 0
  rw [densityOp_zero, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h0
  exact h0

private lemma sum_modeIndex {α : Type*} [AddCommMonoid α] (f : ModeIndex M nkx nky → α) :
    ∑ x : ModeIndex M nkx nky, f x =
      ∑ k : KGrid nkx nky, ∑ m : Fin (2 * M), f ⟨m, k⟩ := by
  let e : ModeIndex M nkx nky ≃ Fin (2 * M) × KGrid nkx nky :=
    ⟨fun x ↦ (x.band, x.mom), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e f (fun p ↦ f ⟨p.1, p.2⟩) (fun _ ↦ rfl), Fintype.sum_prod_type_right]

/-- Multiplication by the unitary momentum shift matrix `π_{q'}` preserves the squared Frobenius
norm: `‖Λ(q') π_{q'}‖_F^2 = ‖Λ(q')‖_F^2`. -/
theorem frobenius_norm_sq_shiftedFormFactor (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    ‖shiftedFormFactor S q'‖ ^ 2 = ‖blockFormFactor S q'‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_eq_trace_mul_conjTranspose, frobenius_norm_sq_eq_trace_mul_conjTranspose,
    shiftedFormFactor_def, Matrix.conjTranspose_mul,
    Matrix.mul_assoc (blockFormFactor S q') (momentumShift q'),
    ← Matrix.mul_assoc (momentumShift q') (momentumShift q')ᴴ,
    momentumShift_mul_conjTranspose, Matrix.one_mul]

/-- The squared Frobenius norm of the block-diagonal form factor `Λ(q') = ⨁_k Λ_k(q')` equals
`∑_{k ∈ K} ‖Λ_k(q')‖_F^2`. -/
theorem frobenius_norm_sq_blockFormFactor (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    ‖blockFormFactor S q'‖ ^ 2 = ∑ k : KGrid nkx nky, ‖S.formFactorGrid k q'‖ ^ 2 := by
  simp_rw [Matrix.frobenius_norm_sq_eq_sum_normSq, blockFormFactor_apply S q']
  rw [sum_modeIndex]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_modeIndex, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [Ne.symm hk']
  · simp

/-- Momentum block of `Λ(q') π_{q'} X`: `[Λ(q') π_{q'} X](k, k') = Λ_k(q') X(k + q', k')`. -/
lemma block_shiftedFormFactor_mul (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ)
    (X : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) (k k' : KGrid nkx nky) :
    block (shiftedFormFactor S q' * X) k k' =
      S.formFactorGrid k q' * block X (k + toKGrid nkx nky q') k' := by
  ext m n
  simp only [block_apply, Matrix.mul_apply]
  rw [sum_modeIndex, Finset.sum_eq_single (k + toKGrid nkx nky q')]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [shiftedFormFactor_apply]
  · intro k₁ _ hk₁
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [shiftedFormFactor_apply, hk₁]
  · simp

/-- Momentum block of `X Λ(q') π_{q'}`:
`[X Λ(q') π_{q'}](k, k') = X(k, k' - q') Λ_{k' - q'}(q')`. -/
lemma block_mul_shiftedFormFactor (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ)
    (X : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) (k k' : KGrid nkx nky) :
    block (X * shiftedFormFactor S q') k k' =
      block X k (k' - toKGrid nkx nky q') * S.formFactorGrid (k' - toKGrid nkx nky q') q' := by
  ext m n
  simp only [block_apply, Matrix.mul_apply]
  rw [sum_modeIndex, Finset.sum_eq_single (k' - toKGrid nkx nky q')]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [shiftedFormFactor_apply]
  · intro k₁ _ hk₁
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : k' ≠ k₁ + toKGrid nkx nky q' := fun h ↦ hk₁ (eq_sub_of_add_eq h.symm)
    simp [shiftedFormFactor_apply, hne]
  · simp

private lemma trace_eq_sum_block_trace
    (U : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    U.trace = ∑ k : KGrid nkx nky, (block U k k).trace := by
  simp only [Matrix.trace, Matrix.diag, block_apply]
  exact sum_modeIndex (fun x ↦ U x x)

private lemma trace_mul_eq_sum_block_trace
    (U V : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    (U * V).trace = ∑ k : KGrid nkx nky, ∑ k' : KGrid nkx nky,
      (block U k k' * block V k' k).trace := by
  rw [trace_eq_sum_block_trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag, block_apply, Matrix.mul_apply]
  trans ∑ m : Fin (2 * M), ∑ k' : KGrid nkx nky, ∑ n : Fin (2 * M),
      U ⟨m, k⟩ ⟨n, k'⟩ * V ⟨n, k'⟩ ⟨m, k⟩
  · refine Finset.sum_congr rfl fun m _ ↦ sum_modeIndex (fun x ↦ U ⟨m, k⟩ x * V x ⟨m, k⟩)
  · rw [Finset.sum_comm]

/-- Trace of `Λ(q') π_{q'} X` expanded over momentum blocks `k ∈ K`. -/
lemma trace_shiftedFormFactor_mul (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ)
    (X : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    (shiftedFormFactor S q' * X).trace =
      ∑ k : KGrid nkx nky,
        (S.formFactorGrid k q' * block X (k + toKGrid nkx nky q') k).trace := by
  rw [trace_eq_sum_block_trace]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [block_shiftedFormFactor_mul]

/-- Momentum-block expansion of the Hartree trace `Tr(Λ(q') π_{q'} Q)`. -/
theorem trace_shiftedFormFactor_shiftedOneRDM_eq (S : FlatBandSystem M nkx nky ℋ)
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) (q' : ℤ × ℤ) :
    (shiftedFormFactor S q' * shiftedOneRDM P).trace =
      ∑ k : KGrid nkx nky,
        (S.formFactorGrid k q' * block (shiftedOneRDM P) (k + toKGrid nkx nky q') k).trace :=
  trace_shiftedFormFactor_mul S q' (shiftedOneRDM P)

/-- Momentum-block expansion of the Fock exchange trace `Tr(Λ(q') π_{q'} X (Λ(q') π_{q'})† Y)`. -/
lemma trace_shiftedFormFactor_mul_conjTranspose_mul_block
    (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ)
    (X Y : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    (shiftedFormFactor S q' * X * (shiftedFormFactor S q')ᴴ * Y).trace =
      ∑ k : KGrid nkx nky, ∑ k' : KGrid nkx nky,
        (S.formFactorGrid k q' * block X (k + toKGrid nkx nky q') k' *
          (S.formFactorGrid (k' - toKGrid nkx nky q') q')ᴴ *
            block Y (k' - toKGrid nkx nky q') k).trace := by
  rw [Matrix.mul_assoc (shiftedFormFactor S q' * X) (shiftedFormFactor S q')ᴴ Y,
    trace_mul_eq_sum_block_trace]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [block_shiftedFormFactor_mul, shiftedFormFactor_conjTranspose,
    block_shiftedFormFactor_mul, map_neg, ← sub_eq_add_neg]
  have hct : S.formFactorGrid k' (-q') = (S.formFactorGrid (k' - toKGrid nkx nky q') q')ᴴ := by
    rw [S.formFactorGrid_conjTranspose, sub_add_cancel]
  rw [hct]
  simp only [Matrix.mul_assoc]

private lemma summable_weighted_shiftedFormFactor_norm_sq
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S) :
    Summable fun q' : ℤ × ℤ ↦ V.hatV q' * ‖shiftedFormFactor S q'‖ ^ 2 :=
  V.summable_weighted_normSq.congr fun q' ↦ by rw [Matrix.frobenius_norm_sq_eq_sum_normSq]

private lemma norm_trace_mul_le (X Y : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    ‖(X * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  have htr : (X * Y).trace = ⟪Xᴴ, Y⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [htr, ← frobenius_norm_conjTranspose X]
  exact norm_inner_le_norm Xᴴ Y

private lemma norm_mul_shiftedOneRDM
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hH : P.IsHermitian) (hIdem : P * P = P)
    (A : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    ‖A * shiftedOneRDM P‖ = (1 / 2 : ℝ) * ‖A‖ := by
  have hsq : ‖A * shiftedOneRDM P‖ ^ 2 = ((1 / 2 : ℝ) * ‖A‖) ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobenius_norm_sq_eq_trace_conjTranspose_mul, mul_pow, Complex.ofReal_mul,
      frobenius_norm_sq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      (shiftedOneRDM_isHermitian hH).eq, Matrix.mul_assoc (shiftedOneRDM P),
      Matrix.trace_mul_comm (shiftedOneRDM P), ← Matrix.mul_assoc, Matrix.mul_assoc (Aᴴ * A),
      shiftedOneRDM_mul_self hIdem, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
    push_cast
    ring
  nlinarith [norm_nonneg (A * shiftedOneRDM P), norm_nonneg A]

private lemma summable_hfHartreeTerm (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Q : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    Summable fun q' : ℤ × ℤ ↦
      (V.hatV q' : ℂ) * ((‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 : ℝ) : ℂ) := by
  refine Summable.of_norm_bounded (g := fun q' ↦ ‖Q‖ ^ 2 *
    (V.hatV q' * ‖shiftedFormFactor S q'‖ ^ 2))
    ((summable_weighted_shiftedFormFactor_norm_sq S V).mul_left _) fun q' ↦ ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (V.hatV_pos q').le, Real.norm_of_nonneg (sq_nonneg _)]
  have hle := norm_trace_mul_le (shiftedFormFactor S q') Q
  have hsq : ‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 ≤
      ‖Q‖ ^ 2 * ‖shiftedFormFactor S q'‖ ^ 2 := by
    nlinarith [norm_nonneg (shiftedFormFactor S q' * Q).trace,
      norm_nonneg (shiftedFormFactor S q'), norm_nonneg Q]
  calc V.hatV q' * ‖(shiftedFormFactor S q' * Q).trace‖ ^ 2
      ≤ V.hatV q' * (‖Q‖ ^ 2 * ‖shiftedFormFactor S q'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (V.hatV_pos q').le
    _ = ‖Q‖ ^ 2 * (V.hatV q' * ‖shiftedFormFactor S q'‖ ^ 2) := by ring

private lemma summable_hfNormTerm (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S) :
    Summable fun q' : ℤ × ℤ ↦
      (V.hatV q' : ℂ) * ((‖blockFormFactor S q'‖ ^ 2 : ℝ) : ℂ) := by
  have hreal : Summable fun q' : ℤ × ℤ ↦ V.hatV q' * ‖blockFormFactor S q'‖ ^ 2 :=
    (summable_weighted_shiftedFormFactor_norm_sq S V).congr fun q' ↦ by
      rw [frobenius_norm_sq_shiftedFormFactor]
  exact (Complex.ofRealCLM.summable hreal).congr fun q' ↦ by simp [Complex.ofReal_mul]

private lemma summable_hfExchangeTerm (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hH : P.IsHermitian) (hIdem : P * P = P) :
    let Q := shiftedOneRDM P
    Summable fun q' : ℤ × ℤ ↦
      (V.hatV q' : ℂ) * (shiftedFormFactor S q' * Qᴴ * (shiftedFormFactor S q')ᴴ * Q).trace := by
  intro Q
  refine Summable.of_norm_bounded (g := fun q' ↦ (1 / 4 : ℝ) *
    (V.hatV q' * ‖shiftedFormFactor S q'‖ ^ 2))
    ((summable_weighted_shiftedFormFactor_norm_sq S V).mul_left _) fun q' ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (V.hatV_pos q').le,
    (shiftedOneRDM_isHermitian hH).eq, Matrix.mul_assoc (shiftedFormFactor S q' * Q)]
  have hle : ‖(shiftedFormFactor S q' * Q * ((shiftedFormFactor S q')ᴴ * Q)).trace‖ ≤
      (1 / 4 : ℝ) * ‖shiftedFormFactor S q'‖ ^ 2 := by
    calc ‖(shiftedFormFactor S q' * Q * ((shiftedFormFactor S q')ᴴ * Q)).trace‖
        ≤ ‖shiftedFormFactor S q' * Q‖ * ‖(shiftedFormFactor S q')ᴴ * Q‖ :=
          norm_trace_mul_le _ _
      _ = (1 / 4 : ℝ) * ‖shiftedFormFactor S q'‖ ^ 2 := by
          rw [norm_mul_shiftedOneRDM hH hIdem, norm_mul_shiftedOneRDM hH hIdem,
            frobenius_norm_conjTranspose]
          ring
  calc V.hatV q' * ‖(shiftedFormFactor S q' * Q * ((shiftedFormFactor S q')ᴴ * Q)).trace‖
      ≤ V.hatV q' * ((1 / 4 : ℝ) * ‖shiftedFormFactor S q'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (V.hatV_pos q').le
    _ = (1 / 4 : ℝ) * (V.hatV q' * ‖shiftedFormFactor S q'‖ ^ 2) := by ring

private lemma summable_hfCommutatorTerm (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hH : P.IsHermitian) (hIdem : P * P = P) :
    Summable fun q' : ℤ × ℤ ↦
      V.hatV q' * (‖(shiftedFormFactor S q' * shiftedOneRDM P).trace‖ ^ 2 +
        (1 / 2 : ℝ) * ‖P * shiftedFormFactor S q' - shiftedFormFactor S q' * P‖ ^ 2) := by
  have h1 := (summable_hfHartreeTerm S V (shiftedOneRDM P)).map
    Complex.reCLM Complex.reCLM.continuous
  have h2 := (summable_hfNormTerm S V).map Complex.reCLM Complex.reCLM.continuous
  have h3 := (summable_hfExchangeTerm S V hH hIdem).map Complex.reCLM Complex.reCLM.continuous
  refine (h1.add ((h2.mul_left (1 / 4 : ℝ)).sub h3)).congr fun q' ↦ ?_
  have hlem := trace_mul_shifted_mul_conjTranspose_mul_shifted (shiftedFormFactor S q') hH hIdem
  have hre := congrArg Complex.re hlem
  rw [← frobenius_norm_sq_eq_trace_mul_conjTranspose, frobenius_norm_sq_shiftedFormFactor,
    ← shiftedOneRDM_def] at hre
  simp only [Function.comp_apply, Complex.reCLM_apply, (shiftedOneRDM_isHermitian hH).eq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, mul_zero,
    sub_zero] at hre ⊢
  norm_num at hre ⊢
  rw [hre]
  ring

private lemma inner_fbiHamiltonian_slaterDet_symm
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {r : ℕ} {v : Fin r → EuclideanSpace ℂ (ModeIndex M nkx nky)} (hv : Orthonormal ℂ v) :
    let P := oneRDM (slaterDet v)
    let Q := shiftedOneRDM P
    ⟪slaterDet v, fbiHamiltonian S V (slaterDet v)⟫_ℂ =
      (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) *
          (2 * ((‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 : ℝ) : ℂ) +
            ((shiftedFormFactor S q' * (1 - P) * (shiftedFormFactor S q')ᴴ * P).trace +
              ((shiftedFormFactor S q')ᴴ * (1 - P) * shiftedFormFactor S q' * P).trace))) := by
  intro P Q
  have hQH : Q.IsHermitian := shiftedOneRDM_isHermitian (oneRDM_isHermitian (slaterDet v))
  have hterm : ∀ q' : ℤ × ℤ,
      ((V.hatV q' * ‖densityOp S (-q') (slaterDet v)‖ ^ 2 : ℝ) : ℂ) =
        (V.hatV q' : ℂ) *
          (((‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 : ℝ) : ℂ) +
            (shiftedFormFactor S q' * (1 - P) * (shiftedFormFactor S q')ᴴ * P).trace) := by
    intro q'
    have hinner :
        ⟪slaterDet v,
          (shiftedOneBodyOp (shiftedFormFactor S q') ∘ₗ
            shiftedOneBodyOp (shiftedFormFactor S q')ᴴ) (slaterDet v)⟫_ℂ =
        ((‖densityOp S (-q') (slaterDet v)‖ ^ 2 : ℝ) : ℂ) := by
      rw [shiftedFormFactor_conjTranspose, ← densityOp_def, ← densityOp_def, LinearMap.comp_apply,
        ← LinearMap.adjoint_inner_left, adjoint_densityOp, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    have hquad :
        ((‖densityOp S (-q') (slaterDet v)‖ ^ 2 : ℝ) : ℂ) =
          (shiftedFormFactor S q' * Q).trace * ((shiftedFormFactor S q')ᴴ * Q).trace +
            (shiftedFormFactor S q' * (1 - P) * (shiftedFormFactor S q')ᴴ * P).trace := by
      have hq := quadratic_expectation_slaterDet hv
        (shiftedFormFactor S q') (shiftedFormFactor S q')ᴴ
      rw [hinner] at hq
      dsimp only [Q, P]
      rw [shiftedOneRDM_def]
      convert hq
    rw [Complex.ofReal_mul, hquad, trace_mul_hermitian_mul_conjTranspose_eq_norm_sq _ hQH]
  have hsumm : Summable fun q' : ℤ × ℤ ↦
      (V.hatV q' : ℂ) *
        (((‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 : ℝ) : ℂ) +
          (shiftedFormFactor S q' * (1 - P) * (shiftedFormFactor S q')ᴴ * P).trace) :=
    (Complex.ofRealCLM.summable (summable_fbiEnergyTerm S V (slaterDet v))).congr fun q' ↦ by
      simpa only [Complex.ofRealCLM_apply] using hterm q'
  rw [inner_fbiHamiltonian_eq_tsum]
  congr 1
  rw [tsum_congr hterm, tsum_even_add_neg V.hatV_even hsumm]
  congr 1
  refine tsum_congr fun q' ↦ ?_
  have hneg_norm : ‖(shiftedFormFactor S (-q') * Q).trace‖ =
      ‖(shiftedFormFactor S q' * Q).trace‖ := by
    conv_lhs =>
      rw [← shiftedFormFactor_conjTranspose, Matrix.trace_mul_comm _ Q, ← hQH.eq,
        ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Complex.star_def,
        Complex.norm_conj]
  rw [hneg_norm, ← shiftedFormFactor_conjTranspose, Matrix.conjTranspose_conjTranspose]
  ring

/-- Hartree-Fock energy in expanded matrix form:
`⟪Ψ, Ĥ_FBI Ψ⟫ = (N_k |Ω|)⁻¹ ∑'_{q'} V̂(q') (|Tr(A(q') Q)|^2 + (1/4) ‖Λ(q')‖_F^2 -`
`Tr(A(q') Q† A(q')† Q))`, where `A(q') = Λ(q') π_{q'}` and `Q = P - (1/2) I`. -/
theorem hfEnergy_eq_matrix_form (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {r : ℕ} {v : Fin r → EuclideanSpace ℂ (ModeIndex M nkx nky)} (hv : Orthonormal ℂ v) :
    let P := oneRDM (slaterDet v)
    let Q := shiftedOneRDM P
    ⟪slaterDet v, fbiHamiltonian S V (slaterDet v)⟫_ℂ =
      (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) *
        ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) *
          (((‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 : ℝ) : ℂ) +
            (1 / 4 : ℂ) * ((‖blockFormFactor S q'‖ ^ 2 : ℝ) : ℂ) -
            (shiftedFormFactor S q' * Qᴴ * (shiftedFormFactor S q')ᴴ * Q).trace) := by
  intro P Q
  have hQH : Q.IsHermitian := shiftedOneRDM_isHermitian (oneRDM_isHermitian (slaterDet v))
  rw [inner_fbiHamiltonian_slaterDet_symm S V hv, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun q' ↦ ?_
  set A := shiftedFormFactor S q'
  have h1 := trace_mul_one_sub_proj_mul_conjTranspose_eq_shifted A P
  have h2 := trace_mul_one_sub_proj_mul_conjTranspose_eq_shifted Aᴴ P
  rw [Matrix.conjTranspose_conjTranspose] at h2
  rw [← shiftedOneRDM_def] at h1 h2
  have hnorm : (A * Aᴴ).trace = ((‖blockFormFactor S q'‖ ^ 2 : ℝ) : ℂ) := by
    rw [← frobenius_norm_sq_eq_trace_mul_conjTranspose, frobenius_norm_sq_shiftedFormFactor]
  rw [h1, h2, Matrix.trace_mul_comm Aᴴ A, trace_conjTranspose_mul_mul_mul A Q, hnorm, hQH.eq]
  ring

/-- Hartree-Fock energy in momentum-block form, expressing the Hartree, constant form-factor norm,
and Fock exchange series explicitly in terms of `Λ_k(q')` and `Q(k, k')`. -/
theorem hfEnergy_eq_block_form (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {r : ℕ} {v : Fin r → EuclideanSpace ℂ (ModeIndex M nkx nky)} (hv : Orthonormal ℂ v) :
    let P := oneRDM (slaterDet v)
    let Q := shiftedOneRDM P
    ⟪slaterDet v, fbiHamiltonian S V (slaterDet v)⟫_ℂ =
      (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) *
        ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) *
          ((‖∑ k : KGrid nkx nky,
              (S.formFactorGrid k q' *
                block Q (k + toKGrid nkx nky q') k).trace‖ ^ 2 : ℝ) : ℂ) +
      (((4 * ((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) *
        ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) *
          ((∑ k : KGrid nkx nky, ‖S.formFactorGrid k q'‖ ^ 2 : ℝ) : ℂ) -
      (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) *
        ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) *
          ∑ k : KGrid nkx nky, ∑ k' : KGrid nkx nky,
            (S.formFactorGrid k q' * block Q (k + toKGrid nkx nky q') k' *
              (S.formFactorGrid (k' - toKGrid nkx nky q') q')ᴴ *
                block Q (k' - toKGrid nkx nky q') k).trace := by
  intro P Q
  have hPH : P.IsHermitian := oneRDM_isHermitian (slaterDet v)
  have hPidem : P * P = P := oneRDM_slaterDet_mul_self hv
  have hs1 := summable_hfHartreeTerm S V Q
  have hs2 := (summable_hfNormTerm S V).mul_left (1 / 4 : ℂ)
  have hs3 := summable_hfExchangeTerm S V hPH hPidem
  rw [hfEnergy_eq_matrix_form S V hv]
  have hfun :
      (fun q' : ℤ × ℤ ↦ (V.hatV q' : ℂ) *
        (((‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 : ℝ) : ℂ) +
          (1 / 4 : ℂ) * ((‖blockFormFactor S q'‖ ^ 2 : ℝ) : ℂ) -
          (shiftedFormFactor S q' * Qᴴ * (shiftedFormFactor S q')ᴴ * Q).trace)) =
      fun q' : ℤ × ℤ ↦
        ((V.hatV q' : ℂ) * ((‖(shiftedFormFactor S q' * Q).trace‖ ^ 2 : ℝ) : ℂ) +
          (1 / 4 : ℂ) * ((V.hatV q' : ℂ) * ((‖blockFormFactor S q'‖ ^ 2 : ℝ) : ℂ))) -
        (V.hatV q' : ℂ) *
          (shiftedFormFactor S q' * Qᴴ * (shiftedFormFactor S q')ᴴ * Q).trace := by
    ext q'; ring
  have hQH : (shiftedOneRDM P).IsHermitian := shiftedOneRDM_isHermitian hPH
  rw [hfun, (hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2, tsum_mul_left]
  dsimp only [Q]
  simp_rw [hQH.eq, trace_shiftedFormFactor_mul, frobenius_norm_sq_blockFormFactor,
    trace_shiftedFormFactor_mul_conjTranspose_mul_block]
  have hpref4 :
      (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) * (1 / 4 : ℂ) =
        (((4 * ((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) := by
    have h4 : (1 / 4 : ℂ) = (((4 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h4, ← Complex.ofReal_mul, ← mul_inv]
    congr 2
    ring
  rw [mul_sub, mul_add, ← mul_assoc, hpref4]

/-- Hartree-Fock energy in nonnegative commutator form:
`⟪Ψ, Ĥ_FBI Ψ⟫ = (N_k |Ω|)⁻¹ ∑'_{q'} V̂(q') (|Tr(A(q') Q)|^2 + (1/2) ‖[P, A(q')]‖_F^2)`. -/
theorem hfEnergy_eq_commutator_form (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {r : ℕ} {v : Fin r → EuclideanSpace ℂ (ModeIndex M nkx nky)} (hv : Orthonormal ℂ v) :
    let P := oneRDM (slaterDet v)
    ⟪slaterDet v, fbiHamiltonian S V (slaterDet v)⟫_ℂ =
      (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) *
        ∑' q' : ℤ × ℤ,
          ((V.hatV q' *
            (‖(shiftedFormFactor S q' * shiftedOneRDM P).trace‖ ^ 2 +
              (1 / 2 : ℝ) *
                ‖P * shiftedFormFactor S q' - shiftedFormFactor S q' * P‖ ^ 2) : ℝ) : ℂ) := by
  intro P
  rw [inner_fbiHamiltonian_slaterDet_symm S V hv, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun q' ↦ ?_
  rw [trace_mul_proj_mul_conjTranspose_sub_add_comm (shiftedFormFactor S q')
    (oneRDM_isHermitian (slaterDet v)) (oneRDM_slaterDet_mul_self hv)]
  push_cast
  ring

/-- Necessary and sufficient trace and commutator characterization of half-filled Hartree-Fock
ground states of the frustration-free FBI Hamiltonian. -/
theorem isHFGroundState_iff_trace_and_comm
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    IsHFGroundState S V P ↔
      P.IsHermitian ∧ P * P = P ∧ P.trace = ((M * nkx * nky : ℕ) : ℂ) ∧
        (∀ q' : ℤ × ℤ, (shiftedFormFactor S q' * shiftedOneRDM P).trace = 0) ∧
        (∀ q' : ℤ × ℤ, P * shiftedFormFactor S q' - shiftedFormFactor S q' * P = 0) := by
  rw [isHFGroundState_iff]
  constructor
  · rintro ⟨v, hv, hP, hgs⟩
    have hPH : P.IsHermitian := hP ▸ oneRDM_isHermitian (slaterDet v)
    have hPidem : P * P = P := hP ▸ oneRDM_slaterDet_mul_self hv
    have hPtr : P.trace = ((M * nkx * nky : ℕ) : ℂ) := hP ▸ trace_oneRDM_slaterDet hv
    rw [isManyBodyGroundState_iff, hfEnergy_eq_commutator_form S V hv, hP, mul_eq_zero,
      or_iff_right (fbiPrefactor_ne_zero S V), ← Complex.ofReal_tsum, Complex.ofReal_eq_zero,
      tsum_real_eq_zero_iff (summable_hfCommutatorTerm S V hPH hPidem)
        (fun q' ↦ mul_nonneg (V.hatV_pos q').le (by positivity))] at hgs
    have hboth : ∀ q' : ℤ × ℤ,
        (shiftedFormFactor S q' * shiftedOneRDM P).trace = 0 ∧
        P * shiftedFormFactor S q' - shiftedFormFactor S q' * P = 0 := by
      intro q'
      have hq := hgs q'
      rw [mul_eq_zero, or_iff_right (V.hatV_pos q').ne'] at hq
      have h1 : ‖(shiftedFormFactor S q' * shiftedOneRDM P).trace‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(shiftedFormFactor S q' * shiftedOneRDM P).trace‖,
          sq_nonneg ‖P * shiftedFormFactor S q' - shiftedFormFactor S q' * P‖]
      have h2 : ‖P * shiftedFormFactor S q' - shiftedFormFactor S q' * P‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(shiftedFormFactor S q' * shiftedOneRDM P).trace‖,
          sq_nonneg ‖P * shiftedFormFactor S q' - shiftedFormFactor S q' * P‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
    exact ⟨hPH, hPidem, hPtr, fun q' ↦ (hboth q').1, fun q' ↦ (hboth q').2⟩
  · rintro ⟨hPH, hPidem, hPtr, htr, hcomm⟩
    rcases exists_slaterDet_oneRDM_eq hPH hPidem hPtr with ⟨v, hv, hP⟩
    refine ⟨v, hv, hP, ?_⟩
    rw [isManyBodyGroundState_iff, hfEnergy_eq_commutator_form S V hv, hP]
    simp_rw [htr, hcomm]
    simp

omit [NeZero nkx] [NeZero nky] in
private lemma block_sub (X Y : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ)
    (k k' : KGrid nkx nky) :
    block (X - Y) k k' = block X k k' - block Y k k' := by
  ext m n; simp only [block_apply, Matrix.sub_apply]

omit [NeZero nkx] [NeZero nky] in
private lemma block_zero (k k' : KGrid nkx nky) :
    block (0 : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) k k' = 0 := by
  ext m n; simp only [block_apply, Matrix.zero_apply]

/-- Momentum-block equivalence of the commutator condition `[P, Λ(q') π_{q'}] = 0`:
`P(k, k') Λ_{k'}(q') - Λ_k(q') P(k + q', k' + q') = 0` for all `k, k' ∈ K`. -/
theorem comm_shiftedFormFactor_iff_block (S : FlatBandSystem M nkx nky ℋ)
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) (q' : ℤ × ℤ) :
    P * shiftedFormFactor S q' - shiftedFormFactor S q' * P = 0 ↔
      ∀ k k' : KGrid nkx nky,
        block P k k' * S.formFactorGrid k' q' -
          S.formFactorGrid k q' *
            block P (k + toKGrid nkx nky q') (k' + toKGrid nkx nky q') = 0 := by
  constructor
  · intro h k k'
    have hb : block (P * shiftedFormFactor S q' - shiftedFormFactor S q' * P)
        k (k' + toKGrid nkx nky q') = 0 := by rw [h, block_zero]
    rw [block_sub, block_mul_shiftedFormFactor, block_shiftedFormFactor_mul,
      add_sub_cancel_right] at hb
    exact hb
  · intro h
    apply block_ext
    intro k k''
    have hb := h k (k'' - toKGrid nkx nky q')
    rw [block_sub, block_mul_shiftedFormFactor, block_shiftedFormFactor_mul, block_zero]
    rwa [sub_add_cancel] at hb

/-- Specialization of the commutator ground-state condition to reciprocal lattice shifts
`q' = G ∈ Γ*`: `P(k, k') Λ_{k'}(G) - Λ_k(G) P(k, k') = 0` for all `k, k' ∈ K` and `G ∈ Γ*`. -/
theorem comm_formFactor_recip_of_isHFGroundState
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (k k' : KGrid nkx nky) (G : ℤ × ℤ) :
    block P k k' * S.formFactorGrid k' (recipLift nkx nky G) -
      S.formFactorGrid k (recipLift nkx nky G) * block P k k' = 0 := by
  have hcomm := ((isHFGroundState_iff_trace_and_comm S V P).mp hP).2.2.2.2 (recipLift nkx nky G)
  have hblock := (comm_shiftedFormFactor_iff_block S P (recipLift nkx nky G)).mp hcomm k k'
  simpa only [toKGrid_recipLift, add_zero] using hblock

end FlatBandHartreeFock

end Papers.arxiv_2403_19890
