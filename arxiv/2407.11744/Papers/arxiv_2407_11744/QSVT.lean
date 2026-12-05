module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_11744.BlockEncoding
public import Papers.arxiv_2407_11744.QSP

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Quantum Singular Value Transformation (QSVT) — Core Lifting

This module proves, completely unconditionally under standard Lean axioms, the core alternating
phase modulation and exact singular-value polynomial transformation theorems (Gilyén, Su, Low,
Wiebe 2019, Theorem 17):
`qsvtSeq`, `qsvtSeq_mulVec_triplet`, `qsvt_exact_even`, and `qsvt_exact_odd`.
Perturbation robustness, `lemma_qsvt` (Theorem 56), and `lemma_amp_amp` (Theorem 30) live in
`QSVTTransform`.
-/

public section

namespace Papers.arxiv_2407_11744

open Polynomial Matrix Finset
open scoped ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ### Orthogonal Projectors and Alternating Phase Modulation Sequences -/

/-- A complex square matrix `Π` is an orthogonal projector if it is Hermitian and idempotent. -/
def IsOrthogonalProjector {ι : Type*} [Fintype ι] (Pr : Matrix ι ι ℂ) : Prop :=
  Pr.IsHermitian ∧ Pr * Pr = Pr

/-- Projector-controlled phase operator `e^{i φ (2 Π - I)} = e^{i φ} Π + e^{-i φ} (I - Π)`. -/
noncomputable def projPhase {ι : Type*} [DecidableEq ι]
    (Pr : Matrix ι ι ℂ) (φ : ℝ) : Matrix ι ι ℂ :=
  Complex.exp (φ * Complex.I) • Pr + Complex.exp (-(φ * Complex.I)) • (1 - Pr)

theorem projPhase_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Pr : Matrix ι ι ℂ} (hPr : IsOrthogonalProjector Pr) (φ : ℝ) :
    projPhase Pr φ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h1 : (projPhase Pr φ)ᴴ = projPhase Pr (-φ) := by
    simp only [projPhase, conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_one, hPr.1.eq]
    have hs1 : star (Complex.exp (φ * Complex.I)) = Complex.exp (-(φ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
    have hs2 : star (Complex.exp (-(φ * Complex.I))) = Complex.exp (φ * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
    simp [hs1, hs2]
  rw [h1]
  have hPr2 : Pr * Pr = Pr := hPr.2
  have hPrc : Pr * (1 - Pr) = 0 := by rw [mul_sub, mul_one, hPr2, sub_self]
  have hcPr : (1 - Pr) * Pr = 0 := by rw [sub_mul, one_mul, hPr2, sub_self]
  have hcc : (1 - Pr) * (1 - Pr) = 1 - Pr := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hPr2]; abel
  have he1 : Complex.exp (φ * Complex.I) * Complex.exp (-(φ * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he2 : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [projPhase, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hPr2, hPrc, hcPr, hcc, smul_zero, add_zero, zero_add, Complex.ofReal_neg, neg_mul,
    neg_neg, he1, he2, one_smul]
  abel

theorem projPhase_mulVec_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Pr : Matrix ι ι ℂ} (φ : ℝ) {v : ι → ℂ} (hv : Pr *ᵥ v = v) :
    projPhase Pr φ *ᵥ v = Complex.exp (φ * Complex.I) • v := by
  simp [projPhase, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hv]

theorem projPhase_mulVec_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Pr : Matrix ι ι ℂ} (φ : ℝ) {v : ι → ℂ} (hv : Pr *ᵥ v = 0) :
    projPhase Pr φ *ᵥ v = Complex.exp (-(φ * Complex.I)) • v := by
  simp [projPhase, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hv]

/-- Alternating phase modulation sequence `U_Ψ` of degree `d` for unitary `U` and orthogonal
projectors `Pr, Prt`. -/
noncomputable def qsvtSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Pr Prt : Matrix ι ι ℂ) : ∀ (d : ℕ), (Fin (d + 1) → ℝ) → Matrix ι ι ℂ
  | 0, Ψ => projPhase Pr (Ψ 0)
  | d + 1, Ψ =>
    if Even (d + 1) then
      projPhase Pr (Ψ 0) * Uᴴ * qsvtSeq U Pr Prt d (fun i ↦ Ψ i.succ)
    else
      projPhase Prt (Ψ 0) * U * qsvtSeq U Pr Prt d (fun i ↦ Ψ i.succ)

theorem qsvtSeq_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U Pr Prt : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hPr : IsOrthogonalProjector Pr) (hPrt : IsOrthogonalProjector Prt)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    qsvtSeq U Pr Prt d Ψ ∈ unitaryGroup ι ℂ := by
  induction d with
  | zero => exact projPhase_mem_unitary hPr (Ψ 0)
  | succ d ih =>
    unfold qsvtSeq
    split_ifs
    · exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (projPhase_mem_unitary hPr (Ψ 0)) (conjTranspose_mem_unitaryGroup hU))
        (ih (fun i ↦ Ψ i.succ))
    · exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (projPhase_mem_unitary hPrt (Ψ 0)) hU)
        (ih (fun i ↦ Ψ i.succ))

/-- Telescoping perturbation bound for alternating phase modulation sequences:
`‖qsvtSeq U Pr Prt d Ψ - qsvtSeq V Pr Prt d Ψ‖ ≤ d * ‖U - V‖`. -/
theorem l2_opNorm_qsvtSeq_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V Pr Prt : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ)
    (hPr : IsOrthogonalProjector Pr) (hPrt : IsOrthogonalProjector Prt)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    ‖qsvtSeq U Pr Prt d Ψ - qsvtSeq V Pr Prt d Ψ‖ ≤ (d : ℝ) * ‖U - V‖ := by
  induction d with
  | zero => simp [qsvtSeq]
  | succ d ih =>
    have hstep : ∀ (P A B X Y : Matrix ι ι ℂ),
        P ∈ unitaryGroup ι ℂ → B ∈ unitaryGroup ι ℂ → X ∈ unitaryGroup ι ℂ →
        ‖A - B‖ ≤ ‖U - V‖ → ‖X - Y‖ ≤ (d : ℝ) * ‖U - V‖ →
        ‖P * A * X - P * B * Y‖ ≤ ((d + 1 : ℕ) : ℝ) * ‖U - V‖ := by
      intro P A B X Y hP hB hX hAB hXY
      have hdecomp : P * A * X - P * B * Y =
          P * (A - B) * X + P * B * (X - Y) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [hdecomp]
      have hPn : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hP
      have hBn : ‖B‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hB
      have hXn : ‖X‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hX
      have ht1 : ‖P * (A - B) * X‖ ≤ ‖U - V‖ := by
        calc ‖P * (A - B) * X‖ ≤ ‖P * (A - B)‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖P‖ * ‖A - B‖) * 1 :=
              mul_le_mul (Matrix.l2_opNorm_mul _ _) hXn (norm_nonneg _) (by positivity)
          _ ≤ (1 * ‖U - V‖) * 1 := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le_one
              exact mul_le_mul hPn hAB (norm_nonneg _) zero_le_one
          _ = ‖U - V‖ := by ring
      have ht2 : ‖P * B * (X - Y)‖ ≤ (d : ℝ) * ‖U - V‖ := by
        calc ‖P * B * (X - Y)‖ ≤ ‖P * B‖ * ‖X - Y‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖P‖ * ‖B‖) * ((d : ℝ) * ‖U - V‖) :=
              mul_le_mul (Matrix.l2_opNorm_mul _ _) hXY (norm_nonneg _) (by positivity)
          _ ≤ (1 * 1) * ((d : ℝ) * ‖U - V‖) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul hPn hBn (norm_nonneg _) zero_le_one
          _ = (d : ℝ) * ‖U - V‖ := by ring
      calc ‖P * (A - B) * X + P * B * (X - Y)‖
          ≤ ‖P * (A - B) * X‖ + ‖P * B * (X - Y)‖ := norm_add_le _ _
        _ ≤ ‖U - V‖ + (d : ℝ) * ‖U - V‖ := add_le_add ht1 ht2
        _ = ((d + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring
    unfold qsvtSeq
    split_ifs
    · refine hstep _ Uᴴ Vᴴ _ _ (projPhase_mem_unitary hPr _)
        (conjTranspose_mem_unitaryGroup hV) (qsvtSeq_mem_unitary hU hPr hPrt d _) ?_
        (ih (fun i ↦ Ψ i.succ))
      rw [← conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    · exact hstep _ U V _ _ (projPhase_mem_unitary hPrt _) hV
        (qsvtSeq_mem_unitary hU hPr hPrt d _) le_rfl (ih (fun i ↦ Ψ i.succ))

/-! ### Core QSVT 2D Jordan-Subspace Lifting -/

private theorem unitary_dot_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (v : ι → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  have hUhU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  calc star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)
      = (star v ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ v) := by
        rw [star_mulVec]
    _ = star v ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by rw [mulVec_mulVec]
    _ = star v ⬝ᵥ v := by rw [hUhU, one_mulVec]

private theorem projector_pythagoras {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Pr : Matrix ι ι ℂ} (hPr : IsOrthogonalProjector Pr) (x : ι → ℂ) :
    star x ⬝ᵥ x = star (Pr *ᵥ x) ⬝ᵥ (Pr *ᵥ x) + star ((1 - Pr) *ᵥ x) ⬝ᵥ ((1 - Pr) *ᵥ x) := by
  have hx : x = Pr *ᵥ x + (1 - Pr) *ᵥ x := by simp [sub_mulVec, one_mulVec]
  have hcross1 : star (Pr *ᵥ x) ⬝ᵥ ((1 - Pr) *ᵥ x) = 0 := by
    calc star (Pr *ᵥ x) ⬝ᵥ ((1 - Pr) *ᵥ x)
        = (star x ᵥ* Prᴴ) ⬝ᵥ ((1 - Pr) *ᵥ x) := by rw [star_mulVec]
      _ = star x ⬝ᵥ ((Pr * (1 - Pr)) *ᵥ x) := by
          rw [hPr.1.eq, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
      _ = 0 := by rw [mul_sub, mul_one, hPr.2, sub_self, zero_mulVec, dotProduct_zero]
  have hcross2 : star ((1 - Pr) *ᵥ x) ⬝ᵥ (Pr *ᵥ x) = 0 := by
    have h := congrArg star hcross1
    rw [star_dotProduct, star_star, star_zero] at h
    exact h
  conv_lhs => rw [hx]
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1, hcross2]
  ring

private theorem vec_eq_zero_of_star_dot_self {ι : Type*} [Fintype ι]
    {x : ι → ℂ} (hx : star x ⬝ᵥ x = 0) : x = 0 := by
  funext i
  have hre : (star x ⬝ᵥ x).re = ∑ j : ι, ‖x j‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum : ∑ j : ι, ‖x j‖ ^ 2 = 0 := by rw [← hre, hx, Complex.zero_re]
  have hi : ‖x i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖x j‖).mp hsum i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Unified 2D invariant-subspace induction for QSVT: handles both general singular triplets
`(σ ∈ [0, 1], w ≠ v)` and signed Hermitian eigenvectors `(σ ∈ [-1, 1], w = v)`. -/
theorem qsvtSeq_mulVec_triplet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U Pr Prt : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hPr : IsOrthogonalProjector Pr) (hPrt : IsOrthogonalProjector Prt)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (-1 : ℝ) 1) {v w : ι → ℂ}
    (hv : Pr *ᵥ v = v) (hw : Prt *ᵥ w = w) (hnorm : star v ⬝ᵥ v = star w ⬝ᵥ w)
    (hUv : Prt *ᵥ (U *ᵥ v) = (σ : ℂ) • w) (hUhw : Pr *ᵥ (Uᴴ *ᵥ w) = (σ : ℂ) • v)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    (Even d → Pr *ᵥ (qsvtSeq U Pr Prt d Ψ *ᵥ v) = (qspRSeq d Ψ σ 0 0) • v) ∧
    (Odd d → Prt *ᵥ (qsvtSeq U Pr Prt d Ψ *ᵥ v) = (qspRSeq d Ψ σ 0 0) • w) := by
  have hUUh : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hUhU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have h1s : 0 ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  set s : ℝ := Real.sqrt (1 - σ ^ 2)
  have hs2 : (s : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h1s]; push_cast; rfl
  -- Construct the orthogonal complements vP ∈ ker Π, wP ∈ ker Prt
  have hexists_perp : ∃ vP wP : ι → ℂ,
      Pr *ᵥ vP = 0 ∧ Prt *ᵥ wP = 0 ∧
      U *ᵥ v = (σ : ℂ) • w + (s : ℂ) • wP ∧
      Uᴴ *ᵥ w = (σ : ℂ) • v + (s : ℂ) • vP ∧
      U *ᵥ vP = (s : ℂ) • w - (σ : ℂ) • wP ∧
      Uᴴ *ᵥ wP = (s : ℂ) • v - (σ : ℂ) • vP := by
    by_cases hs0 : s = 0
    · have hσ2 : σ ^ 2 = 1 := by
        have hsq := Real.sq_sqrt h1s
        rw [show Real.sqrt (1 - σ ^ 2) = s from rfl, hs0] at hsq
        linarith
      have hwperp0 : (1 - Prt) *ᵥ (U *ᵥ v) = 0 := by
        refine vec_eq_zero_of_star_dot_self ?_
        have hpy := projector_pythagoras hPrt (U *ᵥ v)
        rw [unitary_dot_self hU v, hUv, star_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hnorm] at hpy
        have hss : star (σ : ℂ) * (σ : ℂ) = 1 := by
          simp only [Complex.star_def, Complex.conj_ofReal, ← sq]
          exact_mod_cast hσ2
        rw [hss, one_mul] at hpy
        linear_combination -hpy
      have hvperp0 : (1 - Pr) *ᵥ (Uᴴ *ᵥ w) = 0 := by
        refine vec_eq_zero_of_star_dot_self ?_
        have hpy := projector_pythagoras hPr (Uᴴ *ᵥ w)
        rw [unitary_dot_self (conjTranspose_mem_unitaryGroup hU) w, hUhw, star_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hnorm] at hpy
        have hss : star (σ : ℂ) * (σ : ℂ) = 1 := by
          simp only [Complex.star_def, Complex.conj_ofReal, ← sq]
          exact_mod_cast hσ2
        rw [hss, one_mul] at hpy
        linear_combination -hpy
      have hUv_eq : U *ᵥ v = (σ : ℂ) • w := by
        have h1 : U *ᵥ v = Prt *ᵥ (U *ᵥ v) + (1 - Prt) *ᵥ (U *ᵥ v) := by
          rw [sub_mulVec, one_mulVec]; abel
        rw [h1, hUv, hwperp0, add_zero]
      have hUhw_eq : Uᴴ *ᵥ w = (σ : ℂ) • v := by
        have h1 : Uᴴ *ᵥ w = Pr *ᵥ (Uᴴ *ᵥ w) + (1 - Pr) *ᵥ (Uᴴ *ᵥ w) := by
          rw [sub_mulVec, one_mulVec]; abel
        rw [h1, hUhw, hvperp0, add_zero]
      exact ⟨0, 0, by simp, by simp, by simp [hs0, hUv_eq], by simp [hs0, hUhw_eq],
        by simp [hs0], by simp [hs0]⟩
    · have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      let wP : ι → ℂ := (s : ℂ)⁻¹ • ((1 - Prt) *ᵥ (U *ᵥ v))
      let vP : ι → ℂ := (s : ℂ)⁻¹ • ((1 - Pr) *ᵥ (Uᴴ *ᵥ w))
      have hPrvP : Pr *ᵥ vP = 0 := by
        rw [mulVec_smul, mulVec_mulVec, mul_sub, mul_one, hPr.2, sub_self, zero_mulVec, smul_zero]
      have hPrtwP : Prt *ᵥ wP = 0 := by
        rw [mulVec_smul, mulVec_mulVec, mul_sub, mul_one, hPrt.2, sub_self, zero_mulVec, smul_zero]
      have hUv_eq : U *ᵥ v = (σ : ℂ) • w + (s : ℂ) • wP := by
        simp only [wP, smul_smul, mul_inv_cancel₀ hsc, one_smul, sub_mulVec, one_mulVec, hUv]
        abel
      have hUhw_eq : Uᴴ *ᵥ w = (σ : ℂ) • v + (s : ℂ) • vP := by
        simp only [vP, smul_smul, mul_inv_cancel₀ hsc, one_smul, sub_mulVec, one_mulVec, hUhw]
        abel
      have hUvP : U *ᵥ vP = (s : ℂ) • w - (σ : ℂ) • wP := by
        have h1 : U *ᵥ ((1 - Pr) *ᵥ (Uᴴ *ᵥ w)) =
            (1 - (σ : ℂ) ^ 2) • w - ((σ : ℂ) * (s : ℂ)) • wP := by
          rw [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, hUUh, one_mulVec, hUhw,
            mulVec_smul, hUv_eq, smul_add, smul_smul, smul_smul, ← sq]
          ext i; simp; ring
        simp only [vP, mulVec_smul, h1, ← hs2, smul_sub, smul_smul]
        have hc1 : (s : ℂ)⁻¹ * (s : ℂ) ^ 2 = (s : ℂ) := by
          rw [sq, ← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
        have hc2 : (s : ℂ)⁻¹ * ((σ : ℂ) * (s : ℂ)) = (σ : ℂ) := by
          rw [mul_comm (σ : ℂ), ← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
        rw [hc1, hc2]
      have hUhwP : Uᴴ *ᵥ wP = (s : ℂ) • v - (σ : ℂ) • vP := by
        have h1 : Uᴴ *ᵥ ((1 - Prt) *ᵥ (U *ᵥ v)) =
            (1 - (σ : ℂ) ^ 2) • v - ((σ : ℂ) * (s : ℂ)) • vP := by
          rw [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, hUhU, one_mulVec, hUv,
            mulVec_smul, hUhw_eq, smul_add, smul_smul, smul_smul, ← sq]
          ext i; simp; ring
        simp only [wP, mulVec_smul, h1, ← hs2, smul_sub, smul_smul]
        have hc1 : (s : ℂ)⁻¹ * (s : ℂ) ^ 2 = (s : ℂ) := by
          rw [sq, ← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
        have hc2 : (s : ℂ)⁻¹ * ((σ : ℂ) * (s : ℂ)) = (σ : ℂ) := by
          rw [mul_comm (σ : ℂ), ← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
        rw [hc1, hc2]
      exact ⟨vP, wP, hPrvP, hPrtwP, hUv_eq, hUhw_eq, hUvP, hUhwP⟩
  obtain ⟨vP, wP, hPrvP, hPrtwP, hUv_eq, hUhw_eq, hUvP, hUhwP⟩ := hexists_perp
  -- Full 2-component induction on d
  have hind : ∀ (n : ℕ) (Φ : Fin (n + 1) → ℝ),
      (Even n → qsvtSeq U Pr Prt n Φ *ᵥ v =
        (qspRSeq n Φ σ 0 0) • v + (qspRSeq n Φ σ 1 0) • vP) ∧
      (Odd n → qsvtSeq U Pr Prt n Φ *ᵥ v =
        (qspRSeq n Φ σ 0 0) • w + (qspRSeq n Φ σ 1 0) • wP) := by
    intro n
    induction n with
    | zero =>
      intro Φ
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      simp [qsvtSeq, qspRSeq_zero_apply_zero_zero, qspRSeq_zero_apply_one_zero,
        projPhase_mulVec_range _ hv]
    | succ n ih =>
      intro Φ
      obtain ⟨ihe, iho⟩ := ih (fun i ↦ Φ i.succ)
      set A := qspRSeq n (fun i ↦ Φ i.succ) σ 0 0
      set B := qspRSeq n (fun i ↦ Φ i.succ) σ 1 0
      have hqsp0 : qspRSeq (n + 1) Φ σ 0 0 =
          Complex.exp (Φ 0 * Complex.I) * ((σ : ℂ) * A + (s : ℂ) * B) :=
        qspRSeq_succ_apply_zero_zero n Φ σ
      have hqsp1 : qspRSeq (n + 1) Φ σ 1 0 =
          Complex.exp (-(Φ 0 * Complex.I)) * ((s : ℂ) * A - (σ : ℂ) * B) :=
        qspRSeq_succ_apply_one_zero n Φ σ
      constructor
      · intro hev
        have hodd : Odd n := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
        have hprev := iho hodd
        simp only [qsvtSeq, hev, ↓reduceIte, ← mulVec_mulVec, hprev, mulVec_add, mulVec_smul,
          hUhw_eq, hUhwP, projPhase_mulVec_range _ hv, projPhase_mulVec_ker _ hPrvP, hqsp0, hqsp1,
          smul_add, smul_sub, smul_smul, mulVec_sub]
        ext i; simp; ring
      · intro hodd
        have hnev : ¬Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
        have hev : Even n := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
        have hprev := ihe hev
        simp only [qsvtSeq, hnev, ↓reduceIte, ← mulVec_mulVec, hprev, mulVec_add, mulVec_smul,
          hUv_eq, hUvP, projPhase_mulVec_range _ hw, projPhase_mulVec_ker _ hPrtwP, hqsp0, hqsp1,
          smul_add, smul_sub, smul_smul, mulVec_sub]
        ext i; simp; ring
  obtain ⟨he, ho⟩ := hind d Ψ
  exact ⟨fun hd ↦ by
      rw [he hd, mulVec_add, mulVec_smul, mulVec_smul, hv, hPrvP, smul_zero, add_zero],
    fun hd ↦ by rw [ho hd, mulVec_add, mulVec_smul, mulVec_smul, hw, hPrtwP, smul_zero, add_zero]⟩

/-- Zero-singular-value case of QSVT lifting: if `Π *ᵥ v = v` and `Prt *ᵥ (U *ᵥ v) = 0`, no left
singular vector `w` is required. -/
theorem qsvtSeq_mulVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U Pr Prt : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    {v : ι → ℂ} (hv : Pr *ᵥ v = v) (hUv : Prt *ᵥ (U *ᵥ v) = 0)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    (Even d → Pr *ᵥ (qsvtSeq U Pr Prt d Ψ *ᵥ v) = (qspRSeq d Ψ 0 0 0) • v) ∧
    (Odd d → Prt *ᵥ (qsvtSeq U Pr Prt d Ψ *ᵥ v) = 0) := by
  have hUhU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  let wP : ι → ℂ := U *ᵥ v
  have hPrtwP : Prt *ᵥ wP = 0 := hUv
  have hUhwP : Uᴴ *ᵥ wP = v := by simp [wP, mulVec_mulVec, hUhU]
  have hind : ∀ (n : ℕ) (Φ : Fin (n + 1) → ℝ),
      (Even n → qsvtSeq U Pr Prt n Φ *ᵥ v = (qspRSeq n Φ 0 0 0) • v) ∧
      (Odd n → qsvtSeq U Pr Prt n Φ *ᵥ v = (qspRSeq n Φ 0 1 0) • wP) := by
    intro n
    induction n with
    | zero =>
      intro Φ
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      simp [qsvtSeq, qspRSeq_zero_apply_zero_zero, projPhase_mulVec_range _ hv]
    | succ n ih =>
      intro Φ
      obtain ⟨ihe, iho⟩ := ih (fun i ↦ Φ i.succ)
      constructor
      · intro hev
        have hodd : Odd n := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
        have hprev := iho hodd
        have h00 : qspRSeq (n + 1) Φ 0 0 0 =
            Complex.exp (Φ 0 * Complex.I) * qspRSeq n (fun i ↦ Φ i.succ) 0 1 0 := by
          simpa using qspRSeq_succ_apply_zero_zero n Φ 0
        simp [qsvtSeq, hev, ← mulVec_mulVec, hprev, mulVec_smul, hUhwP,
          projPhase_mulVec_range _ hv, h00, smul_smul, mul_comm]
      · intro hodd
        have hnev : ¬Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
        have hev : Even n := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
        have hprev := ihe hev
        have h10 : qspRSeq (n + 1) Φ 0 1 0 =
            Complex.exp (-(Φ 0 * Complex.I)) * qspRSeq n (fun i ↦ Φ i.succ) 0 0 0 := by
          simpa using qspRSeq_succ_apply_one_zero n Φ 0
        simp [qsvtSeq, hnev, ← mulVec_mulVec, hprev, mulVec_smul,
          projPhase_mulVec_ker _ hPrtwP, h10, smul_smul, wP, mul_comm]
  obtain ⟨he, ho⟩ := hind d Ψ
  exact ⟨fun hd ↦ by rw [he hd, mulVec_smul, hv],
    fun hd ↦ by rw [ho hd, mulVec_smul, hPrtwP, smul_zero]⟩

/-! ### Block-Encoding Projector and Real-Part QSVT Unitary -/

/-- Orthogonal projector `|a₀⟩⟨a₀| ⊗ I` onto the `a₀`-ancilla subspace. -/
def ancillaProj {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (a₀ : κ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  fun p q ↦ if p.1 = a₀ ∧ q.1 = a₀ ∧ p.2 = q.2 then 1 else 0

theorem ancillaProj_apply {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (a₀ : κ) (p q : κ × ι) :
    ancillaProj a₀ p q = if p.1 = a₀ ∧ q.1 = a₀ ∧ p.2 = q.2 then 1 else 0 := by rfl

theorem ancillaProj_isOrthogonalProjector {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a₀ : κ) :
    IsOrthogonalProjector (ancillaProj (ι := ι) a₀) := by
  constructor
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [conjTranspose_apply, ancillaProj]
    by_cases h : b = a₀ ∧ a = a₀ ∧ j = i
    · simp [h.1, h.2.1, h.2.2]
    · have h' : ¬(a = a₀ ∧ b = a₀ ∧ i = j) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h2, h1, h3.symm⟩
      simp [h, h']
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, ancillaProj]
    by_cases h : a = a₀ ∧ b = a₀ ∧ i = j
    · rcases h with ⟨ha, hb, hi⟩
      rw [ha, hb, hi]
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : a = a₀ ∧ c = a₀ ∧ i = k
      · have h2 : ¬(b = a₀ ∧ k = j) := fun ⟨hb, hkj⟩ ↦
          h ⟨h1.1, hb, h1.2.2.trans hkj⟩
        simp [h1.1, h1.2.1, h1.2.2, h2]
      · simp [h1]

/-- Embed a system vector `v : ι → ℂ` into `|a₀⟩ ⊗ v`. -/
private def embedAnc {κ ι : Type*} [DecidableEq κ] (a₀ : κ) (v : ι → ℂ) : κ × ι → ℂ :=
  fun p ↦ if p.1 = a₀ then v p.2 else 0

private theorem ancillaProj_mulVec_embedAnc {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a₀ : κ) (v : ι → ℂ) :
    ancillaProj a₀ *ᵥ embedAnc a₀ v = embedAnc a₀ v := by
  ext ⟨a, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, ancillaProj, embedAnc]
  by_cases ha : a = a₀
  · subst a
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc]
    · simp
  · simp [ha]

private theorem ancillaProj_mulVec_mulVec_embedAnc {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a₀ : κ) (M : Matrix (κ × ι) (κ × ι) ℂ) (v : ι → ℂ) :
    ancillaProj a₀ *ᵥ (M *ᵥ embedAnc a₀ v) = embedAnc a₀ (topLeftBlock a₀ M *ᵥ v) := by
  ext ⟨a, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, ancillaProj, embedAnc, topLeftBlock_apply]
  by_cases ha : a = a₀
  · subst a
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single i]
      · simp only [true_and, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_single a₀]
        · refine Finset.sum_congr rfl fun j _ ↦ by simp
        · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
        · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc]
    · simp
  · simp [ha]

/-- 1-extra-ancilla Hadamard-LCU real-part QSVT unitary:
`(H ⊗ I) · diag(qsvtSeq U Pr Pr d Ψ, qsvtSeq U Pr Pr d (-Ψ)) · (H ⊗ I)`. -/
noncomputable def qsvtRealUnitary {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    Matrix ((Bool × κ) × ι) ((Bool × κ) × ι) ℂ :=
  let Pr := ancillaProj (ι := ι) a₀
  let Vp := qsvtSeq U Pr Pr d Ψ
  let Vm := qsvtSeq U Pr Pr d (-Ψ)
  fun p q ↦
    match p.1.1, q.1.1 with
    | false, false => (1 / 2 : ℂ) * (Vp (p.1.2, p.2) (q.1.2, q.2) + Vm (p.1.2, p.2) (q.1.2, q.2))
    | false, true  => (1 / 2 : ℂ) * (Vp (p.1.2, p.2) (q.1.2, q.2) - Vm (p.1.2, p.2) (q.1.2, q.2))
    | true,  false => (1 / 2 : ℂ) * (Vp (p.1.2, p.2) (q.1.2, q.2) - Vm (p.1.2, p.2) (q.1.2, q.2))
    | true,  true  => (1 / 2 : ℂ) * (Vp (p.1.2, p.2) (q.1.2, q.2) + Vm (p.1.2, p.2) (q.1.2, q.2))

theorem qsvtRealUnitary_mem_unitary {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a₀ : κ) {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    qsvtRealUnitary a₀ U d Ψ ∈ unitaryGroup ((Bool × κ) × ι) ℂ := by
  have hPr := ancillaProj_isOrthogonalProjector (ι := ι) a₀
  have hVp : qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ *
      (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (qsvtSeq_mem_unitary hU hPr hPr d Ψ)
  have hVm : qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ) *
      (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ))ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (qsvtSeq_mem_unitary hU hPr hPr d (-Ψ))
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext ⟨⟨b₁, a₁⟩, i₁⟩ ⟨⟨b₂, a₂⟩, i₂⟩
  have hp := congrFun (congrFun hVp (a₁, i₁)) (a₂, i₂)
  have hm := congrFun (congrFun hVm (a₁, i₁)) (a₂, i₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq] at hp hm
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  set Vp := qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ
  set Vm := qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ)
  cases b₁ <;> cases b₂ <;> simp only [qsvtRealUnitary, Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and, ↓reduceIte, star_mul', star_add, star_sub, star_div₀, star_one,
    star_ofNat]
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (Vp (a₁, i₁) (x, y) - Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) - star (Vm (a₂, i₂) (x, y)))) +
          1 / 2 * (Vp (a₁, i₁) (x, y) + Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) + star (Vm (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, Vp (a₁, i₁) (x, y) * star (Vp (a₂, i₂) (x, y))) +
            (∑ x : κ, ∑ y : ι, Vm (a₁, i₁) (x, y) * star (Vm (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = if a₁ = a₂ ∧ i₁ = i₂ then 1 else 0 := by rw [hp, hm]; ring
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (Vp (a₁, i₁) (x, y) - Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) + star (Vm (a₂, i₂) (x, y)))) +
          1 / 2 * (Vp (a₁, i₁) (x, y) + Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) - star (Vm (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, Vp (a₁, i₁) (x, y) * star (Vp (a₂, i₂) (x, y))) -
            (∑ x : κ, ∑ y : ι, Vm (a₁, i₁) (x, y) * star (Vm (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = 0 := by rw [hp, hm]; ring
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (Vp (a₁, i₁) (x, y) + Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) - star (Vm (a₂, i₂) (x, y)))) +
          1 / 2 * (Vp (a₁, i₁) (x, y) - Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) + star (Vm (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, Vp (a₁, i₁) (x, y) * star (Vp (a₂, i₂) (x, y))) -
            (∑ x : κ, ∑ y : ι, Vm (a₁, i₁) (x, y) * star (Vm (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = 0 := by rw [hp, hm]; ring
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (Vp (a₁, i₁) (x, y) + Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) + star (Vm (a₂, i₂) (x, y)))) +
          1 / 2 * (Vp (a₁, i₁) (x, y) - Vm (a₁, i₁) (x, y)) *
            (1 / 2 * (star (Vp (a₂, i₂) (x, y)) - star (Vm (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, Vp (a₁, i₁) (x, y) * star (Vp (a₂, i₂) (x, y))) +
            (∑ x : κ, ∑ y : ι, Vm (a₁, i₁) (x, y) * star (Vm (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = if a₁ = a₂ ∧ i₁ = i₂ then 1 else 0 := by rw [hp, hm]; ring

theorem topLeftBlock_qsvtRealUnitary {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (a₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U d Ψ) =
      (1 / 2 : ℂ) • (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
        topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ))) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, topLeftBlock_apply, smul_eq_mul]
  rfl

/-! ### Canonical Singular-Value Polynomial Application (Theorem 17) -/

/-- Even-part half-degree polynomial `∑ m, P.coeff (2m) X^m`. -/
noncomputable def evenHalfPoly (P : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * m)) * X ^ m

/-- Odd-part half-degree polynomial `∑ m, P.coeff (2m + 1) X^m`. -/
noncomputable def oddHalfPoly (P : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * m + 1)) * X ^ m

/-- Canonical even singular-value polynomial transformation `P^{(SV)}(A) = P_even(Aᴴ A)`. -/
noncomputable def svPolyEven {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℝ[X]) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  aeval (Aᴴ * A) (evenHalfPoly P)

/-- Canonical odd singular-value polynomial transformation `P^{(SV)}(A) = A P_odd(Aᴴ A)`. -/
noncomputable def svPolyOdd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℝ[X]) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * aeval (Aᴴ * A) (oddHalfPoly P)

theorem svPolyEven_eq_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℝ[X]) (A : Matrix ι ι ℂ) :
    svPolyEven P A = aeval (Aᴴ * A) (evenHalfPoly P) := by rfl

theorem svPolyOdd_eq_mul_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℝ[X]) (A : Matrix ι ι ℂ) :
    svPolyOdd P A = A * aeval (Aᴴ * A) (oddHalfPoly P) := by rfl

theorem svPolyEven_C {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Matrix ι ι ℂ) :
    svPolyEven (C c) A = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  unfold svPolyEven evenHalfPoly
  simp [Algebra.algebraMap_eq_smul_one]

private theorem coeff_comp_neg_X (P : ℝ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : ℝ[X]) = C (-1) * X by simp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; simp [Polynomial.coeff_monomial]; ring
    · simp [Polynomial.coeff_monomial, Ne.symm h]

theorem coeff_zero_of_even {P : ℝ[X]} (heven : ∀ x : ℝ, P.eval (-x) = P.eval x)
    {k : ℕ} (hk : Odd k) : P.coeff k = 0 := by
  have hcomp : P.comp (-X) = P := by
    refine Polynomial.funext fun x ↦ ?_
    simp [Polynomial.eval_comp, heven x]
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff k) hcomp
  rw [coeff_comp_neg_X, hk.neg_one_pow] at hc
  linarith

theorem coeff_zero_of_odd {P : ℝ[X]} (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x)
    {k : ℕ} (hk : Even k) : P.coeff k = 0 := by
  have hcomp : P.comp (-X) = -P := by
    refine Polynomial.funext fun x ↦ ?_
    simp [Polynomial.eval_comp, hodd x]
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff k) hcomp
  rw [coeff_comp_neg_X, hk.neg_one_pow, Polynomial.coeff_neg] at hc
  linarith

theorem evenHalfPoly_comp_sq {P : ℝ[X]} (heven : ∀ x : ℝ, P.eval (-x) = P.eval x) :
    (evenHalfPoly P).comp (X ^ 2) = P := by
  ext k
  simp only [evenHalfPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · rw [← two_mul]
    by_cases hm : m < P.natDegree / 2 + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [show 2 * m ≠ 2 * j by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj
        simp [show 2 * m ≠ 2 * j by omega]]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rw [coeff_zero_of_even heven hodd]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨m, rfl⟩ := hodd
    simp [show 2 * m + 1 ≠ 2 * j by omega]

theorem oddHalfPoly_comp_sq {P : ℝ[X]} (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x) :
    X * (oddHalfPoly P).comp (X ^ 2) = P := by
  ext k
  simp only [oddHalfPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rcases Nat.even_or_odd k with hev | ⟨m, rfl⟩
  · rw [coeff_zero_of_odd hodd hev]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show X * (C (P.coeff (2 * j + 1)) * X ^ (2 * j)) =
      C (P.coeff (2 * j + 1)) * X ^ (2 * j + 1) by ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    obtain ⟨m, rfl⟩ := hev
    simp [show m + m ≠ 2 * j + 1 by omega]
  · by_cases hm : m < P.natDegree / 2 + 1
    · rw [Finset.sum_eq_single m]
      · rw [show X * (C (P.coeff (2 * m + 1)) * X ^ (2 * m)) =
          C (P.coeff (2 * m + 1)) * X ^ (2 * m + 1) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp
      · intro j _ hj
        rw [show X * (C (P.coeff (2 * j + 1)) * X ^ (2 * j)) =
          C (P.coeff (2 * j + 1)) * X ^ (2 * j + 1) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [show m ≠ j by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show X * (C (P.coeff (2 * j + 1)) * X ^ (2 * j)) =
          C (P.coeff (2 * j + 1)) * X ^ (2 * j + 1) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [show m ≠ j by omega]]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem svPolyEven_eq_aeval_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℝ[X]} (heven : ∀ x : ℝ, P.eval (-x) = P.eval x)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    svPolyEven P A = aeval A P := by
  unfold svPolyEven
  rw [hA.eq, ← sq, show A ^ 2 = aeval A (X ^ 2 : ℝ[X]) by simp, ← Polynomial.aeval_comp,
    evenHalfPoly_comp_sq heven]

theorem svPolyOdd_eq_aeval_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℝ[X]} (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    svPolyOdd P A = aeval A P := by
  unfold svPolyOdd
  calc A * aeval (Aᴴ * A) (oddHalfPoly P)
      = aeval A (X : ℝ[X]) * aeval A ((oddHalfPoly P).comp (X ^ 2)) := by
          rw [aeval_X, hA.eq, ← sq, show A ^ 2 = aeval A (X ^ 2 : ℝ[X]) by simp,
            ← Polynomial.aeval_comp]
    _ = aeval A (X * (oddHalfPoly P).comp (X ^ 2)) := (map_mul _ _ _).symm
    _ = aeval A P := by rw [oddHalfPoly_comp_sq hodd]

/-- Action of `aeval H Q` on an eigenvector `v` of `H` with eigenvalue `lam`. -/
theorem aeval_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {lam : ℝ} {v : ι → ℂ} (hv : H *ᵥ v = (lam : ℂ) • v) (Q : ℝ[X]) :
    aeval H Q *ᵥ v = ((Q.eval lam : ℝ) : ℂ) • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, add_mulVec, hp, hq, add_smul]
  | monomial n a =>
    have hpow : ∀ m : ℕ, (H ^ m) *ᵥ v = ((lam : ℂ) ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← mulVec_mulVec, ihm, mulVec_smul, hv, smul_smul, ← pow_succ]
    ext i
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec, hpow, eval_monomial, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring

/-- **QSVT Theorem 17 (Exact Even Singular Value Transformation, given phases)**:
if `Ψ` realizes an even real polynomial `P` in the reflection QSP convention, then
`qsvtRealUnitary a₀ U d Ψ` is an exact block encoding of `svPolyEven P A`. -/
theorem qsvt_exact_even_of_phases {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {A : Matrix ι ι ℂ} {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : IsExactBlockEncoding a₀ A U) {d : ℕ} (hd : Even d)
    {P : ℝ[X]} (heven : ∀ x : ℝ, P.eval (-x) = P.eval x)
    {Ψ : Fin (d + 1) → ℝ}
    (hΨ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (qspRSeq d Ψ x 0 0 + qspRSeq d (-Ψ) x 0 0) / 2 = ((P.eval x : ℝ) : ℂ)) :
    IsExactBlockEncoding (false, a₀) (svPolyEven P A) (qsvtRealUnitary a₀ U d Ψ) := by
  rw [isExactBlockEncoding_iff] at hU ⊢
  obtain ⟨hUunit, hUblock⟩ := hU
  refine ⟨qsvtRealUnitary_mem_unitary a₀ hUunit d Ψ, ?_⟩
  rw [topLeftBlock_qsvtRealUnitary]
  have hPr := ancillaProj_isOrthogonalProjector (ι := ι) a₀
  have hAnorm : ‖A‖ ≤ 1 := by
    rw [← hUblock]
    exact (l2_opNorm_topLeftBlock_le a₀ U).trans (l2_opNorm_le_one_of_mem_unitaryGroup hUunit)
  set H : Matrix ι ι ℂ := Aᴴ * A
  have hHpos : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : H.IsHermitian := hHpos.isHermitian
  -- Verify equality on the orthonormal eigenbasis of Aᴴ A
  have honb : ∀ k : ι,
      ((1 / 2 : ℂ) • (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
        topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ)))) *ᵥ
          (hH.eigenvectorBasis k).ofLp =
        svPolyEven P A *ᵥ (hH.eigenvectorBasis k).ofLp := by
    intro k
    set v : ι → ℂ := (hH.eigenvectorBasis k).ofLp
    set lam : ℝ := hH.eigenvalues k
    have hlam0 : 0 ≤ lam := hHpos.eigenvalues_nonneg k
    have hlam1 : lam ≤ 1 := by
      have h1 : ‖hH.eigenvalues k‖ ≤ ‖hH.eigenvalues‖ := norm_le_pi_norm hH.eigenvalues k
      rw [Real.norm_eq_abs, abs_of_nonneg hlam0, ← hH.l2_opNorm_eq_norm_eigenvalues] at h1
      have hHn : ‖H‖ ≤ 1 := by
        calc ‖Aᴴ * A‖ ≤ ‖Aᴴ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖A‖ * ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ 1 * 1 := mul_le_mul hAnorm hAnorm (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact h1.trans hHn
    set σ : ℝ := Real.sqrt lam
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg lam
    have hσ1 : σ ≤ 1 := Real.sqrt_le_one.mpr hlam1
    have hσ2 : σ ^ 2 = lam := Real.sq_sqrt hlam0
    have hHv : H *ᵥ v = (lam : ℂ) • v := by
      ext j
      have := congrFun (hH.mulVec_eigenvectorBasis k) j
      simpa only [v, lam, Pi.smul_apply, smul_eq_mul, Complex.real_smul] using this
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have h1 := hH.eigenvectorBasis.orthonormal.1 k
      have hsq : (star v ⬝ᵥ v).re = ‖hH.eigenvectorBasis k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, v]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have him : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
      apply Complex.ext
      · rw [hsq, h1]; simp
      · rw [him]; simp
    have hRHS : svPolyEven P A *ᵥ v = ((P.eval σ : ℝ) : ℂ) • v := by
      unfold svPolyEven
      rw [aeval_mulVec_of_eigenvector hHv]
      have hev : (evenHalfPoly P).eval lam = P.eval σ := by
        have hcomp := congrArg (Polynomial.eval σ) (evenHalfPoly_comp_sq heven)
        simpa [Polynomial.eval_comp, hσ2] using hcomp
      rw [hev]
    have hLHS_seq : ∀ Φ : Fin (d + 1) → ℝ,
        topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ) *ᵥ v =
          (qspRSeq d Φ σ 0 0) • v := by
      intro Φ
      have hEmb : ancillaProj a₀ *ᵥ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ *ᵥ
          embedAnc a₀ v) = (qspRSeq d Φ σ 0 0) • embedAnc a₀ v := by
        by_cases hσ_zero : σ = 0
        · have hAv0 : A *ᵥ v = 0 := by
            refine vec_eq_zero_of_star_dot_self ?_
            calc star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
                = star v ⬝ᵥ (H *ᵥ v) := by
                  rw [star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
              _ = (lam : ℂ) * (star v ⬝ᵥ v) := by rw [hHv, dotProduct_smul, smul_eq_mul]
              _ = 0 := by rw [← hσ2, hσ_zero]; simp
          have hUv0 : ancillaProj a₀ *ᵥ (U *ᵥ embedAnc a₀ v) = 0 := by
            rw [ancillaProj_mulVec_mulVec_embedAnc, hUblock, hAv0]
            ext ⟨a, i⟩; simp [embedAnc]
          simpa [hσ_zero] using (qsvtSeq_mulVec_zero hUunit
            (ancillaProj_mulVec_embedAnc a₀ v) hUv0 d Φ).1 hd
        · have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_zero
          let w : ι → ℂ := (σ : ℂ)⁻¹ • (A *ᵥ v)
          have hAw : A *ᵥ v = (σ : ℂ) • w := by
            simp [w, smul_smul, mul_inv_cancel₀ hσc]
          have hAhw : Aᴴ *ᵥ w = (σ : ℂ) • v := by
            simp only [w, mulVec_smul, mulVec_mulVec]
            change (σ : ℂ)⁻¹ • (H *ᵥ v) = (σ : ℂ) • v
            rw [hHv, ← hσ2, Complex.ofReal_pow, smul_smul, sq, ← mul_assoc,
              inv_mul_cancel₀ hσc, one_mul]
          have hw_dot : star w ⬝ᵥ w = 1 := by
            calc star w ⬝ᵥ w
                = star (σ : ℂ)⁻¹ * (σ : ℂ)⁻¹ * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
                  simp [w, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
              _ = ((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) * (star v ⬝ᵥ (H *ᵥ v)) := by
                  rw [star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
                  simp [H, Complex.conj_ofReal]
              _ = ((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) * ((σ : ℂ) ^ 2 * 1) := by
                  rw [hHv, dotProduct_smul, smul_eq_mul, hv_dot, ← hσ2, Complex.ofReal_pow]
              _ = 1 := by field_simp [hσc]
          have hdot_emb : star (embedAnc a₀ v) ⬝ᵥ embedAnc a₀ v =
              star (embedAnc a₀ w) ⬝ᵥ embedAnc a₀ w := by
            have h1 : ∀ u : ι → ℂ, star (embedAnc a₀ u) ⬝ᵥ embedAnc a₀ u = star u ⬝ᵥ u := by
              intro u
              simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, embedAnc]
              rw [Finset.sum_eq_single a₀]
              · simp
              · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
              · simp
            rw [h1 v, h1 w, hv_dot, hw_dot]
          have hUv_emb : ancillaProj a₀ *ᵥ (U *ᵥ embedAnc a₀ v) = (σ : ℂ) • embedAnc a₀ w := by
            rw [ancillaProj_mulVec_mulVec_embedAnc, hUblock, hAw]
            ext ⟨a, i⟩; by_cases ha : a = a₀ <;> simp [embedAnc, ha]
          have hUhw_emb : ancillaProj a₀ *ᵥ (Uᴴ *ᵥ embedAnc a₀ w) = (σ : ℂ) • embedAnc a₀ v := by
            have htopUh : topLeftBlock a₀ Uᴴ = Aᴴ := by
              ext i j; simp [topLeftBlock_apply, conjTranspose_apply, ← hUblock]
            rw [ancillaProj_mulVec_mulVec_embedAnc, htopUh, hAhw]
            ext ⟨a, i⟩; by_cases ha : a = a₀ <;> simp [embedAnc, ha]
          exact (qsvtSeq_mulVec_triplet hUunit hPr hPr ⟨by linarith, hσ1⟩
            (ancillaProj_mulVec_embedAnc a₀ v) (ancillaProj_mulVec_embedAnc a₀ w)
            hdot_emb hUv_emb hUhw_emb d Φ).1 hd
      rw [ancillaProj_mulVec_mulVec_embedAnc] at hEmb
      ext i
      have hci := congrFun hEmb (a₀, i)
      simpa [embedAnc] using hci
    rw [hRHS, smul_mulVec, add_mulVec, hLHS_seq Ψ, hLHS_seq (-Ψ), ← add_smul, smul_smul]
    have hmid := hΨ σ ⟨by linarith, hσ1⟩
    rw [show (1 / 2 : ℂ) * (qspRSeq d Ψ σ 0 0 + qspRSeq d (-Ψ) σ 0 0) =
      (qspRSeq d Ψ σ 0 0 + qspRSeq d (-Ψ) σ 0 0) / 2 by ring, hmid]
  -- Two matrices agreeing on the orthonormal basis `hH.eigenvectorBasis` are equal
  ext i j
  have hvec : ∀ x : EuclideanSpace ℂ ι,
      ((1 / 2 : ℂ) • (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
        topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ)))) *ᵥ x.ofLp =
      svPolyEven P A *ᵥ x.ofLp := by
    intro x
    have hx := hH.eigenvectorBasis.sum_repr' x
    have hx_ofLp : x.ofLp = ∑ k : ι,
        (inner ℂ (hH.eigenvectorBasis k) x) • (hH.eigenvectorBasis k).ofLp := by
      have := congrArg WithLp.ofLp hx
      simpa using this.symm
    rw [hx_ofLp, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [mulVec_smul, mulVec_smul, honb k]
  have hej := congrFun (hvec (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i
  simpa [mulVec, dotProduct, Pi.single_apply] using hej

/-- **QSVT Theorem 17 (Exact Even Singular Value Transformation)**:
for any exact block encoding `U` of `A` and any even real polynomial `P` of degree `≤ d` (with `d`
even) satisfying `|P(x)| ≤ 1` on `[-1, 1]`, there exists a phase sequence `Ψ : Fin (d + 1) → ℝ`
such that `qsvtRealUnitary a₀ U d Ψ` is an exact block encoding of `svPolyEven P A`. -/
theorem qsvt_exact_even {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {A : Matrix ι ι ℂ} {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : IsExactBlockEncoding a₀ A U) {d : ℕ} (hd : Even d)
    {P : ℝ[X]} (hdeg : P.natDegree ≤ d) (heven : ∀ x : ℝ, P.eval (-x) = P.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ∃ Ψ : Fin (d + 1) → ℝ,
      IsExactBlockEncoding (false, a₀) (svPolyEven P A) (qsvtRealUnitary a₀ U d Ψ) := by
  have hpar : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x := fun x ↦ by
    rw [hd.neg_one_pow, one_mul, heven x]
  obtain ⟨Ψ, hΨ⟩ := qsp_real_poly_reflection hdeg hpar hbdd
  exact ⟨Ψ, qsvt_exact_even_of_phases hU hd heven fun x hx ↦ (hΨ x hx).1⟩

/-- **QSVT Theorem 17 (Exact Odd Singular Value Transformation, given phases)**:
if `Ψ` realizes an odd real polynomial `P` in the reflection QSP convention, then
`qsvtRealUnitary a₀ U d Ψ` is an exact block encoding of `svPolyOdd P A`. -/
theorem qsvt_exact_odd_of_phases {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {A : Matrix ι ι ℂ} {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : IsExactBlockEncoding a₀ A U) {d : ℕ} (hd : Odd d)
    {P : ℝ[X]} (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x)
    {Ψ : Fin (d + 1) → ℝ}
    (hΨ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (qspRSeq d Ψ x 0 0 + qspRSeq d (-Ψ) x 0 0) / 2 = ((P.eval x : ℝ) : ℂ)) :
    IsExactBlockEncoding (false, a₀) (svPolyOdd P A) (qsvtRealUnitary a₀ U d Ψ) := by
  rw [isExactBlockEncoding_iff] at hU ⊢
  obtain ⟨hUunit, hUblock⟩ := hU
  refine ⟨qsvtRealUnitary_mem_unitary a₀ hUunit d Ψ, ?_⟩
  rw [topLeftBlock_qsvtRealUnitary]
  have hPr := ancillaProj_isOrthogonalProjector (ι := ι) a₀
  have hAnorm : ‖A‖ ≤ 1 := by
    rw [← hUblock]
    exact (l2_opNorm_topLeftBlock_le a₀ U).trans (l2_opNorm_le_one_of_mem_unitaryGroup hUunit)
  set H : Matrix ι ι ℂ := Aᴴ * A
  have hHpos : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : H.IsHermitian := hHpos.isHermitian
  have honb : ∀ k : ι,
      ((1 / 2 : ℂ) • (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
        topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ)))) *ᵥ
          (hH.eigenvectorBasis k).ofLp =
        svPolyOdd P A *ᵥ (hH.eigenvectorBasis k).ofLp := by
    intro k
    set v : ι → ℂ := (hH.eigenvectorBasis k).ofLp
    set lam : ℝ := hH.eigenvalues k
    have hlam0 : 0 ≤ lam := hHpos.eigenvalues_nonneg k
    have hlam1 : lam ≤ 1 := by
      have h1 : ‖hH.eigenvalues k‖ ≤ ‖hH.eigenvalues‖ := norm_le_pi_norm hH.eigenvalues k
      rw [Real.norm_eq_abs, abs_of_nonneg hlam0, ← hH.l2_opNorm_eq_norm_eigenvalues] at h1
      have hHn : ‖H‖ ≤ 1 := by
        calc ‖Aᴴ * A‖ ≤ ‖Aᴴ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖A‖ * ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ 1 * 1 := mul_le_mul hAnorm hAnorm (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact h1.trans hHn
    set σ : ℝ := Real.sqrt lam
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg lam
    have hσ1 : σ ≤ 1 := Real.sqrt_le_one.mpr hlam1
    have hσ2 : σ ^ 2 = lam := Real.sq_sqrt hlam0
    have hHv : H *ᵥ v = (lam : ℂ) • v := by
      ext j
      have := congrFun (hH.mulVec_eigenvectorBasis k) j
      simpa only [v, lam, Pi.smul_apply, smul_eq_mul, Complex.real_smul] using this
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have h1 := hH.eigenvectorBasis.orthonormal.1 k
      have hsq : (star v ⬝ᵥ v).re = ‖hH.eigenvectorBasis k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, v]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have him : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
      apply Complex.ext
      · rw [hsq, h1]; simp
      · rw [him]; simp
    by_cases hσ_zero : σ = 0
    · have hAv0 : A *ᵥ v = 0 := by
        refine vec_eq_zero_of_star_dot_self ?_
        calc star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
            = star v ⬝ᵥ (H *ᵥ v) := by
              rw [star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
          _ = (lam : ℂ) * (star v ⬝ᵥ v) := by rw [hHv, dotProduct_smul, smul_eq_mul]
          _ = 0 := by rw [← hσ2, hσ_zero]; simp
      have hRHS : svPolyOdd P A *ᵥ v = 0 := by
        unfold svPolyOdd
        rw [← mulVec_mulVec, aeval_mulVec_of_eigenvector hHv, mulVec_smul, hAv0, smul_zero]
      have hUv0 : ancillaProj a₀ *ᵥ (U *ᵥ embedAnc a₀ v) = 0 := by
        rw [ancillaProj_mulVec_mulVec_embedAnc, hUblock, hAv0]
        ext ⟨a, i⟩; simp [embedAnc]
      have hLHS0 : ∀ Φ : Fin (d + 1) → ℝ,
          topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ) *ᵥ v = 0 := by
        intro Φ
        have hEmb := (qsvtSeq_mulVec_zero hUunit
          (ancillaProj_mulVec_embedAnc a₀ v) hUv0 d Φ).2 hd
        rw [ancillaProj_mulVec_mulVec_embedAnc] at hEmb
        ext i; have hci := congrFun hEmb (a₀, i); simpa [embedAnc] using hci
      rw [hRHS, smul_mulVec, add_mulVec, hLHS0 Ψ, hLHS0 (-Ψ), add_zero, smul_zero]
    · have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_zero
      let w : ι → ℂ := (σ : ℂ)⁻¹ • (A *ᵥ v)
      have hAw : A *ᵥ v = (σ : ℂ) • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hσc]
      have hAhw : Aᴴ *ᵥ w = (σ : ℂ) • v := by
        simp only [w, mulVec_smul, mulVec_mulVec]
        change (σ : ℂ)⁻¹ • (H *ᵥ v) = (σ : ℂ) • v
        rw [hHv, ← hσ2, Complex.ofReal_pow, smul_smul, sq, ← mul_assoc,
          inv_mul_cancel₀ hσc, one_mul]
      have hw_dot : star w ⬝ᵥ w = 1 := by
        calc star w ⬝ᵥ w
            = star (σ : ℂ)⁻¹ * (σ : ℂ)⁻¹ * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
              simp [w, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
          _ = ((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) * (star v ⬝ᵥ (H *ᵥ v)) := by
              rw [star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
              simp [H, Complex.conj_ofReal]
          _ = ((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) * ((σ : ℂ) ^ 2 * 1) := by
              rw [hHv, dotProduct_smul, smul_eq_mul, hv_dot, ← hσ2, Complex.ofReal_pow]
          _ = 1 := by field_simp [hσc]
      have hRHS : svPolyOdd P A *ᵥ v = ((P.eval σ : ℝ) : ℂ) • w := by
        unfold svPolyOdd
        rw [← mulVec_mulVec, aeval_mulVec_of_eigenvector hHv, mulVec_smul, hAw, smul_smul]
        have hodd_ev : (oddHalfPoly P).eval lam * σ = P.eval σ := by
          have hcomp := congrArg (Polynomial.eval σ) (oddHalfPoly_comp_sq hodd)
          simp only [eval_mul, eval_X, Polynomial.eval_comp, eval_pow, hσ2] at hcomp
          linarith
        rw [← Complex.ofReal_mul, hodd_ev]
      have hdot_emb : star (embedAnc a₀ v) ⬝ᵥ embedAnc a₀ v =
          star (embedAnc a₀ w) ⬝ᵥ embedAnc a₀ w := by
        have h1 : ∀ u : ι → ℂ, star (embedAnc a₀ u) ⬝ᵥ embedAnc a₀ u = star u ⬝ᵥ u := by
          intro u
          simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, embedAnc]
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
          · simp
        rw [h1 v, h1 w, hv_dot, hw_dot]
      have hUv_emb : ancillaProj a₀ *ᵥ (U *ᵥ embedAnc a₀ v) = (σ : ℂ) • embedAnc a₀ w := by
        rw [ancillaProj_mulVec_mulVec_embedAnc, hUblock, hAw]
        ext ⟨a, i⟩; by_cases ha : a = a₀ <;> simp [embedAnc, ha]
      have hUhw_emb : ancillaProj a₀ *ᵥ (Uᴴ *ᵥ embedAnc a₀ w) = (σ : ℂ) • embedAnc a₀ v := by
        have htopUh : topLeftBlock a₀ Uᴴ = Aᴴ := by
          ext i j; simp [topLeftBlock_apply, conjTranspose_apply, ← hUblock]
        rw [ancillaProj_mulVec_mulVec_embedAnc, htopUh, hAhw]
        ext ⟨a, i⟩; by_cases ha : a = a₀ <;> simp [embedAnc, ha]
      have hLHS_seq : ∀ Φ : Fin (d + 1) → ℝ,
          topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ) *ᵥ v =
            (qspRSeq d Φ σ 0 0) • w := by
        intro Φ
        have hEmb := (qsvtSeq_mulVec_triplet hUunit hPr hPr ⟨by linarith, hσ1⟩
          (ancillaProj_mulVec_embedAnc a₀ v) (ancillaProj_mulVec_embedAnc a₀ w)
          hdot_emb hUv_emb hUhw_emb d Φ).2 hd
        rw [ancillaProj_mulVec_mulVec_embedAnc] at hEmb
        ext i; have hci := congrFun hEmb (a₀, i); simpa [embedAnc] using hci
      rw [hRHS, smul_mulVec, add_mulVec, hLHS_seq Ψ, hLHS_seq (-Ψ), ← add_smul, smul_smul]
      have hmid := hΨ σ ⟨by linarith, hσ1⟩
      rw [show (1 / 2 : ℂ) * (qspRSeq d Ψ σ 0 0 + qspRSeq d (-Ψ) σ 0 0) =
        (qspRSeq d Ψ σ 0 0 + qspRSeq d (-Ψ) σ 0 0) / 2 by ring, hmid]
  ext i j
  have hvec : ∀ x : EuclideanSpace ℂ ι,
      ((1 / 2 : ℂ) • (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
        topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ)))) *ᵥ x.ofLp =
      svPolyOdd P A *ᵥ x.ofLp := by
    intro x
    have hx := hH.eigenvectorBasis.sum_repr' x
    have hx_ofLp : x.ofLp = ∑ k : ι,
        (inner ℂ (hH.eigenvectorBasis k) x) • (hH.eigenvectorBasis k).ofLp := by
      have := congrArg WithLp.ofLp hx
      simpa using this.symm
    rw [hx_ofLp, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [mulVec_smul, mulVec_smul, honb k]
  have hej := congrFun (hvec (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i
  simpa [mulVec, dotProduct, Pi.single_apply] using hej

/-- **QSVT Theorem 17 (Exact Odd Singular Value Transformation)**:
for any exact block encoding `U` of `A` and any odd real polynomial `P` of degree `≤ d` (with `d`
odd) satisfying `|P(x)| ≤ 1` on `[-1, 1]`, there exists a phase sequence `Ψ : Fin (d + 1) → ℝ`
such that `qsvtRealUnitary a₀ U d Ψ` is an exact block encoding of `svPolyOdd P A`. -/
theorem qsvt_exact_odd {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {A : Matrix ι ι ℂ} {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : IsExactBlockEncoding a₀ A U) {d : ℕ} (hd : Odd d)
    {P : ℝ[X]} (hdeg : P.natDegree ≤ d) (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ∃ Ψ : Fin (d + 1) → ℝ,
      IsExactBlockEncoding (false, a₀) (svPolyOdd P A) (qsvtRealUnitary a₀ U d Ψ) := by
  have hpar : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x := fun x ↦ by
    rw [hd.neg_one_pow, neg_one_mul, hodd x]
  obtain ⟨Ψ, hΨ⟩ := qsp_real_poly_reflection hdeg hpar hbdd
  exact ⟨Ψ, qsvt_exact_odd_of_phases hU hd hodd fun x hx ↦ (hΨ x hx).1⟩

end Papers.arxiv_2407_11744
