module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
public import Papers.arxiv_2405_19713.Numerical
public import Papers.arxiv_2405_19713.PowerSeries
public import Papers.arxiv_2405_19713.SchurReorder
public import PaperLib.Analysis.EquiangularTightFrame.Basic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Source Formalization Notes

Compiling formal counterexamples on canonical matrix carriers establishing all compiled
discrepancies identified in `arXiv.tex` (`arXiv:2405.19713v2`),
under standard Lean axioms:

1. `counterexample_norlund_regularity` and `not_cor_norlund_literal`: non-commuting positive
   definite Nörlund weights satisfying `NorlundWeight P` for which a conventionally convergent
   matrix series fails to be Nörlund summable (disproving Corollary 3.3 `cor:norlund`,
   `arXiv.tex:333–353`, as literally stated without commutativity).
2. `counterexample_lemma_abel_jordan_from_one` and `counterexample_lemma_abel_jordan_entry`: the
   `k = 1`-indexed Neumann series for the `1 × 1` zero Jordan block converges in the Abel sense
   to `0`, not `(I - J)⁻¹ = I`, and the `(0, 1)` entry of `(I - J_{1/2})⁻¹` for `d = 2` equals
   `(1 - 1/2)⁻¹ ^ 2 = 4` rather than `(1 - 1/2)⁻¹ ^ (2 - 1) = 2` (disproving the literal
   `k = 1` formulation and displayed upper-right entry of Lemma 4.6, `arXiv.tex:771–796`).
3. `counterexample_hadamard_l2OpNorm`, `counterexample_mixedBlock_l2OpNorm_bound`,
   `counterexample_kahan_eq6_5_scalar`, `counterexample_kahan_eq6_5_asymptotic`, and
   `counterexample_kahan_eq6_5_l2OpNorm`: spectral-norm and standard floating-point `(5.1)`
   counterexamples (with exact zero/cancellation arithmetic) to Eq. (6.4) (`eq:Hadamard`,
   `arXiv.tex:1103`), Eq. (6.5) (`eq:compensated_bound`, `arXiv.tex:1165–1170`) and its
   `L2Operator` norm bound, and the `√d`-free Corollary 6.1 bound (`arXiv.tex:1192–1204`).
4. `counterexample_pade_eq7_4_remainder` and `counterexample_pade_system_upper_bound`: explicit
   discrepancies in Section 7 Padé approximation (`arXiv.tex:1258–1274`) — the omitted
   `+ O(X^{m+n+1})` remainder in Eq. (7.4) (`eq:pade`, `arXiv.tex:1258–1261`) and the upper
   index `k = m+1, ..., n` instead of `k = m+1, ..., m+n` in Eq. (7.5) (`eq:pade-system`,
   `arXiv.tex:1268–1274`).
5. `counterexample_schur_clustered_condition_ii`: for `X = I₂` and any `δ > 0`, no unitary Schur
   partition simultaneously satisfies `δ`-separation of distinct diagonal blocks and the strict
   distinct-eigenvalue Condition `(ii)` of `arXiv.tex:1322` (`μ ≠ λ`).

## Formalization notes

See `Papers/arxiv_2405_19713/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Counterexample to Corollary 3.3 (Regularity of Matrix Nörlund Means) -/

section NorlundCounterexample

private noncomputable def ceA (r : ℕ) : ℝ :=
  Real.sqrt (r + 1 : ℝ)

private noncomputable def ceB (r : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (ceA r)

private def ceSgn (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 else -1

private lemma ceA_ge_one (r : ℕ) : 1 ≤ ceA r := by
  have h : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [ceA]
  exact h1.le.trans (Real.sqrt_le_sqrt h)

private lemma ceA_pos (r : ℕ) : 0 < ceA r :=
  lt_of_lt_of_le zero_lt_one (ceA_ge_one r)

private lemma ceA_sq (r : ℕ) : ceA r ^ 2 = (r : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

private lemma ceB_nonneg (r : ℕ) : 0 ≤ ceB r := by
  unfold ceB
  positivity

private lemma ceB_sq (r : ℕ) : ceB r ^ 2 = (1 / 4 : ℝ) * ceA r := by
  unfold ceB
  rw [mul_pow, Real.sq_sqrt (ceA_pos r).le]
  norm_num

private lemma ceSgn_sq (k : ℕ) : ceSgn k ^ 2 = 1 := by
  unfold ceSgn
  split_ifs <;> norm_num

private lemma abs_ceSgn (k : ℕ) : |ceSgn k| = 1 := by
  unfold ceSgn
  split_ifs <;> norm_num

private noncomputable def ceWeight (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then ((ceA (k / 2) : ℝ) : ℂ)
    else if i = 1 ∧ j = 1 then 1
    else ((ceSgn k * ceB (k / 2) : ℝ) : ℂ)

private lemma ceWeight_apply_00 (k : ℕ) : ceWeight k 0 0 = ((ceA (k / 2) : ℝ) : ℂ) := by
  simp [ceWeight]

private lemma ceWeight_apply_11 (k : ℕ) : ceWeight k 1 1 = 1 := by
  simp [ceWeight]

private lemma ceWeight_apply_01 (k : ℕ) :
    ceWeight k 0 1 = ((ceSgn k * ceB (k / 2) : ℝ) : ℂ) := by
  simp [ceWeight]

private lemma ceWeight_apply_10 (k : ℕ) :
    ceWeight k 1 0 = ((ceSgn k * ceB (k / 2) : ℝ) : ℂ) := by
  simp [ceWeight]

private lemma ceWeight_isHermitian (k : ℕ) : (ceWeight k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ceWeight]

private lemma star_dotProduct_ceWeight_im (k : ℕ) (x : Fin 2 → ℂ) :
    (star x ⬝ᵥ (ceWeight k *ᵥ x)).im = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ceWeight_apply_00, ceWeight_apply_01,
    ceWeight_apply_10, ceWeight_apply_11]
  simp [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma star_dotProduct_ceWeight_re_ge (k : ℕ) (x : Fin 2 → ℂ) :
    (1 / 2 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ (star x ⬝ᵥ (ceWeight k *ᵥ x)).re := by
  have hre : (star x ⬝ᵥ (ceWeight k *ᵥ x)).re =
      ceA (k / 2) * ‖x 0‖ ^ 2 +
        2 * ceSgn k * ceB (k / 2) * (star (x 0) * x 1).re + ‖x 1‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ceWeight_apply_00, ceWeight_apply_01,
      ceWeight_apply_10, ceWeight_apply_11, Pi.star_apply, mul_add, one_mul]
    have h00 : (star (x 0) * ((ceA (k / 2) : ℂ) * x 0)).re = ceA (k / 2) * ‖x 0‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have h11 : (star (x 1) * x 1).re = ‖x 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have h01 : (star (x 0) * (((ceSgn k * ceB (k / 2) : ℝ) : ℂ) * x 1) +
        star (x 1) * (((ceSgn k * ceB (k / 2) : ℝ) : ℂ) * x 0)).re =
        2 * ceSgn k * ceB (k / 2) * (star (x 0) * x 1).re := by
      simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp only [Complex.add_re] at h01 ⊢
    linarith [h00, h11, h01]
  have hcross : |2 * ceSgn k * ceB (k / 2) * (star (x 0) * x 1).re| ≤
      (1 / 2 : ℝ) * (ceA (k / 2) * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
    have h2 : |(star (x 0) * x 1).re| ≤ ‖x 0‖ * ‖x 1‖ := by
      calc |(star (x 0) * x 1).re| ≤ ‖star (x 0) * x 1‖ := Complex.abs_re_le_norm _
        _ = ‖x 0‖ * ‖x 1‖ := by rw [norm_mul, norm_star]
    have h3 : 2 * (Real.sqrt (ceA (k / 2)) * ‖x 0‖) * ‖x 1‖ ≤
        (Real.sqrt (ceA (k / 2)) * ‖x 0‖) ^ 2 + ‖x 1‖ ^ 2 :=
      two_mul_le_add_sq _ _
    have h4 : (Real.sqrt (ceA (k / 2)) * ‖x 0‖) ^ 2 = ceA (k / 2) * ‖x 0‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (ceA_pos (k / 2)).le]
    have h5 : |2 * ceSgn k * ceB (k / 2) * (star (x 0) * x 1).re| ≤
        Real.sqrt (ceA (k / 2)) * ‖x 0‖ * ‖x 1‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_ceSgn, abs_of_nonneg (ceB_nonneg (k / 2))]
      have hB2 : 2 * 1 * ceB (k / 2) = Real.sqrt (ceA (k / 2)) := by
        unfold ceB
        ring
      rw [hB2, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    linarith
  have hneg : -(2 * ceSgn k * ceB (k / 2) * (star (x 0) * x 1).re) ≤
      |2 * ceSgn k * ceB (k / 2) * (star (x 0) * x 1).re| := neg_le_abs _
  have ha1 : (1 / 2 : ℝ) * ‖x 0‖ ^ 2 ≤ (1 / 2 : ℝ) * ceA (k / 2) * ‖x 0‖ ^ 2 := by
    have := ceA_ge_one (k / 2)
    nlinarith [sq_nonneg ‖x 0‖]
  linarith

private lemma ceWeight_posDef (k : ℕ) : (ceWeight k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨ceWeight_isHermitian k, fun x hx ↦ ?_⟩
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im]
  refine ⟨?_, (star_dotProduct_ceWeight_im k x).symm⟩
  have hge := star_dotProduct_ceWeight_re_ge k x
  have hpos : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    have h1 : ‖x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    apply hx
    ext i
    fin_cases i
    · exact norm_eq_zero.mp h0
    · exact norm_eq_zero.mp h1
  linarith

private noncomputable def ceQ (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j ∈ Finset.range (n + 1), ceWeight j

private lemma ceQ_posDef (n : ℕ) : (ceQ n).PosDef := by
  induction n with
  | zero => simpa [ceQ] using ceWeight_posDef 0
  | succ n ih =>
    rw [ceQ, Finset.sum_range_succ]
    exact ih.add (ceWeight_posDef (n + 1))

private lemma ceWeight_pair (m : ℕ) :
    ceWeight (2 * m) + ceWeight (2 * m + 1) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((2 * ceA m : ℝ) : ℂ) else 2) := by
  ext i j
  have h2m_div : (2 * m) / 2 = m := by omega
  have h2m_mod : (2 * m) % 2 = 0 := by omega
  have h2m1_div : (2 * m + 1) / 2 = m := by omega
  have h2m1_mod : (2 * m + 1) % 2 = 1 := by omega
  fin_cases i <;> fin_cases j <;>
    simp [ceWeight, ceSgn, h2m_div, h2m_mod, h2m1_div, h2m1_mod] <;>
    ring

private noncomputable def ceDiagA (N : ℕ) : ℝ :=
  2 * ∑ m ∈ Finset.range (N + 1), ceA m

private lemma ceDiagA_ge (N : ℕ) : 2 * ((N : ℝ) + 1) ≤ ceDiagA N := by
  unfold ceDiagA
  have hsum : ((N : ℝ) + 1) ≤ ∑ m ∈ Finset.range (N + 1), ceA m := by
    calc ((N : ℝ) + 1) = ∑ _m ∈ Finset.range (N + 1), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; ring
      _ ≤ ∑ m ∈ Finset.range (N + 1), ceA m :=
          Finset.sum_le_sum fun m _ ↦ ceA_ge_one m
  linarith

private lemma ceQ_odd (N : ℕ) :
    ceQ (2 * N + 1) =
      Matrix.diagonal (fun i : Fin 2 ↦
        if i = 0 then ((ceDiagA N : ℝ) : ℂ) else ((2 * ((N : ℝ) + 1) : ℝ) : ℂ)) := by
  induction N with
  | zero =>
    have h0 : ceQ (2 * 0 + 1) = ceWeight (2 * 0) + ceWeight (2 * 0 + 1) := by
      simp [ceQ, Finset.sum_range_succ]
    rw [h0, ceWeight_pair 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceDiagA]
  | succ N ih =>
    have hsplit : ceQ (2 * (N + 1) + 1) =
        ceQ (2 * N + 1) + (ceWeight (2 * (N + 1)) + ceWeight (2 * (N + 1) + 1)) := by
      unfold ceQ
      rw [show 2 * (N + 1) + 1 + 1 = (2 * N + 1 + 1) + 2 from by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show 2 * N + 1 + 1 = 2 * (N + 1) from by omega]
      abel
    rw [hsplit, ih, ceWeight_pair (N + 1), Matrix.diagonal_add]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ceDiagA, Finset.sum_range_succ] <;> ring

private lemma ceQ_odd_inv (N : ℕ) :
    (ceQ (2 * N + 1))⁻¹ =
      Matrix.diagonal (fun i : Fin 2 ↦
        if i = 0 then (((ceDiagA N)⁻¹ : ℝ) : ℂ)
        else (((2 * ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [ceQ_odd, Matrix.diagonal_mul_diagonal]
  have hA : ceDiagA N ≠ 0 := by linarith [ceDiagA_ge N, Nat.cast_nonneg (α := ℝ) N]
  have hB : (2 * ((N : ℝ) + 1)) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j
  · change ((ceDiagA N : ℝ) : ℂ) * (((ceDiagA N)⁻¹ : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hA, Complex.ofReal_one]
  · simp
  · simp
  · change ((2 * ((N : ℝ) + 1) : ℝ) : ℂ) * (((2 * ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hB, Complex.ofReal_one]

private lemma star_dotProduct_ceQ_re_ge (n : ℕ) (hn : 2 ≤ n) (x : Fin 2 → ℂ) :
    ((n / 2 : ℕ) + 1 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ (star x ⬝ᵥ (ceQ n *ᵥ x)).re := by
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rcases Nat.even_or_odd' n with ⟨r, hr | hr⟩
  · subst hr
    have hr1 : 1 ≤ r := by omega
    have hsplit : ceQ (2 * r) = ceQ (2 * (r - 1) + 1) + ceWeight (2 * r) := by
      unfold ceQ
      rw [show 2 * r + 1 = (2 * (r - 1) + 1 + 1) + 1 from by omega, Finset.sum_range_succ]
      have heq : 2 * (r - 1) + 1 + 1 = 2 * r := by omega
      rw [heq]
    rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_re, ceQ_odd]
    have h1 : 2 * ((r - 1 : ℕ) + 1 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤
        (star x ⬝ᵥ (Matrix.diagonal (fun i : Fin 2 ↦
          if i = 0 then ((ceDiagA (r - 1) : ℝ) : ℂ)
          else ((2 * ((r - 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ)) *ᵥ x)).re := by
      have hre : (star x ⬝ᵥ (Matrix.diagonal (fun i : Fin 2 ↦
          if i = 0 then ((ceDiagA (r - 1) : ℝ) : ℂ)
          else ((2 * ((r - 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ)) *ᵥ x)).re =
          ceDiagA (r - 1) * ‖x 0‖ ^ 2 + 2 * ((r - 1 : ℕ) + 1 : ℝ) * ‖x 1‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
          ↓reduceIte, h10]
        have h0 : (star (x 0) * (((ceDiagA (r - 1) : ℝ) : ℂ) * x 0)).re =
            ceDiagA (r - 1) * ‖x 0‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        have h1' : (star (x 1) * (((2 * ((r - 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) * x 1)).re =
            2 * ((r - 1 : ℕ) + 1 : ℝ) * ‖x 1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        simp only [Complex.add_re]
        linarith [h0, h1']
      rw [hre]
      have hA := ceDiagA_ge (r - 1)
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    have h2 : 0 ≤ (star x ⬝ᵥ (ceWeight (2 * r) *ᵥ x)).re := by
      have := star_dotProduct_ceWeight_re_ge (2 * r) x
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by positivity
      linarith
    have h3 : (((2 * r) / 2 : ℕ) + 1 : ℝ) ≤ 2 * ((r - 1 : ℕ) + 1 : ℝ) := by
      have hdiv : (2 * r) / 2 = r := by omega
      rw [hdiv]
      have hsub : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
        have := Nat.sub_add_cancel hr1
        exact_mod_cast this
      rw [hsub]
      have hr_cast : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  · subst hr
    rw [ceQ_odd]
    have hre : (star x ⬝ᵥ (Matrix.diagonal (fun i : Fin 2 ↦
        if i = 0 then ((ceDiagA r : ℝ) : ℂ)
        else ((2 * ((r : ℝ) + 1) : ℝ) : ℂ)) *ᵥ x)).re =
        ceDiagA r * ‖x 0‖ ^ 2 + 2 * ((r : ℝ) + 1) * ‖x 1‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
        ↓reduceIte, h10]
      have h0 : (star (x 0) * (((ceDiagA r : ℝ) : ℂ) * x 0)).re =
          ceDiagA r * ‖x 0‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have h1' : (star (x 1) * (((2 * ((r : ℝ) + 1) : ℝ) : ℂ) * x 1)).re =
          2 * ((r : ℝ) + 1) * ‖x 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      simp only [Complex.add_re]
      linarith [h0, h1']
    rw [hre]
    have hA := ceDiagA_ge r
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, Nat.cast_nonneg (α := ℝ) r]

private lemma l2OpNorm_ceQ_inv_le (n : ℕ) (hn : 2 ≤ n) :
    ‖(ceQ n)⁻¹‖ ≤ (((n / 2 : ℕ) + 1 : ℝ))⁻¹ := by
  let c : ℝ := (n / 2 : ℕ) + 1
  have hc : 0 < c := by positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let y : EuclideanSpace ℂ (Fin 2) := (ceQ n)⁻¹.toEuclideanLin x
  change ‖y‖ ≤ c⁻¹ * ‖x‖
  have hdet : IsUnit (ceQ n).det := (Matrix.isUnit_iff_isUnit_det _).mp (ceQ_posDef n).isUnit
  have hQx : ceQ n *ᵥ y.ofLp = x.ofLp := by
    change ceQ n *ᵥ ((ceQ n)⁻¹ *ᵥ x.ofLp) = x.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hnorm_y : ‖y‖ ^ 2 = ‖y.ofLp 0‖ ^ 2 + ‖y.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hquad := star_dotProduct_ceQ_re_ge n hn y.ofLp
  rw [hQx, ← hnorm_y] at hquad
  have hinner : (star y.ofLp ⬝ᵥ x.ofLp).re ≤ ‖y‖ * ‖x‖ := by
    have h2 : star y.ofLp ⬝ᵥ x.ofLp = inner ℂ y x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    calc (star y.ofLp ⬝ᵥ x.ofLp).re
        ≤ ‖star y.ofLp ⬝ᵥ x.ofLp‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ‖inner ℂ y x‖ := by rw [h2]
      _ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
  have hsq : c * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := hquad.trans hinner
  by_cases hy : ‖y‖ = 0
  · rw [hy]
    positivity
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have hmul : c * ‖y‖ ≤ ‖x‖ := by nlinarith
    calc ‖y‖ = c⁻¹ * (c * ‖y‖) := by field_simp
      _ ≤ c⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma l2OpNorm_ceWeight_le (k : ℕ) :
    ‖ceWeight k‖ ≤ 2 * Real.sqrt ((k / 2 : ℕ) + 1 : ℝ) := by
  refine (l2OpNorm_le_frobeniusNorm (ceWeight k)).trans ?_
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (by positivity)).mp ?_
  rw [frobeniusNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, ceWeight_apply_00, ceWeight_apply_01, ceWeight_apply_10,
    ceWeight_apply_11, norm_one, one_pow]
  have hn0 : ‖((ceA (k / 2) : ℝ) : ℂ)‖ ^ 2 = ((k / 2 : ℕ) : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ceA_pos (k / 2)).le, ceA_sq]
  have hns : ‖((ceSgn k * ceB (k / 2) : ℝ) : ℂ)‖ ^ 2 = (1 / 4 : ℝ) * ceA (k / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ceSgn_sq, one_mul, ceB_sq]
  rw [hn0, hns]
  have hle : ceA (k / 2) ≤ ((k / 2 : ℕ) : ℝ) + 1 := by
    calc ceA (k / 2) ≤ ceA (k / 2) ^ 2 := by nlinarith [ceA_ge_one (k / 2)]
      _ = ((k / 2 : ℕ) : ℝ) + 1 := ceA_sq (k / 2)
  linarith [Nat.cast_nonneg (α := ℝ) (k / 2)]

private lemma ceWeight_norlundWeight : NorlundWeight ceWeight := by
  rw [norlundWeight_iff]
  refine ⟨ceWeight_posDef, ?_⟩
  have hbound : Tendsto (fun k : ℕ ↦ 2 / Real.sqrt ((k / 2 : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt ((k / 2 : ℕ) + 1 : ℝ)) atTop atTop := by
      refine Filter.Tendsto.comp Real.tendsto_sqrt_atTop ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt b
      refine ⟨2 * N, fun k hk ↦ ?_⟩
      have hdiv : N ≤ k / 2 := by omega
      have h1 : b < ((k / 2 : ℕ) : ℝ) + 1 := by
        have : (N : ℝ) ≤ (k / 2 : ℕ) := by exact_mod_cast hdiv
        linarith
      exact h1.le
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hsqrt.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  rw [eventually_atTop]
  refine ⟨2, fun k hk ↦ ?_⟩
  change ‖(ceQ k)⁻¹‖ * ‖ceWeight k‖ ≤ _
  have h1 := l2OpNorm_ceQ_inv_le k hk
  have h2 := l2OpNorm_ceWeight_le k
  have hmul : ‖(ceQ k)⁻¹‖ * ‖ceWeight k‖ ≤
      (((k / 2 : ℕ) + 1 : ℝ))⁻¹ * (2 * Real.sqrt ((k / 2 : ℕ) + 1 : ℝ)) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  refine hmul.trans_eq ?_
  have hpos : 0 < Real.sqrt ((k / 2 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt ((k / 2 : ℕ) + 1 : ℝ) ^ 2 = ((k / 2 : ℕ) : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  calc (((k / 2 : ℕ) + 1 : ℝ))⁻¹ * (2 * Real.sqrt ((k / 2 : ℕ) + 1 : ℝ))
      = (Real.sqrt ((k / 2 : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (2 * Real.sqrt ((k / 2 : ℕ) + 1 : ℝ)) := by
          rw [hsq]
    _ = 2 / Real.sqrt ((k / 2 : ℕ) + 1 : ℝ) := by
          field_simp

private noncomputable def ceSeqS (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / Real.sqrt (Real.sqrt (Real.sqrt (k + 1 : ℝ)))

private noncomputable def ceMatS (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ceSeqS k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private noncomputable def ceSeriesA : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ceMatS 0
  | k + 1 => ceMatS (k + 1) - ceMatS k

private lemma partialSum_ceSeriesA (n : ℕ) : partialSum ceSeriesA n = ceMatS n := by
  induction n with
  | zero => simp [partialSum_zero, ceSeriesA]
  | succ n ih =>
    rw [partialSum_succ, ih, ceSeriesA]
    abel

private lemma ceSeriesA_convSummable : ConvSummable ceSeriesA 0 := by
  rw [convSummable_iff]
  have hS_eq : partialSum ceSeriesA = ceMatS := funext partialSum_ceSeriesA
  rw [hS_eq]
  have hsqrt3 : Tendsto (fun k : ℕ ↦ Real.sqrt (Real.sqrt (Real.sqrt (k + 1 : ℝ))))
      atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp ?_))
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hnorm : Tendsto (fun k : ℕ ↦ ‖ceSeqS k‖) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ‖ceSeqS k‖) =
        fun k : ℕ ↦ (Real.sqrt (Real.sqrt (Real.sqrt (k + 1 : ℝ))))⁻¹ := by
      ext k
      rw [Real.norm_eq_abs, ceSeqS, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Real.sqrt_nonneg _), one_div]
    rw [heq]
    exact hsqrt3.inv_tendsto_atTop
  have hs0 : Tendsto ceSeqS atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsc : Tendsto (fun k : ℕ ↦ ((ceSeqS k : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hs0
  have hmat : Tendsto (fun k : ℕ ↦ ((ceSeqS k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      atTop (𝓝 ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) :=
    hsc.smul tendsto_const_nhds
  rw [zero_smul] at hmat
  exact hmat

private lemma ceTerm_nonneg (N k : ℕ) (hk : k ∈ Finset.range (2 * N + 2)) :
    0 ≤ -(ceSeqS k * (ceSgn (2 * N + 1 - k) * ceB ((2 * N + 1 - k) / 2))) := by
  have hk_le : k ≤ 2 * N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdenom_pos : 0 < Real.sqrt (Real.sqrt (Real.sqrt (k + 1 : ℝ))) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hB_nn := ceB_nonneg ((2 * N + 1 - k) / 2)
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hmod : (2 * N + 1 - 2 * j) % 2 = 1 := by omega
    have hsgn : ceSgn (2 * N + 1 - 2 * j) = -1 := by simp [ceSgn, hmod]
    have hpow : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    rw [hsgn, ceSeqS, hpow]
    simp only [neg_mul, one_mul, mul_neg, neg_neg]
    positivity
  · have hmod : (2 * N + 1 - (2 * j + 1)) % 2 = 0 := by omega
    have hsgn : ceSgn (2 * N + 1 - (2 * j + 1)) = 1 := by simp only [ceSgn, hmod, ↓reduceIte]
    have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hsgn, ceSeqS, hpow]
    simp only [one_mul, neg_div, neg_mul, neg_neg]
    positivity

private lemma norlundMean_ce_10_bound (N : ℕ) :
    (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) ≤
      -(norlundMean ceWeight ceSeriesA (2 * N + 1) 1 0).re := by
  rw [norlundMean_def]
  change (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) ≤
    -(((ceQ (2 * N + 1))⁻¹ *
      ∑ k ∈ Finset.range (2 * N + 1 + 1),
        ceWeight (2 * N + 1 - k) * partialSum ceSeriesA k) 1 0).re
  rw [ceQ_odd_inv]
  have hmul :
      ((Matrix.diagonal (fun i : Fin 2 ↦
        if i = 0 then (((ceDiagA N)⁻¹ : ℝ) : ℂ) else (((2 * ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ))) *
        ∑ k ∈ Finset.range (2 * N + 1 + 1), ceWeight (2 * N + 1 - k) * partialSum ceSeriesA k) 1 0 =
      (((2 * ((N : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (2 * N + 2),
          ((ceSeqS k * (ceSgn (2 * N + 1 - k) * ceB ((2 * N + 1 - k) / 2)) : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul, Matrix.sum_apply]
    simp only [show ((1 : Fin 2) = 0) ↔ False from by decide, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialSum_ceSeriesA, ceMatS, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul, ceWeight_apply_10]
    push_cast
    ring
  rw [hmul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_neg,
    ← Finset.sum_neg_distrib]
  let u : ℕ → ℝ := fun k ↦ -(ceSeqS k * (ceSgn (2 * N + 1 - k) * ceB ((2 * N + 1 - k) / 2)))
  have hu_ge : ∀ j ∈ Finset.range (N / 2 + 1),
      (1 / 4 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) ≤ u (2 * j) := by
    intro j hj
    have hj_le : j ≤ N / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2j_le : 2 * j ≤ N := by omega
    have hmod : (2 * N + 1 - 2 * j) % 2 = 1 := by omega
    have hdiv : (2 * N + 1 - 2 * j) / 2 = N - j := by omega
    have hsgn : ceSgn (2 * N + 1 - 2 * j) = -1 := by simp [ceSgn, hmod]
    have hpow : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have hu_eq : u (2 * j) = ceB (N - j) / Real.sqrt (Real.sqrt (Real.sqrt (2 * j + 1 : ℝ))) := by
      simp [u, ceSeqS, hpow, hsgn, hdiv, div_eq_mul_inv]
      ring
    rw [hu_eq]
    have hNj_ge : ((N : ℝ) + 1) / 16 ≤ ((N - j : ℕ) : ℝ) + 1 := by
      have hj_real : 2 * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2j_le
      have : j ≤ N := by omega
      rw [Nat.cast_sub this]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hB_ge : (1 / 4 : ℝ) * Real.sqrt (Real.sqrt (N + 1 : ℝ)) ≤ ceB (N - j) := by
      have hs : Real.sqrt (Real.sqrt (((N : ℝ) + 1) / 16)) =
          (1 / 2 : ℝ) * Real.sqrt (Real.sqrt (N + 1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.sqrt_mul (by positivity),
          show (16⁻¹ : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by positivity), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]
        ring
      have hle := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hNj_ge)
      rw [hs] at hle
      unfold ceB ceA
      linarith
    have hden_le : Real.sqrt (Real.sqrt (Real.sqrt (2 * j + 1 : ℝ))) ≤
        Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) := by
      refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_))
      have : (2 * j + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ h2j_le
      exact this
    have hden_pos : 0 < Real.sqrt (Real.sqrt (Real.sqrt (2 * j + 1 : ℝ))) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    have hw_pos : 0 < Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    calc (1 / 4 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ)))
        = ((1 / 4 : ℝ) * Real.sqrt (Real.sqrt (N + 1 : ℝ))) /
            Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) := by
          rw [eq_div_iff hw_pos.ne', mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
      _ ≤ ceB (N - j) / Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) :=
          div_le_div_of_nonneg_right hB_ge hw_pos.le
      _ ≤ ceB (N - j) / Real.sqrt (Real.sqrt (Real.sqrt (2 * j + 1 : ℝ))) :=
          div_le_div_of_nonneg_left (ceB_nonneg _) hden_pos hden_le
  have hsum_ge : ∑ j ∈ Finset.range (N / 2 + 1), u (2 * j) ≤
      ∑ k ∈ Finset.range (2 * N + 2), u k := by
    have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b hab ↦ by
      dsimp only at hab; omega
    rw [← Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ ↦ ceTerm_nonneg N k hk)
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    rw [Finset.mem_range] at hj ⊢
    omega
  have hcard : ((N : ℝ) + 1) / 2 ≤ ((N / 2 : ℕ) + 1 : ℝ) := by
    have h1 : N + 1 ≤ 2 * (N / 2 + 1) := by omega
    have h2 : (N : ℝ) + 1 ≤ 2 * ((N / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast h1
    linarith
  have hsum_even : (((N : ℝ) + 1) / 8) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) ≤
      ∑ j ∈ Finset.range (N / 2 + 1), u (2 * j) := by
    have hconst : ∑ _j ∈ Finset.range (N / 2 + 1),
        ((1 / 4 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ)))) ≤
        ∑ j ∈ Finset.range (N / 2 + 1), u (2 * j) :=
      Finset.sum_le_sum hu_ge
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hconst
    have hmul' : (((N : ℝ) + 1) / 8) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) ≤
        ((N / 2 + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ)))) := by
      have hw : 0 ≤ Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))) := Real.sqrt_nonneg _
      push_cast
      nlinarith
    exact hmul'.trans hconst
  have hNpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  calc (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ)))
      = (2 * ((N : ℝ) + 1))⁻¹ *
          ((((N : ℝ) + 1) / 8) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ)))) := by
        field_simp; ring
    _ ≤ (2 * ((N : ℝ) + 1))⁻¹ * ∑ k ∈ Finset.range (2 * N + 2), u k :=
        mul_le_mul_of_nonneg_left (hsum_even.trans hsum_ge) (by positivity)

/-- **Counterexample to Corollary 3.3 (`cor:norlund`, `arXiv.tex:333–353`)**:
there exist non-commuting positive definite matrices `P_k` satisfying `NorlundWeight P` and a
conventionally summable matrix series `A` (`ConvSummable A 0`) that is not Nörlund summable to any
matrix limit `S`. -/
theorem counterexample_norlund_regularity :
    ∃ (P A : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      NorlundWeight P ∧ ConvSummable A 0 ∧ ∀ S, ¬ NorlundSummable P A S := by
  refine ⟨ceWeight, ceSeriesA, ceWeight_norlundWeight, ceSeriesA_convSummable, fun S hS ↦ ?_⟩
  rw [norlundSummable_iff] at hS
  have hnorm_lim : Tendsto (fun n ↦ ‖norlundMean ceWeight ceSeriesA n‖) atTop (𝓝 ‖S‖) :=
    hS.norm
  have hodd_lim : Tendsto (fun N ↦ ‖norlundMean ceWeight ceSeriesA (2 * N + 1)‖)
      atTop (𝓝 ‖S‖) :=
    hnorm_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hodd_lim 1 one_pos
  have hsqrt3 : Tendsto (fun N : ℕ ↦ (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (N + 1 : ℝ))))
      atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp ?_))
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hsqrt3) (‖S‖ + 2))
  let N := max N₀ N₁
  have h1 := hN₀ N (le_max_left _ _)
  rw [Real.dist_eq, abs_sub_lt_iff] at h1
  have h2 := hN₁ N (le_max_right _ _)
  have h3 := norlundMean_ce_10_bound N
  have h4 : -(norlundMean ceWeight ceSeriesA (2 * N + 1) 1 0).re ≤
      ‖norlundMean ceWeight ceSeriesA (2 * N + 1)‖ := by
    have ha : -(norlundMean ceWeight ceSeriesA (2 * N + 1) 1 0).re ≤
        ‖norlundMean ceWeight ceSeriesA (2 * N + 1) 1 0‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    exact ha.trans (Matrix.norm_apply_le_l2_opNorm _ 1 0)
  linarith

/-- Explicit universal negation of the literal Corollary 3.3 statement (`cor:norlund`,
`arXiv.tex:333–353`) without commutativity: it is false that every `NorlundWeight P` is
regular on `2 × 2` complex matrices. -/
theorem not_cor_norlund_literal :
    ¬ ∀ (P A : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ),
      NorlundWeight P → ConvSummable A S → NorlundSummable P A S := by
  intro h
  obtain ⟨P, A, hP, hA, hnot⟩ := counterexample_norlund_regularity
  exact hnot 0 (h P A 0 hP hA)

end NorlundCounterexample

/-! ### 2. Counterexample to Lemma 4.6 (`k = 1` Starting Index) -/

/-- **Counterexample to Lemma 4.6 as literally stated (`k = 1`, `arXiv.tex:771–796`, lines 774 &
788)**: for the `1 × 1` Jordan block `J₀ = upperJordanBlock 1 0 = 0`, we have
`0 ∈ closedUnitDisc \ {1}`, `∑_{k=1}^∞ J₀^k` is Abel summable to `0`, and it is not Abel summable
to `(I - J₀)⁻¹ = I`. -/
theorem counterexample_lemma_abel_jordan_from_one :
    (0 : ℂ) ∈ closedUnitDisc \ {1} ∧
      AbelSummableFromOne (fun k ↦ (Matrix.upperJordanBlock 1 (0 : ℂ)) ^ k) 0 ∧
      ¬ AbelSummableFromOne (fun k ↦ (Matrix.upperJordanBlock 1 (0 : ℂ)) ^ k)
        (1 - Matrix.upperJordanBlock 1 (0 : ℂ))⁻¹ := by
  have hJ0 : Matrix.upperJordanBlock 1 (0 : ℂ) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hmem : (0 : ℂ) ∈ closedUnitDisc \ {1} := by
    refine ⟨?_, ?_⟩
    · simp [mem_closedUnitDisc]
    · simp
  have hpow : ∀ x : ℝ, ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 n,
        ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock 1 (0 : ℂ)) ^ k) = 0 := by
    intro x n
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkne : k ≠ 0 := by omega
    rw [hJ0, zero_pow hkne, smul_zero]
  have hconv : ∀ x : ℝ, ConvSummableFromOne
      (fun k ↦ ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock 1 (0 : ℂ)) ^ k) 0 := by
    intro x
    rw [convSummableFromOne_iff]
    simp_rw [hpow x]
    exact tendsto_const_nhds
  have habel0 : AbelSummableFromOne (fun k ↦ (Matrix.upperJordanBlock 1 (0 : ℂ)) ^ k) 0 := by
    rw [abelSummableFromOne_iff]
    refine ⟨fun x _ ↦ ⟨0, hconv x⟩, ?_⟩
    have hlim : (fun x : ℝ ↦ convSumFromOne
        (fun k ↦ ((x ^ k : ℝ) : ℂ) • (Matrix.upperJordanBlock 1 (0 : ℂ)) ^ k)) =
        fun _ ↦ 0 := by
      ext x i j
      rw [(hconv x).convSumFromOne_eq]
    rw [hlim]
    exact tendsto_const_nhds
  refine ⟨hmem, habel0, fun h1 ↦ ?_⟩
  rw [abelSummableFromOne_iff] at h1
  rw [abelSummableFromOne_iff] at habel0
  have heq : (0 : Matrix (Fin 1) (Fin 1) ℂ) = (1 - Matrix.upperJordanBlock 1 (0 : ℂ))⁻¹ :=
    tendsto_nhds_unique habel0.2 h1.2
  rw [hJ0, sub_zero, inv_one] at heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp at h00

/-- **Counterexample to the upper-right entry display in Lemma 4.6 (`arXiv.tex:771–796`, display
`arXiv.tex:789–796`)**: for `d = 2` and `λ = 1 / 2 ∈ closedUnitDisc \ {1}`, the `(0, 1)` entry of
`(I - J_{1/2})⁻¹` equals `(1 - 1/2)⁻¹ ^ 2 = 4`, whereas the displayed matrix in `arXiv.tex:790`
lists `(1 - λ)^{-(d-1)} = (1 - 1/2)⁻¹ ^ 1 = 2` in its upper-right corner. -/
theorem counterexample_lemma_abel_jordan_entry :
    let J := Matrix.upperJordanBlock 2 (1 / 2 : ℂ)
    (1 / 2 : ℂ) ∈ closedUnitDisc \ {1} ∧
      ((1 - J)⁻¹ 0 1) = (1 - (1 / 2 : ℂ))⁻¹ ^ 2 ∧
      ((1 - J)⁻¹ 0 1) ≠ (1 - (1 / 2 : ℂ))⁻¹ ^ (2 - 1) := by
  intro J
  have hmem : (1 / 2 : ℂ) ∈ closedUnitDisc \ {1} := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedUnitDisc]
      norm_num
    · norm_num
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 4], ![0, 2]]
  have hinv : (1 - J)⁻¹ = Minv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Minv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.upperJordanBlock_apply] <;>
      norm_num
  rw [hinv]
  refine ⟨hmem, ?_, ?_⟩
  · simp [Minv]
    norm_num
  · simp [Minv]
    norm_num

/-! ### 3. Counterexamples to Eq. (6.4) and Corollary 6.1 Spectral-Norm Bounds -/

section HadamardCounterexamples

private def hadamardSignMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1

private lemma hadamardSignMat_hadamard_self :
    hadamardSignMat.hadamard hadamardSignMat = Matrix.allOnesMatrix (Fin 2) (Fin 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardSignMat, Matrix.allOnesMatrix_apply]

private lemma maxEntryNorm_hadamardSignMat : maxEntryNorm hadamardSignMat ≤ 1 := by
  rw [maxEntryNorm_le_iff zero_le_one]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hadamardSignMat]

private lemma l2OpNorm_hadamardSignMat_eq : ‖hadamardSignMat‖ = Real.sqrt 2 := by
  have hH_symm : hadamardSignMatᴴ = hadamardSignMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardSignMat]
  have hH_sq : hadamardSignMat * hadamardSignMat =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardSignMat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hnorm_sq : ‖hadamardSignMat‖ ^ 2 = 2 := by
    calc ‖hadamardSignMat‖ ^ 2 = ‖hadamardSignMat‖ * ‖hadamardSignMat‖ := sq _
      _ = ‖hadamardSignMatᴴ * hadamardSignMat‖ :=
          (Matrix.l2_opNorm_conjTranspose_mul_self hadamardSignMat).symm
      _ = ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by rw [hH_symm, hH_sq]
      _ = 2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ = 2 := by
          have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) =
              Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [hone, Matrix.l2_opNorm_diagonal]
          have hpi : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = 1 := by simp
          rw [hpi, mul_one]
  have hnn : 0 ≤ ‖hadamardSignMat‖ := norm_nonneg _
  calc ‖hadamardSignMat‖ = Real.sqrt (‖hadamardSignMat‖ ^ 2) := (Real.sqrt_sq hnn).symm
    _ = Real.sqrt 2 := by rw [hnorm_sq]

private lemma two_le_l2OpNorm_allOnesMatrix :
    2 ≤ ‖(Matrix.allOnesMatrix (Fin 2) (Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    have hsq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg v), hsq]
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; exact Real.sqrt_pos.mpr (by norm_num)
  have hmul : (Matrix.allOnesMatrix (Fin 2) (Fin 2) :
      Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = (2 : ℝ) • v := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, Matrix.allOnesMatrix_apply]
  have hle : ‖(Matrix.allOnesMatrix (Fin 2) (Fin 2) :
      Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ ≤
      ‖(Matrix.allOnesMatrix (Fin 2) (Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (Matrix.allOnesMatrix (Fin 2) (Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)).le_opNorm v
  rw [hmul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hle
  nlinarith

/-- **Counterexample to Eq. (6.4) (`eq:Hadamard`, `arXiv.tex:1103`)**:
the `2 × 2` Hadamard sign matrix `H` satisfies `‖H ⊙ H‖ = 2 > √2 = ‖H‖ * max_{i,j} |H i j|`. -/
theorem counterexample_hadamard_l2OpNorm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, ‖A.hadamard B‖ > ‖A‖ * maxEntryNorm B := by
  refine ⟨hadamardSignMat, hadamardSignMat, ?_⟩
  rw [hadamardSignMat_hadamard_self]
  have hlt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp hsq
  calc ‖hadamardSignMat‖ * maxEntryNorm hadamardSignMat
      ≤ ‖hadamardSignMat‖ * 1 := mul_le_mul_of_nonneg_left maxEntryNorm_hadamardSignMat
          (norm_nonneg _)
    _ = Real.sqrt 2 := by rw [mul_one, l2OpNorm_hadamardSignMat_eq]
    _ < 2 := hlt
    _ ≤ ‖(Matrix.allOnesMatrix (Fin 2) (Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)‖ :=
        two_le_l2OpNorm_allOnesMatrix

/-- **Counterexample to the `√d`-free Corollary 6.1 spectral-norm bound (`arXiv.tex:1192–1204`)**:
for any `ε > 0`, taking `d = 2`, `m = b = 1`, `A 0 = H`, exact `fastSum`, and `accurateSum`
perturbing entry `(i, j)` by `1 + ε * H i j` satisfies the entrywise error bounds `εF = 0` and
`εA = ε`, yet violates `‖S - Ŝ‖ ≤ (εF + εA + εF * εA) ∑ ‖A_k‖`. -/
theorem counterexample_mixedBlock_l2OpNorm_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ (fastSum : (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (accurateSum : (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ B : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
        ∃ ΔF : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ j r c, |ΔF j r c| ≤ 0) ∧
          fastSum B = ∑ j, B j ⊙ (Matrix.allOnesMatrix (Fin 2) (Fin 2) + ΔF j)) ∧
      (∀ C : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
        ∃ ΔA : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ i r c, |ΔA i r c| ≤ ε) ∧
          accurateSum C = ∑ i, C i ⊙ (Matrix.allOnesMatrix (Fin 2) (Fin 2) + ΔA i)) ∧
      ‖∑ k, A k - mixedBlockMatSum (b := 1) (m := 1) fastSum accurateSum A‖ >
        (0 + ε + 0 * ε) * ∑ k, ‖A k‖ := by
  let fastSum : (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun B ↦ ∑ j, B j
  let accurateSum : (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun C ↦ ∑ i, C i ⊙ (Matrix.allOnesMatrix (Fin 2) (Fin 2) + ε • hadamardSignMat)
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ hadamardSignMat
  refine ⟨fastSum, accurateSum, A, ?_, ?_, ?_⟩
  · intro B
    refine ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp, ?_⟩
    ext r c
    simp [fastSum, Matrix.allOnesMatrix_apply]
  · intro C
    refine ⟨fun _ ↦ ε • hadamardSignMat, fun _ r c ↦ ?_, rfl⟩
    have hH : |hadamardSignMat r c| = 1 := by
      fin_cases r <;> fin_cases c <;> simp [hadamardSignMat]
    simp [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε, hH]
  · have hmix : mixedBlockMatSum (b := 1) (m := 1) fastSum accurateSum A =
        hadamardSignMat + ε • Matrix.allOnesMatrix (Fin 2) (Fin 2) := by
      rw [mixedBlockMatSum_def]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [fastSum, accurateSum, A, hadamardSignMat, Matrix.allOnesMatrix_apply]; ring
    have hdiff : ∑ k, A k - mixedBlockMatSum (b := 1) (m := 1) fastSum accurateSum A =
        -(ε • Matrix.allOnesMatrix (Fin 2) (Fin 2)) := by
      rw [Fin.sum_univ_one, hmix]
      simp [A]
    have hnorm_lhs : 2 * ε ≤
        ‖∑ k, A k - mixedBlockMatSum (b := 1) (m := 1) fastSum accurateSum A‖ := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      nlinarith [two_le_l2OpNorm_allOnesMatrix]
    have hrhs : (0 + ε + 0 * ε) * ∑ k, ‖A k‖ = ε * Real.sqrt 2 := by
      rw [Fin.sum_univ_one]
      simp [A, l2OpNorm_hadamardSignMat_eq]
    have hlt : Real.sqrt 2 < 2 := by
      have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      exact (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp hsq
    rw [hrhs]
    nlinarith

/-! ### 3b. Counterexamples to Eq. (6.5) (`eq:compensated_bound`, `arXiv.tex:1165–1170`) -/

private noncomputable def strictFloatArith (u : ℝ) (hu : 0 ≤ u) : FloatArith u where
  u_nonneg := hu
  flAdd x y := if x = 0 ∨ y = 0 ∨ x + y = 0 then x + y else (x + y) * (1 + u)
  flSub x y :=
    if x = 0 ∨ y = 0 ∨ x = y then x - y
    else if 1 < |x| ∧ |y| < 1 / 2 then (x - y) * (1 - u)
    else (x - y) * (1 + u)
  flAdd_spec x y := by
    split_ifs
    · exact ⟨0, by simpa using hu, by ring⟩
    · exact ⟨u, by rw [abs_of_nonneg hu], rfl⟩
  flSub_spec x y := by
    split_ifs
    · exact ⟨0, by simpa using hu, by ring⟩
    · exact ⟨-u, by rw [abs_neg, abs_of_nonneg hu], by ring⟩
    · exact ⟨u, by rw [abs_of_nonneg hu], rfl⟩

private lemma strictFloatArith_exact_props (u : ℝ) (hu : 0 ≤ u) (x : ℝ) :
    (strictFloatArith u hu).flAdd x 0 = x ∧
      (strictFloatArith u hu).flAdd 0 x = x ∧
      (strictFloatArith u hu).flAdd x (-x) = 0 ∧
      (strictFloatArith u hu).flSub x 0 = x ∧
      (strictFloatArith u hu).flSub 0 x = -x ∧
      (strictFloatArith u hu).flSub x x = 0 := by
  simp [strictFloatArith]

private lemma strictFloatArith_flAdd_neg (u : ℝ) (hu : 0 ≤ u) (x y : ℝ) :
    (strictFloatArith u hu).flAdd (-x) (-y) = -((strictFloatArith u hu).flAdd x y) := by
  dsimp [strictFloatArith]
  have hcond : (-x = 0 ∨ -y = 0 ∨ -x + -y = 0) ↔ (x = 0 ∨ y = 0 ∨ x + y = 0) := by
    simp only [neg_eq_zero, show -x + -y = -(x + y) by ring]
  simp only [hcond]
  split_ifs <;> ring

private lemma strictFloatArith_flSub_neg (u : ℝ) (hu : 0 ≤ u) (x y : ℝ) :
    (strictFloatArith u hu).flSub (-x) (-y) = -((strictFloatArith u hu).flSub x y) := by
  dsimp [strictFloatArith]
  have hc1 : (-x = 0 ∨ -y = 0 ∨ -x = -y) ↔ (x = 0 ∨ y = 0 ∨ x = y) := by
    simp only [neg_eq_zero, neg_inj]
  have hc2 : (1 < |-x| ∧ |-y| < 1 / 2) ↔ (1 < |x| ∧ |y| < 1 / 2) := by
    simp only [abs_neg]
  simp only [hc1, hc2]
  split_ifs <;> ring

private lemma strictFloatArith_kahanState_neg (u : ℝ) (hu : 0 ≤ u) :
    ∀ {n : ℕ} (a : Fin n → ℝ),
      kahanScalarState (strictFloatArith u hu) (fun k ↦ -a k) =
        (-(kahanScalarState (strictFloatArith u hu) a).1,
         -(kahanScalarState (strictFloatArith u hu) a).2)
  | 0, _ => by simp
  | n + 1, a => by
    have ih := strictFloatArith_kahanState_neg u hu (Fin.init a)
    have hinit : Fin.init (fun k : Fin (n + 1) ↦ -a k) = fun k ↦ -(Fin.init a k) := rfl
    rw [kahanScalarState_succ, hinit, ih, kahanScalarState_succ]
    simp only [kahanStep_def, strictFloatArith_flSub_neg, strictFloatArith_flAdd_neg]

private lemma strictFloatArith_kahan_neg (u : ℝ) (hu : 0 ≤ u) {n : ℕ} (a : Fin n → ℝ) :
    kahanScalarSum (strictFloatArith u hu) (fun k ↦ -a k) =
      -kahanScalarSum (strictFloatArith u hu) a := by
  rw [kahanScalarSum_def, strictFloatArith_kahanState_neg, kahanScalarSum_def]

private lemma strictFloatArith_flAdd_pos {u : ℝ} (hu : 0 ≤ u) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    (strictFloatArith u hu).flAdd x y = (x + y) * (1 + u) := by
  dsimp [strictFloatArith]
  split_ifs with h
  · rcases h with rfl | rfl | h <;> linarith
  · rfl

private lemma strictFloatArith_flSub_pos_le_one {u : ℝ} (hu : 0 ≤ u) {x y : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hxy : x ≠ y) :
    (strictFloatArith u hu).flSub x y = (x - y) * (1 + u) := by
  dsimp [strictFloatArith]
  split_ifs with h1 h2
  · rcases h1 with rfl | rfl | h <;> [linarith; linarith; exact absurd h hxy]
  · rw [abs_of_pos hx] at h2; linarith [h2.1]
  · rfl

private lemma strictFloatArith_flSub_gt_one_small {u : ℝ} (hu : 0 ≤ u) {x y : ℝ}
    (hx : 1 < x) (hy0 : 0 < y) (hy : y < 1 / 2) :
    (strictFloatArith u hu).flSub x y = (x - y) * (1 - u) := by
  dsimp [strictFloatArith]
  split_ifs with h1 h2
  · rcases h1 with rfl | rfl | h <;> linarith
  · rfl
  · exact absurd ⟨by rwa [abs_of_pos (by linarith)], by rwa [abs_of_pos hy0]⟩ h2

private lemma strictFloatArith_flSub_gt_one_large {u : ℝ} (hu : 0 ≤ u) {x y : ℝ}
    (hx : 1 < x) (hy : 1 / 2 ≤ y) (hxy : x ≠ y) :
    (strictFloatArith u hu).flSub x y = (x - y) * (1 + u) := by
  dsimp [strictFloatArith]
  split_ifs with h1 h2
  · rcases h1 with rfl | rfl | h <;> [linarith; linarith; exact absurd h hxy]
  · rw [abs_of_pos (by linarith : 0 < y)] at h2; linarith [h2.2]
  · rfl

private lemma strictFloatArith_kahan_poly {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 10) :
    kahanScalarSum (strictFloatArith u hu0.le) ![u ^ 2, u ^ 2, 1, 0] -
        ∑ k : Fin 4, (![u ^ 2, u ^ 2, 1, 0] : Fin 4 → ℝ) k =
      3 * u + 4 * u ^ 2 + 5 * u ^ 3 - 9 * u ^ 4 - 26 * u ^ 5 - 34 * u ^ 6 -
        35 * u ^ 7 - 26 * u ^ 8 - 11 * u ^ 9 - 2 * u ^ 10 := by
  let fl := strictFloatArith u hu0.le
  let a1 : Fin 1 → ℝ := ![u ^ 2]
  let a2 : Fin 2 → ℝ := ![u ^ 2, u ^ 2]
  let a3 : Fin 3 → ℝ := ![u ^ 2, u ^ 2, 1]
  let a : Fin 4 → ℝ := ![u ^ 2, u ^ 2, 1, 0]
  have hex := strictFloatArith_exact_props u hu0.le
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu0
  have hstep0 : kahanScalarState fl a1 = (u ^ 2, 0) := by
    have hi1 : Fin.init a1 = ![] := by ext i; exact Fin.elim0 i
    rw [kahanScalarState_succ, hi1, kahanScalarState_zero]
    change kahanStep fl (0, 0) (u ^ 2) = (u ^ 2, 0)
    rw [kahanStep_def]; dsimp only
    rw [(hex (u ^ 2)).2.2.2.1, (hex (u ^ 2)).2.1, (hex (u ^ 2)).2.2.2.1, (hex (u ^ 2)).2.2.2.2.2]
  let s2 : ℝ := (u ^ 2 + u ^ 2) * (1 + u)
  let u1 : ℝ := (s2 - u ^ 2) * (1 + u)
  let c2 : ℝ := (u1 - u ^ 2) * (1 + u)
  have hu2_le : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hs2_pos : 0 < s2 := by dsimp [s2]; positivity
  have hs2_lt : s2 < 1 / 2 := by dsimp [s2]; nlinarith
  have hu1_pos : 0 < u1 := by dsimp [u1, s2]; nlinarith
  have hu1_le : u1 ≤ 1 := by dsimp [u1, s2]; nlinarith
  have hu1_ne : u1 ≠ u ^ 2 := ne_of_gt (by dsimp [u1, s2]; nlinarith)
  have hstep1 : kahanScalarState fl a2 = (s2, c2) := by
    have hi2 : Fin.init a2 = a1 := by ext i; fin_cases i; rfl
    rw [kahanScalarState_succ, hi2, hstep0]
    change kahanStep fl (u ^ 2, 0) (u ^ 2) = (s2, c2)
    rw [kahanStep_def, (hex (u ^ 2)).2.2.2.1,
      strictFloatArith_flAdd_pos hu0.le hu2_pos hu2_pos]
    change (s2, fl.flSub (fl.flSub s2 (u ^ 2)) (u ^ 2)) = (s2, c2)
    rw [strictFloatArith_flSub_pos_le_one hu0.le hs2_pos (by linarith) hu2_pos
        (by dsimp [s2]; nlinarith)]
    change (s2, fl.flSub u1 (u ^ 2)) = (s2, c2)
    rw [strictFloatArith_flSub_pos_le_one hu0.le hu1_pos hu1_le hu2_pos hu1_ne]
  have hc2_eq : c2 = 3 * u ^ 3 + 5 * u ^ 4 + 2 * u ^ 5 := by dsimp [c2, u1, s2]; ring
  have hc2_pos : 0 < c2 := by rw [hc2_eq]; positivity
  have hc2_le : c2 ≤ u / 20 := by
    have hc2_fac : c2 = u * (3 * u ^ 2 + 5 * u ^ 3 + 2 * u ^ 4) := by rw [hc2_eq]; ring
    have hu3_le : u ^ 3 ≤ 1 / 1000 := by nlinarith
    have hu4_le : u ^ 4 ≤ 1 / 10000 := by nlinarith
    have hfac : 3 * u ^ 2 + 5 * u ^ 3 + 2 * u ^ 4 ≤ 1 / 20 := by linarith
    rw [hc2_fac]; nlinarith
  let y2 : ℝ := (1 - c2) * (1 + u)
  let s3 : ℝ := (s2 + y2) * (1 + u)
  let u2 : ℝ := (s3 - s2) * (1 - u)
  let c3 : ℝ := (u2 - y2) * (1 + u)
  have hy2_ge : 1 + (9 / 10 : ℝ) * u ≤ y2 := by
    have : y2 = 1 + u - c2 * (1 + u) := by dsimp [y2]; ring
    have : c2 * (1 + u) ≤ (1 / 10 : ℝ) * u := by nlinarith
    linarith
  have hs3_gt1 : 1 < s3 := by dsimp [s3]; nlinarith
  have hu2_gt1 : 1 < u2 := by
    have : u2 = y2 * (1 - u ^ 2) + u * s2 * (1 - u) := by dsimp [u2, s3]; ring
    have : 0 < u * s2 * (1 - u) := by nlinarith
    have : 1 < y2 * (1 - u ^ 2) := by nlinarith
    linarith
  have hu2_lt_y2 : u2 - y2 < 0 := by
    have hdiff : u2 - y2 = u ^ 2 * (-y2 + 2 * u * (1 - u ^ 2)) := by dsimp [u2, s3, s2]; ring
    have : -y2 + 2 * u * (1 - u ^ 2) < 0 := by nlinarith
    rw [hdiff]; nlinarith
  have hstep2 : kahanScalarState fl a3 = (s3, c3) := by
    have hi3 : Fin.init a3 = a2 := by ext i; fin_cases i <;> rfl
    rw [kahanScalarState_succ, hi3, hstep1]
    change kahanStep fl (s2, c2) 1 = (s3, c3)
    rw [kahanStep_def,
      strictFloatArith_flSub_pos_le_one hu0.le zero_lt_one le_rfl hc2_pos (by linarith)]
    change (fl.flAdd s2 y2, fl.flSub (fl.flSub (fl.flAdd s2 y2) s2) y2) = (s3, c3)
    rw [strictFloatArith_flAdd_pos hu0.le hs2_pos (by linarith)]
    change (s3, fl.flSub (fl.flSub s3 s2) y2) = (s3, c3)
    rw [strictFloatArith_flSub_gt_one_small hu0.le hs3_gt1 hs2_pos hs2_lt]
    change (s3, fl.flSub u2 y2) = (s3, c3)
    rw [strictFloatArith_flSub_gt_one_large hu0.le hu2_gt1 (by linarith) (by linarith)]
  have hc3_neg : c3 < 0 := by dsimp [c3]; nlinarith
  have hkt_eq : kahanScalarSum fl a = (s3 + -c3) * (1 + u) := by
    have hi4 : Fin.init a = a3 := by ext i; fin_cases i <;> rfl
    rw [kahanScalarSum_def, kahanScalarState_succ, hi4, hstep2]
    change (kahanStep fl (s3, c3) 0).1 = (s3 + -c3) * (1 + u)
    rw [kahanStep_def, (hex c3).2.2.2.2.1]
    exact strictFloatArith_flAdd_pos hu0.le (by linarith) (by linarith)
  have hsum_eq : ∑ k : Fin 4, a k = 2 * u ^ 2 + 1 := by simp [a, Fin.sum_univ_four]; ring
  rw [hkt_eq, hsum_eq]
  dsimp [c3, u2, s3, y2, c2, u1, s2]
  ring

private lemma strictFloatArith_pow_le_milli_mul {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 10)
    {k : ℕ} (hk : 4 ≤ k) : u ^ k ≤ (1 / 1000 : ℝ) * u := by
  have h1 : u ^ (k - 1) ≤ (1 / 10 : ℝ) ^ 3 :=
    (pow_le_pow_left₀ hu0.le hu1 _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  rw [show u ^ k = u ^ (k - 1) * u by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  exact (mul_le_mul_of_nonneg_right h1 hu0.le).trans_eq (by norm_num)

private lemma strictFloatArith_tail_poly_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 10) :
    9 * u ^ 4 + 26 * u ^ 5 + 34 * u ^ 6 + 35 * u ^ 7 +
        26 * u ^ 8 + 11 * u ^ 9 + 2 * u ^ 10 ≤ (143 / 1000 : ℝ) * u := by
  have hp := fun k hk ↦ strictFloatArith_pow_le_milli_mul hu0 hu1 (k := k) hk
  linarith [hp 4 (by omega), hp 5 (by omega), hp 6 (by omega), hp 7 (by omega),
    hp 8 (by omega), hp 9 (by omega), hp 10 (by omega)]

private lemma strictFloatArith_kahan_err_gt {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 10) :
    let err := 3 * u + 4 * u ^ 2 + 5 * u ^ 3 - 9 * u ^ 4 - 26 * u ^ 5 - 34 * u ^ 6 -
      35 * u ^ 7 - 26 * u ^ 8 - 11 * u ^ 9 - 2 * u ^ 10
    0 < err ∧ (2 * u + 2 * u ^ 2) * (1 + 2 * u ^ 2) < err := by
  intro err
  have htail := strictFloatArith_tail_poly_le hu0 hu1
  have h4 := strictFloatArith_pow_le_milli_mul hu0 hu1 (k := 4) (by omega)
  have hgt : (2 * u + 2 * u ^ 2) * (1 + 2 * u ^ 2) < err := by
    have hdiff : err - (2 * u + 2 * u ^ 2) * (1 + 2 * u ^ 2) =
        u + 2 * u ^ 2 + u ^ 3 - 4 * u ^ 4 -
          (9 * u ^ 4 + 26 * u ^ 5 + 34 * u ^ 6 + 35 * u ^ 7 +
            26 * u ^ 8 + 11 * u ^ 9 + 2 * u ^ 10) := by
      dsimp [err]; ring
    linarith [sq_nonneg u, pow_nonneg hu0.le 3]
  have hpos : 0 < (2 * u + 2 * u ^ 2) * (1 + 2 * u ^ 2) := by positivity
  exact ⟨hpos.trans hgt, hgt⟩

/-- **Counterexample to Eq. (6.5) (`eq:compensated_bound`, `arXiv.tex:1165–1167`)** under the
standard floating-point model of Section 5 (`arXiv.tex:1059–1062`) with exact zero and cancellation
arithmetic: for any `0 < u ≤ 1 / 10`, `strictFloatArith u` satisfies all zero/cancellation
axioms and violates `|kahanScalarSum fl a - ∑ k, a k| ≤ (2 * u + 2 * u ^ 2) * ∑ k, |a k|`
on `a = ![u ^ 2, u ^ 2, 1, 0]`. -/
theorem counterexample_kahan_eq6_5_scalar {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 10) :
    ∃ (fl : FloatArith u) (a : Fin 4 → ℝ),
      (∀ x, fl.flAdd x 0 = x ∧ fl.flAdd 0 x = x ∧ fl.flAdd x (-x) = 0 ∧
        fl.flSub x 0 = x ∧ fl.flSub 0 x = -x ∧ fl.flSub x x = 0) ∧
      |kahanScalarSum fl a - ∑ k, a k| > (2 * u + 2 * u ^ 2) * ∑ k, |a k| := by
  let fl := strictFloatArith u hu0.le
  let a : Fin 4 → ℝ := ![u ^ 2, u ^ 2, 1, 0]
  refine ⟨fl, a, strictFloatArith_exact_props u hu0.le, ?_⟩
  have hdiff := strictFloatArith_kahan_poly hu0 hu1
  have hsum_abs : ∑ k : Fin 4, |a k| = 1 + 2 * u ^ 2 := by
    simp [a, Fin.sum_univ_four, abs_of_nonneg (sq_nonneg u)]; ring
  obtain ⟨hpos, hgt⟩ := strictFloatArith_kahan_err_gt hu0 hu1
  change |kahanScalarSum fl a - ∑ k, a k| > (2 * u + 2 * u ^ 2) * ∑ k, |a k|
  rw [hdiff, abs_of_pos hpos, hsum_abs]
  exact hgt

/-- **Asymptotic counterexample to Eq. (6.5) (`eq:compensated_bound`, `arXiv.tex:1165–1167`)**:
for every constant `C : ℝ`, for all sufficiently small `u > 0`, `strictFloatArith u` violates
the scalar bound `(2 * u + C * u ^ 2) * ∑ k, |a k|` on `a = ![u ^ 2, u ^ 2, 1, 0]`. -/
theorem counterexample_kahan_eq6_5_asymptotic (C : ℝ) :
    ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u < u₀ →
      ∃ (fl : FloatArith u) (a : Fin 4 → ℝ),
        (∀ x, fl.flAdd x 0 = x ∧ fl.flAdd 0 x = x ∧ fl.flAdd x (-x) = 0 ∧
          fl.flSub x 0 = x ∧ fl.flSub 0 x = -x ∧ fl.flSub x x = 0) ∧
        |kahanScalarSum fl a - ∑ k, a k| > (2 * u + C * u ^ 2) * ∑ k, |a k| := by
  let u₀ : ℝ := 1 / (2 * (|C| + 10))
  refine ⟨u₀, by dsimp [u₀]; positivity, fun u hu0 hu_lt ↦ ?_⟩
  have hu1 : u ≤ 1 / 10 := hu_lt.le.trans (by
    dsimp [u₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg C])
  let fl := strictFloatArith u hu0.le
  let a : Fin 4 → ℝ := ![u ^ 2, u ^ 2, 1, 0]
  refine ⟨fl, a, strictFloatArith_exact_props u hu0.le, ?_⟩
  have hdiff := strictFloatArith_kahan_poly hu0 hu1
  have hsum_abs : ∑ k : Fin 4, |a k| = 1 + 2 * u ^ 2 := by
    simp [a, Fin.sum_univ_four, abs_of_nonneg (sq_nonneg u)]; ring
  obtain ⟨hpos, _⟩ := strictFloatArith_kahan_err_gt hu0 hu1
  have hCu : u * (2 * (|C| + 10)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (show u < 1 / (2 * (|C| + 10)) from hu_lt)
  have hCu2 : |C| * u ^ 2 ≤ (1 / 2 : ℝ) * u := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hu0.le
  have hCu4 : 2 * |C| * u ^ 4 ≤ (1 / 100 : ℝ) * u := by
    have hu2_le : u ^ 2 ≤ 1 / 100 := (pow_le_pow_left₀ hu0.le hu1 2).trans_eq (by norm_num)
    calc 2 * |C| * u ^ 4 = (2 * |C| * u) * u * u ^ 2 := by ring
      _ ≤ (1 * u) * (1 / 100 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hu0.le)
          hu2_le (sq_nonneg u) (by positivity)
      _ = (1 / 100 : ℝ) * u := by ring
  have htail := strictFloatArith_tail_poly_le hu0 hu1
  have hC_le : (2 * u + C * u ^ 2) * (1 + 2 * u ^ 2) ≤
      (2 * u + |C| * u ^ 2) * (1 + 2 * u ^ 2) :=
    mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg u)]) (by positivity)
  have herr_gt : (2 * u + |C| * u ^ 2) * (1 + 2 * u ^ 2) <
      3 * u + 4 * u ^ 2 + 5 * u ^ 3 - 9 * u ^ 4 - 26 * u ^ 5 - 34 * u ^ 6 -
        35 * u ^ 7 - 26 * u ^ 8 - 11 * u ^ 9 - 2 * u ^ 10 := by
    have h1 : (2 * u + |C| * u ^ 2) * (1 + 2 * u ^ 2) =
        2 * u + |C| * u ^ 2 + 4 * u ^ 3 + 2 * |C| * u ^ 4 := by ring
    linarith [sq_nonneg u, pow_nonneg hu0.le 3]
  change |kahanScalarSum fl a - ∑ k, a k| > (2 * u + C * u ^ 2) * ∑ k, |a k|
  rw [hdiff, abs_of_pos hpos, hsum_abs]
  exact hC_le.trans_lt herr_gt

/-- **Counterexample to the Section 6.2 spectral-norm bound (`arXiv.tex:1169–1170`)**:
for any `0 < u ≤ 1 / 10`, on `d = 2` with `A = ![u ^ 2 • H, u ^ 2 • H, H, 0]`,
`fl := strictFloatArith u` satisfies all exact zero/cancellation properties and
`‖∑ k, A k - kahanMatSum fl A‖ > (2 * u + 2 * u ^ 2) * ∑ k, ‖A k‖`. -/
theorem counterexample_kahan_eq6_5_l2OpNorm {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 10) :
    ∃ (fl : FloatArith u) (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ x, fl.flAdd x 0 = x ∧ fl.flAdd 0 x = x ∧ fl.flAdd x (-x) = 0 ∧
        fl.flSub x 0 = x ∧ fl.flSub 0 x = -x ∧ fl.flSub x x = 0) ∧
      ‖∑ k, A k - kahanMatSum fl A‖ > (2 * u + 2 * u ^ 2) * ∑ k, ‖A k‖ := by
  let fl := strictFloatArith u hu0.le
  let A : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![u ^ 2 • hadamardSignMat, u ^ 2 • hadamardSignMat, hadamardSignMat, 0]
  refine ⟨fl, A, strictFloatArith_exact_props u hu0.le, ?_⟩
  let a : Fin 4 → ℝ := ![u ^ 2, u ^ 2, 1, 0]
  let err : ℝ := 3 * u + 4 * u ^ 2 + 5 * u ^ 3 - 9 * u ^ 4 - 26 * u ^ 5 - 34 * u ^ 6 -
    35 * u ^ 7 - 26 * u ^ 8 - 11 * u ^ 9 - 2 * u ^ 10
  obtain ⟨herr_pos, herr_gt⟩ := strictFloatArith_kahan_err_gt hu0 hu1
  have hpoly := strictFloatArith_kahan_poly hu0 hu1
  have hneg := strictFloatArith_kahan_neg u hu0.le a
  have hpos_entry : ∀ i j : Fin 2, hadamardSignMat i j = 1 →
      (fun k : Fin 4 ↦ A k i j) = a := fun i j hij ↦ by ext k; fin_cases k <;> simp [A, a, hij]
  have hpos_diff : ∀ i j : Fin 2, hadamardSignMat i j = 1 →
      (∑ k, A k - kahanMatSum fl A) i j = (-err) * hadamardSignMat i j := by
    intro i j hij
    simp only [Matrix.sub_apply, Matrix.sum_apply, kahanMatSum_apply, hpos_entry i j hij, hij]
    linarith
  have h11_entry : (fun k : Fin 4 ↦ A k 1 1) = fun k ↦ -a k := by
    ext k; have hh11 : hadamardSignMat 1 1 = -1 := by simp [hadamardSignMat]
    fin_cases k <;> simp [A, a, hh11]
  have h11_diff : (∑ k, A k - kahanMatSum fl A) 1 1 = (-err) * hadamardSignMat 1 1 := by
    have hh11 : hadamardSignMat 1 1 = -1 := by simp [hadamardSignMat]
    simp only [Matrix.sub_apply, Matrix.sum_apply, kahanMatSum_apply,
      h11_entry, hh11, Finset.sum_neg_distrib]
    linarith
  have hdiff_eq : ∑ k, A k - kahanMatSum fl A = (-err) • hadamardSignMat := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j
    · exact hpos_diff 0 0 (by simp [hadamardSignMat])
    · exact hpos_diff 0 1 (by simp [hadamardSignMat])
    · exact hpos_diff 1 0 (by simp [hadamardSignMat])
    · exact h11_diff
  have hnorm_lhs : ‖∑ k, A k - kahanMatSum fl A‖ = err * Real.sqrt 2 := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos herr_pos,
      l2OpNorm_hadamardSignMat_eq]
  have hsum_norm : ∑ k, ‖A k‖ = (1 + 2 * u ^ 2) * Real.sqrt 2 := by
    rw [Fin.sum_univ_four]
    dsimp [A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
      l2OpNorm_hadamardSignMat_eq, norm_zero]
    ring
  change ‖∑ k, A k - kahanMatSum fl A‖ > (2 * u + 2 * u ^ 2) * ∑ k, ‖A k‖
  rw [hnorm_lhs, hsum_norm, ← mul_assoc]
  exact mul_lt_mul_of_pos_right herr_gt (Real.sqrt_pos.mpr (by norm_num))

end HadamardCounterexamples

/-! ### 4. Counterexamples to Section 7 Padé Equations (7.4)–(7.5) (`arXiv.tex:1258–1274`) -/

/-- **Counterexample to exact Eq. (7.4) (`eq:pade`, `arXiv.tex:1258–1261`) without
`+ O(X^{m+n+1})`**: for `d = 1`, `m = 0`, `n = 1`, `p(z) = 1`, `q(z) = 1 - z`, `D(z) = 1 + z`
(representing `∑_{k=0}^{m+n} B_{m+n,k} X^k` with `B_{1,0} = B_{1,1} = I`), and `X = (1 / 2) • I`,
`(p - q * D).coeff k = 0` for all `k ≤ 1` and `q(X)` is invertible, yet
`p(X) q(X)⁻¹ ≠ D(X)` and `p(X) ≠ q(X) D(X)`. -/
theorem counterexample_pade_eq7_4_remainder :
    let p : Polynomial ℂ := 1
    let q : Polynomial ℂ := 1 - Polynomial.X
    let D : Polynomial ℂ := 1 + Polynomial.X
    let X : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℂ)) • 1
    (∀ k ≤ 1, (p - q * D).coeff k = 0) ∧
      IsUnit (Polynomial.aeval X q) ∧
      Polynomial.aeval X p * (Polynomial.aeval X q)⁻¹ ≠ Polynomial.aeval X D ∧
      Polynomial.aeval X p ≠ Polynomial.aeval X (q * D) := by
  intro p q D X
  have hpqd : p - q * D = Polynomial.X ^ 2 := by
    dsimp [p, q, D]
    ring
  have hvanish : ∀ k ≤ 1, (p - q * D).coeff k = 0 := by
    intro k hk
    rw [hpqd, Polynomial.coeff_X_pow]
    have hne : k ≠ 2 := by omega
    simp [hne]
  have hqX : Polynomial.aeval X q = ((1 / 2 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [q, X]
    norm_num
  have hq_unit : IsUnit (Polynomial.aeval X q) := by
    rw [hqX]
    refine ⟨⟨((1 / 2 : ℂ)) • 1, (2 : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
      · rw [smul_mul_smul, one_mul]; norm_num
  have hq_inv : (Polynomial.aeval X q)⁻¹ = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hqX, smul_mul_smul, one_mul]
    norm_num
  have hpX : Polynomial.aeval X p = 1 := by simp [p]
  have hDX : Polynomial.aeval X D = ((3 / 2 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [D, X]
    norm_num
  have hqDX : Polynomial.aeval X (q * D) = ((3 / 4 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [map_mul, hqX, hDX, smul_mul_smul, one_mul]
    norm_num
  refine ⟨hvanish, hq_unit, ?_, ?_⟩
  · rw [hpX, hq_inv, Matrix.one_mul, hDX]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp at h00
    norm_num at h00
  · rw [hpX, hqDX]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp at h00
    norm_num at h00

/-- **Counterexample to the upper index `n` in Eq. (7.5) (`eq:pade-system`,
`arXiv.tex:1268–1274`)**: line 1271 writes `0 if k = m + 1, ..., n` instead of
`0 if k = m + 1, ..., m + n` (whereas line 1274 states a system of `m + n + 1` linear equations).
For `d = 1`, `m = 1`, `n = 1`, `a _ = 1`, conventional weights `c N k = if k = N then 1 else 0`,
`b = seqSeriesCoeff a c 2`, `β = (1, 1, 0, ...)`, and `γ = (1, 0, ...)`, the normalization
`γ 0 = 1`, degree bounds, and literal `arXiv.tex:1268–1273` equations (`k ≤ 1` and `k ∈ [2, 1]`)
all hold, yet at `k = m + n = 2` the convolution sum equals `1 ≠ 0` and `(p - q * D).coeff 2 =
-1 ≠ 0`, violating degree-`m + n` Padé matching. -/
theorem counterexample_pade_system_upper_bound :
    let a : ℕ → ℂ := fun _ ↦ 1
    let c : ℕ → ℕ → ℂ := fun N k ↦ if k = N then 1 else 0
    let b : ℕ → ℂ := seqSeriesCoeff a c 2
    let β : ℕ → ℂ := fun k ↦ if k ≤ 1 then 1 else 0
    let γ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let p : Polynomial ℂ := ∑ k ∈ Finset.range 2, Polynomial.C (β k) * Polynomial.X ^ k
    let q : Polynomial ℂ := ∑ k ∈ Finset.range 2, Polynomial.C (γ k) * Polynomial.X ^ k
    let D : Polynomial ℂ := ∑ k ∈ Finset.range 3, Polynomial.C (b k) * Polynomial.X ^ k
    γ 0 = 1 ∧ (∀ k > 1, β k = 0) ∧ (∀ k > 1, γ k = 0) ∧
      (∀ k ≤ 1, ∑ j ∈ Finset.range (k + 1), γ (k - j) * b j = β k) ∧
      (∀ k ∈ Finset.Icc 2 1, ∑ j ∈ Finset.range (k + 1), γ (k - j) * b j = 0) ∧
      ∑ j ∈ Finset.range 3, γ (2 - j) * b j = 1 ∧
      ∑ j ∈ Finset.range 3, γ (2 - j) * b j ≠ 0 ∧
      (p - q * D).coeff 2 = -1 ∧
      (p - q * D).coeff 2 ≠ 0 := by
  intro a c b β γ p q D
  have hb0 : b 0 = 1 := by
    dsimp only [b]
    rw [seqSeriesCoeff_def, show Finset.Icc 0 2 = {0, 1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [a, c]
  have hb1 : b 1 = 1 := by
    dsimp only [b]
    rw [seqSeriesCoeff_def, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide)]
    simp [a, c]
  have hb2 : b 2 = 1 := by
    dsimp only [b]
    rw [seqSeriesCoeff_def]
    simp [a, c]
  have hsys_le : ∀ k ≤ 1, ∑ j ∈ Finset.range (k + 1), γ (k - j) * b j = β k := by
    intro k hk
    interval_cases k
    · simp [γ, β, hb0]
    · simp [Finset.sum_range_succ, γ, β, hb1]
  have hsys_empty : ∀ k ∈ Finset.Icc 2 1, ∑ j ∈ Finset.range (k + 1), γ (k - j) * b j = 0 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  have hconv2 : ∑ j ∈ Finset.range 3, γ (2 - j) * b j = 1 := by
    simp [Finset.sum_range_succ, γ, hb2]
  have hp_eq : p = 1 + Polynomial.X := by
    dsimp only [p]
    simp [Finset.sum_range_succ, β]
  have hq_eq : q = 1 := by
    dsimp only [q]
    simp [γ]
  have hD_eq : D = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    dsimp only [D]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hcoeff2 : (p - q * D).coeff 2 = -1 := by
    rw [hp_eq, hq_eq, hD_eq, one_mul]
    have hsub : (1 + Polynomial.X - (1 + Polynomial.X + Polynomial.X ^ 2) : Polynomial ℂ) =
        -(Polynomial.X ^ 2) := by ring
    rw [hsub, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
    simp
  refine ⟨by simp [γ], fun k hk ↦ by simp [β, Nat.not_le.mpr hk],
    fun k hk ↦ by simp [γ, show k ≠ 0 by omega], hsys_le, hsys_empty, hconv2,
    by rw [hconv2]; exact one_ne_zero, hcoeff2, by rw [hcoeff2]; norm_num⟩

/-! ### 5. Counterexample to Strict Distinct-Eigenvalue Condition `(ii)` (`arXiv.tex:1322`) -/

/-- **Counterexample to the literal distinct-eigenvalue Condition `(ii)` (`arXiv.tex:1322`)**:
for `X = 1 : Matrix (Fin 2) (Fin 2) ℂ` and any `δ > 0`, no unitary Schur partition
`1 = Q * T * Qᴴ` with block sizes `s : Fin r → ℕ` (`s i ≥ 1`, `∑ i, s i = 2`) satisfies both
inter-block `δ`-separation (`i ≠ j`) and the strict requirement that every `1 < s i` block has
two distinct eigenvalues `μ ≠ λ` within distance `δ`. -/
theorem counterexample_schur_clustered_condition_ii {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ (r : ℕ) (s : Fin r → ℕ) (hsum : ∑ i, s i = 2)
      (Q : Matrix (Fin 2) (Fin 2) ℂ) (_ : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ)
      (T : Matrix (Fin 2) (Fin 2) ℂ),
      T.IsUpperTriangular ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ) = Q * T * Qᴴ ∧
      (∀ i : Fin r, 1 ≤ s i) ∧
      (∀ i j : Fin r, i ≠ j →
        ∀ lam ∈ spectrum ℂ (blockEntry s hsum T i i),
        ∀ mu ∈ spectrum ℂ (blockEntry s hsum T j j), δ < ‖lam - mu‖) ∧
      (∀ i : Fin r, 1 < s i →
        ∀ lam ∈ spectrum ℂ (blockEntry s hsum T i i),
          ∃ mu ∈ spectrum ℂ (blockEntry s hsum T i i), mu ≠ lam ∧ ‖lam - mu‖ ≤ δ) := by
  rintro ⟨r, s, hsum, Q, hQ, T, _, h1_eq, hs_pos, hcond1, hcond2⟩
  have hT_one : T = 1 := by
    have hQ1 : Qᴴ * Q = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
    calc
      T = (Qᴴ * Q) * T * (Qᴴ * Q) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
      _ = Qᴴ * (Q * T * Qᴴ) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * 1 * Q := by rw [← h1_eq]
      _ = 1 := by rw [Matrix.mul_one, hQ1]
  have hblock_one : ∀ i : Fin r,
      blockEntry s hsum T i i = (1 : Matrix (Fin (s i)) (Fin (s i)) ℂ) := by
    intro i
    rw [hT_one]
    ext a b
    rw [blockEntry_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  have hspec_one : ∀ {m : ℕ}, 1 ≤ m →
      ∀ z : ℂ, z ∈ spectrum ℂ (1 : Matrix (Fin m) (Fin m) ℂ) ↔ z = 1 := by
    intro m hm z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      show z • (1 : Matrix (Fin m) (Fin m) ℂ) - 1 = (z - 1) • 1 by rw [sub_smul, one_smul]]
    by_cases hz : z = 1
    · subst hz
      simp only [sub_self, zero_smul, iff_true]
      rintro ⟨v, hv⟩
      have hmul := congr_fun (congr_fun (hv ▸ v.mul_inv) ⟨0, hm⟩) ⟨0, hm⟩
      simp at hmul
    · simp only [hz, iff_false, not_not]
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      refine ⟨⟨(z - 1) • 1, (z - 1)⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
        simp only [smul_mul_smul, one_mul, mul_inv_cancel₀ hne, inv_mul_cancel₀ hne, one_smul]
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · have : r = 0 := by omega
    subst this; simp at hsum
  · have hs0 : s 0 = 2 := by simpa using hsum
    have h1_mem : (1 : ℂ) ∈ spectrum ℂ (blockEntry s hsum T 0 0) := by
      rw [hblock_one 0, hspec_one (hs_pos 0)]
    obtain ⟨mu, hmu_mem, hmu_ne, _⟩ := hcond2 0 (by omega) 1 h1_mem
    rw [hblock_one 0, hspec_one (hs_pos 0)] at hmu_mem
    exact hmu_ne hmu_mem
  · let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, hr2⟩
    have h0 : (1 : ℂ) ∈ spectrum ℂ (blockEntry s hsum T i0 i0) := by
      rw [hblock_one i0, hspec_one (hs_pos i0)]
    have h1 : (1 : ℂ) ∈ spectrum ℂ (blockEntry s hsum T i1 i1) := by
      rw [hblock_one i1, hspec_one (hs_pos i1)]
    have hlt := hcond1 i0 i1 (fun h ↦ by
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      exact absurd hval (by decide)) 1 h0 1 h1
    rw [sub_self, norm_zero] at hlt
    linarith

end Papers.arxiv_2405_19713
