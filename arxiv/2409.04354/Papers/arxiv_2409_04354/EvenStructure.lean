module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, John Urschel, "On the
   Frobenius norm of the inverse of a non-negative matrix", arXiv:2409.04354 (v1),
   https://arxiv.org/abs/2409.04354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_04354.Basic

import Mathlib.Tactic.Positivity

/-!
# Even-Dimension Structure and Drnovšek's Functional (`arXiv:2409.04354`)

Drnovšek's even-dimension auxiliary matrix `H(B)`, quadratic functional `h(B)`, row-sum deviation
`r`, gap `c`, Cheng--Drnovšek's even-dimension Frobenius norm lower bound, and the structural
properties of potential even-dimension counterexamples from Section 2 of Elsa Frankel and John
Urschel, *On the Frobenius Norm of the Inverse of a Non-Negative Matrix*
(`arXiv:2409.04354v1`).

## Main declarations

* **Even-dimension functionals and auxiliary matrix (`Papers.arxiv_2409_04354`)**:
  `drnovsekQuad`, `drnovsekQuad_def`, `drnovsekQuad_zero`,
  `drnovsekRowDev`, `drnovsekRowDev_def`, `drnovsekRowDev_apply`,
  `drnovsekGap`, `drnovsekGap_def`, `drnovsekGap_zero`,
  `drnovsekH`, `drnovsekH_def`, `drnovsekH_eq`.
* **Cheng--Drnovšek even-dimension bound (`Papers.arxiv_2409_04354`)**:
  `drnovsekQuad_le`, `cheng_even_inv_maxNorm_le_frobenius_norm_inv`.
* **Even-dimension counterexample structure and witness (`Papers.arxiv_2409_04354`)**:
  `drnovsek_even_properties`, `cheng_even_witness_fin4`.

## Source correspondence

* `arXiv:2409.04354v1`:
  - Section 2 (lines 183--193): Drnovšek's block matrices `F`, `G`, auxiliary matrix `H`,
    quadratic functional `h`, upper bound $h(A) \le \frac{n(n^2-2n+2)}{n-2}$
    (`drnovsekQuad_le`), and Cheng--Drnovšek's lower bound
    (`cheng_even_inv_maxNorm_le_frobenius_norm_inv`).
  - Section 2, Lemma 2.1 (lines 197--226): Gap bounds $0 \le c < 1$, row-deviation
    and binarity identity, Frobenius norm bound on $H(B)$, and product identity for $B(B^T + H(B))$
    (`drnovsek_even_properties`).
-/

public section

namespace Papers.arxiv_2409_04354

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Even-dimension functionals and auxiliary matrix -/

section EvenDefs

/-- Drnovšek's quadratic functional
`h(B) = (4(n-1)^2 / (n(n-2))) ∑ᵢⱼ Bᵢⱼ^2 - (4/n) ∑ᵢ (∑ⱼ Bᵢⱼ)^2`
for an `n × n` real matrix `B` (source Section 2, line 189). -/
@[expose] noncomputable def drnovsekQuad {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (4 * ((n : ℝ) - 1) ^ 2 / (n * (n - 2))) * (∑ i, ∑ j, B i j ^ 2) -
    (4 / (n : ℝ)) * ∑ i, (∑ j, B i j) ^ 2

/-- Definitional expansion of `drnovsekQuad`. -/
theorem drnovsekQuad_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    drnovsekQuad B =
      (4 * ((n : ℝ) - 1) ^ 2 / (n * (n - 2))) * (∑ i, ∑ j, B i j ^ 2) -
        (4 / (n : ℝ)) * ∑ i, (∑ j, B i j) ^ 2 :=
  rfl

@[simp, grind =]
theorem drnovsekQuad_zero {n : ℕ} : drnovsekQuad (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [drnovsekQuad_def]

/-- Drnovšek's row-sum deviation vector `r = B 1 - ((n - 1)^2 / (2(n - 2))) • 1`
for an `n × n` real matrix `B` (source Section 2, line 198). -/
@[expose] noncomputable def drnovsekRowDev {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ (∑ j, B i j) - ((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2))

/-- Definitional expansion of `drnovsekRowDev`. -/
theorem drnovsekRowDev_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    drnovsekRowDev B = fun i ↦ (∑ j, B i j) - ((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2)) :=
  rfl

@[simp, grind =]
theorem drnovsekRowDev_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    drnovsekRowDev B i = (∑ j, B i j) - ((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2)) :=
  rfl

/-- Drnovšek's quadratic gap `c = n(n^2 - 2n + 2) / (n - 2) - h(B)`
for an `n × n` real matrix `B` (source Section 2, line 198). -/
@[expose] noncomputable def drnovsekGap {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / (n - 2) - drnovsekQuad B

/-- Definitional expansion of `drnovsekGap`. -/
theorem drnovsekGap_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    drnovsekGap B = (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / (n - 2) - drnovsekQuad B :=
  rfl

@[simp, grind =]
theorem drnovsekGap_zero {n : ℕ} :
    drnovsekGap (0 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / (n - 2) := by
  simp [drnovsekGap_def]

/-- Drnovšek's auxiliary difference matrix `H(B)` measuring the scaled discrepancy between the
lower-right blocks of `F(B)` and `G(B)` (source Section 2, line 185). -/
@[expose] noncomputable def drnovsekH {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((Real.sqrt (n * (n - 2))) / (2 * (n - 1))) •
    ((((Real.sqrt (n / (n - 2))) * (n / 2)) • B⁻¹) -
      ((Real.sqrt ((n - 2) / n)) •
        (((2 * ((n : ℝ) - 1) / (n - 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) 1) * Bᵀ)))

/-- Definitional expansion of `drnovsekH`. -/
theorem drnovsekH_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    drnovsekH B =
      ((Real.sqrt (n * (n - 2))) / (2 * (n - 1))) •
        ((((Real.sqrt (n / (n - 2))) * (n / 2)) • B⁻¹) -
          ((Real.sqrt ((n - 2) / n)) •
            (((2 * ((n : ℝ) - 1) / (n - 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) 1) * Bᵀ))) :=
  rfl

private lemma sqrt_mul_div_identities {n : ℕ} (hn_gt : 2 < n) :
    Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) = n ∧
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) * Real.sqrt (((n : ℝ) - 2) / n) = (n : ℝ) - 2 ∧
      Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * Real.sqrt (((n : ℝ) - 2) / n) = 1 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_mul (by positivity),
      show (n : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) / ((n : ℝ) - 2)) = (n : ℝ) ^ 2 by
        field_simp,
      Real.sqrt_sq hn0.le]
  · rw [← Real.sqrt_mul (by positivity),
      show (n : ℝ) * ((n : ℝ) - 2) * (((n : ℝ) - 2) / n) = ((n : ℝ) - 2) ^ 2 by
        field_simp,
      Real.sqrt_sq hn2.le]
  · rw [← Real.sqrt_mul (by positivity),
      show ((n : ℝ) / ((n : ℝ) - 2)) * (((n : ℝ) - 2) / n) = 1 by field_simp,
      Real.sqrt_one]

/-- Simplified algebraic form of `drnovsekH` for `2 < n`. -/
theorem drnovsekH_eq {n : ℕ} (hn_gt : 2 < n) (B : Matrix (Fin n) (Fin n) ℝ) :
    drnovsekH B =
      ((n : ℝ) ^ 2 / (4 * (n - 1))) • B⁻¹ - Bᵀ +
        (((n : ℝ) - 2) / (n * (n - 1))) • Matrix.vecMulVec (1 : Fin n → ℝ) (B *ᵥ 1) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨hsqrt1, hsqrt2, _⟩ := sqrt_mul_div_identities hn_gt
  rw [drnovsekH_def, smul_sub, smul_smul, smul_smul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, smul_sub,
    smul_smul, smul_smul]
  have hc1 :
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1)) *
          (Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / 2)) =
        (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) := by
    calc
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1)) *
          (Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / 2))
        = (Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 2))) *
            (n : ℝ) / (4 * ((n : ℝ) - 1)) := by field_simp; ring
      _ = (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) := by rw [hsqrt1]; ring
  have hc2 :
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1)) *
          Real.sqrt (((n : ℝ) - 2) / n) * (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) =
        1 := by
    calc
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1)) *
          Real.sqrt (((n : ℝ) - 2) / n) * (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2))
        = (Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) * Real.sqrt (((n : ℝ) - 2) / n)) /
            ((n : ℝ) - 2) * ((2 * ((n : ℝ) - 1)) / (2 * ((n : ℝ) - 1))) := by field_simp
      _ = 1 := by rw [hsqrt2]; field_simp
  have hc3 :
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1)) *
          Real.sqrt (((n : ℝ) - 2) / n) * (2 / (n : ℝ)) =
        ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    calc
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1)) *
          Real.sqrt (((n : ℝ) - 2) / n) * (2 / (n : ℝ))
        = (Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) * Real.sqrt (((n : ℝ) - 2) / n)) *
            (2 / ((n : ℝ) * (2 * ((n : ℝ) - 1)))) := by field_simp
      _ = ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by rw [hsqrt2]; field_simp
  rw [hc1, hc2, hc3, one_smul]
  abel

end EvenDefs

/-! ### Block matrices F and G and quadratic bound -/

section ChengEvenBound

private noncomputable def drnovsekF {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
    ((Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / 2)) • B⁻¹)

private noncomputable def drnovsekG {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
    (Real.sqrt (((n : ℝ) - 2) / n) •
      (((2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) 1) * Bᵀ))

private lemma frobenius_real_inner_fromBlocks {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (A₁₁ B₁₁ : Matrix α γ ℝ) (A₁₂ B₁₂ : Matrix α δ ℝ)
    (A₂₁ B₂₁ : Matrix β γ ℝ) (A₂₂ B₂₂ : Matrix β δ ℝ) :
    ⟪Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂, Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂⟫_ℝ =
      ⟪A₁₁, B₁₁⟫_ℝ + ⟪A₁₂, B₁₂⟫_ℝ + ⟪A₂₁, B₂₁⟫_ℝ + ⟪A₂₂, B₂₂⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring

private lemma frobenius_real_inner_borderBlock (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) A,
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) B⟫_ℝ =
      2 * (n : ℝ) + ⟪A, B⟫_ℝ := by
  rw [frobenius_real_inner_fromBlocks, inner_zero_left, zero_add]
  have h12 : ⟪Matrix.of (fun (_ : Unit) (_ : Fin n) ↦ (1 : ℝ)), Matrix.of (fun _ _ ↦ 1)⟫_ℝ =
      (n : ℝ) := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp
  have h21 : ⟪Matrix.of (fun (_ : Fin n) (_ : Unit) ↦ (1 : ℝ)), Matrix.of (fun _ _ ↦ 1)⟫_ℝ =
      (n : ℝ) := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp
  rw [h12, h21]
  ring

private lemma drnovsekF_norm_sq {n : ℕ} (hn_gt : 2 < n) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖drnovsekF B‖ ^ 2 = 2 * (n : ℝ) + ((n : ℝ) ^ 3 / (4 * ((n : ℝ) - 2))) * ‖B⁻¹‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  rw [drnovsekF, ← real_inner_self_eq_norm_sq, frobenius_real_inner_borderBlock,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

private lemma drnovsekG_norm_sq {n : ℕ} (hn_gt : 2 < n) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖drnovsekG B‖ ^ 2 = 2 * (n : ℝ) + drnovsekQuad B := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  rw [drnovsekG, ← real_inner_self_eq_norm_sq, frobenius_real_inner_borderBlock]
  set M : Matrix (Fin n) (Fin n) ℝ :=
    (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) 1
  have hM_mul : M * Bᵀ =
      (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) • Bᵀ -
        (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) (B *ᵥ 1) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.vecMulVec_mul,
      Matrix.vecMul_transpose]
  have hMB_sq : ‖M * Bᵀ‖ ^ 2 =
      (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) ^ 2) * (∑ i, ∑ j, B i j ^ 2) -
        (4 / ((n : ℝ) - 2)) * ∑ i, (∑ j, B i j) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, hM_mul, Finset.sum_comm]
    have hrow : ∀ j : Fin n,
        ∑ i : Fin n,
          (((2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) • Bᵀ -
            (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) (B *ᵥ 1)) i j) ^ 2 =
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) ^ 2) * (∑ i : Fin n, B j i ^ 2) -
            (4 / ((n : ℝ) - 2)) * (∑ k : Fin n, B j k) ^ 2 := by
      intro j
      set S : ℝ := ∑ k : Fin n, B j k
      have hB1 : (B *ᵥ 1) j = S := by
        simp [S, Matrix.mulVec, dotProduct]
      have hterm : ∀ i : Fin n,
          (((2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) • Bᵀ -
            (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) (B *ᵥ 1)) i j) ^ 2 =
            (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) ^ 2) * B j i ^ 2 -
              (8 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2))) * S * B j i +
              (4 / (n : ℝ) ^ 2) * S ^ 2 := by
        intro i
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, Pi.one_apply, one_mul, smul_eq_mul, smul_eq_mul, hB1]
        field_simp
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) ^ 2) * (∑ i : Fin n, B j i ^ 2) -
          (8 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2))) * S * S +
          (n : ℝ) * ((4 / (n : ℝ) ^ 2) * S ^ 2) = _
      field_simp
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h22 :
      ⟪Real.sqrt (((n : ℝ) - 2) / n) • (M * Bᵀ), Real.sqrt (((n : ℝ) - 2) / n) • (M * Bᵀ)⟫_ℝ =
        drnovsekQuad B := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (by positivity), hMB_sq, drnovsekQuad_def]
    field_simp
  rw [h22]

private lemma drnovsekF_inner_drnovsekG {n : ℕ} (hn_gt : 2 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_unit : IsUnit B) :
    ⟪drnovsekF B, drnovsekG B⟫_ℝ = (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  obtain ⟨_, _, hsqrt3⟩ := sqrt_mul_div_identities hn_gt
  rw [drnovsekF, drnovsekG, frobenius_real_inner_borderBlock]
  set M : Matrix (Fin n) (Fin n) ℝ :=
    (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) 1
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hBt_inv : Bᵀ * B⁻¹ᵀ = 1 := by
    have h := congrArg Matrix.transpose (Matrix.nonsing_inv_mul B hB_det)
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at h
  have htrace_inner : ⟪B⁻¹, M * Bᵀ⟫_ℝ = M.trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.trace_mul_comm, Matrix.mul_assoc, hBt_inv, Matrix.mul_one]
  have hM_trace : M.trace = 2 * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) := by
    simp only [M, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_vecMulVec, _root_.one_dotProduct_one, smul_eq_mul]
    field_simp
    ring
  have h22 :
      ⟪(Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / 2)) • B⁻¹,
        Real.sqrt (((n : ℝ) - 2) / n) • (M * Bᵀ)⟫_ℝ =
        (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) := by
    rw [frobenius_inner_smul_left, conj_trivial, ← inner_conj_symm B⁻¹,
      frobenius_inner_smul_left, map_mul, conj_trivial, conj_trivial, inner_conj_symm,
      htrace_inner, hM_trace]
    calc
      Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / 2) *
          (Real.sqrt (((n : ℝ) - 2) / n) * (2 * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2)))
        = (Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * Real.sqrt (((n : ℝ) - 2) / n)) *
            ((n : ℝ) / 2 * (2 * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2))) := by ring
      _ = (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) := by
          rw [hsqrt3, one_mul]
          field_simp
  rw [h22]
  field_simp
  ring

private lemma drnovsekF_sub_drnovsekG_norm_sq {n : ℕ} (hn_gt : 2 < n)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖drnovsekF B - drnovsekG B‖ ^ 2 =
      (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * ‖drnovsekH B‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) := Real.sqrt_pos.mpr (by positivity)
  set D : Matrix (Fin n) (Fin n) ℝ :=
    (Real.sqrt ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / 2)) • B⁻¹ -
      Real.sqrt (((n : ℝ) - 2) / n) •
        (((2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (2 / (n : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) 1) * Bᵀ)
  have hsub : drnovsekF B - drnovsekG B = Matrix.fromBlocks 0 0 0 D := by
    ext (i | i) (j | j) <;> simp [drnovsekF, drnovsekG, D]
  have hD : D = (2 * ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) • drnovsekH B := by
    rw [drnovsekH_def]
    change D = (2 * ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) •
      ((Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1))) • D)
    rw [smul_smul,
      show 2 * ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) *
          (Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 1))) = 1 by field_simp,
      one_smul]
  rw [hsub, ← real_inner_self_eq_norm_sq, frobenius_real_inner_fromBlocks,
    inner_zero_left, inner_zero_left, inner_zero_left, real_inner_self_eq_norm_sq, hD,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Upper bound `h(B) ≤ n(n^2 - 2n + 2) / (n - 2)` on Drnovšek's quadratic functional for even
`n > 2` and entrywise nonnegative matrices `B` with `‖B‖_max ≤ 1`
(source Section 2, lines 191--192). -/
theorem drnovsekQuad_le {n : ℕ} (hn_gt : 2 < n) (hn_even : Even n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_max : Matrix.maxNorm B ≤ 1) :
    drnovsekQuad B ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / (n - 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  set a : ℝ := 4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))
  set b : ℝ := 4 / (n : ℝ)
  have hab : b < a := by
    have hdiff : a - b =
        4 * (((n : ℝ) - 2) ^ 2 + ((n : ℝ) - 2) + 1) / ((n : ℝ) * ((n : ℝ) - 2)) := by
      simp only [a, b]
      field_simp
      ring
    have hpos : 0 < a - b := by
      rw [hdiff]
      positivity
    linarith
  obtain ⟨p, hp⟩ := hn_even
  have hp_pos : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hp_sub : (p : ℝ) - 1 ≠ 0 := by
    have : 1 < p := by omega
    have : (1 : ℝ) < p := by exact_mod_cast this
    linarith
  have hrow_bound : ∀ i : Fin n,
      a * (∑ j : Fin n, B i j ^ 2) - b * (∑ j : Fin n, B i j) ^ 2 ≤
        ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) := by
    intro i
    have hrow : ∀ j : Fin n, 0 ≤ B i j ∧ B i j ≤ 1 := fun j ↦
      ⟨hB_nn i j, le_trans (le_abs_self (B i j))
        (le_trans (Matrix.abs_apply_le_maxNorm B i j) hB_max)⟩
    obtain ⟨y, hy_bin, hy_le, _⟩ := sum_sq_sub_sq_sum_le_max_binary a b hab (B i) hrow
    let S : ℕ := (Finset.univ.filter fun j : Fin n ↦ y j = 1).card
    have hy_sum : ∑ j : Fin n, y j = (S : ℝ) := by
      calc
        ∑ j : Fin n, y j
          = ∑ j : Fin n, (if y j = 1 then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by rcases hy_bin j with h | h <;> simp [h]
        _ = (S : ℝ) := by rw [Finset.sum_boole]
    have hy_sq : ∑ j : Fin n, y j ^ 2 = (S : ℝ) := by
      calc
        ∑ j : Fin n, y j ^ 2
          = ∑ j : Fin n, (if y j = 1 then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by rcases hy_bin j with h | h <;> simp [h]
        _ = (S : ℝ) := by rw [Finset.sum_boole]
    let d : ℤ := (S : ℤ) - (p : ℤ)
    have hd_nonneg : 0 ≤ d * (((n : ℤ) - 2) * d - 1) := by
      have hn2Z : (1 : ℤ) ≤ (n : ℤ) - 2 := by omega
      rcases lt_trichotomy d 0 with hd | hd | hd
      · have hneg : ((n : ℤ) - 2) * d - 1 ≤ 0 := by nlinarith
        nlinarith
      · rw [hd]
        norm_num
      · have hpos : 0 ≤ ((n : ℤ) - 2) * d - 1 := by nlinarith
        nlinarith
    have hd_real : (0 : ℝ) ≤ (d : ℝ) * (((n : ℝ) - 2) * (d : ℝ) - 1) := by
      exact_mod_cast hd_nonneg
    have hS_real : (S : ℝ) = (p : ℝ) + (d : ℝ) := by
      have hS_int : (S : ℤ) = (p : ℤ) + d := by simp [d]
      exact_mod_cast hS_int
    have hn_real : (n : ℝ) = 2 * (p : ℝ) := by
      have : (n : ℤ) = 2 * (p : ℤ) := by omega
      exact_mod_cast this
    have hid :
        ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) - (a * (S : ℝ) - b * (S : ℝ) ^ 2) =
          (4 / ((n : ℝ) * ((n : ℝ) - 2))) * ((d : ℝ) * (((n : ℝ) - 2) * (d : ℝ) - 1)) := by
      simp only [a, b, hS_real, hn_real]
      field_simp
      ring
    have hcoeff : 0 ≤ 4 / ((n : ℝ) * ((n : ℝ) - 2)) := by positivity
    have hdiff_nn : 0 ≤ ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) -
        (a * (∑ j : Fin n, y j ^ 2) - b * (∑ j : Fin n, y j) ^ 2) := by
      rw [hy_sq, hy_sum, hid]
      exact mul_nonneg hcoeff hd_real
    linarith
  have hsum :
      drnovsekQuad B =
        ∑ i : Fin n, (a * (∑ j : Fin n, B i j ^ 2) - b * (∑ j : Fin n, B i j) ^ 2) := by
    rw [drnovsekQuad_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    drnovsekQuad B
      = ∑ i : Fin n, (a * (∑ j : Fin n, B i j ^ 2) - b * (∑ j : Fin n, B i j) ^ 2) := hsum
    _ ≤ ∑ _i : Fin n, ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow_bound i
    _ = (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / (n - 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Cheng--Drnovšek lower bound for even-dimensional invertible entrywise nonnegative matrices:
`(2 * √(n^2 - 2n + 2) / n) * ‖A‖_max⁻¹ ≤ ‖A⁻¹‖_F` for `2 < n` even
(source Section 2, lines 186--193). -/
theorem cheng_even_inv_maxNorm_le_frobenius_norm_inv (n : ℕ) (hn_gt : 2 < n) (hn_even : Even n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_nn : ∀ i j, 0 ≤ A i j) (hA_unit : IsUnit A) :
    (2 * Real.sqrt ((n : ℝ) ^ 2 - 2 * n + 2) / n) * (Matrix.maxNorm A)⁻¹ ≤ ‖A⁻¹‖ := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hAne : A ≠ 0 := by
    rintro rfl
    have h01 : (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa only [hA_unit.unit_spec, Matrix.zero_mul] using hA_unit.unit.mul_inv
    let i0 : Fin n := ⟨0, by omega⟩
    have h01e := congrFun (congrFun h01 i0) i0
    simp at h01e
  have hm_pos : 0 < Matrix.maxNorm A := maxNorm_pos_of_ne_zero hAne
  set m : ℝ := Matrix.maxNorm A
  set B : Matrix (Fin n) (Fin n) ℝ := m⁻¹ • A
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (hA_nn i j)
  have hmB : Matrix.maxNorm B = 1 := by
    rw [Matrix.maxNorm_smul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_cancel₀ hm_pos.ne']
  obtain ⟨hB_unit, hB_inv⟩ := isUnit_smul_and_inv (inv_ne_zero hm_pos.ne') hA_unit
  rw [inv_inv] at hB_inv
  have hB_inv_norm : ‖B⁻¹‖ = m * ‖A⁻¹‖ := by
    rw [hB_inv, norm_smul, Real.norm_of_nonneg hm_pos.le]
  have hinner := drnovsekF_inner_drnovsekG hn_gt hB_unit
  have hF_sq := drnovsekF_norm_sq hn_gt B
  have hG_sq := drnovsekG_norm_sq hn_gt B
  have hquad := drnovsekQuad_le hn_gt hn_even B hB_nn hmB.le
  have hcs : ⟪drnovsekF B, drnovsekG B⟫_ℝ ^ 2 ≤ ‖drnovsekF B‖ ^ 2 * ‖drnovsekG B‖ ^ 2 := by
    have h := real_inner_le_norm (drnovsekF B) (drnovsekG B)
    have hnonneg : 0 ≤ ⟪drnovsekF B, drnovsekG B⟫_ℝ := by
      rw [hinner]
      have hnum : 0 ≤ (n : ℝ) ^ 2 - 2 := by
        have : (2 : ℝ) < n := by exact_mod_cast hn_gt
        nlinarith
      positivity
    rw [← mul_pow]
    exact pow_le_pow_left₀ hnonneg h 2
  have hG_bound : ‖drnovsekG B‖ ^ 2 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) := by
    rw [hG_sq]
    have hid : 2 * (n : ℝ) + (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) =
        (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) := by
      field_simp
      ring
    linarith
  have hK_pos : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) := by
    have hnum : 0 < (n : ℝ) ^ 2 - 2 := by
      have : (2 : ℝ) < n := by exact_mod_cast hn_gt
      nlinarith
    positivity
  have hFG :
      ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) ^ 2 ≤
        ‖drnovsekF B‖ ^ 2 * ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) := by
    calc
      ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) ^ 2
        = ⟪drnovsekF B, drnovsekG B⟫_ℝ ^ 2 := by rw [hinner]
      _ ≤ ‖drnovsekF B‖ ^ 2 * ‖drnovsekG B‖ ^ 2 := hcs
      _ ≤ ‖drnovsekF B‖ ^ 2 * ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hG_bound (sq_nonneg _)
  have hF_ge : (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) ≤ ‖drnovsekF B‖ ^ 2 := by
    rw [sq] at hFG
    exact le_of_mul_le_mul_right hFG hK_pos
  have hBinv_sq :
      (4 * ((n : ℝ) ^ 2 - 2 * n + 2) / (n : ℝ) ^ 2) ≤ ‖B⁻¹‖ ^ 2 := by
    rw [hF_sq] at hF_ge
    have hdiff :
        (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) - 2 * (n : ℝ) =
          (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) := by
      field_simp
      ring
    have hstep : (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2) ≤
        ((n : ℝ) ^ 3 / (4 * ((n : ℝ) - 2))) * ‖B⁻¹‖ ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep
      (show 0 ≤ 4 * ((n : ℝ) - 2) / (n : ℝ) ^ 3 by positivity)
    have hl :
        (4 * ((n : ℝ) - 2) / (n : ℝ) ^ 3) *
            ((n : ℝ) * ((n : ℝ) ^ 2 - 2 * n + 2) / ((n : ℝ) - 2)) =
          4 * ((n : ℝ) ^ 2 - 2 * n + 2) / (n : ℝ) ^ 2 := by
      field_simp
    have hr :
        (4 * ((n : ℝ) - 2) / (n : ℝ) ^ 3) *
            (((n : ℝ) ^ 3 / (4 * ((n : ℝ) - 2))) * ‖B⁻¹‖ ^ 2) = ‖B⁻¹‖ ^ 2 := by
      field_simp
    linarith
  have hpoly_nn : 0 ≤ (n : ℝ) ^ 2 - 2 * n + 2 := by
    have : (n : ℝ) ^ 2 - 2 * n + 2 = ((n : ℝ) - 1) ^ 2 + 1 := by ring
    linarith [sq_nonneg ((n : ℝ) - 1)]
  have hsqrt_sq :
      (2 * Real.sqrt ((n : ℝ) ^ 2 - 2 * n + 2) / n) ^ 2 =
        4 * ((n : ℝ) ^ 2 - 2 * n + 2) / (n : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hpoly_nn]
    ring
  have hBinv_ge : 2 * Real.sqrt ((n : ℝ) ^ 2 - 2 * n + 2) / n ≤ ‖B⁻¹‖ := by
    rw [← hsqrt_sq] at hBinv_sq
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hBinv_sq
  rw [hB_inv_norm] at hBinv_ge
  calc
    (2 * Real.sqrt ((n : ℝ) ^ 2 - 2 * n + 2) / n) * m⁻¹
      ≤ (m * ‖A⁻¹‖) * m⁻¹ := mul_le_mul_of_nonneg_right hBinv_ge (inv_nonneg.mpr hm_pos.le)
    _ = ‖A⁻¹‖ := by field_simp

end ChengEvenBound

/-! ### Even-dimension counterexample structure and witness -/

section EvenProp

private lemma drnovsekF_norm_sq_le_of_inv_le {n : ℕ} (hn_gt : 2 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) :
    ‖drnovsekF B‖ ^ 2 ≤
      (n : ℝ) * ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4) /
        (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hn_add1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [drnovsekF_norm_sq hn_gt B]
  have hinv_sq : ‖B⁻¹‖ ^ 2 ≤ ((2 * (n : ℝ)) / ((n : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hB_inv 2
  have hmul := mul_le_mul_of_nonneg_left hinv_sq
    (show 0 ≤ (n : ℝ) ^ 3 / (4 * ((n : ℝ) - 2)) by positivity)
  have hid :
      2 * (n : ℝ) + ((n : ℝ) ^ 3 / (4 * ((n : ℝ) - 2))) * ((2 * (n : ℝ)) / ((n : ℝ) + 1)) ^ 2 =
        (n : ℝ) * ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4) /
          (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) := by
    field_simp
    ring
  linarith

private lemma drnovsekGap_lt_one {n : ℕ} (hn4 : 4 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_unit : IsUnit B) (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) :
    drnovsekGap B < 1 := by
  have hn_gt : 2 < n := by omega
  have hnR4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn_add1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpoly_denom : 0 < (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4 := by
    have hsq : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcu : (64 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hF_norm_le := drnovsekF_norm_sq_le_of_inv_le hn_gt hB_inv
  have hG_norm_eq :
      ‖drnovsekG B‖ ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) - drnovsekGap B := by
    rw [drnovsekG_norm_sq hn_gt B, drnovsekGap_def]
    field_simp
    ring
  have hinner := drnovsekF_inner_drnovsekG hn_gt hB_unit
  have hcs : ⟪drnovsekF B, drnovsekG B⟫_ℝ ^ 2 ≤ ‖drnovsekF B‖ ^ 2 * ‖drnovsekG B‖ ^ 2 := by
    have h := real_inner_le_norm (drnovsekF B) (drnovsekG B)
    have hnonneg : 0 ≤ ⟪drnovsekF B, drnovsekG B⟫_ℝ := by
      rw [hinner]
      have hnum : 0 ≤ (n : ℝ) ^ 2 - 2 := by nlinarith
      positivity
    rw [← mul_pow]
    exact pow_le_pow_left₀ hnonneg h 2
  have hbound :
      ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) ^ 2 ≤
        ((n : ℝ) * ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4) /
          (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2)) *
          ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) - drnovsekGap B) := by
    calc
      ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) ^ 2
        = ⟪drnovsekF B, drnovsekG B⟫_ℝ ^ 2 := by rw [hinner]
      _ ≤ ‖drnovsekF B‖ ^ 2 * ‖drnovsekG B‖ ^ 2 := hcs
      _ ≤ ((n : ℝ) * ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4) /
            (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2)) * ‖drnovsekG B‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hF_norm_le (sq_nonneg _)
      _ = _ := by rw [hG_norm_eq]
  by_contra hc_ge
  push Not at hc_ge
  have hbound1 :
      ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) ^ 2 ≤
        ((n : ℝ) * ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4) /
          (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2)) *
          ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) - 1) :=
    le_trans hbound (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hdiff_id :
      ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) ^ 2 -
          ((n : ℝ) * ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4) /
            (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2)) *
            ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) - 1) =
        (n : ℝ) * (2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 5) + 4 * (n : ℝ) + 8) /
          (((n : ℝ) - 2) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    field_simp
    ring
  have hdiff_pos :
      0 < (n : ℝ) * (2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 5) + 4 * (n : ℝ) + 8) /
        (((n : ℝ) - 2) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    have hn5 : 0 < (n : ℝ) ^ 2 - 5 := by nlinarith
    positivity
  linarith

private lemma drnovsekRowDev_norm_sq_add_binary_gap {n : ℕ} (hn_gt : 2 < n)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖(WithLp.toLp 2 (drnovsekRowDev B) : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        ((n : ℝ) - 1) ^ 2 / (n - 2) * ∑ i, ∑ j, B i j * (1 - B i j) =
      drnovsekGap B * n / 4 + (n : ℝ) / (4 * ((n : ℝ) - 2) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  rw [EuclideanSpace.real_norm_sq_eq]
  set R : ℝ := ∑ i : Fin n, drnovsekRowDev B i ^ 2
  set D : ℝ := ∑ i : Fin n, ∑ j : Fin n, B i j * (1 - B i j)
  have hsq_id : ∑ i : Fin n, ∑ j : Fin n, B i j ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, B i j) - D := by
    simp_rw [D, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcomplete : ∀ i : Fin n,
      (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * (∑ j : Fin n, B i j) -
        (4 / (n : ℝ)) * (∑ j : Fin n, B i j) ^ 2 =
        ((n : ℝ) - 1) ^ 4 / ((n : ℝ) * ((n : ℝ) - 2) ^ 2) -
          (4 / (n : ℝ)) * drnovsekRowDev B i ^ 2 := by
    intro i
    rw [drnovsekRowDev_apply]
    field_simp
    ring
  have hquad_rw :
      drnovsekQuad B =
        ((n : ℝ) - 1) ^ 4 / ((n : ℝ) - 2) ^ 2 - (4 / (n : ℝ)) * R -
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * D := by
    rw [drnovsekQuad_def, hsq_id, mul_sub,
      show ∑ i : Fin n, (∑ j : Fin n, B i j) = ∑ i : Fin n, ∑ j : Fin n, B i j from rfl,
      show (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) *
          (∑ i : Fin n, ∑ j : Fin n, B i j) -
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * D -
          (4 / (n : ℝ)) * ∑ i : Fin n, (∑ j : Fin n, B i j) ^ 2 =
        (∑ i : Fin n,
          ((4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * (∑ j : Fin n, B i j) -
            (4 / (n : ℝ)) * (∑ j : Fin n, B i j) ^ 2)) -
          (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * D by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring]
    simp_rw [hcomplete, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hc : (n : ℝ) * (((n : ℝ) - 1) ^ 4 / ((n : ℝ) * ((n : ℝ) - 2) ^ 2)) =
        ((n : ℝ) - 1) ^ 4 / ((n : ℝ) - 2) ^ 2 := by
      field_simp
    rw [hc, ← show R = ∑ i : Fin n, drnovsekRowDev B i ^ 2 from rfl]
  change R + ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) * D =
    drnovsekGap B * n / 4 + (n : ℝ) / (4 * ((n : ℝ) - 2) ^ 2)
  rw [drnovsekGap_def, hquad_rw]
  field_simp
  ring

private lemma drnovsekH_norm_sq_le {n : ℕ} (hn_gt : 2 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_unit : IsUnit B) (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) :
    ‖drnovsekH B‖ ^ 2 ≤
      ((n : ℝ) * (n - 2) / (4 * (n - 1) ^ 2)) *
        ((n : ℝ) * (n ^ 2 - 2 * n - 2) / ((n - 2) * (n + 1) ^ 2) - drnovsekGap B) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_add1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hF_norm_le := drnovsekF_norm_sq_le_of_inv_le hn_gt hB_inv
  have hG_norm_eq :
      ‖drnovsekG B‖ ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) - drnovsekGap B := by
    rw [drnovsekG_norm_sq hn_gt B, drnovsekGap_def]
    field_simp
    ring
  have hinner := drnovsekF_inner_drnovsekG hn_gt hB_unit
  have hdiff_sq := norm_sub_sq_real (drnovsekF B) (drnovsekG B)
  rw [drnovsekF_sub_drnovsekG_norm_sq hn_gt B] at hdiff_sq
  have hFG_sub :
      ‖drnovsekF B‖ ^ 2 - 2 * ⟪drnovsekF B, drnovsekG B⟫_ℝ + ‖drnovsekG B‖ ^ 2 ≤
        (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n - 2) / (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) -
          drnovsekGap B := by
    rw [hG_norm_eq, hinner]
    have hid :
        (n : ℝ) * ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 - 6 * (n : ℝ) - 4) /
            (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) -
          2 * ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2)) +
          ((n : ℝ) * ((n : ℝ) ^ 2 - 2) / ((n : ℝ) - 2) - drnovsekGap B) =
        (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n - 2) / (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) -
          drnovsekGap B := by
      field_simp
      ring
    linarith
  have hscaled :
      (4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * ‖drnovsekH B‖ ^ 2 ≤
        (n : ℝ) * ((n : ℝ) ^ 2 - 2 * n - 2) / (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) -
          drnovsekGap B := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hscaled
    (show 0 ≤ (n : ℝ) * ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1) ^ 2) by positivity)
  have hl :
      ((n : ℝ) * ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1) ^ 2)) *
          ((4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 2))) * ‖drnovsekH B‖ ^ 2) =
        ‖drnovsekH B‖ ^ 2 := by
    field_simp
  rwa [hl] at hmul

private lemma mul_transpose_add_drnovsekH {n : ℕ} (hn_gt : 2 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB_unit : IsUnit B) :
    B * (Bᵀ + drnovsekH B) =
      ((n : ℝ) ^ 2 / (4 * (n - 1))) • 1 +
      (((n : ℝ) - 1) ^ 3 / (4 * n * (n - 2))) • Matrix.vecMulVec (1 : Fin n → ℝ) 1 +
      (((n : ℝ) - 1) / (2 * n)) •
        (Matrix.vecMulVec (drnovsekRowDev B) 1 + Matrix.vecMulVec 1 (drnovsekRowDev B)) +
      (((n : ℝ) - 2) / (n * (n - 1))) •
        Matrix.vecMulVec (drnovsekRowDev B) (drnovsekRowDev B) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hmulVec_one :
      B *ᵥ 1 = drnovsekRowDev B + (((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2))) • 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.add_apply,
      drnovsekRowDev_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [drnovsekH_eq hn_gt B, hmulVec_one, Matrix.vecMulVec_add, Matrix.vecMulVec_smul,
    smul_add, smul_smul]
  have hc_const :
      (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * (((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2))) =
        ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    field_simp
  have hsum_eq :
      Bᵀ +
        (((n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1))) • B⁻¹ - Bᵀ +
          ((((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) •
              Matrix.vecMulVec (1 : Fin n → ℝ) (drnovsekRowDev B) +
            ((((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) *
              (((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2)))) •
              Matrix.vecMulVec (1 : Fin n → ℝ) 1)) =
        ((n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1))) • B⁻¹ +
          (((n : ℝ) - 1) / (2 * (n : ℝ))) • Matrix.vecMulVec (1 : Fin n → ℝ) 1 +
          (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) •
            Matrix.vecMulVec (1 : Fin n → ℝ) (drnovsekRowDev B) := by
    rw [hc_const]
    abel
  rw [hsum_eq, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv B hB_det, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hmulVec_one,
    Matrix.add_vecMulVec, Matrix.add_vecMulVec, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec,
    smul_add, smul_add, smul_smul, smul_smul]
  have hcA :
      (((n : ℝ) - 1) / (2 * (n : ℝ))) * (((n : ℝ) - 1) ^ 2 / (2 * ((n : ℝ) - 2))) =
        ((n : ℝ) - 1) ^ 3 / (4 * (n : ℝ) * ((n : ℝ) - 2)) := by
    field_simp
    ring
  rw [hcA, hc_const, smul_add]
  abel

/-- Structural properties of an even-dimensional invertible nonnegative matrix `B` with
`‖B‖_max ≤ 1` and `‖B⁻¹‖_F ≤ 2n / (n + 1)` (source Section 2, lines 197--204). -/
theorem drnovsek_even_properties
    (n : ℕ) (hn_gt : 2 < n) (hn_even : Even n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_unit : IsUnit B)
    (hB_max : Matrix.maxNorm B ≤ 1)
    (hB_inv : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1)) :
    0 ≤ drnovsekGap B ∧ drnovsekGap B < 1 ∧
      (‖(WithLp.toLp 2 (drnovsekRowDev B) : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        ((n : ℝ) - 1) ^ 2 / (n - 2) * ∑ i, ∑ j, B i j * (1 - B i j) =
        drnovsekGap B * n / 4 + (n : ℝ) / (4 * ((n : ℝ) - 2) ^ 2)) ∧
      ‖drnovsekH B‖ ^ 2 ≤
        ((n : ℝ) * (n - 2) / (4 * (n - 1) ^ 2)) *
          ((n : ℝ) * (n ^ 2 - 2 * n - 2) / ((n - 2) * (n + 1) ^ 2) - drnovsekGap B) ∧
      B * (Bᵀ + drnovsekH B) =
        ((n : ℝ) ^ 2 / (4 * (n - 1))) • 1 +
        (((n : ℝ) - 1) ^ 3 / (4 * n * (n - 2))) • Matrix.vecMulVec (1 : Fin n → ℝ) 1 +
        (((n : ℝ) - 1) / (2 * n)) •
          (Matrix.vecMulVec (drnovsekRowDev B) 1 + Matrix.vecMulVec 1 (drnovsekRowDev B)) +
        (((n : ℝ) - 2) / (n * (n - 1))) •
          Matrix.vecMulVec (drnovsekRowDev B) (drnovsekRowDev B) := by
  have hn4 : 4 ≤ n := by
    rcases hn_even with ⟨k, hk⟩
    omega
  exact ⟨sub_nonneg.mpr (drnovsekQuad_le hn_gt hn_even B hB_nn hB_max),
    drnovsekGap_lt_one hn4 hB_unit hB_inv,
    drnovsekRowDev_norm_sq_add_binary_gap hn_gt B,
    drnovsekH_norm_sq_le hn_gt hB_unit hB_inv,
    mul_transpose_add_drnovsekH hn_gt hB_unit⟩

/-- Concrete non-vacuity and strict-inequality witness for Cheng--Drnovšek's even-dimension lower
bound on `1 : Matrix (Fin 4) (Fin 4) ℝ`, where
`(2 * √10 / 4) * 1⁻¹ < 2 = ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹‖`. -/
theorem cheng_even_witness_fin4 :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1
    (∀ i j, 0 ≤ A i j) ∧ IsUnit A ∧ Matrix.maxNorm A = 1 ∧ ‖A⁻¹‖ = 2 ∧
      (2 * Real.sqrt ((4 : ℝ) ^ 2 - 2 * 4 + 2) / 4) * (Matrix.maxNorm A)⁻¹ < ‖A⁻¹‖ := by
  intro A
  have hA_nn : ∀ i j : Fin 4, 0 ≤ A i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [A, hij]
  have hA_unit : IsUnit A := isUnit_one
  have hmax : Matrix.maxNorm A = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.maxNorm_le_iff zero_le_one]
      intro i j
      by_cases hij : i = j <;> simp [A, hij]
    · calc
        (1 : ℝ) = |A 0 0| := by simp [A]
        _ ≤ Matrix.maxNorm A := Matrix.abs_apply_le_maxNorm A 0 0
  have hnorm_sq : ‖A⁻¹‖ ^ 2 = 4 := by
    rw [inv_one, frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.one_apply, Fin.sum_univ_four]
    norm_num
  have hnorm : ‖A⁻¹‖ = 2 := by
    have hsq : ‖A⁻¹‖ ^ 2 = (2 : ℝ) ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hlt : (2 * Real.sqrt ((4 : ℝ) ^ 2 - 2 * 4 + 2) / 4) * (Matrix.maxNorm A)⁻¹ < ‖A⁻¹‖ := by
    rw [hmax, inv_one, mul_one, hnorm]
    have hsqrt_lt : Real.sqrt 10 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hval : ((4 : ℝ) ^ 2 - 2 * 4 + 2) = 10 := by norm_num
    rw [hval]
    linarith
  exact ⟨hA_nn, hA_unit, hmax, hnorm, hlt⟩

end EvenProp

end Papers.arxiv_2409_04354
