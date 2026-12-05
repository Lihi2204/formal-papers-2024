module

/- Source paper attribution (adapted work):
   Title: "Arbitrarily Finely Divisible Matrices"
   Authors: Priyanka Joshi, Helena Šmigoc (2024)
   Source: arXiv:2409.11125 (https://arxiv.org/abs/2409.11125)
   Copyright © 2024 Priyanka Joshi, Helena Šmigoc.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0, Section 5).
   Adaptation: Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2409_11125.StochasticLimits

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Concrete Examples for Arbitrarily Finely Divisible Matrices (`arXiv:2409.11125`, Sections 3 & 4)

Formalization of the concrete matrix families, root sequences, multiplicity rearrangement
matrices, and spectral invariants from Sections 3 and 4 of Priyanka Joshi and Helena Šmigoc,
*Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Example 3.7 (`AFDmatrices.tex`, lines 349–470)**:
   - `6 × 6` diagonal matrix `A = diag(λ, λ, λ, -λ, -λ, -λ)` (`λ > 0`), diagonal root sequence
     `B_j' → L' = diag(1, 1, -1, -1, -1, 1)`, commuting block-triangular conjugators
     `Z_j = S_j ⊕ S_j' → Z_∞`, and conjugated root sequence `B_j = Z_j B_j' Z_j⁻¹ → L` with
     constant `2 × 2` multiplicity rearrangement matrix `![![2, 1], ![1, 2]]`.
2. **Example 4.5 (`\label{ex:singularlimit}`, lines 588–617)**:
   - `4 × 4` singular irreducible stochastic limits: the `1 × 1 + 3 × 3` bipartite family
     `K₁(a, b)` with spectrum `{1, -1, 0, 0}`, and the `2 × 2 + 2 × 2` bipartite family
     `K₂(s, t, u, v)` whose characteristic polynomial `(X - 1)(X + 1)(X² - (s - t)(u - v))` gives
     spectrum `{1, -1, 0, 0}` iff `s = t` or `u = v`, with `rank = 3` when `s = t, u ≠ v` and
     `rank = 2` when `s = t, u = v`.
3. **Example 4.7 (`\label{ex:small limits}`, lines 633–734)**:
   - Eigenspace descriptions for `C₂ ⊕ C₂` (`E(1, C₂ ⊕ C₂)` and `E(-1, C₂ ⊕ C₂)`), and exact
     `2 × 2` multiplicity rearrangement constraints for `(A, C₂ ⊕ C₂)` when `A` has simple
     non-unit eigenvalues.
4. **Example 4.10 (`\label{ex:M-matrix}`, lines 760–783)**:
   - `3 × 3` nonsingular M-matrix `M`, `L = 1 ⊕ C₂`, and `A = L M⁻¹` with characteristic polynomial
     `(X - 1)(X - 1/5)(X + 1/9)`, exact stochastic root exponent set `P_+(A) = 2ℕ + 1`, and
     unique stochastic root limit `L_+(A) = {L}`.

## Main declarations

* `ex37A`, `ex37BPrime`, `ex37LPrime`, `ex37Z`, `ex37ZInf`, `ex37L`,
  `ex37BPrime_pow_two_mul`, `tendsto_ex37BPrime`, `tendsto_ex37B`,
  `ex37_multRearrangement_LPrime`, `ex37_multRearrangement_L`
* `ex45K1`, `ex45K2`, `ex45K1_properties`, `ex45K2_properties`, `ex45K2_rank_eq`
* `ex47_c2_oplus_c2_eigenspaces`
* `ex410M`, `ex410L`, `ex410A`, `ex410_properties`

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`):
* Example 3.7 (lines 349–470): `ex37A`, `ex37BPrime`, `ex37LPrime`, `ex37Z`, `ex37ZInf`, `ex37L`,
  `ex37BPrime_pow_two_mul`, `tendsto_ex37BPrime`, `tendsto_ex37B`,
  `ex37_multRearrangement_LPrime`, `ex37_multRearrangement_L`.
* Example `\label{ex:singularlimit}` (lines 588–617): `ex45K1`, `ex45K2`, `ex45K1_properties`,
  `ex45K2_properties`, `ex45K2_rank_eq`.
* Example `\label{ex:small limits}` (lines 633–734): `ex47_c2_oplus_c2_eigenspaces`.
* Example `\label{ex:M-matrix}` (lines 760–783): `ex410M`, `ex410L`, `ex410A`, `ex410_properties`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 1. Example 3.7: Conjugated 6 × 6 root sequence with constant multiplicity rearrangement -/

section Example37

/-- Diagonal matrix `A = diag(λ, λ, λ, -λ, -λ, -λ)` of Example 3.7. -/
noncomputable def ex37A (lam : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  diagonal ![lam, lam, lam, -lam, -lam, -lam]

/-- Diagonal `2j`-th root `B_j'` of `ex37A lam` for `lam > 0` and `j ≥ 1`. -/
noncomputable def ex37BPrime (lam : ℝ) (j : ℕ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ((lam ^ ((1 : ℝ) / (2 * (j : ℝ))) : ℝ) : ℂ) •
    diagonal
      ![1, 1, -1,
        -Complex.exp (Complex.I * Real.pi / (2 * (j : ℝ))),
        -Complex.exp (Complex.I * Real.pi / (2 * (j : ℝ))),
        Complex.exp (Complex.I * Real.pi / (2 * (j : ℝ)))]

/-- Diagonal limit `L' = diag(1, 1, -1, -1, -1, 1)` of `ex37BPrime lam j` as `j → ∞`. -/
noncomputable def ex37LPrime : Matrix (Fin 6) (Fin 6) ℂ :=
  diagonal ![1, 1, -1, -1, -1, 1]

/-- First `3 × 3` conjugating block `S_j` in Example 3.7. -/
noncomputable def ex37S₁ (j : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![1, (1 : ℂ) / (j : ℂ) + 1, -(1 : ℂ) / (j : ℂ) ^ 2],
      ![0, 1, ((j : ℂ) - 1) / (j : ℂ)],
      ![2, 0, 1]]

/-- Second `3 × 3` conjugating block `S_j'` in Example 3.7. -/
noncomputable def ex37S₂ (j : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![1, (3 : ℂ) / (j : ℂ) + 2, 5 - (9 : ℂ) / (j : ℂ) ^ 2],
      ![0, 1, 2 - (3 : ℂ) / (j : ℂ)],
      ![(2 : ℂ) / 3, 0, 1]]

/-- Block-diagonal conjugator `Z_j = S_j ⊕ S_j'` in Example 3.7. -/
noncomputable def ex37Z (j : ℕ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![1, (1 : ℂ) / (j : ℂ) + 1, -(1 : ℂ) / (j : ℂ) ^ 2, 0, 0, 0],
      ![0, 1, ((j : ℂ) - 1) / (j : ℂ), 0, 0, 0],
      ![2, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, (3 : ℂ) / (j : ℂ) + 2, 5 - (9 : ℂ) / (j : ℂ) ^ 2],
      ![0, 0, 0, 0, 1, 2 - (3 : ℂ) / (j : ℂ)],
      ![0, 0, 0, (2 : ℂ) / 3, 0, 1]]

/-- Limit conjugator `Z_∞ = lim_{j → ∞} Z_j` in Example 3.7. -/
noncomputable def ex37ZInf : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![1, 1, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0],
      ![2, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 2, 5],
      ![0, 0, 0, 0, 1, 2],
      ![0, 0, 0, (2 : ℂ) / 3, 0, 1]]

/-- Explicit `6 × 6` limit matrix `L` displayed in Example 3.7
(`AFDmatrices.tex`, lines 413–421). -/
noncomputable def ex37L : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0],
      ![(4 : ℂ) / 3, -(1 : ℂ) / 3, -(2 : ℂ) / 3, 0, 0, 0],
      ![(4 : ℂ) / 3, -(4 : ℂ) / 3, (1 : ℂ) / 3, 0, 0, 0],
      ![0, 0, 0, -21, 40, 30],
      ![0, 0, 0, -8, 15, 12],
      ![0, 0, 0, -4, 8, 5]]

/-- `(B_j')^{2j} = A` for all `lam > 0` and `1 ≤ j`. -/
theorem ex37BPrime_pow_two_mul {lam : ℝ} (hlam : 0 < lam) {j : ℕ} (hj : 1 ≤ j) :
    (ex37BPrime lam j) ^ (2 * j) = ex37A (lam : ℂ) := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscal : (((lam ^ ((1 : ℝ) / (2 * (j : ℝ))) : ℝ) : ℂ)) ^ (2 * j) = (lam : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    have hexp : (1 : ℝ) / (2 * (j : ℝ)) * ((2 * j : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hj_ne]
    rw [hexp, Real.rpow_one]
  set w : ℂ := Complex.exp (Complex.I * Real.pi / (2 * (j : ℝ)))
  have hw_pow : w ^ (2 * j) = -1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    have hj_c : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hj_c]
  have hneg_w_pow : (-w) ^ (2 * j) = -1 := by
    rw [neg_pow, Even.neg_one_pow (even_two_mul j), one_mul, hw_pow]
  have hdiag_pow :
      (diagonal ![(1 : ℂ), 1, -1, -w, -w, w]) ^ (2 * j) =
        diagonal ![(1 : ℂ), 1, 1, -1, -1, -1] := by
    rw [diagonal_pow]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [Even.neg_one_pow (even_two_mul j), hw_pow, hneg_w_pow]
  change (((lam ^ ((1 : ℝ) / (2 * (j : ℝ))) : ℝ) : ℂ) •
      diagonal ![(1 : ℂ), 1, -1, -w, -w, w]) ^ (2 * j) =
      diagonal ![(lam : ℂ), lam, lam, -lam, -lam, -lam]
  rw [smul_pow, hscal, hdiag_pow]
  ext k l; fin_cases k <;> fin_cases l <;> simp

/-- `B_j' → L'` as `j → ∞` (`L' ∈ complexRootLimits A`). -/
theorem tendsto_ex37BPrime {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ ex37BPrime lam (n + 1)) atTop (𝓝 ex37LPrime) ∧
      ex37LPrime ∈ complexRootLimits (ex37A (lam : ℂ)) := by
  have hc_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hzero_r : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hc_top.const_mul_atTop zero_lt_two)
  have hscal : Tendsto (fun n : ℕ ↦ ((lam ^ ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have hr := (Real.continuousAt_const_rpow hlam.ne').tendsto.comp hzero_r
    rw [Real.rpow_zero] at hr
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hzero_c : Tendsto (fun n : ℕ ↦ Complex.I * Real.pi / (2 * (((n + 1 : ℕ) : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (Complex.I * Real.pi) *
        (((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) atTop (𝓝 ((Complex.I * Real.pi) * 0)) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hzero_r)
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    push_cast; ring
  have hexp : Tendsto
      (fun n : ℕ ↦ Complex.exp (Complex.I * Real.pi / (2 * (((n + 1 : ℕ) : ℝ) : ℂ))))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hzero_c
  let f : ℂ × ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun p ↦
    p.1 • diagonal ![1, 1, -1, -p.2, -p.2, p.2]
  have hf_cont : Continuous f := by
    refine continuous_fst.smul (continuous_matrix fun k l ↦ ?_)
    fin_cases k <;> fin_cases l <;> dsimp [diagonal] <;> fun_prop
  have hf_one : f (1, 1) = ex37LPrime := by
    ext k l; fin_cases k <;> fin_cases l <;> simp [f, ex37LPrime]
  have hlim : Tendsto (fun n : ℕ ↦ ex37BPrime lam (n + 1)) atTop (𝓝 ex37LPrime) := by
    rw [← hf_one]
    exact (hf_cont.tendsto (1, 1)).comp
      ((nhds_prod_eq (x := (1 : ℂ)) (y := (1 : ℂ))).symm ▸ hscal.prodMk hexp)
  refine ⟨hlim, mem_rootLimits_of_tendsto_atTop
    (c := fun n : ℕ ↦ 2 * (n + 1)) (B := fun n : ℕ ↦ ex37BPrime lam (n + 1))
    (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by omega⟩)
    (fun n ↦ by omega) (fun _ ↦ Set.mem_univ _)
    (fun n ↦ ex37BPrime_pow_two_mul hlam (by omega)) hlim⟩

/-- Explicit inverse `Z_j⁻¹` of `ex37Z j` for `j ≥ 1`. -/
private noncomputable def ex37ZInv (j : ℕ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![(1 : ℂ) / 3, -((1 : ℂ) / (j : ℂ) + 1) / 3, (1 : ℂ) / 3, 0, 0, 0],
      ![2 * ((j : ℂ) - 1) / (3 * (j : ℂ)), (1 + (2 : ℂ) / (j : ℂ) ^ 2) / 3,
        -((j : ℂ) - 1) / (3 * (j : ℂ)), 0, 0, 0],
      ![-(2 : ℂ) / 3, 2 * ((1 : ℂ) / (j : ℂ) + 1) / 3, (1 : ℂ) / 3, 0, 0, 0],
      ![0, 0, 0, 3, -3 * ((3 : ℂ) / (j : ℂ) + 2), -3],
      ![0, 0, 0, 2 * (2 - (3 : ℂ) / (j : ℂ)), 3 - 2 * (5 - (9 : ℂ) / (j : ℂ) ^ 2),
        -3 * (2 - (3 : ℂ) / (j : ℂ))],
      ![0, 0, 0, -2, 2 * ((3 : ℂ) / (j : ℂ) + 2), 3]]

/-- Explicit inverse `Z_∞⁻¹` of `ex37ZInf`. -/
private noncomputable def ex37ZInfInv : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![(1 : ℂ) / 3, -(1 : ℂ) / 3, (1 : ℂ) / 3, 0, 0, 0],
      ![(2 : ℂ) / 3, (1 : ℂ) / 3, -(1 : ℂ) / 3, 0, 0, 0],
      ![-(2 : ℂ) / 3, (2 : ℂ) / 3, (1 : ℂ) / 3, 0, 0, 0],
      ![0, 0, 0, 3, -6, -3],
      ![0, 0, 0, 4, -7, -6],
      ![0, 0, 0, -2, 4, 3]]

private noncomputable def ex37AMat (lam : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![lam, 0, 0, 0, 0, 0],
      ![0, lam, 0, 0, 0, 0],
      ![0, 0, lam, 0, 0, 0],
      ![0, 0, 0, -lam, 0, 0],
      ![0, 0, 0, 0, -lam, 0],
      ![0, 0, 0, 0, 0, -lam]]

private lemma ex37A_eq_ex37AMat (lam : ℂ) : ex37A lam = ex37AMat lam := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [ex37A, ex37AMat]

private lemma ex37Z_mul_inv {j : ℕ} (hj : 1 ≤ j) : ex37Z j * ex37ZInv j = 1 := by
  have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext k l; fin_cases k <;> fin_cases l <;>
    simp [ex37Z, ex37ZInv, Matrix.mul_apply, Fin.sum_univ_six] <;>
    field_simp [hj_ne] <;> ring

private lemma ex37Z_inv_mul {j : ℕ} (hj : 1 ≤ j) : ex37ZInv j * ex37Z j = 1 := by
  have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext k l; fin_cases k <;> fin_cases l <;>
    simp [ex37Z, ex37ZInv, Matrix.mul_apply, Fin.sum_univ_six] <;>
    field_simp [hj_ne] <;> ring

private lemma ex37ZInf_mul_inv : ex37ZInf * ex37ZInfInv = 1 := by
  ext k l; fin_cases k <;> fin_cases l <;>
    simp [ex37ZInf, ex37ZInfInv, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

private lemma ex37ZInf_inv_mul : ex37ZInfInv * ex37ZInf = 1 := by
  ext k l; fin_cases k <;> fin_cases l <;>
    simp [ex37ZInf, ex37ZInfInv, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

private lemma ex37ZInf_conj : ex37ZInf * ex37LPrime * ex37ZInf⁻¹ = ex37L := by
  rw [Matrix.inv_eq_right_inv ex37ZInf_mul_inv]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [ex37ZInf, ex37LPrime, ex37ZInfInv, ex37L, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_six] <;>
    norm_num

private lemma ex37Z_commute (j : ℕ) (lam : ℂ) : Commute (ex37Z j) (ex37A lam) := by
  rw [Commute, SemiconjBy, ex37A_eq_ex37AMat]; ext k l
  fin_cases k <;> fin_cases l <;>
    simp [ex37Z, ex37AMat, Matrix.mul_apply, Fin.sum_univ_six] <;> ring

private lemma ex37ZInf_commute (lam : ℂ) : Commute ex37ZInf (ex37A lam) := by
  rw [Commute, SemiconjBy, ex37A_eq_ex37AMat]; ext k l
  fin_cases k <;> fin_cases l <;>
    simp [ex37ZInf, ex37AMat, Matrix.mul_apply, Fin.sum_univ_six] <;> ring

/-- Every `ex37Z j` (`1 ≤ j`) and `ex37ZInf` are invertible, commute with `ex37A lam`, and
`ex37ZInf * ex37LPrime * ex37ZInf⁻¹ = ex37L`. -/
theorem ex37Z_properties (lam : ℂ) :
    (∀ j : ℕ, 1 ≤ j → IsUnit (ex37Z j) ∧ Commute (ex37Z j) (ex37A lam)) ∧
      IsUnit ex37ZInf ∧ Commute ex37ZInf (ex37A lam) ∧
      ex37ZInf * ex37LPrime * ex37ZInf⁻¹ = ex37L :=
  ⟨fun j hj ↦
    ⟨⟨⟨ex37Z j, ex37ZInv j, ex37Z_mul_inv hj, ex37Z_inv_mul hj⟩, rfl⟩, ex37Z_commute j lam⟩,
    ⟨⟨ex37ZInf, ex37ZInfInv, ex37ZInf_mul_inv, ex37ZInf_inv_mul⟩, rfl⟩,
    ex37ZInf_commute lam, ex37ZInf_conj⟩

private noncomputable def ex37G (invJ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![1, invJ + 1, -(invJ ^ 2), 0, 0, 0],
      ![0, 1, 1 - invJ, 0, 0, 0],
      ![2, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 3 * invJ + 2, 5 - 9 * invJ ^ 2],
      ![0, 0, 0, 0, 1, 2 - 3 * invJ],
      ![0, 0, 0, (2 : ℂ) / 3, 0, 1]]

private noncomputable def ex37GInv (invJ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![(1 : ℂ) / 3, -(invJ + 1) / 3, (1 : ℂ) / 3, 0, 0, 0],
      ![2 * (1 - invJ) / 3, (1 + 2 * invJ ^ 2) / 3, -(1 - invJ) / 3, 0, 0, 0],
      ![-(2 : ℂ) / 3, 2 * (invJ + 1) / 3, (1 : ℂ) / 3, 0, 0, 0],
      ![0, 0, 0, 3, -3 * (3 * invJ + 2), -3],
      ![0, 0, 0, 2 * (2 - 3 * invJ), 3 - 2 * (5 - 9 * invJ ^ 2), -3 * (2 - 3 * invJ)],
      ![0, 0, 0, -2, 2 * (3 * invJ + 2), 3]]

private lemma ex37G_zero : ex37G 0 = ex37ZInf := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [ex37G, ex37ZInf]

private lemma ex37GInv_zero : ex37GInv 0 = ex37ZInf⁻¹ := by
  rw [Matrix.inv_eq_right_inv ex37ZInf_mul_inv]
  ext k l; fin_cases k <;> fin_cases l <;> simp [ex37GInv, ex37ZInfInv] <;> norm_num

private lemma ex37G_eq_ex37Z (n : ℕ) : ex37G ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) = ex37Z (n + 1) := by
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  ext k l; fin_cases k <;> fin_cases l <;>
    simp [ex37G, ex37Z] <;>
    field_simp [hne, hne']; ring

private lemma ex37GInv_eq_ex37ZInv (n : ℕ) :
    ex37GInv ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) = (ex37Z (n + 1))⁻¹ := by
  rw [Matrix.inv_eq_right_inv (ex37Z_mul_inv (by omega))]
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  ext k l; fin_cases k <;> fin_cases l <;>
    simp [ex37GInv, ex37ZInv] <;>
    field_simp [hne, hne'] <;> ring

/-- Conjugated root sequence `B_j = Z_j B_j' Z_j⁻¹` satisfies `B_j^{2j} = A` and `B_j → L`,
so `L ∈ complexRootLimits A` (`AFDmatrices.tex`, line 412). -/
theorem tendsto_ex37B {lam : ℝ} (hlam : 0 < lam) :
    let B : ℕ → Matrix (Fin 6) (Fin 6) ℂ :=
      fun n ↦ ex37Z (n + 1) * ex37BPrime lam (n + 1) * (ex37Z (n + 1))⁻¹
    (∀ n : ℕ, (B n) ^ (2 * (n + 1)) = ex37A (lam : ℂ)) ∧
      Tendsto B atTop (𝓝 ex37L) ∧
      ex37L ∈ complexRootLimits (ex37A (lam : ℂ)) := by
  intro B
  obtain ⟨hZ_props, _, _, hconj⟩ := ex37Z_properties (lam : ℂ)
  have hzero_r : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by push_cast; rfl
  have hinv_c : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hzero_r
    rw [Complex.ofReal_zero] at hc
    refine hc.congr fun n ↦ ?_
    simp
  have hg_cont : Continuous ex37G := by
    refine continuous_matrix fun k l ↦ ?_
    fin_cases k <;> fin_cases l <;> dsimp [ex37G] <;> fun_prop
  have hgInv_cont : Continuous ex37GInv := by
    refine continuous_matrix fun k l ↦ ?_
    fin_cases k <;> fin_cases l <;> dsimp [ex37GInv] <;> fun_prop
  have hZ_lim : Tendsto (fun n : ℕ ↦ ex37Z (n + 1)) atTop (𝓝 ex37ZInf) := by
    simp_rw [← ex37G_eq_ex37Z]
    rw [← ex37G_zero]
    exact (hg_cont.tendsto 0).comp hinv_c
  have hZinv_lim : Tendsto (fun n : ℕ ↦ (ex37Z (n + 1))⁻¹) atTop (𝓝 ex37ZInf⁻¹) := by
    simp_rw [← ex37GInv_eq_ex37ZInv]
    rw [← ex37GInv_zero]
    exact (hgInv_cont.tendsto 0).comp hinv_c
  have hB_lim : Tendsto B atTop (𝓝 ex37L) := by
    rw [← hconj]
    exact (hZ_lim.mul (tendsto_ex37BPrime hlam).1).mul hZinv_lim
  have hB_pow : ∀ n : ℕ, (B n) ^ (2 * (n + 1)) = ex37A (lam : ℂ) := by
    intro n
    obtain ⟨hunit, hcomm⟩ := hZ_props (n + 1) (by omega)
    have hinv_eq : (ex37Z (n + 1))⁻¹ = ex37ZInv (n + 1) :=
      Matrix.inv_eq_right_inv (ex37Z_mul_inv (by omega))
    have hmul_inv : ex37Z (n + 1) * (ex37Z (n + 1))⁻¹ = 1 := by
      rw [hinv_eq]; exact ex37Z_mul_inv (by omega)
    have hinv_mul : (ex37Z (n + 1))⁻¹ * ex37Z (n + 1) = 1 := by
      rw [hinv_eq]; exact ex37Z_inv_mul (by omega)
    have hpow_conj : ∀ k : ℕ,
        (ex37Z (n + 1) * ex37BPrime lam (n + 1) * (ex37Z (n + 1))⁻¹) ^ k =
          ex37Z (n + 1) * (ex37BPrime lam (n + 1)) ^ k * (ex37Z (n + 1))⁻¹ := by
      intro k
      induction k with
      | zero => simpa using hmul_inv.symm
      | succ k ih =>
        calc (ex37Z (n + 1) * ex37BPrime lam (n + 1) * (ex37Z (n + 1))⁻¹) ^ (k + 1)
            = (ex37Z (n + 1) * ex37BPrime lam (n + 1) * (ex37Z (n + 1))⁻¹) ^ k *
                (ex37Z (n + 1) * ex37BPrime lam (n + 1) * (ex37Z (n + 1))⁻¹) := pow_succ _ k
          _ = (ex37Z (n + 1) * (ex37BPrime lam (n + 1)) ^ k * (ex37Z (n + 1))⁻¹) *
                (ex37Z (n + 1) * ex37BPrime lam (n + 1) * (ex37Z (n + 1))⁻¹) := by rw [ih]
          _ = ex37Z (n + 1) * ((ex37BPrime lam (n + 1)) ^ k *
                ((ex37Z (n + 1))⁻¹ * ex37Z (n + 1)) * ex37BPrime lam (n + 1)) *
                (ex37Z (n + 1))⁻¹ := by simp only [mul_assoc]
          _ = ex37Z (n + 1) * (ex37BPrime lam (n + 1)) ^ (k + 1) * (ex37Z (n + 1))⁻¹ := by
            rw [hinv_mul, mul_one, ← pow_succ]
    dsimp [B]
    rw [hpow_conj, ex37BPrime_pow_two_mul hlam (by omega), hcomm.eq, mul_assoc, hmul_inv, mul_one]
  exact ⟨hB_pow, hB_lim, mem_rootLimits_of_tendsto_atTop
    (c := fun n : ℕ ↦ 2 * (n + 1)) (B := B)
    (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by omega⟩)
    (fun n ↦ by omega) (fun _ ↦ Set.mem_univ _) hB_pow hB_lim⟩

/-- Multiplicity rearrangement entries for `(A, L')` and `(A, L)` in Example 3.7 equal
`M[λ, 1] = 2`, `M[λ, -1] = 1`, `M[-λ, 1] = 1`, `M[-λ, -1] = 2` (`AFDmatrices.tex`, line 446). -/
theorem ex37_multRearrangement {lam : ℝ} (hlam : 0 < lam) :
    let A := ex37A (lam : ℂ)
    genEigenspaceInterDim A ex37LPrime (lam : ℂ) 1 = 2 ∧
      genEigenspaceInterDim A ex37LPrime (lam : ℂ) (-1) = 1 ∧
      genEigenspaceInterDim A ex37LPrime (-(lam : ℂ)) 1 = 1 ∧
      genEigenspaceInterDim A ex37LPrime (-(lam : ℂ)) (-1) = 2 ∧
      genEigenspaceInterDim A ex37L (lam : ℂ) 1 = 2 ∧
      genEigenspaceInterDim A ex37L (lam : ℂ) (-1) = 1 ∧
      genEigenspaceInterDim A ex37L (-(lam : ℂ)) 1 = 1 ∧
      genEigenspaceInterDim A ex37L (-(lam : ℂ)) (-1) = 2 := by
  intro A
  have hlam_ne : (lam : ℂ) ≠ -(lam : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1_ne : (1 : ℂ) ≠ -1 := by norm_num
  have hdiag_dim : ∀ (v1 v2 : Fin 6 → ℂ) (μ ν : ℂ),
      genEigenspaceInterDim (diagonal v1) (diagonal v2) μ ν =
        Finset.card (Finset.univ.filter fun i : Fin 6 ↦ v1 i = μ ∧ v2 i = ν) := by
    intro v1 v2 μ ν
    rw [genEigenspaceInterDim_def]
    let S : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ v1 i = μ ∧ v2 i = ν
    have heq : rightGenEigenspace μ (diagonal v1) ⊓ rightGenEigenspace ν (diagonal v2) =
        Submodule.span ℂ ((fun i : Fin 6 ↦ Pi.single i (1 : ℂ)) '' (S : Set (Fin 6))) := by
      apply le_antisymm
      · intro v hv
        rw [Submodule.mem_inf, rightGenEigenspace_def, rightGenEigenspace_def,
          Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace] at hv
        obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hv
        have hv_eq : v = ∑ i ∈ S, v i • Pi.single i (1 : ℂ) := by
          ext i
          rw [Finset.sum_apply]
          by_cases hi : i ∈ S
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [hj]
            · intro hni; exact absurd hi hni
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
            have hvi0 : v i = 0 := by
              by_cases h1 : v1 i = μ
              · have h2 := hi h1
                have hpow := congrFun hk₂ i
                have hdiag : (diagonal v2).mulVecLin - ν • 1 =
                    (diagonal fun r ↦ v2 r - ν).mulVecLin :=
                  LinearMap.ext fun v' ↦ funext fun r ↦ by
                    simp [Matrix.mulVec_diagonal, sub_mul]
                rw [hdiag] at hpow
                have hpow_i : (v2 i - ν) ^ k₂ * v i = 0 := by
                  have hiter : ∀ m : ℕ,
                      (((diagonal fun r ↦ v2 r - ν).mulVecLin ^ m) v) i =
                      (v2 i - ν) ^ m * v i := fun m ↦ by
                    induction m with
                    | zero => simp
                    | succ m ih =>
                      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
                      simp [Matrix.mulVec_diagonal, ih, pow_succ', mul_assoc]
                  simpa [hiter] using hpow
                exact (mul_eq_zero.mp hpow_i).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h2))
              · have hpow := congrFun hk₁ i
                have hdiag : (diagonal v1).mulVecLin - μ • 1 =
                    (diagonal fun r ↦ v1 r - μ).mulVecLin :=
                  LinearMap.ext fun v' ↦ funext fun r ↦ by
                    simp [Matrix.mulVec_diagonal, sub_mul]
                rw [hdiag] at hpow
                have hpow_i : (v1 i - μ) ^ k₁ * v i = 0 := by
                  have hiter : ∀ m : ℕ,
                      (((diagonal fun r ↦ v1 r - μ).mulVecLin ^ m) v) i =
                      (v1 i - μ) ^ m * v i := fun m ↦ by
                    induction m with
                    | zero => simp
                    | succ m ih =>
                      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
                      simp [Matrix.mulVec_diagonal, ih, pow_succ', mul_assoc]
                  simpa [hiter] using hpow
                exact (mul_eq_zero.mp hpow_i).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h1))
            rw [hvi0, Finset.sum_eq_zero]
            intro j hj
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hij : i ≠ j := by rintro rfl; exact hi hj.1 hj.2
            simp [hij]
        rw [hv_eq]
        exact Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [Finset.mem_coe] at hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨mem_rightGenEigenspace_of_mulVec_eq_smul ?_,
          mem_rightGenEigenspace_of_mulVec_eq_smul ?_⟩
        · ext r; by_cases hri : r = i <;> simp [Matrix.mulVec_diagonal, hri, hi.1]
        · ext r; by_cases hri : r = i <;> simp [Matrix.mulVec_diagonal, hri, hi.2]
    rw [heq]
    have hli : LinearIndependent ℂ
        (fun i : S ↦ (Pi.single (i : Fin 6) (1 : ℂ) : Fin 6 → ℂ)) :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        have h : (∑ j : S, g j • (Pi.single (j : Fin 6) (1 : ℂ) : Fin 6 → ℂ)) i.1 = 0 :=
          congrFun hg i.1
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Subtype.val_inj,
          smul_eq_mul, mul_ite, mul_one, mul_zero] at h
        rw [Finset.sum_ite_eq] at h
        simpa using h
    have himg : ((fun i : Fin 6 ↦ (Pi.single i (1 : ℂ) : Fin 6 → ℂ)) '' (S : Set (Fin 6))) =
        Set.range (fun i : S ↦ (Pi.single (i : Fin 6) (1 : ℂ) : Fin 6 → ℂ)) := by
      ext x; simp
    rw [himg, finrank_span_eq_card hli, Fintype.card_coe]
  have h11 : genEigenspaceInterDim A ex37LPrime (lam : ℂ) 1 = 2 := by
    dsimp only [A, ex37A, ex37LPrime]
    rw [hdiag_dim]
    have hcard : (Finset.univ.filter fun i : Fin 6 ↦
        ![(lam : ℂ), lam, lam, -lam, -lam, -lam] i = lam ∧
        ![(1 : ℂ), 1, -1, -1, -1, 1] i = 1) = {0, 1} := by
      ext i; fin_cases i <;> simp [hlam_ne.symm, h1_ne.symm]
    rw [hcard]; decide
  have h1m1 : genEigenspaceInterDim A ex37LPrime (lam : ℂ) (-1) = 1 := by
    dsimp only [A, ex37A, ex37LPrime]
    rw [hdiag_dim]
    have hcard : (Finset.univ.filter fun i : Fin 6 ↦
        ![(lam : ℂ), lam, lam, -lam, -lam, -lam] i = lam ∧
        ![(1 : ℂ), 1, -1, -1, -1, 1] i = -1) = {2} := by
      ext i; fin_cases i <;> simp [hlam_ne.symm, h1_ne]
    rw [hcard]; decide
  have hm11 : genEigenspaceInterDim A ex37LPrime (-(lam : ℂ)) 1 = 1 := by
    dsimp only [A, ex37A, ex37LPrime]
    rw [hdiag_dim]
    have hcard : (Finset.univ.filter fun i : Fin 6 ↦
        ![(lam : ℂ), lam, lam, -lam, -lam, -lam] i = -lam ∧
        ![(1 : ℂ), 1, -1, -1, -1, 1] i = 1) = {5} := by
      ext i; fin_cases i <;> simp [hlam_ne, h1_ne.symm]
    rw [hcard]; decide
  have hm1m1 : genEigenspaceInterDim A ex37LPrime (-(lam : ℂ)) (-1) = 2 := by
    dsimp only [A, ex37A, ex37LPrime]
    rw [hdiag_dim]
    have hcard : (Finset.univ.filter fun i : Fin 6 ↦
        ![(lam : ℂ), lam, lam, -lam, -lam, -lam] i = -lam ∧
        ![(1 : ℂ), 1, -1, -1, -1, 1] i = -1) = {3, 4} := by
      ext i; fin_cases i <;> simp [hlam_ne, h1_ne]
    rw [hcard]; decide
  obtain ⟨_, _, hcomm_Z, hconj⟩ := ex37Z_properties (lam : ℂ)
  let e : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) :=
    LinearEquiv.ofLinearMap ex37ZInf.mulVecLin ex37ZInfInv.mulVecLin
      (LinearMap.ext fun w ↦ by
        change ex37ZInf *ᵥ (ex37ZInfInv *ᵥ w) = w
        rw [Matrix.mulVec_mulVec, ex37ZInf_mul_inv, Matrix.one_mulVec])
      (LinearMap.ext fun w ↦ by
        change ex37ZInfInv *ᵥ (ex37ZInf *ᵥ w) = w
        rw [Matrix.mulVec_mulVec, ex37ZInf_inv_mul, Matrix.one_mulVec])
  have hconj_dim : ∀ μ ν : ℂ,
      genEigenspaceInterDim A ex37L μ ν = genEigenspaceInterDim A ex37LPrime μ ν := by
    intro μ ν
    rw [genEigenspaceInterDim_def, genEigenspaceInterDim_def]
    refine (LinearEquiv.finrank_eq
      ((Submodule.equivMapOfInjective e.toLinearMap e.injective _).trans
        (LinearEquiv.ofEq _ _ ?_))).symm
    ext v
    simp only [Submodule.mem_map, Submodule.mem_inf, rightGenEigenspace_def,
      Module.End.mem_maxGenEigenspace]
    have hcomm_linA : A.mulVecLin ∘ₗ ex37ZInf.mulVecLin = ex37ZInf.mulVecLin ∘ₗ A.mulVecLin :=
      LinearMap.ext fun u ↦ by
        change A *ᵥ (ex37ZInf *ᵥ u) = ex37ZInf *ᵥ (A *ᵥ u)
        rw [Matrix.mulVec_mulVec, ← hcomm_Z.eq, ← Matrix.mulVec_mulVec]
    have hcomm_linL : ex37L.mulVecLin ∘ₗ ex37ZInf.mulVecLin =
        ex37ZInf.mulVecLin ∘ₗ ex37LPrime.mulVecLin := by
      have hZL : ex37L * ex37ZInf = ex37ZInf * ex37LPrime := by
        rw [← hconj, Matrix.inv_eq_right_inv ex37ZInf_mul_inv, mul_assoc, ex37ZInf_inv_mul, mul_one]
      exact LinearMap.ext fun u ↦ by
        change ex37L *ᵥ (ex37ZInf *ᵥ u) = ex37ZInf *ᵥ (ex37LPrime *ᵥ u)
        rw [Matrix.mulVec_mulVec, hZL, ← Matrix.mulVec_mulVec]
    have hfZ_A : (A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) μ) ∘ₗ ex37ZInf.mulVecLin =
        ex37ZInf.mulVecLin ∘ₗ (A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) μ) := by
      refine LinearMap.ext fun u ↦ ?_
      have hcomm_u := LinearMap.congr_fun hcomm_linA u
      simp only [LinearMap.comp_apply] at hcomm_u
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, hcomm_u]
    have hpow_commA : ∀ k : ℕ, ((A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) μ) ^ k) ∘ₗ
        ex37ZInf.mulVecLin =
        ex37ZInf.mulVecLin ∘ₗ
          ((A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) μ) ^ k) := by
      intro k; induction k with
      | zero => ext x; simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ih,
          ← LinearMap.comp_assoc, hfZ_A, LinearMap.comp_assoc]
    have hfZ_L : (ex37L.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) ν) ∘ₗ
        ex37ZInf.mulVecLin =
        ex37ZInf.mulVecLin ∘ₗ
          (ex37LPrime.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) ν) := by
      refine LinearMap.ext fun u ↦ ?_
      have hcomm_u := LinearMap.congr_fun hcomm_linL u
      simp only [LinearMap.comp_apply] at hcomm_u
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, hcomm_u]
    have hpow_commL : ∀ k : ℕ,
        ((ex37L.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) ν) ^ k) ∘ₗ
          ex37ZInf.mulVecLin =
        ex37ZInf.mulVecLin ∘ₗ
          ((ex37LPrime.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 6 → ℂ)) ν) ^ k) := by
      intro k; induction k with
      | zero => ext x; simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ih,
          ← LinearMap.comp_assoc, hfZ_L, LinearMap.comp_assoc]
        congr 1
        rw [← Module.End.mul_eq_comp, ← pow_succ']
    constructor
    · rintro ⟨w, ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, rfl⟩
      refine ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩⟩
      · have h1 := LinearMap.congr_fun (hpow_commA k₁) w
        simp only [Algebra.algebraMap_eq_smul_one] at h1
        simpa [e, Matrix.mulVecLin_apply, LinearMap.comp_apply, hk₁] using h1
      · have h2 := LinearMap.congr_fun (hpow_commL k₂) w
        simp only [Algebra.algebraMap_eq_smul_one] at h2
        simpa [e, Matrix.mulVecLin_apply, LinearMap.comp_apply, hk₂] using h2
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      refine ⟨e.symm v, ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩⟩, e.apply_symm_apply v⟩
      · apply e.injective
        have h1 := LinearMap.congr_fun (hpow_commA k₁) (e.symm v)
        have hev : ex37ZInf.mulVecLin (e.symm v) = v := e.apply_symm_apply v
        change ((A.mulVecLin - μ • 1) ^ k₁) (ex37ZInf.mulVecLin (e.symm v)) =
          ex37ZInf.mulVecLin (((A.mulVecLin - μ • 1) ^ k₁) (e.symm v)) at h1
        rw [hev, hk₁] at h1
        change ex37ZInf.mulVecLin (((A.mulVecLin - μ • 1) ^ k₁) (e.symm v)) =
          ex37ZInf.mulVecLin 0
        rw [← h1, map_zero]
      · apply e.injective
        have h2 := LinearMap.congr_fun (hpow_commL k₂) (e.symm v)
        have hev : ex37ZInf.mulVecLin (e.symm v) = v := e.apply_symm_apply v
        change ((ex37L.mulVecLin - ν • 1) ^ k₂) (ex37ZInf.mulVecLin (e.symm v)) =
          ex37ZInf.mulVecLin (((ex37LPrime.mulVecLin - ν • 1) ^ k₂) (e.symm v)) at h2
        rw [hev, hk₂] at h2
        change ex37ZInf.mulVecLin (((ex37LPrime.mulVecLin - ν • 1) ^ k₂) (e.symm v)) =
          ex37ZInf.mulVecLin 0
        rw [← h2, map_zero]
  exact ⟨h11, h1m1, hm11, hm1m1,
    (hconj_dim _ _).trans h11, (hconj_dim _ _).trans h1m1,
    (hconj_dim _ _).trans hm11, (hconj_dim _ _).trans hm1m1⟩

end Example37

/-! ### 2. Example 4.5: Singular `4 × 4` stochastic limits -/

section Example45

/-- `1 × 1 + 3 × 3` bipartite `4 × 4` matrix `K₁(a, b)` of Example 4.5. -/
def ex45K1 (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, a, b, 1 - a - b],
      ![1, 0, 0, 0],
      ![1, 0, 0, 0],
      ![1, 0, 0, 0]]

/-- `2 × 2 + 2 × 2` bipartite `4 × 4` matrix `K₂(s, t, u, v)` of Example 4.5. -/
def ex45K2 (s t u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 0, s, 1 - s],
      ![0, 0, t, 1 - t],
      ![u, 1 - u, 0, 0],
      ![v, 1 - v, 0, 0]]

/-- For `a > 0`, `b > 0`, `a + b < 1`, `ex45K1 a b` is an irreducible row-stochastic matrix with
characteristic polynomial `X^2 * (X - 1) * (X + 1)`. -/
theorem ex45K1_properties {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    ex45K1 a b ∈ rowStochastic ℝ (Fin 4) ∧
      (ex45K1 a b).IsIrreducible ∧
      ((ex45K1 a b).map Complex.ofReal).charpoly = X ^ 2 * (X - 1) * (X + 1) := by
  have hsto : ex45K1 a b ∈ rowStochastic ℝ (Fin 4) := by
    refine mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [ex45K1] <;> linarith
    · fin_cases i <;> simp [ex45K1, Fin.sum_univ_four]
  have hirr : (ex45K1 a b).IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess (fun i j ↦ hsto.1 i j)]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K1]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K1]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K1]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K1]⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K1]⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K1]⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
    · exact ⟨2, by rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]; simp [ex45K1]; linarith⟩
  have hchar : ((ex45K1 a b).map Complex.ofReal).charpoly = X ^ 2 * (X - 1) * (X + 1) := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Fin.succAbove, Matrix.submatrix_apply, Matrix.charmatrix,
      Matrix.map_apply, ex45K1, Matrix.of_apply, Matrix.det_fin_three]
    ring
  exact ⟨hsto, hirr, hchar⟩

/-- For `s, t, u, v ∈ (0, 1)`, `ex45K2 s t u v` is an irreducible row-stochastic matrix with
characteristic polynomial `(X - 1)(X + 1)(X^2 - (s - t)(u - v))`. -/
theorem ex45K2_properties {s t u v : ℝ} (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) :
    ex45K2 s t u v ∈ rowStochastic ℝ (Fin 4) ∧
      (ex45K2 s t u v).IsIrreducible ∧
      ((ex45K2 s t u v).map Complex.ofReal).charpoly =
        (X - 1) * (X + 1) * (X ^ 2 - C (((s - t) * (u - v) : ℝ) : ℂ)) := by
  have hs0 : 0 < s := hs.1; have hs1 : 0 < 1 - s := by linarith [hs.2]
  have ht0 : 0 < t := ht.1; have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hu0 : 0 < u := hu.1; have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hv0 : 0 < v := hv.1; have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hsto : ex45K2 s t u v ∈ rowStochastic ℝ (Fin 4) := by
    refine mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [ex45K2] <;> linarith
    · fin_cases i <;> simp [ex45K2, Fin.sum_univ_four]
  have hirr : (ex45K2 s t u v).IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess (fun i j ↦ hsto.1 i j)]
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · exact ⟨1, by rw [pow_one]; simp [ex45K2]; linarith⟩
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
    · refine ⟨2, Nat.one_le_ofNat, ?_⟩
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex45K2]
      positivity
  have hchar : ((ex45K2 s t u v).map Complex.ofReal).charpoly =
      (X - 1) * (X + 1) * (X ^ 2 - C (((s - t) * (u - v) : ℝ) : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Fin.succAbove, Matrix.submatrix_apply, Matrix.charmatrix,
      Matrix.map_apply, ex45K2, Matrix.of_apply, Matrix.det_fin_three]
    ring
  exact ⟨hsto, hirr, hchar⟩

/-- For `s, u, v ∈ (0, 1)`, when `s = t`, `(ex45K2 s s u v).rank = 2` if `u = v` and `3` if
`u ≠ v` (`AFDmatrices.tex`, lines 610–613). -/
theorem ex45K2_rank_eq {s u v : ℝ} (hs : s ∈ Set.Ioo 0 1) (hu : u ∈ Set.Ioo 0 1)
    (_hv : v ∈ Set.Ioo 0 1) :
    (ex45K2 s s u v).rank = if u = v then 2 else 3 := by
  let K := ex45K2 s s u v
  have h_le3 : K.rank ≤ 3 := by
    rw [Matrix.rank]
    have hsub : LinearMap.range K.mulVecLin ≤
        Submodule.span ℝ (Set.range ![K.col 0, K.col 1, K.col 2]) := by
      rintro _ ⟨x, rfl⟩
      have hexp : K *ᵥ x =
          x 0 • K.col 0 + x 1 • K.col 1 + (x 2 + x 3 * ((1 - s) / s)) • K.col 2 := by
        ext j
        fin_cases j <;>
          simp [K, ex45K2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
          field_simp [hs.1.ne']
      rw [Matrix.mulVecLin_apply, hexp]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    have hcard := finrank_span_le_card (R := ℝ) (Set.range ![K.col 0, K.col 1, K.col 2])
    have hle_card : (Set.range ![K.col 0, K.col 1, K.col 2]).toFinset.card ≤ 3 := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact le_trans (Submodule.finrank_mono hsub) (hcard.trans hle_card)
  split_ifs with huv
  · subst huv
    have h_le2 : K.rank ≤ 2 := by
      rw [Matrix.rank]
      let b0 : Fin 4 → ℝ := ![1, 1, 0, 0]
      let b1 : Fin 4 → ℝ := ![0, 0, 1, 1]
      have hsub : LinearMap.range K.mulVecLin ≤
          Submodule.span ℝ (Set.range ![b0, b1]) := by
        rintro _ ⟨x, rfl⟩
        have hexp : K *ᵥ x = (K *ᵥ x) 0 • b0 + (K *ᵥ x) 2 • b1 := by
          ext j
          fin_cases j <;>
            simp [b0, b1, K, ex45K2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        rw [Matrix.mulVecLin_apply, hexp]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have hcard := finrank_span_le_card (R := ℝ) (Set.range ![b0, b1])
      have hle_card : (Set.range ![b0, b1]).toFinset.card ≤ 2 := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      exact le_trans (Submodule.finrank_mono hsub) (hcard.trans hle_card)
    have h_ge2 : 2 ≤ K.rank := by
      rw [Matrix.rank]
      have hli : LinearIndependent ℝ ![K.col 0, K.col 2] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have h0 := congrFun hg 0
        have h2 := congrFun hg 2
        simp [Fin.sum_univ_two, Fin.isValue, K, ex45K2] at h0 h2
        have hg0 : g 0 = 0 := h2.resolve_right hu.1.ne'
        have hg1 : g 1 = 0 := h0.resolve_right hs.1.ne'
        intro i; fin_cases i
        · exact hg0
        · exact hg1
      have hsub : Submodule.span ℝ (Set.range ![K.col 0, K.col 2]) ≤
          LinearMap.range K.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · refine ⟨![1, 0, 0, 0], ?_⟩
          ext j; fin_cases j <;>
            simp [K, ex45K2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        · refine ⟨![0, 0, 1, 0], ?_⟩
          ext j; fin_cases j <;>
            simp [K, ex45K2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hcard := finrank_span_eq_card hli
      simp only [Fintype.card_fin] at hcard
      exact hcard.symm.trans_le (Submodule.finrank_mono hsub)
    exact le_antisymm h_le2 h_ge2
  · have h_ge3 : 3 ≤ K.rank := by
      rw [Matrix.rank]
      have hli : LinearIndependent ℝ ![K.col 0, K.col 1, K.col 2] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have h0' : g 2 * s = 0 := by
          simpa [Fin.sum_univ_three, K, ex45K2, Matrix.col_apply, Matrix.of_apply] using
            congrFun hg 0
        have h2' : g 0 * u + g 1 * (1 - u) = 0 := by
          simpa [Fin.sum_univ_three, K, ex45K2, Matrix.col_apply, Matrix.of_apply] using
            congrFun hg 2
        have h3' : g 0 * v + g 1 * (1 - v) = 0 := by
          simpa [Fin.sum_univ_three, K, ex45K2, Matrix.col_apply, Matrix.of_apply] using
            congrFun hg 3
        have hg2 : g 2 = 0 := (mul_eq_zero.mp h0').resolve_right hs.1.ne'
        have hg01 : g 0 = g 1 := by
          have hdiff : (g 0 - g 1) * (u - v) = 0 := by linear_combination h2' - h3'
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huv))
        have hg0 : g 0 = 0 := by linear_combination h2' + (1 - u) * hg01
        have hg1 : g 1 = 0 := by linarith
        intro i; fin_cases i
        · exact hg0
        · exact hg1
        · exact hg2
      have hsub : Submodule.span ℝ (Set.range ![K.col 0, K.col 1, K.col 2]) ≤
          LinearMap.range K.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · refine ⟨![1, 0, 0, 0], ?_⟩
          ext j; fin_cases j <;>
            simp [K, ex45K2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        · refine ⟨![0, 1, 0, 0], ?_⟩
          ext j; fin_cases j <;>
            simp [K, ex45K2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        · refine ⟨![0, 0, 1, 0], ?_⟩
          ext j; fin_cases j <;>
            simp [K, ex45K2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hcard := finrank_span_eq_card hli
      simp only [Fintype.card_fin] at hcard
      exact hcard.symm.trans_le (Submodule.finrank_mono hsub)
    exact le_antisymm h_le3 h_ge3

end Example45

/-! ### 3. Example 4.7: Eigenspace inclusions for `C₂ ⊕ C₂` -/

section Example47

/-- The `4 × 4` block cycle `C₂ ⊕ C₂` of Example 4.7. -/
noncomputable def ex47C2OplusC2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 1, 0, 0],
      ![1, 0, 0, 0],
      ![0, 0, 0, 1],
      ![0, 0, 1, 0]]

/-- Exact characterization of the generalized eigenspaces `E(1, C₂ ⊕ C₂)` and
`E(-1, C₂ ⊕ C₂)` in Example 4.7 (`AFDmatrices.tex`, lines 722–733):
`v ∈ E(1, C₂ ⊕ C₂) ↔ v 0 = v 1 ∧ v 2 = v 3` and
`v ∈ E(-1, C₂ ⊕ C₂) ↔ v 0 + v 1 = 0 ∧ v 2 + v 3 = 0`. -/
theorem ex47_c2_oplus_c2_eigenspaces (v : Fin 4 → ℂ) :
    (v ∈ rightGenEigenspace 1 (ex47C2OplusC2.map Complex.ofReal) ↔ v 0 = v 1 ∧ v 2 = v 3) ∧
      (v ∈ rightGenEigenspace (-1) (ex47C2OplusC2.map Complex.ofReal) ↔
        v 0 + v 1 = 0 ∧ v 2 + v 3 = 0) := by
  let L := ex47C2OplusC2.map Complex.ofReal
  have hL_sq : L.mulVecLin ^ 2 = 1 := by
    ext u i
    fin_cases i <;> fin_cases u <;>
      simp [L, ex47C2OplusC2, sq, Module.End.mul_eq_comp, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
  constructor
  · rw [rightGenEigenspace_def, Module.End.mem_maxGenEigenspace]
    refine ⟨?_, fun ⟨h01, h23⟩ ↦ ⟨1, ?_⟩⟩
    · rintro ⟨k, hk⟩
      have hpow : ∀ m : ℕ, 1 ≤ m →
          (L.mulVecLin - 1) ^ m = ((-2 : ℂ) ^ (m - 1)) • (L.mulVecLin - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [pow_succ', ih, mul_smul_comm, Module.End.mul_eq_comp, LinearMap.sub_comp,
            LinearMap.comp_sub, LinearMap.comp_sub]
          refine LinearMap.ext fun u ↦ funext fun i ↦ ?_
          have hL2u : (L.mulVecLin (L.mulVecLin u)) i = u i := by
            have := congrFun (LinearMap.congr_fun hL_sq u) i
            simpa [sq, Module.End.mul_eq_comp] using this
          simp only [Nat.add_sub_cancel, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.comp_apply, one_apply_eq_self, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, hL2u]
          have hpow_succ : (-2 : ℂ) ^ m = (-2 : ℂ) ^ (m - 1) * (-2 : ℂ) := by
            cases m with
            | zero => omega
            | succ m => simp [pow_succ]
          rw [hpow_succ]; ring
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hv0 : v = 0 := by simpa using hk
        exact ⟨by simp [hv0], by simp [hv0]⟩
      · have hpow_k := hpow k hk_pos
        rw [one_smul] at hk
        change ((L.mulVecLin - 1) ^ k) v = 0 at hk
        rw [hpow_k] at hk
        have h0 : (-2 : ℂ) ^ (k - 1) * (v 1 - v 0) = 0 := by
          simpa [L, ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hk 0
        have h2 : (-2 : ℂ) ^ (k - 1) * (v 3 - v 2) = 0 := by
          simpa [L, ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hk 2
        have h10 : v 1 - v 0 = 0 :=
          (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
        have h32 : v 3 - v 2 = 0 :=
          (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num))
        exact ⟨by linear_combination -h10, by linear_combination -h32⟩
    · ext i; fin_cases i <;>
        simp [ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h01, h23]
  · rw [rightGenEigenspace_def, Module.End.mem_maxGenEigenspace]
    refine ⟨?_, fun ⟨h01, h23⟩ ↦ ⟨1, ?_⟩⟩
    · rintro ⟨k, hk⟩
      have hpow : ∀ m : ℕ, 1 ≤ m →
          (L.mulVecLin - (-1)) ^ m = ((2 : ℂ) ^ (m - 1)) • (L.mulVecLin - (-1)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [pow_succ', ih, mul_smul_comm, Module.End.mul_eq_comp, LinearMap.sub_comp,
            LinearMap.comp_sub, LinearMap.comp_sub]
          refine LinearMap.ext fun u ↦ funext fun i ↦ ?_
          have hL2u : (L.mulVecLin (L.mulVecLin u)) i = u i := by
            have := congrFun (LinearMap.congr_fun hL_sq u) i
            simpa [sq, Module.End.mul_eq_comp] using this
          simp only [Nat.add_sub_cancel, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.comp_apply, LinearMap.neg_apply, one_apply_eq_self, map_neg,
            Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, hL2u]
          have hpow_succ : (2 : ℂ) ^ m = (2 : ℂ) ^ (m - 1) * (2 : ℂ) := by
            cases m with
            | zero => omega
            | succ m => simp [pow_succ]
          rw [hpow_succ]; ring
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hv0 : v = 0 := by simpa using hk
        exact ⟨by simp [hv0], by simp [hv0]⟩
      · have hpow_k := hpow k hk_pos
        rw [neg_smul, one_smul] at hk
        change ((L.mulVecLin - (-1)) ^ k) v = 0 at hk
        rw [hpow_k] at hk
        have h0_fac : (2 : ℂ) ^ (k - 1) * (v 1 + v 0) = 0 := by
          have h0 := congrFun hk 0
          simp [L, ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            sub_eq_add_neg] at h0
          linear_combination h0
        have h2_fac : (2 : ℂ) ^ (k - 1) * (v 3 + v 2) = 0 := by
          have h2 := congrFun hk 2
          simp [L, ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            sub_eq_add_neg] at h2
          linear_combination h2
        have h10 : v 1 + v 0 = 0 :=
          (mul_eq_zero.mp h0_fac).resolve_left (pow_ne_zero _ (by norm_num))
        have h32 : v 3 + v 2 = 0 :=
          (mul_eq_zero.mp h2_fac).resolve_left (pow_ne_zero _ (by norm_num))
        exact ⟨by linear_combination h10, by linear_combination h32⟩
    · have h01' : v 1 + v 0 = 0 := by linear_combination h01
      have h23' : v 3 + v 2 = 0 := by linear_combination h23
      ext i; fin_cases i
      · simpa [ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h01'
      · simpa [ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h01
      · simpa [ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h23'
      · simpa [ex47C2OplusC2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h23

end Example47

/-! ### 4. Example 4.10: `3 × 3` nonsingular M-matrix example -/

section Example410

/-- Nonsingular M-matrix `M` of Example 4.10. -/
noncomputable def ex410M : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeStochasticMMatrix

/-- Permutation limit `L = 1 ⊕ C₂` of Example 4.10. -/
noncomputable def ex410L : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeBlockCycle

/-- Explicit matrix `A = L M⁻¹ = (1/45) * ![![27, 9, 9], ![18, 11, 16], ![18, 16, 11]]` of
Example 4.10. -/
noncomputable def ex410A : Matrix (Fin 3) (Fin 3) ℝ :=
  (45 : ℝ)⁻¹ • Matrix.of ![![(27 : ℝ), 9, 9], ![18, 11, 16], ![18, 16, 11]]

private lemma ex410_comm_involution_unique (M' : Matrix (Fin 3) (Fin 3) ℝ)
    (hM'_sto : M' ∈ rowStochastic ℝ (Fin 3)) (hcomm_M' : Commute ex410M M')
    (hM'_sq : M' ^ 2 = 1) (hM'_ne1 : M' ≠ 1) :
    M' = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 1], ![0, 1, 0]] := by
  have hcomm_entry10 :
      -(2 * M' 0 0) + 6 * M' 1 0 + -(3 * M' 2 0) =
        M' 1 0 * 3 + -(M' 1 1 * 2) + -(M' 1 2 * 2) := by
    simpa [ex410M, finThreeStochasticMMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] using
      congrFun (congrFun hcomm_M'.eq 1) 0
  have hcomm_entry11 :
      -(2 * M' 0 1) + 6 * M' 1 1 + -(3 * M' 2 1) =
        -M' 1 0 + M' 1 1 * 6 + -(M' 1 2 * 3) := by
    simpa [ex410M, finThreeStochasticMMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] using
      congrFun (congrFun hcomm_M'.eq 1) 1
  have hcomm_entry20 :
      -(2 * M' 0 0) + -(3 * M' 1 0) + 6 * M' 2 0 =
        M' 2 0 * 3 + -(M' 2 1 * 2) + -(M' 2 2 * 2) := by
    simpa [ex410M, finThreeStochasticMMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] using
      congrFun (congrFun hcomm_M'.eq 2) 0
  have hr0 := sum_row_of_mem_rowStochastic hM'_sto 0
  have hr1 := sum_row_of_mem_rowStochastic hM'_sto 1
  have hr2 := sum_row_of_mem_rowStochastic hM'_sto 2
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2
  have hM'_10_eq_20 : M' 1 0 = M' 2 0 := by
    linarith only [hcomm_entry10, hcomm_entry20, hr1, hr2]
  have hM'_00_add_10 : M' 0 0 + M' 1 0 = 1 := by
    linarith only [hcomm_entry10, hr1, hM'_10_eq_20]
  have hM'_10_eq_01_02 : M' 1 0 = M' 0 1 + M' 0 2 := by
    linarith only [hr0, hM'_00_add_10]
  have hsq00 := congrFun (congrFun hM'_sq 0) 0
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at hsq00
  have hM'_10 : M' 1 0 = 0 := by
    have hquad : M' 1 0 * (M' 1 0 - 1) = 0 := by
      linear_combination (1 / 2 : ℝ) *
        (hsq00 - (M' 0 0 + 1 - M' 1 0) * hM'_00_add_10 +
          M' 1 0 * hM'_10_eq_01_02 + M' 0 2 * hM'_10_eq_20)
    rcases mul_eq_zero.mp hquad with h0 | h1
    · exact h0
    · exfalso
      have h10_1 : M' 1 0 = 1 := sub_eq_zero.mp h1
      have h00_0 : M' 0 0 = 0 := by linarith only [hM'_00_add_10, h10_1]
      have h20_1 : M' 2 0 = 1 := by linarith only [hM'_10_eq_20, h10_1]
      have hnn02 := hM'_sto.1 0 2
      have hnn11 := hM'_sto.1 1 1; have hnn12 := hM'_sto.1 1 2
      have hnn21 := hM'_sto.1 2 1; have hnn22 := hM'_sto.1 2 2
      have h11_0 : M' 1 1 = 0 := by linarith only [hr1, h10_1, hnn11, hnn12]
      have h12_0 : M' 1 2 = 0 := by linarith only [hr1, h10_1, hnn11, hnn12]
      have h21_0 : M' 2 1 = 0 := by linarith only [hr2, h20_1, hnn21, hnn22]
      have h22_0 : M' 2 2 = 0 := by linarith only [hr2, h20_1, hnn21, hnn22]
      have hsq11 := congrFun (congrFun hM'_sq 1) 1
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
        h10_1, h11_0, h12_0, h21_0] at hsq11
      linarith only [hcomm_entry11, hsq11, hM'_10_eq_01_02, h10_1, h11_0, h12_0, h21_0, hnn02]
  have hM'_20 : M' 2 0 = 0 := by linarith only [hM'_10_eq_20, hM'_10]
  have hM'_00 : M' 0 0 = 1 := by linarith only [hM'_00_add_10, hM'_10]
  have hnn01 := hM'_sto.1 0 1; have hnn02 := hM'_sto.1 0 2
  have hM'_01 : M' 0 1 = 0 := by linarith only [hr0, hM'_00, hnn01, hnn02]
  have hM'_02 : M' 0 2 = 0 := by linarith only [hr0, hM'_00, hnn01, hnn02]
  have hM'_12_eq_21 : M' 1 2 = M' 2 1 := by
    linarith only [hcomm_entry11, hM'_10, hM'_01]
  have hM'_11_eq_22 : M' 1 1 = M' 2 2 := by
    linarith only [hr1, hr2, hM'_10, hM'_20, hM'_12_eq_21]
  have hsq11 := congrFun (congrFun hM'_sq 1) 1
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    hM'_10, hM'_01, ← hM'_12_eq_21] at hsq11
  simp only [hM'_10] at hr1
  have hM'_11 : M' 1 1 = 0 := by
    have hprod : M' 1 1 * M' 1 2 = 0 := by
      linear_combination (1 / 2 : ℝ) * ((M' 1 1 + M' 1 2 + 1) * hr1 - hsq11)
    rcases mul_eq_zero.mp hprod with h11 | h12
    · exact h11
    · exfalso
      have h11_one : M' 1 1 = 1 := by linarith only [hr1, h12]
      have hM'_eq_one : M' = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.one_apply] <;> norm_num <;>
          linarith only [hM'_00, hM'_01, hM'_02, hM'_10, hM'_11_eq_22, hM'_12_eq_21, hM'_20,
            h11_one, h12]
      exact hM'_ne1 hM'_eq_one
  have hM'_12 : M' 1 2 = 1 := by linarith only [hr1, hM'_11]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp <;>
    linarith only [hM'_00, hM'_01, hM'_02, hM'_10, hM'_11, hM'_12, hM'_20,
      hM'_11_eq_22, hM'_12_eq_21]

private lemma ex410A_charpoly :
    (ex410A.map Complex.ofReal).charpoly =
      (X - 1) * (X - C ((1 / 5 : ℝ) : ℂ)) * (X - C ((-1 / 9 : ℝ) : ℂ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.map_apply, ex410A, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
    Fin.reduceEq, one_ne_zero]
  norm_num
  simp only [mul_assoc, ← C_mul]
  ring_nf
  simp only [sq, mul_assoc, ← C_mul, ← C_ofNat]
  norm_num
  have hc0 : -C (121 / 3375 : ℂ) + C (256 / 3375) + C (22 / 1125) + C (22 / 1125) -
      C (64 / 1125) = C (1 / 45) := by
    simp only [← C_neg, ← C_add, ← C_sub]; norm_num
  have hc1 : C (22 / 75 : ℂ) + C (121 / 2025) - C (256 / 2025) - C (2 / 25) - C (2 / 25) =
      C (1 / 5) - C (1 / 45) - C (1 / 9) := by
    simp only [← C_add, ← C_sub]; norm_num
  have hc2 : -C (3 / 5 : ℂ) - C (22 / 45) = -C 1 - C (1 / 5) + C (1 / 9) := by
    simp only [← C_neg, ← C_add, ← C_sub]; norm_num
  linear_combination (norm := skip) hc0 + hc1 * X + hc2 * X ^ 2
  simp only [map_one]
  ring

/-- Complete verification of Example 4.10 (`\label{ex:M-matrix}`, `AFDmatrices.tex`, lines 760–783):
`A = L M⁻¹ ∈ S_3^+`, `σ(A) = {1, 1/5, -1/9}`, `P_+(A) = 2ℕ + 1`, and `L_+(A) = {L}`. -/
theorem ex410_properties :
    ex410A = ex410L * ex410M⁻¹ ∧
      ex410A ∈ rowStochastic ℝ (Fin 3) ∧
      (ex410A.map Complex.ofReal).charpoly =
        (X - 1) * (X - C ((1 / 5 : ℝ) : ℂ)) * (X - C ((-1 / 9 : ℝ) : ℂ)) ∧
      stochasticRootExponents ex410A = arithProgNat 2 1 ∧
      stochasticRootLimits ex410A = {ex410L} := by
  obtain ⟨hL_sto, _, hL_ord, hM_ns, _, _, hcomm_ML, hA_sto, hroots, hlim, hcop, _, hno_even⟩ :=
    finThreeBlockCycle_mMatrix_witness
  have hMinv : ex410M⁻¹ =
      (45 : ℝ)⁻¹ • Matrix.of ![![(27 : ℝ), 9, 9], ![18, 16, 11], ![18, 11, 16]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex410M, finThreeStochasticMMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hL_mat : ex410L = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 1], ![0, 1, 0]] :=
    ex410_comm_involution_unique ex410L hL_sto hcomm_ML ((hL_ord 2).mpr ⟨1, rfl⟩) (fun h1 ↦ by
      have hdvd := (hL_ord 1).mp (by simpa [ex410L] using h1)
      omega)
  have hA_eq : ex410A = ex410L * ex410M⁻¹ := by
    rw [hMinv, hL_mat, Matrix.mul_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex410A]
  have hP_eq : stochasticRootExponents ex410A = arithProgNat 2 1 := by
    ext c
    rw [mem_stochasticRootExponents, mem_arithProgNat]
    refine ⟨fun ⟨hc1, B, _, hB_pow⟩ ↦ ?_, ?_⟩
    · by_cases heven : Even c
      · exact absurd ⟨B, hA_eq ▸ hB_pow⟩ (hno_even c heven)
      · rw [Nat.not_even_iff_odd] at heven
        obtain ⟨k, rfl⟩ := heven
        exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      have hcop_k : Nat.Coprime (2 * k + 1) 2 :=
        Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      obtain ⟨B, hB_sto, hB_pow⟩ := hcop (2 * k + 1) (by omega) hcop_k
      exact ⟨by omega, B, hB_sto, hA_eq ▸ hB_pow⟩
  have hL_mem : ex410L ∈ stochasticRootLimits ex410A := by
    rw [hA_eq]
    exact mem_rootLimits_of_tendsto_atTop
      (c := fun k : ℕ ↦ 2 * k + 1)
      (B := fun k : ℕ ↦ finThreeBlockCycle * (mMatrixRoot finThreeStochasticMMatrix (2 * k + 1))⁻¹)
      (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by omega⟩)
      (fun k ↦ by omega) (fun k ↦ (hroots k).1) (fun k ↦ (hroots k).2) hlim
  have hA_sto' : ex410A ∈ rowStochastic ℝ (Fin 3) := by
    rw [hA_eq]; exact hA_sto
  have hL_uniq : stochasticRootLimits ex410A = {ex410L} := by
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hL_mem)
    intro L' hL'
    rw [Set.mem_singleton_iff]
    have hA_irr : ex410A.IsIrreducible := by
      rw [isIrreducible_iff_forall_hasAccess (fun i j ↦ hA_sto'.1 i j)]
      intro i j
      refine ⟨1, ?_⟩
      rw [pow_one]
      fin_cases i <;> fin_cases j <;> simp [ex410A]
    have hA_unit : IsUnit ex410A.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, hA_eq]
      refine IsUnit.mul ?_ (Matrix.isUnit_nonsing_inv_iff.mpr hM_ns.isUnit)
      rw [Matrix.isUnit_iff_isUnit_det, hL_mat, Matrix.det_fin_three]; norm_num
    have hAFD : IsArbitrarilyFinelyDivisible ex410A := by
      refine ⟨hA_sto', ?_⟩
      have hset : arithProgNat 2 1 = Set.range (fun k : ℕ ↦ 2 * k + 1) := by
        ext x; simp only [mem_arithProgNat, Set.mem_range]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
      rw [hP_eq, hset]
      exact Set.infinite_range_of_injective fun a b hab ↦ by omega
    have hcomm_L' : Commute ex410A L' := commute_of_mem_stochasticRootLimits hL'
    obtain ⟨t, sizes, e, _, hsizes, hsum, hL'_sim⟩ :=
      thm_nonsinglimit hA_sto' hA_unit hA_irr hAFD hL'
    have hL'_sto : L' ∈ rowStochastic ℝ (Fin 3) :=
      mem_rowStochastic_of_mem_stochasticRootLimits hL'
    have hdet_A : ex410A.det < 0 := by
      rw [ex410A, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three]; norm_num
    have hnot_one : L' ≠ 1 := by
      rintro rfl
      obtain ⟨c, B, _, _, _, hpow, hlimB⟩ := mem_stochasticRootLimits.mp hL'
      have hdet_B_lim : Tendsto (fun i ↦ (B i).det) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          ((Continuous.matrix_det continuous_id).continuousAt
            (x := (1 : Matrix (Fin 3) (Fin 3) ℝ))).tendsto.comp hlimB
      obtain ⟨i, hi_pos⟩ :=
        (hdet_B_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < 1))).exists
      have hpow_det : (B i).det ^ c i = ex410A.det := by rw [← Matrix.det_pow, hpow i]
      linarith [pow_pos hi_pos (c i)]
    have hL'_sq : L' ^ 2 = 1 := by
      have ht_le : t ≤ 3 := by
        have h1 : ∑ _k : Fin t, 1 ≤ ∑ k : Fin t, sizes k :=
          Finset.sum_le_sum fun k _ ↦ hsizes k
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at h1
        omega
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        subst ht0; simp at hsum
      rcases Nat.lt_trichotomy t 2 with ht1 | rfl | ht3
      · exfalso
        have ht_eq1 : t = 1 := by omega
        subst ht_eq1
        have hs0 : sizes 0 = 3 := by simpa using hsum
        have hlcm_dvd3 : Finset.univ.lcm sizes ∣ 3 :=
          Finset.lcm_dvd fun k _ ↦ by fin_cases k; simp [hs0]
        have hL'3 : L' ^ 3 = 1 :=
          (pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle
            hsizes e hL'_sim 3).mpr hlcm_dvd3
        obtain ⟨c, B, _, _, _, hpow, hlimB⟩ := mem_stochasticRootLimits.mp hL'
        have hdet_B_lim : Tendsto (fun i ↦ (B i).det) atTop (𝓝 L'.det) :=
          ((Continuous.matrix_det continuous_id).continuousAt (x := L')).tendsto.comp hlimB
        have hdet_L' : L'.det = 1 := by
          have h3_pow : L'.det ^ 3 = 1 := by rw [← Matrix.det_pow, hL'3, Matrix.det_one]
          nlinarith [sq_nonneg (L'.det - 1), sq_nonneg (L'.det + 1 / 2)]
        obtain ⟨i, hi_pos⟩ :=
          (hdet_B_lim.eventually (Ioi_mem_nhds (by linarith [hdet_L'] : (0 : ℝ) < L'.det))).exists
        have hpow_det : (B i).det ^ c i = ex410A.det := by rw [← Matrix.det_pow, hpow i]
        linarith [pow_pos hi_pos (c i)]
      · have hlcm_dvd2 : Finset.univ.lcm sizes ∣ 2 := by
          refine Finset.lcm_dvd fun k _ ↦ ?_
          have hs0 := hsizes 0; have hs1 := hsizes 1
          simp only [Fin.sum_univ_two] at hsum
          have hk_le : sizes k ≤ 2 := by
            fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;> omega
          have hk_ge : 1 ≤ sizes k := hsizes k
          interval_cases (sizes k) <;> decide
        exact (pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle
          hsizes e hL'_sim 2).mpr hlcm_dvd2
      · exfalso
        have ht_eq3 : t = 3 := by omega
        subst ht_eq3
        have hlcm_dvd1 : Finset.univ.lcm sizes ∣ 1 := by
          refine Finset.lcm_dvd fun k _ ↦ ?_
          have hs0 := hsizes 0; have hs1 := hsizes 1; have hs2 := hsizes 2
          simp only [Fin.sum_univ_three] at hsum
          have hk_eq : sizes k = 1 := by
            fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> omega
          simp [hk_eq]
        have hL'1 : L' ^ 1 = 1 :=
          (pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle
            hsizes e hL'_sim 1).mpr hlcm_dvd1
        rw [pow_one] at hL'1
        exact hnot_one hL'1
    have hcomm_ML' : Commute ex410M L' := by
      have h00 := congrFun (congrFun hcomm_L'.eq 0) 0
      have h01 := congrFun (congrFun hcomm_L'.eq 0) 1
      have h02 := congrFun (congrFun hcomm_L'.eq 0) 2
      have h10 := congrFun (congrFun hcomm_L'.eq 1) 0
      have h11 := congrFun (congrFun hcomm_L'.eq 1) 1
      have h12 := congrFun (congrFun hcomm_L'.eq 1) 2
      have h20 := congrFun (congrFun hcomm_L'.eq 2) 0
      have h21 := congrFun (congrFun hcomm_L'.eq 2) 1
      have h22 := congrFun (congrFun hcomm_L'.eq 2) 2
      simp [ex410A, Matrix.mul_apply, Fin.sum_univ_three]
        at h00 h01 h02 h10 h11 h12 h20 h21 h22
      have hr0 := sum_row_of_mem_rowStochastic hL'_sto 0
      have hr1 := sum_row_of_mem_rowStochastic hL'_sto 1
      have hr2 := sum_row_of_mem_rowStochastic hL'_sto 2
      simp only [Fin.sum_univ_three] at hr0 hr1 hr2
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ex410M, finThreeStochasticMMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
        linarith only [h00, h01, h02, h10, h11, h12, h20, h21, h22, hr0, hr1, hr2]
    exact (ex410_comm_involution_unique L' hL'_sto hcomm_ML' hL'_sq hnot_one).trans hL_mat.symm
  exact ⟨hA_eq, hA_sto', ex410A_charpoly, hP_eq, hL_uniq⟩

end Example410

end Papers.arxiv_2409_11125
