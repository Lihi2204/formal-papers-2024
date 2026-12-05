module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Equiangular
   Lines and p-adic van Lint-Seidel Relative Bound", arXiv:2408.00810,
   https://arxiv.org/abs/2408.00810, DOI: https://doi.org/10.4064/ba240825-18-10. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00810.PadicEquiangular

import Mathlib.NumberTheory.Padics.Hensel

/-!
# Non-Scalar $p$-adic Equiangular Pairs and $p$-adic Regular Tetrahedron Families

Concrete non-degenerate $p$-adic equiangular line constructions certifying joint inhabitation of all
Section 2 definitions and hypotheses in K. Mahesh Krishna, *$p$-adic Equiangular Lines and $p$-adic
van Lint–Seidel Relative Bound* (`arXiv:2408.00810`,
`P-ADIC_EQUIANGULAR.tex`):

1. A non-scalar `3`-adic `1`-equiangular pair `Padic.distinctEigPadic3` in `Fin 2 → ℚ_[3]` whose
   frame operator is diagonal with distinct eigenvalues `18 / 25 ≠ 32 / 25`
   (`¬ Padic.IsTightFrame`).
2. The overcomplete `4`-element `±1` regular tetrahedron family `Padic.padicTetrahedronFamily` in
   `Fin 3 → ℚ_[p]` (`n = 4 > d = 3`, `a = 3`, `γ = 1`) for every prime `p`, entering the strict
   large-coherence regime `‖a ^ 2 * n‖ < γ ^ 2` at `p = 2`.
3. The unit-inner-product overcomplete `11`-adic regular tetrahedron `Padic.unitTetrahedronPadic11`
   in `Fin 3 → ℚ_[11]` (`n = 4 > d = 3`, `a = 1`, `γ = 1 > 0`), normalized via Hensel's lemma on
   `X ^ 2 - 3` in `ℤ_[11]` so that every Section 2 definition, theorem, and corollary is
   simultaneously inhabited with `1 < d < n` and `0 < γ`.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2408_00810`:

- Non-scalar `3`-adic equiangular pair (`Padic`): `Padic.distinctEigPadic3`,
  `Padic.distinctEigPadic3_def`, `Padic.distinctEigPadic3_apply`,
  `Padic.isEquiangularLines_distinctEigPadic3`, `Padic.not_isTightFrame_distinctEigPadic3`.
- Prime-uniform `p`-adic regular tetrahedron (`Padic`): `Padic.padicTetrahedronFamily`,
  `Padic.padicTetrahedronFamily_def`, `Padic.padicTetrahedronFamily_apply`,
  `Padic.isScaledEquiangularLines_padicTetrahedronFamily`,
  `Padic.padicTetrahedronFamily_two_regime_le`.
- Unit `11`-adic regular tetrahedron via Hensel's lemma (`Padic`): `Padic.instFactPrimeEleven`,
  `Padic.exists_sq_eq_three_padic11`, `Padic.sqrtThreePadic11`, `Padic.sqrtThreePadic11_spec`,
  `Padic.unitTetrahedronPadic11`, `Padic.unitTetrahedronPadic11_def`,
  `Padic.unitTetrahedronPadic11_apply`, `Padic.isTightFrame_unitTetrahedronPadic11`,
  `Padic.isEquiangularLines_unitTetrahedronPadic11`, `Padic.gerzon_bound_unitTetrahedronPadic11`.

## Source correspondence

Intended-domain non-vacuity constructions for `\label{EL}`, and
`\label{PGERZON}` in `P-ADIC_EQUIANGULAR.tex` (Section 2, lines
149–365).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00810

namespace Padic

/-! ### Non-scalar `3`-adic equiangular pair with distinct frame eigenvalues -/

/-- Non-scalar `3`-adic equiangular pair `τ 0 = ![3 / 5, 4 / 5]`, `τ 1 = ![3 / 5, -4 / 5]` in
`Fin 2 → ℚ_[3]`, whose frame operator is diagonal with distinct eigenvalues `18 / 25 ≠ 32 / 25`. -/
noncomputable def distinctEigPadic3 (j : Fin 2) : Fin 2 → ℚ_[3] :=
  match j with | 0 => ![3 / 5, 4 / 5] | 1 => ![3 / 5, -4 / 5]

/-- Definitional expansion of `Padic.distinctEigPadic3`. -/
theorem distinctEigPadic3_def (j : Fin 2) :
    distinctEigPadic3 j = match j with | 0 => ![3 / 5, 4 / 5] | 1 => ![3 / 5, -4 / 5] := rfl

/-- Coordinatewise evaluation of `Padic.distinctEigPadic3`. -/
@[simp, grind =]
theorem distinctEigPadic3_apply (j i : Fin 2) :
    distinctEigPadic3 j i =
      match j, i with | 0, 0 => 3 / 5 | 0, 1 => 4 / 5 | 1, 0 => 3 / 5 | 1, 1 => -4 / 5 := by
  fin_cases j <;> fin_cases i <;> rfl

/-- `Padic.distinctEigPadic3` is a `3`-adic `1`-equiangular system in `Fin 2 → ℚ_[3]` with diagonal
frame operator of distinct eigenvalues `18 / 25 ≠ 32 / 25`, satisfying
`Padic.IsEquiangularLines.vanLintSeidel_bound`. -/
theorem isEquiangularLines_distinctEigPadic3 :
    IsEquiangularLines 1 distinctEigPadic3 ∧
    frameOp distinctEigPadic3 = _root_.Matrix.toLin' (_root_.Matrix.diagonal ![18 / 25, 32 / 25]) ∧
    (18 / 25 : ℚ_[3]) ≠ 32 / 25 ∧
    ‖(2 : ℚ_[3])‖ ^ 2 ≤ ‖(2 : ℚ_[3])‖ * max ‖(2 : ℚ_[3])‖ (1 ^ 2) := by
  have hnorm3 (m : ℕ) (hm : Nat.Coprime 3 m) : ‖(m : ℚ_[3])‖ = 1 :=
    (_root_.Padic.norm_natCast_eq_one_iff (p := 3) (n := m)).mpr hm
  have hdiag : ∀ j : Fin 2, distinctEigPadic3 j ⬝ᵥ distinctEigPadic3 j = 1 := fun j ↦ by
    fin_cases j <;> simp [dotProduct, Fin.sum_univ_two] <;> norm_num
  have hoff : ∀ j k : Fin 2, j ≠ k → ‖distinctEigPadic3 j ⬝ᵥ distinctEigPadic3 k‖ = 1 :=
      fun j k hjk ↦ by
    have hval : distinctEigPadic3 j ⬝ᵥ distinctEigPadic3 k = (-7 / 25 : ℚ_[3]) := by
      fin_cases j <;> fin_cases k <;>
        simp_all [dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hval, neg_div, norm_neg, norm_div]
    simpa only [Nat.cast_ofNat, div_one] using
      congrArg₂ (· / ·) (hnorm3 7 (by decide)) (hnorm3 25 (by decide))
  have hmat : Matrix.dotFrameMatrix distinctEigPadic3 =
      _root_.Matrix.diagonal ![(18 / 25 : ℚ_[3]), 32 / 25] := by
    ext i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [Matrix.dotFrameMatrix_apply, Fin.sum_univ_two] <;> norm_num
  have hframe : frameOp distinctEigPadic3 =
      _root_.Matrix.toLin' (_root_.Matrix.diagonal ![(18 / 25 : ℚ_[3]), 32 / 25]) := by
    rw [frameOp_def, hmat]
  have hel : IsEquiangularLines 1 distinctEigPadic3 := by
    refine ⟨by norm_num, hdiag, hoff, LinearEquiv.refl ℚ_[3] (Fin 2 → ℚ_[3]),
      ![(18 / 25 : ℚ_[3]), 32 / 25], LinearMap.ext fun x ↦ by simp [hframe], ?_⟩
    have hsum1 : ∑ j : Fin 2, (![(18 / 25 : ℚ_[3]), 32 / 25] : Fin 2 → ℚ_[3]) j = (2 : ℕ) := by
      simp [Fin.sum_univ_two]
      norm_num
    have hsum2 : ∑ j : Fin 2, ((![(18 / 25 : ℚ_[3]), 32 / 25] : Fin 2 → ℚ_[3]) j) ^ 2 =
        ((1348 : ℕ) : ℚ_[3]) / ((625 : ℕ) : ℚ_[3]) := by
      simp [Fin.sum_univ_two]
      norm_num
    rw [hsum1, hsum2, norm_div, hnorm3 2 (by decide), hnorm3 1348 (by decide),
      hnorm3 625 (by decide)]
    norm_num
  exact ⟨hel, hframe, by norm_num, hel.vanLintSeidel_bound⟩

/-- `Padic.distinctEigPadic3` is genuinely non-scalar (`¬ Padic.IsTightFrame distinctEigPadic3`). -/
theorem not_isTightFrame_distinctEigPadic3 : ¬ IsTightFrame distinctEigPadic3 := by
  rintro ⟨b, _, hb⟩
  have hframe := isEquiangularLines_distinctEigPadic3.2.1
  have h0 := congrFun (hb ![1, 0]) 0
  have h1 := congrFun (hb ![0, 1]) 1
  rw [← frameOp_apply, hframe] at h0 h1
  simp only [_root_.Matrix.toLin'_apply, _root_.Matrix.mulVec_diagonal,
    _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_fin_one,
    mul_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  exact isEquiangularLines_distinctEigPadic3.2.2.1 (h0.trans h1.symm)

/-! ### Prime-uniform `p`-adic regular tetrahedron and `11`-adic unit normalization -/

/-- The `4`-element `±1` regular tetrahedron family in `Fin 3 → ℚ_[p]` for any prime `p`, witnessing
joint non-vacuity of the `p`-adic `(γ, a)`-equiangular and tight-frame bounds across all primes. -/
noncomputable def padicTetrahedronFamily (p : ℕ) [Fact p.Prime] (j : Fin 4) (i : Fin 3) : ℚ_[p] :=
  match i, j with
  | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

/-- Definitional equation for `Padic.padicTetrahedronFamily`. -/
theorem padicTetrahedronFamily_def (p : ℕ) [Fact p.Prime] :
    padicTetrahedronFamily p = fun j i ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1 := rfl

/-- Coordinatewise evaluation of `Padic.padicTetrahedronFamily`. -/
@[simp, grind =]
theorem padicTetrahedronFamily_apply (p : ℕ) [Fact p.Prime] (j : Fin 4) (i : Fin 3) :
    padicTetrahedronFamily p j i =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1 := by
  fin_cases j <;> fin_cases i <;> rfl

/-- For every prime `p`, `Padic.padicTetrahedronFamily p` (`n = 4 > d = 3`) is both a `p`-adic tight
frame and a `p`-adic `(1, 3)`-equiangular system in `Fin 3 → ℚ_[p]`. -/
theorem isScaledEquiangularLines_padicTetrahedronFamily (p : ℕ) [Fact p.Prime] :
    IsTightFrame (padicTetrahedronFamily p) ∧
    IsScaledEquiangularLines 1 3 (padicTetrahedronFamily p) := by
  have hdiag : ∀ j : Fin 4,
      padicTetrahedronFamily p j ⬝ᵥ padicTetrahedronFamily p j = (3 : ℚ_[p]) := fun j ↦ by
    fin_cases j <;> simp [dotProduct, Fin.sum_univ_three] <;> norm_num
  have hoff : ∀ j k : Fin 4, j ≠ k →
      ‖padicTetrahedronFamily p j ⬝ᵥ padicTetrahedronFamily p k‖ = 1 := fun j k hjk ↦ by
    have hval : padicTetrahedronFamily p j ⬝ᵥ padicTetrahedronFamily p k = (-1 : ℚ_[p]) := by
      fin_cases j <;> fin_cases k <;>
        simp_all [dotProduct, Fin.sum_univ_three]
    rw [hval, norm_neg, norm_one]
  have hmat : Matrix.dotFrameMatrix (padicTetrahedronFamily p) =
      _root_.Matrix.diagonal (fun _ : Fin 3 ↦ (4 : ℚ_[p])) := by
    ext i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [Matrix.dotFrameMatrix_apply, Fin.sum_univ_four] <;> norm_num
  have htf_eq : ∀ x : Fin 3 → ℚ_[p], (4 : ℚ_[p]) • x =
      ∑ j : Fin 4, (x ⬝ᵥ padicTetrahedronFamily p j) • padicTetrahedronFamily p j := by
    intro x
    rw [← frameOp_apply, frameOp_def, hmat]
    ext i
    simp [_root_.Matrix.mulVec_diagonal]
  exact ⟨⟨4, by norm_num, fun x ↦ (htf_eq x).symm⟩,
    isScaledEquiangularLines_of_tightFrame (by norm_num) hdiag (by norm_num) hoff
      ⟨4, by norm_num, htf_eq⟩⟩

/-- At `p = 2`, `Padic.padicTetrahedronFamily 2` is `(1, 3)`-equiangular, strictly enters the
large-coherence regime `‖(3 : ℚ_[2]) ^ 2 * (4 : ℚ_[2])‖ < 1 ^ 2`, and satisfies
`Padic.IsScaledEquiangularLines.vanLintSeidel_of_norm_le`. -/
theorem padicTetrahedronFamily_two_regime_le :
    IsScaledEquiangularLines 1 3 (padicTetrahedronFamily 2) ∧
    ‖(3 : ℚ_[2]) ^ 2 * (Fintype.card (Fin 4) : ℚ_[2])‖ < (1 : ℝ) ^ 2 ∧
    ‖(Fintype.card (Fin 4) : ℚ_[2])‖ ^ 2 ≤
      ‖(Fintype.card (Fin 3) : ℚ_[2])‖ * ((1 : ℝ) ^ 2 / ‖(3 : ℚ_[2]) ^ 2‖) := by
  have htet := (isScaledEquiangularLines_padicTetrahedronFamily 2).2
  have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
    simpa using (_root_.Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide)
  have h4lt : ‖(Fintype.card (Fin 4) : ℚ_[2])‖ < 1 := by
    simpa using (_root_.Padic.norm_natCast_lt_one_iff (p := 2) (n := 4)).mpr (by decide)
  have hlt : ‖(3 : ℚ_[2]) ^ 2 * (Fintype.card (Fin 4) : ℚ_[2])‖ < (1 : ℝ) ^ 2 := by
    rw [norm_mul, norm_pow, h3]
    linarith
  exact ⟨htet, hlt, htet.vanLintSeidel_of_norm_le hlt.le⟩

/-- Scoped `Fact (Nat.Prime 11)` instance for the `11`-adic unit tetrahedron witness. -/
scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- By Hensel's lemma on `X ^ 2 - 3` at `a = 5` in `ℤ_[11]`, `3` has a unit square root in
`ℚ_[11]`. -/
theorem exists_sq_eq_three_padic11 : ∃ s : ℚ_[11], s ^ 2 = 3 ∧ ‖s‖ = 1 := by
  let F : Polynomial ℤ_[11] := Polynomial.X ^ 2 - Polynomial.C ((3 : ℕ) : ℤ_[11])
  have haeval : F.aeval (5 : ℤ_[11]) = (22 : ℤ_[11]) := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_ofNat]
    norm_num
  have hderiv : F.derivative.aeval (5 : ℤ_[11]) = (10 : ℤ_[11]) := by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, map_mul]
    norm_num
  have h22 : ‖(22 : ℤ_[11])‖ < 1 := by
    simpa using (PadicInt.norm_natCast_lt_one_iff (p := 11) (n := 22)).mpr (by decide)
  have h10 : ‖(10 : ℤ_[11])‖ = 1 := by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := 11) (n := 10)).mpr (by decide)
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma (p := 11) (F := F) (a := 5)
    (by rw [haeval, hderiv, h10]; linarith)
  have hz_sq : z ^ 2 = 1 + 1 + 1 := by
    have h0 : z ^ 2 - 3 = 0 := by simpa [F] using hz
    linear_combination h0
  have hs_sq : (z : ℚ_[11]) ^ 2 = 3 := by
    have hc := congrArg (fun w : ℤ_[11] ↦ (w : ℚ_[11])) hz_sq
    simp only [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one] at hc
    linear_combination hc
  have hnorm3 : ‖(3 : ℚ_[11])‖ = 1 := by
    simpa using (_root_.Padic.norm_natCast_eq_one_iff (p := 11) (n := 3)).mpr (by decide)
  have hs_norm_sq : ‖(z : ℚ_[11])‖ ^ 2 = 1 := by
    rw [← norm_pow, hs_sq, hnorm3]
  exact ⟨(z : ℚ_[11]), hs_sq, by nlinarith [norm_nonneg (z : ℚ_[11])]⟩

/-- Chosen `11`-adic square root of `3` in `ℚ_[11]` with `sqrtThreePadic11 ^ 2 = 3` and norm `1`. -/
noncomputable def sqrtThreePadic11 : ℚ_[11] := exists_sq_eq_three_padic11.choose

/-- Defining specification `sqrtThreePadic11 ^ 2 = 3 ∧ ‖sqrtThreePadic11‖ = 1` of
`Padic.sqrtThreePadic11`. -/
theorem sqrtThreePadic11_spec : sqrtThreePadic11 ^ 2 = 3 ∧ ‖sqrtThreePadic11‖ = 1 :=
  exists_sq_eq_three_padic11.choose_spec

/-- Overcomplete `4`-vector unit-inner-product `1`-equiangular tight frame in `Fin 3 → ℚ_[11]`
(`n = 4 > d = 3`, `a = 1`, `γ = 1 > 0`). -/
noncomputable def unitTetrahedronPadic11 (j : Fin 4) : Fin 3 → ℚ_[11] :=
  sqrtThreePadic11⁻¹ • padicTetrahedronFamily 11 j

/-- Definitional expansion of `Padic.unitTetrahedronPadic11`. -/
theorem unitTetrahedronPadic11_def (j : Fin 4) :
    unitTetrahedronPadic11 j = sqrtThreePadic11⁻¹ • padicTetrahedronFamily 11 j := rfl

/-- Coordinatewise evaluation of `Padic.unitTetrahedronPadic11`. -/
@[simp, grind =]
theorem unitTetrahedronPadic11_apply (j : Fin 4) (i : Fin 3) :
    unitTetrahedronPadic11 j i = sqrtThreePadic11⁻¹ * padicTetrahedronFamily 11 j i := rfl

private lemma dotProduct_unitTetrahedronPadic11_of_ne {j k : Fin 4} (hjk : j ≠ k) :
    unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 k = (-1 / 3 : ℚ_[11]) := by
  have htet_jk : padicTetrahedronFamily 11 j ⬝ᵥ padicTetrahedronFamily 11 k = (-1 : ℚ_[11]) := by
    fin_cases j <;> fin_cases k <;>
      simp_all [dotProduct, padicTetrahedronFamily_apply, Fin.sum_univ_three]
  calc unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 k
      = (sqrtThreePadic11 ^ 2)⁻¹ *
          (padicTetrahedronFamily 11 j ⬝ᵥ padicTetrahedronFamily 11 k) := by
        simp only [unitTetrahedronPadic11_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq,
          mul_inv]
        ring
    _ = (3 : ℚ_[11])⁻¹ * (-1) := by rw [sqrtThreePadic11_spec.1, htet_jk]
    _ = -1 / 3 := by ring

/-- `Padic.unitTetrahedronPadic11` (`n = 4 > d = 3`) is an `11`-adic tight frame with frame scalar
`4 / 3 ≠ 0`. -/
theorem isTightFrame_unitTetrahedronPadic11 : IsTightFrame unitTetrahedronPadic11 := by
  obtain ⟨hs_sq, _⟩ := sqrtThreePadic11_spec
  refine ⟨4 / 3, by norm_num, fun x ↦ ?_⟩
  have hsum : ∑ j : Fin 4, (x ⬝ᵥ unitTetrahedronPadic11 j) • unitTetrahedronPadic11 j =
      (sqrtThreePadic11 ^ 2)⁻¹ • ∑ j : Fin 4,
        (x ⬝ᵥ padicTetrahedronFamily 11 j) • padicTetrahedronFamily 11 j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ funext fun i ↦ ?_
    simp only [unitTetrahedronPadic11_def, dotProduct_smul, smul_eq_mul, Pi.smul_apply, sq, mul_inv]
    ring
  have hmat : Matrix.dotFrameMatrix (padicTetrahedronFamily 11) =
      _root_.Matrix.diagonal (fun _ : Fin 3 ↦ (4 : ℚ_[11])) := by
    ext i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [Matrix.dotFrameMatrix_apply, Fin.sum_univ_four] <;> norm_num
  have htet : ∑ j : Fin 4, (x ⬝ᵥ padicTetrahedronFamily 11 j) •
      padicTetrahedronFamily 11 j = (4 : ℚ_[11]) • x := by
    rw [← frameOp_apply, frameOp_def, hmat]
    ext i
    simp [_root_.Matrix.mulVec_diagonal]
  rw [hsum, hs_sq, htet, smul_smul]
  congr 1
  norm_num

/-- `Padic.unitTetrahedronPadic11` (`n = 4 > d = 3`) jointly inhabits `Padic.IsEquiangularLines`,
`Padic.IsScaledEquiangularLines`, and achieves equality `1 = 1` in
`Padic.IsEquiangularLines.vanLintSeidel_bound`. -/
theorem isEquiangularLines_unitTetrahedronPadic11 :
    IsEquiangularLines 1 unitTetrahedronPadic11 ∧
    IsScaledEquiangularLines 1 1 unitTetrahedronPadic11 ∧
    ‖(4 : ℚ_[11])‖ ^ 2 = ‖(3 : ℚ_[11])‖ * max ‖(4 : ℚ_[11])‖ ((1 : ℝ) ^ 2) := by
  obtain ⟨hs_sq, _⟩ := sqrtThreePadic11_spec
  have htet := (isScaledEquiangularLines_padicTetrahedronFamily 11).2
  have hnorm3 : ‖(3 : ℚ_[11])‖ = 1 := by
    simpa using (_root_.Padic.norm_natCast_eq_one_iff (p := 11) (n := 3)).mpr (by decide)
  have hnorm4 : ‖(4 : ℚ_[11])‖ = 1 := by
    simpa using (_root_.Padic.norm_natCast_eq_one_iff (p := 11) (n := 4)).mpr (by decide)
  have hdiag : ∀ j : Fin 4, unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 j = 1 :=
      fun j ↦ by
    calc unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 j
        = (sqrtThreePadic11 ^ 2)⁻¹ *
            (padicTetrahedronFamily 11 j ⬝ᵥ padicTetrahedronFamily 11 j) := by
          simp only [unitTetrahedronPadic11_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq,
            mul_inv]
          ring
      _ = (3 : ℚ_[11])⁻¹ * 3 := by rw [hs_sq, htet.dotProduct_self j]
      _ = 1 := by norm_num
  have hoff : ∀ j k : Fin 4, j ≠ k →
      ‖unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 k‖ = 1 := fun j k hjk ↦ by
    rw [dotProduct_unitTetrahedronPadic11_of_ne hjk, neg_div, norm_neg, norm_div, norm_one, hnorm3,
      div_one]
  obtain ⟨b, hb0, hb⟩ := isTightFrame_unitTetrahedronPadic11
  have hel : IsEquiangularLines 1 unitTetrahedronPadic11 :=
    isEquiangularLines_of_tightFrame hdiag (by norm_num) hoff ⟨b, hb0, fun x ↦ (hb x).symm⟩
  refine ⟨hel, isScaledEquiangularLines_one_iff.mpr hel, ?_⟩
  rw [hnorm3, hnorm4]
  norm_num

/-- `Padic.unitTetrahedronPadic11` simultaneously satisfies all hypotheses of `Padic.gerzon_bound`
with `a = 1`, `b = 1 / 9`, `a ^ 2 ≠ b`, and `4 ≤ 3 * (3 + 1) / 2`. -/
theorem gerzon_bound_unitTetrahedronPadic11 :
    (∀ j : Fin 4, unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 j = 1) ∧
    (∀ j k : Fin 4, j ≠ k →
      (unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 k) ^ 2 = (1 / 9 : ℚ_[11])) ∧
    (1 : ℚ_[11]) ^ 2 ≠ (1 / 9 : ℚ_[11]) ∧ 4 ≤ 3 * (3 + 1) / 2 := by
  have hel := isEquiangularLines_unitTetrahedronPadic11.1
  have hoff_sq : ∀ j k : Fin 4, j ≠ k →
      (unitTetrahedronPadic11 j ⬝ᵥ unitTetrahedronPadic11 k) ^ 2 = (1 / 9 : ℚ_[11]) :=
      fun j k hjk ↦ by
    rw [dotProduct_unitTetrahedronPadic11_of_ne hjk]
    norm_num
  have hne : (1 : ℚ_[11]) ^ 2 ≠ (1 / 9 : ℚ_[11]) := by norm_num
  exact ⟨hel.dotProduct_self, hoff_sq, hne,
    gerzon_bound one_ne_zero hel.dotProduct_self hoff_sq hne⟩

end Padic

end Papers.arxiv_2408_00810
