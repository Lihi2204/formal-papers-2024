module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Remm,
   "Déterminant d'une matrice carrée", arXiv:2406.03998,
   https://arxiv.org/abs/2406.03998v1 (2024). Original paper copyright (c) 2024
   Elisabeth Remm, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2406_03998.GeneralCase
public import Mathlib.Basic.Real.Basic

/-!
# Errata Counterexamples for `arXiv:2406.03998v1`

Genuine-carrier counterexamples disproving five over-stated formulas and claims in Elisabeth Remm,
*"Déterminant d'une matrice carrée"* (`arXiv:2406.03998v1`):

1. `Papers.arxiv_2406_03998.erratum_phiTwoFour_not_injective`: `-1 ∈ GL(4, ℚ)` is nontrivial yet
   lies in `ker(φ_2)` (`main.tex` lines 474, 677).
2. `Papers.arxiv_2406_03998.erratum_phiCodimOne_double_exponent`: for `g = 2 • 1 ∈ GL(4, ℚ)`,
   `φ_3(φ_3(g)) ≠ (det g)^3 g` (`main.tex` line 628; the true exponent is `n - 2 = 2`).
3. `Papers.arxiv_2406_03998.erratum_laplace_top_rows_sign`: for `n = 4, p = 4, a = 1`, the
   1-based Laplace sign `(-1)^{(1 + 2 + 3 + 4) + 4 - 1}` yields `-1 ≠ det(1)` (`main.tex` line 672).
4. `Papers.arxiv_2406_03998.erratum_det_compound_exponent`: for `n = 4, p = 2, a = 2 • 1`,
   `det(m_2(a)) ≠ (det a)^2` (`main.tex` line 676; the true exponent is `Nat.choose 3 1 = 3`).
5. `Papers.arxiv_2406_03998.erratum_real_diagonal_mCompoundTwo_not_surjective`: the invertible
   diagonal real matrix `diag(1, -1, 1, 1, -1, 1)` satisfies `μ_1 μ_6 = μ_2 μ_5 = μ_3 μ_4` yet has
   no preimage in `GL(4, ℝ)` under `m_2` (`main.tex` lines 464–472).
6. `Papers.arxiv_2406_03998.erratum_mCodimOne_cols_not_in_ker`: for `a = ![![1, 2], ![0, 0]]` of
   rank `1 = 2 - 1`, the columns of `m_1(a) = a` do not lie in `ker(a)` (`main.tex` line 592).

## Source correspondence

* `main.tex`:
  - Lines 464–472 (`erratum_real_diagonal_mCompoundTwo_not_surjective`).
  - Lines 474 and 677 (`erratum_phiTwoFour_not_injective`).
  - Line 592 (`erratum_mCodimOne_cols_not_in_ker`).
  - Line 628 (`erratum_phiCodimOne_double_exponent`).
  - Line 672 (`erratum_laplace_top_rows_sign`).
  - Line 676 (`erratum_det_compound_exponent`).

## Formalization Notes

All declarations in this module are formal counterexamples to the source discrepancies above.
-/

public section

namespace Papers.arxiv_2406_03998

open Matrix

/-- Counterexample to `main.tex` lines 474 and 677: `φ_2 : GL(4, ℚ) →* GL(6, ℚ)` is not injective
since `-1 ≠ 1` lies in its kernel. -/
theorem erratum_phiTwoFour_not_injective :
    (-1 : GL (Fin 4) ℚ) ≠ 1 ∧ phiCompoundHom (R := ℚ) 2 4 (-1 : GL (Fin 4) ℚ) = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h00 := congr($(congrArg Units.val h) 0 0)
    simp at h00
    norm_num at h00
  · rw [← MonoidHom.mem_ker, mem_ker_phiCompoundHom_iff (by decide : 1 ≤ 2) (by decide : 2 + 1 ≤ 4)]
    exact ⟨-1, by norm_num, by ext i j; simp⟩

/-- Counterexample to `main.tex` line 628: for `g = 2 • 1 ∈ GL(4, ℚ)`,
`φ_3(φ_3(g)) = (det g)^2 g ≠ (det g)^3 g`. -/
theorem erratum_phiCodimOne_double_exponent :
    let g : GL (Fin 4) ℚ :=
      { val := (2 : ℚ) • 1
        inv := (2⁻¹ : ℚ) • 1
        val_inv := by rw [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, smul_smul]; norm_num
        inv_val := by rw [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, smul_smul]; norm_num }
    ((phiCodimOneHom (by decide : 1 ≤ 4) (phiCodimOneHom (by decide : 1 ≤ 4) g) :
        GL (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) ≠
      ((g : Matrix (Fin 4) (Fin 4) ℚ).det ^ (4 - 1)) • (g : Matrix (Fin 4) (Fin 4) ℚ) := by
  intro g h
  have hdet : (g : Matrix (Fin 4) (Fin 4) ℚ).det = 16 := by
    change ((2 : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ)).det = 16
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  have hlhs :
      ((phiCodimOneHom (by decide : 1 ≤ 4) (phiCodimOneHom (by decide : 1 ≤ 4) g) :
          GL (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
        (g : Matrix (Fin 4) (Fin 4) ℚ).det ^ (4 - 2) • (g : Matrix (Fin 4) (Fin 4) ℚ) :=
    phiCodimOneHom_phiCodimOneHom (by decide : 1 ≤ 4) (by decide : 2 ≤ 4) g
  rw [hlhs, hdet] at h
  have h00 := congr($h 0 0)
  change ((16 : ℚ) ^ 2 • ((2 : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ))) 0 0 =
    ((16 : ℚ) ^ 3 • ((2 : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ))) 0 0 at h00
  simp at h00

/-- Counterexample to `main.tex` line 672: for `n = 4, p = 4, a = 1`, the 1-based sign formula
`(-1)^((1 + 2 + 3 + 4) + 4 - 1)` evaluates the top-`4`-row Laplace sum to `-1 ≠ det(1)`. -/
theorem erratum_laplace_top_rows_sign :
    let a : Matrix (Fin 4) (Fin 4) ℚ := 1
    let I₀ : Finset (Fin 4) := Finset.univ.map (Fin.castLEEmb (le_refl 4))
    have hI₀c : I₀ᶜ.card = 4 - 4 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_fin]
    (∑ S : Set.powersetCard (Fin 4) 4,
      (-1 : ℚ) ^ ((∑ s ∈ S.val, ((s : ℕ) + 1)) + 4 - 1) *
        (a.submatrix (Fin.castLE (le_refl 4)) (S.val.orderEmbOfFin S.prop)).det *
        (a.submatrix (I₀ᶜ.orderEmbOfFin hI₀c)
          (S.valᶜ.orderEmbOfFin (k := 4 - 4)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det) ≠
      a.det := by
  intro a I₀ hI₀c
  let S₀ : Set.powersetCard (Fin 4) 4 := ⟨Finset.univ, by simp⟩
  have huniq : ∀ S : Set.powersetCard (Fin 4) 4, S = S₀ := fun S ↦
    Subtype.ext (Finset.eq_univ_of_card S.val (by simp))
  have hsub0 : a.submatrix (Fin.castLE (le_refl 4)) (S₀.val.orderEmbOfFin S₀.prop) = 1 := by
    ext i j
    have hord : (S₀.val.orderEmbOfFin S₀.prop : Fin 4 → Fin 4) = id :=
      (Finset.orderEmbOfFin_unique S₀.prop (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
    simp [a, hord, Matrix.one_apply]
  have hsubc :
      a.submatrix (I₀ᶜ.orderEmbOfFin hI₀c)
        (S₀.valᶜ.orderEmbOfFin (k := 4 - 4)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq])) = 1 := by
    ext i
    exact Fin.elim0 i
  rw [Fintype.sum_eq_single S₀ (fun S hS ↦ False.elim (hS (huniq S))), hsub0, hsubc,
    Matrix.det_one, Matrix.det_one]
  have hsum : ∑ s ∈ S₀.val, ((s : ℕ) + 1) = 10 := by
    change ∑ s : Fin 4, ((s : ℕ) + 1) = 10
    rw [Fin.sum_univ_four]
    rfl
  rw [hsum]
  norm_num

/-- Counterexample to `main.tex` line 676: for `n = 4, p = 2, a = 2 • 1`,
`det(m_2(a)) = 16^3 ≠ 16^2 = (det a)^2`. -/
theorem erratum_det_compound_exponent :
    let a : Matrix (Fin 4) (Fin 4) ℚ := (2 : ℚ) • 1
    (mCompound 2 a).det ≠ a.det ^ 2 := by
  intro a
  have hdet : a.det = 16 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  rw [det_mCompound (by decide : 1 ≤ 2) a, hdet]
  norm_num

/-- Counterexample to `main.tex` lines 464–472 over `ℝ`: `b = diag(1, -1, 1, 1, -1, 1)` is
invertible and satisfies `b_{0,0} b_{5,5} = b_{1,1} b_{4,4} = b_{2,2} b_{3,3}`, yet no
`a : GL (Fin 4) ℝ` satisfies `m_2(a) = b`. -/
theorem erratum_real_diagonal_mCompoundTwo_not_surjective :
    let b : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![1, -1, 1, 1, -1, 1]
    b.det ≠ 0 ∧
      (b 0 0) * (b 5 5) = (b 1 1) * (b 4 4) ∧
      (b 0 0) * (b 5 5) = (b 2 2) * (b 3 3) ∧
      ¬ ∃ a : GL (Fin 4) ℝ, mCompound 2 (a : Matrix (Fin 4) (Fin 4) ℝ) = b := by
  intro b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_six]
    norm_num
  · simp [b]
  · simp [b]
  · rintro ⟨a, ha⟩
    set A : Matrix (Fin 4) (Fin 4) ℝ := (a : Matrix (Fin 4) (Fin 4) ℝ)
    let emb3 : Fin 3 → Fin 4 := Fin.castLE (by decide : 3 ≤ 4)
    let M : Matrix (Fin 3) (Fin 3) ℝ := A.submatrix emb3 emb3
    let e3 : Fin (Nat.choose 3 2) ≃ Fin 3 := finCongr (by decide)
    let idx : Fin 3 → Fin (Nat.choose 4 2) := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
    have hlex (k : Fin 3) :
        (emb3 ∘ Set.powersetCard.lexOrderEmb 3 2 (e3.symm k) : Fin 2 → Fin 4) =
          (Set.powersetCard.lexOrderEmb 4 2 (idx k) : Fin 2 → Fin 4) := by
      ext i
      fin_cases k <;> fin_cases i <;>
        simp [emb3, e3, idx, Fin.succAbove, Set.powersetCard.coe_lexOrderEmb_succ,
          Set.powersetCard.coe_lexOrderEmb_four_two_zero,
          Set.powersetCard.coe_lexOrderEmb_four_two_one,
          Set.powersetCard.coe_lexOrderEmb_four_two_three]
    have hsub : (mCompound 2 M).submatrix e3.symm e3.symm = Matrix.diagonal ![1, -1, 1] := by
      ext i j
      rw [submatrix_apply, mCompound_apply, lexCompound_apply]
      have hM :
          (M.submatrix (Set.powersetCard.lexOrderEmb 3 2 (e3.symm i))
            (Set.powersetCard.lexOrderEmb 3 2 (e3.symm j))).det =
            mCompound 2 A (idx i) (idx j) := by
        rw [mCompound_apply, lexCompound_apply]
        congr 1
        ext r c
        simp only [M, submatrix_apply]
        have hr := congrFun (hlex i) r
        have hc := congrFun (hlex j) c
        simp only [Function.comp_apply] at hr hc
        rw [hr, hc]
      rw [hM, ha]
      dsimp only [b]
      fin_cases i <;> fin_cases j <;> simp [idx, Matrix.diagonal] <;> rfl
    have hdet1 : ((mCompound 2 M).submatrix e3.symm e3.symm).det = M.det ^ 2 := by
      rw [det_submatrix_equiv_self, det_mCompound_two]
    have hdet2 : (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ)).det = -1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      norm_num
    rw [hsub, hdet2] at hdet1
    nlinarith [sq_nonneg M.det]

/-- Counterexample to `main.tex` line 592: for `a = ![![1, 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℚ`,
`a.rank + 1 = 2`, yet the columns of `m_1(a) = a` do not lie in `LinearMap.ker a.mulVecLin`. -/
theorem erratum_mCodimOne_cols_not_in_ker :
    let a : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 2], ![0, 0]]
    a.rank + 1 = 2 ∧
      Submodule.span ℚ (Set.range (mCodimOne (by decide : 1 ≤ 2) a).col) ≠
        LinearMap.ker a.mulVecLin := by
  intro a
  have h1 : mCodimOne (by decide : 1 ≤ 2) a = a := by
    ext i j
    rw [mCodimOne_apply, lexCodimOneCompound_apply, lexCompound_apply]
    fin_cases i <;> fin_cases j <;>
      simp [a, Set.powersetCard.lexOrderEmb_one, Matrix.det_unique]
  have hcol0 : a *ᵥ a.col 0 ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [a, mulVec, dotProduct] at h00
  have hne : Submodule.span ℚ (Set.range (mCodimOne (by decide : 1 ≤ 2) a).col) ≠
      LinearMap.ker a.mulVecLin := by
    intro heq
    have hmem : a.col 0 ∈ LinearMap.ker a.mulVecLin := by
      rw [← heq, h1]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply] at hmem
    exact hcol0 hmem
  refine ⟨?_, hne⟩
  have hdet : a.det = 0 := by
    rw [det_fin_two]
    simp [a]
  have hcof_ne : a.cofactor ≠ 0 := by
    intro h0
    have h11 := congr($h0 1 1)
    simp [a, cofactor_apply] at h11
  exact (cofactor_ne_zero_iff_rank_add_one_eq_of_det_eq_zero hdet).mp hcof_ne

end Papers.arxiv_2406_03998
