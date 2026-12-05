module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruddarraju Amrutha, Pratyusha
   Chattopadhyay, "Equality of elementary symplectic group and symplectic group",
   arXiv:2412.10696, https://arxiv.org/abs/2412.10696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2412_10696.ElementarySymplectic
public import Papers.arxiv_2412_10696.HomotopyObstruction

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Corollary 3.6 and Theorem 4.5 over `ℚ[X]`

This module formalizes the Case 2 disproofs of Corollary 3.6 and
Theorem 4.5 of Amrutha–Chattopadhyay (`arXiv:2412.10696`), together
with a non-vacuity witness for the standing hypotheses of Theorem 4.5.

Over the Euclidean domain `R = ℚ[X]` (which satisfies `R = 2R`), we construct an explicit
`2 × 2` elementary symplectic polynomial matrix `counterexampleBlock ∈ ESp_2(ℚ[X])` congruent
to `I_2` modulo `I = (X^2 - 1)` and stabilize it to `counterexampleLift hn ∈ ESp_{2n}(ℚ[X]) ∩
Sp_{2n}(ℚ[X], I)` for all `n ≥ 1`. Using the winding-integral obstruction from
`HomotopyObstruction.lean`, we prove `counterexampleLift hn ∉ ESp_{2n}(ℚ[X], I)`, refuting
Corollary 3.6 (even over Euclidean domains with `2` invertible and `n ≥ 2`) and, via Lemma 3.4
(`lemma_rel_psi_2n`), refuting Theorem 4.5.

## Main declarations

* `Papers.arxiv_2412_10696.counterexampleBlockMatrix`,
  `Papers.arxiv_2412_10696.counterexampleBlock`,
  `Papers.arxiv_2412_10696.counterexampleBlock_mem_ESpStd`,
  `Papers.arxiv_2412_10696.counterexampleBlock_mem_SpStdRel`.
* `Papers.arxiv_2412_10696.counterexampleLift`,
  `Papers.arxiv_2412_10696.counterexampleLift_mem_ESpStd`,
  `Papers.arxiv_2412_10696.counterexampleLift_mem_SpStdRel`,
  `Papers.arxiv_2412_10696.counterexampleLift_not_mem_ESpStdRel`.
* `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_counterexample`,
  `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_false`,
  `Papers.arxiv_2412_10696.cor_ESp_cap_Sp_euclidean_two_mul_false`.
* `Papers.arxiv_2412_10696.twoMulSurjective_rat_poly`,
  `Papers.arxiv_2412_10696.thm_rel_equality_counterexample`,
  `Papers.arxiv_2412_10696.thm_rel_equality_false`,
  `Papers.arxiv_2412_10696.rel_equality_standing_hypotheses_nonvacuous`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_10696

open Matrix Matrix.GeneralLinearGroup

/-! ## 1. Elementary `2 × 2` counterexample matrix over `ℚ[X]` -/

section CounterexampleBlock

/-- The `2 × 2` polynomial matrix over `ℚ[X]` witnessing `ESp_{2n}(R, I) ≠ ESp_{2n}(R) ∩
Sp_{2n}(R, I)` for `R = ℚ[X]` and `I = (X^2 - 1)`. -/
noncomputable def counterexampleBlockMatrix : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (Polynomial ℚ) :=
  !![2 * Polynomial.X ^ 2 - 1, 8 * Polynomial.X * (Polynomial.X ^ 2 - 1);
     Polynomial.X * (1 - Polynomial.X ^ 2), -4 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 - 1]

/-- Definitional unfolding of `counterexampleBlockMatrix`. -/
theorem counterexampleBlockMatrix_def :
    counterexampleBlockMatrix =
      !![2 * Polynomial.X ^ 2 - 1, 8 * Polynomial.X * (Polynomial.X ^ 2 - 1);
         Polynomial.X * (1 - Polynomial.X ^ 2),
         -4 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 - 1] := by
  rfl

/-- Entrywise formula for `counterexampleBlockMatrix`. -/
@[simp]
theorem counterexampleBlockMatrix_apply (i j : Fin (2 * 1)) :
    counterexampleBlockMatrix i j =
      ![![2 * Polynomial.X ^ 2 - 1, 8 * Polynomial.X * (Polynomial.X ^ 2 - 1)],
        ![Polynomial.X * (1 - Polynomial.X ^ 2),
          -4 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 - 1]] i j := by
  rfl

private theorem fin_two_cases (P : Fin (2 * 1) → Prop) (h0 : P 0) (h1 : P 1)
    (i : Fin (2 * 1)) : P i := by
  rcases i with ⟨_ | _ | k, hi⟩
  · exact h0
  · exact h1
  · omega

private noncomputable def counterexampleBlockInvMatrix :
    Matrix (Fin (2 * 1)) (Fin (2 * 1)) (Polynomial ℚ) :=
  !![-4 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 - 1, -8 * Polynomial.X * (Polynomial.X ^ 2 - 1);
     -Polynomial.X * (1 - Polynomial.X ^ 2), 2 * Polynomial.X ^ 2 - 1]

private theorem counterexampleBlockMatrix_mul_inv :
    counterexampleBlockMatrix * counterexampleBlockInvMatrix = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  induction i using fin_two_cases <;> induction j using fin_two_cases <;>
    simp [counterexampleBlockMatrix_apply, counterexampleBlockInvMatrix, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring

private theorem counterexampleBlockInvMatrix_mul :
    counterexampleBlockInvMatrix * counterexampleBlockMatrix = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  induction i using fin_two_cases <;> induction j using fin_two_cases <;>
    simp [counterexampleBlockMatrix_apply, counterexampleBlockInvMatrix, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring

/-- The `2 × 2` counterexample element in `GL (Fin (2 * 1)) (Polynomial ℚ)`. -/
noncomputable def counterexampleBlock : GL (Fin (2 * 1)) (Polynomial ℚ) where
  val := counterexampleBlockMatrix
  inv := counterexampleBlockInvMatrix
  val_inv := counterexampleBlockMatrix_mul_inv
  inv_val := counterexampleBlockInvMatrix_mul

/-- Definitional characterization of `counterexampleBlock` via its underlying matrix and
inverse. -/
theorem counterexampleBlock_def :
    (counterexampleBlock : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (Polynomial ℚ)) =
      counterexampleBlockMatrix ∧
    ((counterexampleBlock⁻¹ : GL (Fin (2 * 1)) (Polynomial ℚ)) :
        Matrix (Fin (2 * 1)) (Fin (2 * 1)) (Polynomial ℚ)) =
      !![-4 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 - 1,
         -8 * Polynomial.X * (Polynomial.X ^ 2 - 1);
         -Polynomial.X * (1 - Polynomial.X ^ 2), 2 * Polynomial.X ^ 2 - 1] :=
  ⟨rfl, rfl⟩

/-- Underlying matrix of `counterexampleBlock`. -/
@[simp]
theorem coe_counterexampleBlock :
    (counterexampleBlock : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (Polynomial ℚ)) =
      counterexampleBlockMatrix := by
  rfl

/-- Explicit factorization of `counterexampleBlock` into elementary symplectic transvections in
`GL (Fin (2 * 1)) (Polynomial ℚ)`. -/
theorem counterexampleBlock_eq_prod_seUnit :
    let h01 : (0 : Fin (2 * 1)) ≠ 1 := by decide
    let h10 : (1 : Fin (2 * 1)) ≠ 0 := by decide
    counterexampleBlock =
      seUnit h10 (-(1 / 2 : ℚ) • Polynomial.X) * seUnit h01 (4 • Polynomial.X) *
        seUnit h10 (-(1 / 2 : ℚ) • Polynomial.X) *
        (seUnit h01 1 * seUnit h10 (-1) * seUnit h01 1) ^ 2 * seUnit h01 (4 • Polynomial.X) := by
  intro h01 h10
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  have hc : (2 : Polynomial ℚ) * Polynomial.C (2⁻¹ : ℚ) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
    norm_num
  simp only [coe_counterexampleBlock, counterexampleBlockMatrix_apply, Units.val_mul,
    coe_seUnit, sq, Matrix.mul_apply]
  induction i using fin_two_cases <;> induction j using fin_two_cases <;>
    simp [Fin.sum_univ_two, Matrix.symplecticElemMatrix_apply, Matrix.symplecticPairFlip_def,
      Polynomial.smul_eq_C_mul, nsmul_eq_mul]
  · linear_combination -2 * Polynomial.X ^ 2 * hc
  · linear_combination -8 * Polynomial.X ^ 3 * hc
  · linear_combination (Polynomial.X ^ 3 * (2 * Polynomial.C (2⁻¹ : ℚ) + 1) - Polynomial.X) * hc
  · linear_combination (4 * Polynomial.X ^ 4 * (2 * Polynomial.C (2⁻¹ : ℚ) + 1) -
      6 * Polynomial.X ^ 2) * hc

/-- `counterexampleBlock` lies in the standard elementary symplectic group `ESp_2(ℚ[X])`. -/
theorem counterexampleBlock_mem_ESpStd : counterexampleBlock ∈ ESpStd 1 (Polynomial ℚ) := by
  rw [counterexampleBlock_eq_prod_seUnit, ESpStd_def]
  simp only [seUnit_def]
  refine mul_mem (mul_mem (mul_mem (mul_mem (symplecticElemUnit_mem_symplecticElemSubgroup _ _)
    (symplecticElemUnit_mem_symplecticElemSubgroup _ _))
    (symplecticElemUnit_mem_symplecticElemSubgroup _ _)) (pow_mem (mul_mem (mul_mem
      (symplecticElemUnit_mem_symplecticElemSubgroup _ _)
      (symplecticElemUnit_mem_symplecticElemSubgroup _ _))
      (symplecticElemUnit_mem_symplecticElemSubgroup _ _)) 2))
    (symplecticElemUnit_mem_symplecticElemSubgroup _ _)

/-- `counterexampleBlock` lies in the standard symplectic group `Sp_2(ℚ[X])`. -/
theorem counterexampleBlock_mem_SpStd : counterexampleBlock ∈ SpStd 1 (Polynomial ℚ) := by
  rw [SpStd_def]
  exact symplecticElemSubgroup_le_stdSymplecticSubgroup 1 (Polynomial ℚ)
    (mem_ESpStd_iff.mp counterexampleBlock_mem_ESpStd)

/-- Modulo `I = (X^2 - 1)`, `counterexampleBlock` reduces to the identity matrix. -/
theorem map_quot_counterexampleBlock_eq_one :
    GeneralLinearGroup.map
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}))
        counterexampleBlock =
      1 := by
  let I : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}
  let q : Polynomial ℚ →+* Polynomial ℚ ⧸ I := Ideal.Quotient.mk I
  have hq : q (Polynomial.X ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hqX2 : q Polynomial.X ^ 2 = 1 := by
    have h := hq
    simp only [map_sub, map_pow, map_one] at h
    exact sub_eq_zero.mp h
  change GeneralLinearGroup.map q counterexampleBlock = 1
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  induction i using fin_two_cases <;> induction j using fin_two_cases <;>
    simp only [Units.val_one, GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      coe_counterexampleBlock, counterexampleBlockMatrix_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  · simp only [↓reduceIte, map_sub, map_mul, map_ofNat, map_pow, map_one]
    linear_combination 2 * hqX2
  · have hne : (0 : Fin (2 * 1)) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, map_mul, map_ofNat, map_sub, map_pow, map_one]
    linear_combination 8 * q Polynomial.X * hqX2
  · have hne : (1 : Fin (2 * 1)) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, map_mul, map_sub, map_one, map_pow]
    linear_combination -q Polynomial.X * hqX2
  · simp only [↓reduceIte, map_sub, map_add, map_neg, map_mul, map_ofNat, map_pow, map_one]
    linear_combination (6 - 4 * (q Polynomial.X ^ 2 + 1)) * hqX2

/-- `counterexampleBlock` lies in the principal congruence subgroup `Sp_2(ℚ[X], (X^2 - 1))`. -/
theorem counterexampleBlock_mem_SpStdRel :
    counterexampleBlock ∈
      SpStdRel 1 (Polynomial ℚ) (Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}) :=
  mem_SpStdRel_iff.mpr ⟨counterexampleBlock_mem_SpStd, map_quot_counterexampleBlock_eq_one⟩

end CounterexampleBlock

/-! ## 2. Stabilization to `GL_{2n}(ℚ[X])` for `n ≥ 1` -/

section StabilizedCounterexample

private theorem reindexGL_symplecticElemUnit_of_val_eq {m₁ m₂ : ℕ} {R : Type*} [CommRing R]
    (e : Fin (2 * m₁) ≃ Fin (2 * m₂)) (he : ∀ x, (e x : ℕ) = (x : ℕ))
    {i j : Fin (2 * m₁)} (hij : i ≠ j) (a : R) :
    Equiv.reindexGL e R (symplecticElemUnit hij a) =
      symplecticElemUnit (e.injective.ne hij) a := by
  have he_symm : ∀ y, (e.symm y : ℕ) = (y : ℕ) := fun y ↦ by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm y)).symm
  have he_flip : ∀ x, e (Matrix.symplecticPairFlip x) = Matrix.symplecticPairFlip (e x) :=
    fun x ↦ Fin.ext (by simp [Matrix.symplecticPairFlip_def, he])
  have he_sign : ∀ x y, Matrix.symplecticSign R (e x) (e y) = Matrix.symplecticSign R x y :=
    fun x y ↦ by simp [Matrix.symplecticSign_def, he]
  apply Units.ext
  refine Matrix.ext fun r s ↦ ?_
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, coe_symplecticElemUnit, coe_symplecticElemUnit]
  simp only [Matrix.symplecticElemMatrix_apply, he_sign]
  have h1 : (e.symm r = e.symm s) ↔ (r = s) := e.symm.injective.eq_iff
  have h2 : (e.symm r = i) ↔ (r = e i) := Equiv.symm_apply_eq e
  have h3 : (e.symm s = j) ↔ (s = e j) := Equiv.symm_apply_eq e
  have h4 : (i ≠ Matrix.symplecticPairFlip j) ↔ (e i ≠ Matrix.symplecticPairFlip (e j)) := by
    rw [← he_flip j]; exact not_congr e.injective.eq_iff.symm
  have h5 : (e.symm r = Matrix.symplecticPairFlip j) ↔
      (r = Matrix.symplecticPairFlip (e j)) := by
    rw [Equiv.symm_apply_eq e, he_flip]
  have h6 : (e.symm s = Matrix.symplecticPairFlip i) ↔
      (s = Matrix.symplecticPairFlip (e i)) := by
    rw [Equiv.symm_apply_eq e, he_flip]
  simp only [h1, h2, h3, h4, h5, h6]

private theorem reindexGL_mem_symplecticElemSubgroup_of_val_eq {m₁ m₂ : ℕ} {R : Type*}
    [CommRing R] (e : Fin (2 * m₁) ≃ Fin (2 * m₂)) (he : ∀ x, (e x : ℕ) = (x : ℕ))
    {g : GL (Fin (2 * m₁)) R} (hg : g ∈ symplecticElemSubgroup m₁ R) :
    Equiv.reindexGL e R g ∈ symplecticElemSubgroup m₂ R := by
  have hle : (symplecticElemSubgroup m₁ R).map (Equiv.reindexGL e R).toMonoidHom ≤
      symplecticElemSubgroup m₂ R := by
    rw [Subgroup.map_le_iff_le_comap, symplecticElemSubgroup_le_iff]
    intro i j hij a
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
      reindexGL_symplecticElemUnit_of_val_eq e he hij a]
    exact symplecticElemUnit_mem_symplecticElemSubgroup _ a
  exact hle (Subgroup.mem_map_of_mem _ hg)

private theorem reindexGL_mem_stdSymplecticSubgroup_of_val_eq {m₁ m₂ : ℕ} {R : Type*}
    [CommRing R] (e : Fin (2 * m₁) ≃ Fin (2 * m₂)) (he : ∀ x, (e x : ℕ) = (x : ℕ))
    {g : GL (Fin (2 * m₁)) R} (hg : g ∈ stdSymplecticSubgroup m₁ R) :
    Equiv.reindexGL e R g ∈ stdSymplecticSubgroup m₂ R := by
  have he_symm : ∀ y, (e.symm y : ℕ) = (y : ℕ) := fun y ↦ by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm y)).symm
  have hJ : (Matrix.symplecticBlockDiag m₁ R).submatrix e.symm e.symm =
      Matrix.symplecticBlockDiag m₂ R := by
    refine Matrix.ext fun r s ↦ ?_
    simp [Matrix.submatrix_apply, Matrix.symplecticBlockDiag_apply, he_symm]
  rw [mem_stdSymplecticSubgroup_iff] at hg ⊢
  rw [Equiv.coe_reindexGL, ← hJ, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, hg]

private theorem blockTwoExtGL_symplecticElemUnit {k : ℕ} {R : Type*} [CommRing R]
    {i j : Fin (2 * 1)} (hij : i ≠ j) (a : R) :
    blockTwoExtGL k (symplecticElemUnit hij a) =
      symplecticElemUnit
        (show (⟨(i : ℕ), by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨(j : ℕ), by omega⟩ by
          intro h; exact hij (Fin.ext (congrArg (Fin.val : Fin (2 * (k + 1)) → ℕ) h)))
        a := by
  have hflip2 : i = Matrix.symplecticPairFlip j := by
    induction i using fin_two_cases <;> induction j using fin_two_cases
    · exact (hij rfl).elim
    · simp [Matrix.symplecticPairFlip_def]
    · simp [Matrix.symplecticPairFlip_def]
    · exact (hij rfl).elim
  have hflipk : (⟨(i : ℕ), by omega⟩ : Fin (2 * (k + 1))) =
      Matrix.symplecticPairFlip ⟨(j : ℕ), by omega⟩ := by
    apply Fin.ext
    have hval := congrArg Fin.val hflip2
    simp only [Matrix.symplecticPairFlip_def] at hval ⊢
    exact hval
  apply Units.ext
  refine Matrix.ext fun r s ↦ ?_
  simp only [coe_blockTwoExtGL, blockTwoExt_apply, coe_symplecticElemUnit,
    Matrix.symplecticElemMatrix_apply]
  simp only [← hflip2, ← hflipk, ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
  by_cases hr : (r : ℕ) < 2 <;> by_cases hs : (s : ℕ) < 2
  · simp only [hr, hs, ↓reduceDIte, Fin.ext_iff]
  · simp only [hr, hs, ↓reduceDIte]
    have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
    have hsj : s ≠ ⟨(j : ℕ), by omega⟩ := fun h ↦ hs (by rw [h]; exact j.isLt)
    simp [hrs, hsj]
  · simp only [hr, hs, ↓reduceDIte]
    have hrs : r ≠ s := fun h ↦ hr (h.symm ▸ hs)
    have hri : r ≠ ⟨(i : ℕ), by omega⟩ := fun h ↦ hr (by rw [h]; exact i.isLt)
    simp [hrs, hri]
  · simp only [hr, hs, ↓reduceDIte]
    have hri : r ≠ ⟨(i : ℕ), by omega⟩ := fun h ↦ hr (by rw [h]; exact i.isLt)
    simp [hri]

private theorem blockTwoExtGL_mem_symplecticElemSubgroup {k : ℕ} {R : Type*} [CommRing R]
    {g : GL (Fin (2 * 1)) R} (hg : g ∈ symplecticElemSubgroup 1 R) :
    blockTwoExtGL k g ∈ symplecticElemSubgroup (k + 1) R := by
  have hle : (symplecticElemSubgroup 1 R).map (blockTwoExtGL k) ≤
      symplecticElemSubgroup (k + 1) R := by
    rw [Subgroup.map_le_iff_le_comap, symplecticElemSubgroup_le_iff]
    intro i j hij a
    rw [Subgroup.mem_comap, blockTwoExtGL_symplecticElemUnit]
    exact symplecticElemUnit_mem_symplecticElemSubgroup _ a
  exact hle (Subgroup.mem_map_of_mem _ hg)

private theorem map_blockTwoExtGL {k : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : GL (Fin (2 * 1)) R) :
    GeneralLinearGroup.map f (blockTwoExtGL k A) =
      blockTwoExtGL k (GeneralLinearGroup.map f A) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  simp only [GeneralLinearGroup.val_map_apply, Matrix.map_apply, coe_blockTwoExtGL,
    blockTwoExt_apply]
  split_ifs <;> simp

private theorem map_reindexGL {m₁ m₂ : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (e : Fin m₁ ≃ Fin m₂) (f : R →+* S) (A : GL (Fin m₁) R) :
    GeneralLinearGroup.map f (Equiv.reindexGL e R A) =
      Equiv.reindexGL e S (GeneralLinearGroup.map f A) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  simp [Equiv.coe_reindexGL]

/-- Stabilization of `counterexampleBlock` to `GL (Fin (2 * n)) (Polynomial ℚ)` for `n ≥ 1`,
embedding into the top-left `2 × 2` block and extending by `1` on the remaining diagonal. -/
noncomputable def counterexampleLift {n : ℕ} (hn : 1 ≤ n) : GL (Fin (2 * n)) (Polynomial ℚ) :=
  Equiv.reindexGL (finCongr (by omega)) (Polynomial ℚ) (blockTwoExtGL (n - 1) counterexampleBlock)

/-- Definitional unfolding of `counterexampleLift`. -/
theorem counterexampleLift_def {n : ℕ} (hn : 1 ≤ n) :
    counterexampleLift hn =
      Equiv.reindexGL (finCongr (by omega)) (Polynomial ℚ)
        (blockTwoExtGL (n - 1) counterexampleBlock) := by
  rfl

/-- Underlying matrix of `counterexampleLift hn`. -/
@[simp]
theorem coe_counterexampleLift {n : ℕ} (hn : 1 ≤ n) :
    (counterexampleLift hn : Matrix (Fin (2 * n)) (Fin (2 * n)) (Polynomial ℚ)) =
      (blockTwoExt (n - 1) counterexampleBlockMatrix).submatrix
        (finCongr (by omega)).symm (finCongr (by omega)).symm := by
  rw [counterexampleLift_def, Equiv.coe_reindexGL, coe_blockTwoExtGL, coe_counterexampleBlock]

/-- For every `n ≥ 1`, `counterexampleLift hn` lies in `ESp_{2n}(ℚ[X])`. -/
theorem counterexampleLift_mem_ESpStd {n : ℕ} (hn : 1 ≤ n) :
    counterexampleLift hn ∈ ESpStd n (Polynomial ℚ) := by
  rw [counterexampleLift_def, ESpStd_def]
  exact reindexGL_mem_symplecticElemSubgroup_of_val_eq (m₁ := n - 1 + 1) (m₂ := n)
    (finCongr (by omega)) (fun _ ↦ rfl)
    (blockTwoExtGL_mem_symplecticElemSubgroup (mem_ESpStd_iff.mp counterexampleBlock_mem_ESpStd))

/-- For every `n ≥ 1`, `counterexampleLift hn` lies in `Sp_{2n}(ℚ[X], (X^2 - 1))`. -/
theorem counterexampleLift_mem_SpStdRel {n : ℕ} (hn : 1 ≤ n) :
    counterexampleLift hn ∈
      SpStdRel n (Polynomial ℚ) (Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}) := by
  rw [mem_SpStdRel_iff]
  refine ⟨?_, ?_⟩
  · rw [SpStd_def]
    exact symplecticElemSubgroup_le_stdSymplecticSubgroup n (Polynomial ℚ)
      (mem_ESpStd_iff.mp (counterexampleLift_mem_ESpStd hn))
  · rw [counterexampleLift_def, map_reindexGL, map_blockTwoExtGL,
      map_quot_counterexampleBlock_eq_one, map_one, map_one]

end StabilizedCounterexample

/-! ## 3. Homotopy-integral obstruction (`counterexampleLift hn ∉ ESp_{2n}(ℚ[X], (X^2 - 1))`) -/

section Obstruction

private theorem contDiff_polynomial_eval_snd {m : WithTop ℕ∞} (p : Polynomial ℝ) :
    ContDiff ℝ m (fun x : ℝ × ℝ ↦ p.eval x.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
    simpa only [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_snd.pow k)

private theorem contDiff_matrix_mul {ι : Type*} [Fintype ι] {m : WithTop ℕ∞}
    {A B : ℝ × ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ m (fun p ↦ A p i j))
    (hB : ∀ i j, ContDiff ℝ m (fun p ↦ B p i j)) :
    ∀ i j, ContDiff ℝ m (fun p ↦ (A p * B p) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦ (hA i k).mul (hB k j)

private theorem exists_homotopy_of_list_mem {n : ℕ}
    (L : List (GL (Fin (2 * n)) (Polynomial ℝ)))
    (hL : ∀ u ∈ L, ∃ g ∈ symplecticElemSubgroup n (Polynomial ℝ),
      ∃ (i j : Fin (2 * n)) (hij : i ≠ j) (x : Polynomial ℝ),
        x ∈ Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℝ)} ∧
        g * symplecticElemUnit hij x * g⁻¹ = u) :
    ∃ Hgl : ℝ → ℝ → GL (Fin (2 * n)) ℝ,
      (∀ s t, Hgl s t ∈ stdSymplecticSubgroup n ℝ) ∧
      (∀ i j, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
        (Hgl p.1 p.2 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) i j)) ∧
      (∀ t, Hgl 0 t = 1) ∧
      (∀ s, Hgl s (-1) = 1 ∧ Hgl s 1 = 1) ∧
      (∀ t, Hgl 1 t = GeneralLinearGroup.map (Polynomial.evalRingHom t) L.prod) := by
  induction L with
  | nil =>
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ one_mem _, fun i j ↦ contDiff_const, fun _ ↦ rfl,
      fun _ ↦ ⟨rfl, rfl⟩, fun t ↦ ?_⟩
    simp
  | cons u L ih =>
    obtain ⟨g, hg, i, j, hij, x, hx, rfl⟩ := hL u (List.mem_cons_self)
    obtain ⟨HglL, hmemL, hdiffL, hzeroL, hbdryL, honeL⟩ :=
      ih fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)
    let gt (t : ℝ) : GL (Fin (2 * n)) ℝ := GeneralLinearGroup.map (Polynomial.evalRingHom t) g
    let Hu (s t : ℝ) : GL (Fin (2 * n)) ℝ :=
      gt t * symplecticElemUnit hij (s * x.eval t) * (gt t)⁻¹
    refine ⟨fun s t ↦ Hu s t * HglL s t, ?_, ?_, ?_, ?_, ?_⟩
    · intro s t
      have hgt : gt t ∈ symplecticElemSubgroup n ℝ :=
        map_symplecticElemSubgroup_le (Polynomial.evalRingHom t) (Subgroup.mem_map_of_mem _ hg)
      have hHu : Hu s t ∈ stdSymplecticSubgroup n ℝ :=
        symplecticElemSubgroup_le_stdSymplecticSubgroup n ℝ
          (mul_mem (mul_mem hgt (symplecticElemUnit_mem_symplecticElemSubgroup hij _))
            (inv_mem hgt))
      exact mul_mem hHu (hmemL s t)
    · have hgt_diff : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
          (gt p.2 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) a b) := by
        intro a b
        simpa [gt, GeneralLinearGroup.map_apply] using
          contDiff_polynomial_eval_snd ((g : Matrix (Fin (2 * n)) (Fin (2 * n)) (Polynomial ℝ)) a b)
      have hgtinv_diff : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
          (((gt p.2)⁻¹ : GL (Fin (2 * n)) ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) a b) := by
        intro a b
        have heq : ∀ p : ℝ × ℝ,
            (((gt p.2)⁻¹ : GL (Fin (2 * n)) ℝ) :
              Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) a b =
            Polynomial.eval p.2
              (((g⁻¹ : GL (Fin (2 * n)) (Polynomial ℝ)) :
                Matrix (Fin (2 * n)) (Fin (2 * n)) (Polynomial ℝ)) a b) := by
          intro p
          have hinv : (gt p.2)⁻¹ = GeneralLinearGroup.map (Polynomial.evalRingHom p.2) g⁻¹ :=
            (map_inv (GeneralLinearGroup.map (Polynomial.evalRingHom p.2)) g).symm
          rw [hinv, GeneralLinearGroup.val_map_apply, Matrix.map_apply]
          rfl
        simp_rw [heq]
        exact contDiff_polynomial_eval_snd _
      have hparam : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 * x.eval p.2) :=
        contDiff_fst.mul (contDiff_polynomial_eval_snd x)
      have helem_diff : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
          (symplecticElemUnit hij (p.1 * x.eval p.2) :
            Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) a b) := by
        intro a b
        simp only [coe_symplecticElemUnit, Matrix.symplecticElemMatrix_apply]
        refine (ContDiff.add contDiff_const ?_).sub ?_
        · split_ifs
          · exact hparam
          · exact contDiff_const
        · split_ifs
          · exact contDiff_const.mul hparam
          · exact contDiff_const
      have hHu_diff : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
          (Hu p.1 p.2 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) a b) := by
        have h1 := contDiff_matrix_mul hgt_diff helem_diff
        have h2 := contDiff_matrix_mul h1 hgtinv_diff
        simpa [Hu, Units.val_mul] using h2
      simpa [Units.val_mul] using contDiff_matrix_mul hHu_diff hdiffL
    · intro t
      simp [Hu, hzeroL t]
    · intro s
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, hq⟩
      have hxneg : x.eval (-1) = 0 := by
        rw [hq]
        simp [Polynomial.eval_sub, Polynomial.eval_pow]
      have hxpos : x.eval 1 = 0 := by
        rw [hq]
        simp [Polynomial.eval_sub, Polynomial.eval_pow]
      refine ⟨?_, ?_⟩
      · simp [Hu, hxneg, (hbdryL s).1]
      · simp [Hu, hxpos, (hbdryL s).2]
    · intro t
      rw [List.prod_cons, map_mul, ← honeL t]
      simp only [Hu, gt, one_mul, map_mul, map_inv, map_symplecticElemUnit]
      rfl

/-- For every `n ≥ 1`, `counterexampleLift hn` does not lie in `ESp_{2n}(ℚ[X], (X^2 - 1))`. -/
theorem counterexampleLift_not_mem_ESpStdRel {n : ℕ} (hn : 1 ≤ n) :
    counterexampleLift hn ∉
      ESpStdRel n (Polynomial ℚ) (Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}) := by
  intro hmem
  rw [ESpStdRel_def] at hmem
  let ι : Polynomial ℚ →+* Polynomial ℝ := Polynomial.mapRingHom (Rat.castHom ℝ)
  let Iℝ : Ideal (Polynomial ℝ) := Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℝ)}
  have hmap_ideal :
      (Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}).map ι = Iℝ := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [ι, Iℝ]
  have hγ_mem : GeneralLinearGroup.map ι (counterexampleLift hn) ∈
      relSymplecticElemSubgroup n (Polynomial ℝ) Iℝ := by
    rw [← hmap_ideal]
    exact map_relSymplecticElemSubgroup_le ι _ (Subgroup.mem_map_of_mem _ hmem)
  obtain ⟨L, hL, hL_prod⟩ := exists_list_prod_conj_eq_of_mem_relSymplecticElemSubgroup hγ_mem
  obtain ⟨Hgl, hmem_sp, hdiff, hzero, hbdry, hone⟩ := exists_homotopy_of_list_mem L hL
  let k : ℕ := n - 1
  have hkn : n = k + 1 := by omega
  let e : Fin (2 * n) ≃ Fin (2 * (k + 1)) := finCongr (by omega)
  let H : ℝ → ℝ → ℂ := fun s t ↦ (symplecticComplexMatrix (Equiv.reindexGL e ℝ (Hgl s t))).det
  have hH_diff : ContDiff ℝ 2 (Function.uncurry H) := by
    have hfun : Function.uncurry H = fun p : ℝ × ℝ ↦
        (symplecticComplexMatrixOfMatrix
          ((Equiv.reindexGL e ℝ (Hgl p.1 p.2) : GL (Fin (2 * (k + 1))) ℝ) :
            Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ)).det := by
      funext p
      dsimp only [Function.uncurry, H]
      rw [symplecticComplexMatrix_def]
    rw [hfun]
    refine contDiff_det_symplecticComplexMatrixOfMatrix fun i j ↦ ?_
    simpa [Equiv.coe_reindexGL, Matrix.submatrix_apply] using hdiff (e.symm i) (e.symm j)
  have hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1, H s t ≠ 0 := by
    intro s _ t _
    exact det_symplecticComplexMatrix_ne_zero
      (reindexGL_mem_stdSymplecticSubgroup_of_val_eq e (fun _ ↦ rfl) (hmem_sp s t))
  have hH_bdry : ∃ c : ℂ, c ≠ 0 ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, H 0 t = c) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H s (-1) = c ∧ H s 1 = c) := by
    refine ⟨(2 : ℂ) ^ (k + 1), pow_ne_zero (k + 1) (by norm_num), fun t _ ↦ ?_,
      fun s _ ↦ ⟨?_, ?_⟩⟩
    · simp [H, hzero t]
    · simp [H, (hbdry s).1]
    · simp [H, (hbdry s).2]
  have hint_zero : ∫ t in (-1 : ℝ)..1, deriv (H 1) t / H 1 t = 0 :=
    intervalIntegral_deriv_div_eq_zero_of_homotopy hH_diff hH_ne hH_bdry
  have hH_one : ∀ t : ℝ, H 1 t = (2 : ℂ) ^ k * counterexampleDetCurve t := by
    intro t
    let f : Polynomial ℚ →+* ℝ := (Polynomial.evalRingHom t).comp ι
    let At : GL (Fin (2 * 1)) ℝ := GeneralLinearGroup.map f counterexampleBlock
    have hreindex : Equiv.reindexGL e ℝ (Hgl 1 t) = blockTwoExtGL k At := by
      rw [hone t, hL_prod, counterexampleLift_def]
      change Equiv.reindexGL e ℝ
          (GeneralLinearGroup.map (Polynomial.evalRingHom t)
            (GeneralLinearGroup.map ι
              (Equiv.reindexGL (finCongr _) (Polynomial ℚ)
                (blockTwoExtGL k counterexampleBlock)))) =
        blockTwoExtGL k At
      rw [map_reindexGL, map_reindexGL, ← GeneralLinearGroup.map_comp_apply]
      have hcomp : ((finCongr (by omega) : Fin (2 * (k + 1)) ≃ Fin (2 * n)).trans e) =
          Equiv.refl (Fin (2 * (k + 1))) := by
        ext x; rfl
      have htrans := MulEquiv.congr_fun
        (Equiv.reindexGL_trans_reindexGL (R := ℝ)
          (e := (finCongr (by omega) : Fin (2 * (k + 1)) ≃ Fin (2 * n))) (e' := e))
        (GeneralLinearGroup.map f (blockTwoExtGL k counterexampleBlock))
      change (e.reindexGL ℝ)
          ((finCongr (by omega)).reindexGL ℝ
            (GeneralLinearGroup.map f (blockTwoExtGL k counterexampleBlock))) = _
      rw [← MulEquiv.trans_apply, htrans, hcomp, Equiv.reindexGL_refl, MulEquiv.refl_apply,
        map_blockTwoExtGL]
    have hfX : f Polynomial.X = t := by
      simp [f, ι, Polynomial.evalRingHom]
    have h00 : At 0 0 = 2 * t ^ 2 - 1 := by
      simp only [At, GeneralLinearGroup.map_apply, coe_counterexampleBlock,
        counterexampleBlockMatrix_apply, Matrix.cons_val_zero, Fin.isValue]
      simp [map_sub, map_mul, map_ofNat, map_pow, map_one, hfX]
    have h01 : At 0 1 = 8 * t * (t ^ 2 - 1) := by
      simp only [At, GeneralLinearGroup.map_apply, coe_counterexampleBlock,
        counterexampleBlockMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      simp [map_sub, map_mul, map_ofNat, map_pow, map_one, hfX]
    have h10 : At 1 0 = t * (1 - t ^ 2) := by
      simp only [At, GeneralLinearGroup.map_apply, coe_counterexampleBlock,
        counterexampleBlockMatrix_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
      simp [map_sub, map_mul, map_pow, map_one, hfX]
    have h11 : At 1 1 = -4 * t ^ 4 + 6 * t ^ 2 - 1 := by
      simp only [At, GeneralLinearGroup.map_apply, coe_counterexampleBlock,
        counterexampleBlockMatrix_apply, Matrix.cons_val_one, Fin.isValue]
      simp [map_sub, map_add, map_neg, map_mul, map_ofNat, map_pow, map_one, hfX]
    dsimp only [H]
    rw [hreindex, det_symplecticComplexMatrix_blockOne, h00, h01, h10, h11,
      counterexampleDetCurve_apply]
    congr 1
    push_cast
    ring
  have hfun : H 1 = fun t ↦ (2 : ℂ) ^ k * counterexampleDetCurve t := funext hH_one
  rw [hfun] at hint_zero
  exact integral_deriv_div_two_pow_mul_counterexampleDetCurve_ne_zero k hint_zero

end Obstruction

/-! ## 4. Case 2 disproofs of Corollary 3.6 and Theorem 4.5, and non-vacuity -/

section Disproofs

/-- **Corollary 3.6 counterexample:** for every `n ≥ 1`, over the principal
ideal domain `R = ℚ[X]` and principal ideal `I = (X^2 - 1)`,
`ESp_{2n}(R, I) ≠ ESp_{2n}(R) ∩ Sp_{2n}(R, I)`. -/
theorem cor_ESp_cap_Sp_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let R := Polynomial ℚ
    let I := Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}
    (∃ a : R, I = Ideal.span {a}) ∧ ESpStdRel n R I ≠ ESpStd n R ⊓ SpStdRel n R I := by
  refine ⟨⟨Polynomial.X ^ 2 - 1, rfl⟩, fun heq ↦ ?_⟩
  have hmem : counterexampleLift hn ∈
      ESpStd n (Polynomial ℚ) ⊓
        SpStdRel n (Polynomial ℚ) (Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}) :=
    ⟨counterexampleLift_mem_ESpStd hn, counterexampleLift_mem_SpStdRel hn⟩
  rw [← heq] at hmem
  exact counterexampleLift_not_mem_ESpStdRel hn hmem

/-- **Disproof of Corollary 3.6 (`\label{ESp cap Sp}`, `main.tex:351–361`):** it is false that
`ESp_{2n}(R, (a)) = ESp_{2n}(R) ∩ Sp_{2n}(R, (a))` holds for every commutative ring `R`, rank `n`,
and principal generator `a : R`. -/
theorem cor_ESp_cap_Sp_false :
    ¬ ∀ (R : Type) [CommRing R] (n : ℕ) (a : R),
      ESpStdRel n R (Ideal.span {a}) = ESpStd n R ⊓ SpStdRel n R (Ideal.span {a}) := by
  intro h
  have h1 := h (Polynomial ℚ) 1 (Polynomial.X ^ 2 - 1)
  exact (cor_ESp_cap_Sp_counterexample le_rfl).2 h1

/-- Multiplication by `2` is surjective on `ℚ[X]`. -/
theorem twoMulSurjective_rat_poly : TwoMulSurjective (Polynomial ℚ) := by
  rw [twoMulSurjective_iff_isUnit]
  refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C (1 / 2 : ℚ), ?_⟩
  rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
  norm_num

/-- **Stronger disproof of Corollary 3.6:** `ESp_{2n}(R, (a)) = ESp_{2n}(R) ∩ Sp_{2n}(R, (a))`
fails even when `R` is a Euclidean domain with `R = 2R` and `n ≥ 2`. -/
theorem cor_ESp_cap_Sp_euclidean_two_mul_false :
    ¬ ∀ (R : Type) [EuclideanDomain R], TwoMulSurjective R →
      ∀ (n : ℕ), 2 ≤ n → ∀ (a : R),
        ESpStdRel n R (Ideal.span {a}) = ESpStd n R ⊓ SpStdRel n R (Ideal.span {a}) := by
  intro h
  have heq := h (Polynomial ℚ) twoMulSurjective_rat_poly 2 le_rfl (Polynomial.X ^ 2 - 1)
  exact (cor_ESp_cap_Sp_counterexample (by omega : 1 ≤ 2)).2 heq

/-- **Theorem 4.5 counterexample:** for every `n ≥ 2`, over the Euclidean
domain `R = ℚ[X]` (satisfying `R = 2R`), the standard form `φ = ψ_n` has `φᵀ = -φ`, Pfaffian `1`,
and `Sp_φ(R, (X^2 - 1)) ≠ ESp_φ(R, (X^2 - 1))`. -/
theorem thm_rel_equality_counterexample {n : ℕ} (hn : 2 ≤ n) :
    let R := Polynomial ℚ
    let φ := psiMatrix n R
    let hφ := isAlternating_psiMatrix n R
    let hdet := isUnit_det_psiMatrix n R
    let I := Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}
    TwoMulSurjective R ∧ φᵀ = -φ ∧ hφ.pfaffian = 1 ∧
      SpPhiRel n R φ I ≠ ESpPhiRel (by omega : 1 ≤ n) hφ hdet I := by
  dsimp only
  let R := Polynomial ℚ
  let φ := psiMatrix n R
  let hφ := isAlternating_psiMatrix n R
  let hdet := isUnit_det_psiMatrix n R
  let I := Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}
  refine ⟨twoMulSurjective_rat_poly, hφ.transpose_eq_neg, ?_, ?_⟩
  · exact (hφ.pfaffian_eq_of_eq (isAlternating_symplecticBlockDiag n R) rfl
      (fun i j ↦ psiMatrix_apply i j)).trans (pfaffian_symplecticBlockDiag n R)
  · rw [lemma_rel_psi_2n hn twoMulSurjective_rat_poly hdet I, ← SpStdRel_def]
    intro heq
    have hmem : counterexampleLift (by omega : 1 ≤ n) ∈ SpStdRel n R I :=
      counterexampleLift_mem_SpStdRel (by omega : 1 ≤ n)
    rw [heq] at hmem
    exact counterexampleLift_not_mem_ESpStdRel (by omega : 1 ≤ n) hmem

/-- **Disproof of Theorem 4.5 (`\label{rel equality}`, `main.tex:426–444`):** it is false that
`Sp_φ(R, I) = ESp_φ(R, I)` holds for every Euclidean domain `R` with `R = 2R`, every `n ≥ 2`,
every alternating matrix `φ` of size `2n` and Pfaffian `1`, and every ideal `I` of `R`. -/
theorem thm_rel_equality_false :
    ¬ ∀ (R : Type) [EuclideanDomain R], TwoMulSurjective R →
      ∀ (n : ℕ) (hn : 2 ≤ n) (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
        (hφ : φ.IsAlternating), hφ.pfaffian = 1 → ∀ (hdet : IsUnit φ.det)
        (I : Ideal R), SpPhiRel n R φ I = ESpPhiRel (by omega : 1 ≤ n) hφ hdet I := by
  intro h
  have hcx := thm_rel_equality_counterexample le_rfl
  obtain ⟨h2, _, hpf, hne⟩ := hcx
  exact hne (h (Polynomial ℚ) h2 2 le_rfl (psiMatrix 2 (Polynomial ℚ))
    (isAlternating_psiMatrix 2 (Polynomial ℚ)) hpf
    (isUnit_det_psiMatrix 2 (Polynomial ℚ))
    (Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℚ)}))

/-- Non-vacuity witness for all standing hypotheses of Theorem 4.5: `R = ℚ[X]` is a Euclidean
domain with `R = 2R`, `n = 2`, there exists a non-standard alternating matrix `φ ≠ ψ_2` with
`φᵀ = -φ`, Pfaffian `1`, and unit determinant, and `I = (X^2 - 1)` is a nontrivial proper ideal. -/
theorem rel_equality_standing_hypotheses_nonvacuous :
    ∃ (R : Type) (_ : EuclideanDomain R) (n : ℕ) (_ : 2 ≤ n)
      (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hφ : φ.IsAlternating) (I : Ideal R),
      TwoMulSurjective R ∧ φᵀ = -φ ∧ hφ.pfaffian = 1 ∧ IsUnit φ.det ∧
        φ ≠ psiMatrix n R ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  let R := Polynomial ℚ
  let φ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R :=
    !![0, 1, Polynomial.X, 0;
       -1, 0, 0, 0;
       -Polynomial.X, 0, 0, 1;
       0, 0, -1, 0]
  have hφ : φ.IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [φ]
    · fin_cases i <;> simp [φ]
  have hpf : hφ.pfaffian = 1 := by
    rw [Matrix.IsAlternating.pfaffian_two]
    simp [φ]
  have hdet : IsUnit φ.det := by
    rw [← hφ.pfaffian_sq_eq_det, hpf, one_pow]
    exact isUnit_one
  have hne_psi : φ ≠ psiMatrix 2 R := by
    intro h
    have h02 := congrArg (· 0 2) h
    have hev : (Polynomial.X : R).eval 1 = (0 : ℚ) := by
      simpa [φ, psiMatrix_apply, Matrix.symplecticBlockDiag_apply] using
        congrArg (Polynomial.eval (1 : ℚ)) h02
    simp at hev
  let I : Ideal R := Ideal.span {(Polynomial.X ^ 2 - 1 : R)}
  have hI_ne_bot : I ≠ ⊥ := by
    intro h
    have hmem : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ∈ (⊥ : Ideal (Polynomial ℚ)) :=
      h ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hmem
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hmem
    simp [Polynomial.eval_sub, Polynomial.eval_pow] at hev
  have hI_ne_top : I ≠ ⊤ := by
    intro h
    have h1 : (1 : Polynomial ℚ) ∈ I := h ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨q, hq⟩
    change (1 : Polynomial ℚ) = (Polynomial.X ^ 2 - 1) * q at hq
    have hev := congrArg (Polynomial.eval (1 : ℚ)) hq
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow] at hev
  exact ⟨R, inferInstance, 2, le_rfl, φ, hφ, I, twoMulSurjective_rat_poly, hφ.transpose_eq_neg,
    hpf, hdet, hne_psi, hI_ne_bot, hI_ne_top⟩

end Disproofs

end Papers.arxiv_2412_10696
