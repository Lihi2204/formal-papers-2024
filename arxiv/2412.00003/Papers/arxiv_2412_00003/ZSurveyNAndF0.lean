module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samapti Pratihar, K. C. Sivakumar, "Inverse
   $Z$-matrices with the bi-diagonal south-west structure", arXiv:2412.00003,
   https://arxiv.org/abs/2412.00003. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_00003/README.md.
-/

public import Papers.arxiv_2412_00003.ZSurvey

import PaperLib.LinearAlgebra.Matrix.MMatrix
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Inverse $Z$-Matrices: Fan, Johnson, and Chen Characterizations of $N$-, $N_0$-, and $F_0$-Matrices

This module formalizes the characterizations of $N$-, $N_0$-, and $F_0$-matrices from
Section 1.1 of Samapti Pratihar and K. C. Sivakumar, *Inverse $Z$-matrices with the bi-diagonal
south-west structure* (`arXiv:2412.00003`), together with the explicit singular $F_0$-matrix
counterexample to the omitted nonsingularity hypothesis in Chen's theorem:

1. **Fan and Johnson characterizations of $N$- and $N_0$-matrices**:
   - Every proper nonempty principal submatrix of an $N$-matrix (resp. $N_0$-matrix) is a
     nonsingular $M$-matrix (resp. $M$-matrix).
   - Every $N_0$-matrix has strictly negative determinant, is invertible, and has a strongly
     connected nonzero digraph.
   - **Fan's theorem** (`isNMatrix_iff_isZMatrix_neg_det_and_proper_isNonsingularMMatrix`) and
     the $N_0$-matrix characterization (`isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix`).
   - **Johnson's theorems** (`isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg` and
     `isN0Matrix_iff_isUnit_and_inv_nonpos_and_isStronglyConnected`), plus the concrete $2 \times 2$
     witness `exampleNMatrixFin2`.
2. **Chen's characterization of $F_0$-matrices and counterexample**:
   - `isF0Matrix_iff_proper_mmatrix_and_sub_n0`, `IsF0Matrix.det_nonpos`, and the repaired
     equivalences `isF0Matrix_and_isUnit_iff` and `isF0Matrix_and_isUnit_iff_inv_minors`
     (via Jacobi's complementary minor formula `inv_principalMinor_compl_eq`) with explicit
     `IsUnit A`.
   - `singularF0Counterexample` in `Matrix (Fin 3) (Fin 3) ℝ`, proving that it satisfies
     `IsF0Matrix` while `det = 0`.

## Main declarations

- `IsNMatrix.proper_isNonsingularMMatrix`, `IsN0Matrix.proper_isMMatrix`, `IsN0Matrix.det_neg`,
  `IsN0Matrix.isStronglyConnectedMatrix`
- `isNMatrix_iff_isZMatrix_neg_det_and_proper_isNonsingularMMatrix`,
  `isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix`
- `isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg`,
  `isN0Matrix_iff_isUnit_and_inv_nonpos_and_isStronglyConnected`, `exampleNMatrixFin2`
- `isF0Matrix_iff_proper_mmatrix_and_sub_n0`, `isF0Matrix_and_isUnit_iff`,
  `inv_principalMinor_compl_eq`, `isF0Matrix_and_isUnit_iff_inv_minors`, `IsF0Matrix.det_nonpos`
- `singularF0Counterexample`, `singularF0Counterexample_det_eq_zero`,
  `singularF0Counterexample_isF0Matrix`

## Source correspondence

- `main.tex` (Section 1.1, lines 135–155):
  - Lines 135–142: `isNMatrix_iff_isZMatrix_neg_det_and_proper_isNonsingularMMatrix`,
    `isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg`,
    `isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix`,
    `isN0Matrix_iff_isUnit_and_inv_nonpos_and_isStronglyConnected`.
  - Lines 143–154: `isF0Matrix_iff_proper_mmatrix_and_sub_n0`, `isF0Matrix_and_isUnit_iff`,
    `isF0Matrix_and_isUnit_iff_inv_minors`, `singularF0Counterexample`.

## Formalization Notes

- `main.tex`, lines 148–153 (citing Chen 1990, Theorem 2.4): the compiled statement omits the
  standing nonsingularity assumption (`IsUnit A`) on `A`. Under the definition at lines 143–145,
  singular $F_0$-matrices exist (`singularF0Counterexample` in `Matrix (Fin 3) (Fin 3) ℝ`), for
  which `det A = 0` contradicts conclusion `(1) det A < 0`. Adding `IsUnit A` yields the exact
  equivalence `isF0Matrix_and_isUnit_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

open Matrix Filter
open scoped Topology

private lemma exists_finset_card_eq {ι : Type*} [Fintype ι] {r : ℕ} (hr : r ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = r := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using hr)
  exact ⟨s, hs⟩

/-! ### 1. Fan and Johnson Characterizations of $N$- and $N_0$-Matrices -/

section FanAndJohnson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every proper nonempty principal submatrix of an $N$-matrix is a nonsingular $M$-matrix. -/
theorem IsNMatrix.proper_isNonsingularMMatrix {A : Matrix ι ι ℝ} (hA : IsNMatrix A)
    {s : Finset ι} (hs_ne : s.Nonempty) (hs_univ : s ≠ Finset.univ) :
    (Matrix.submatrixClass A (s : Set ι)).IsNonsingularMMatrix := by
  rcases hA with ⟨hn, t, B, hB, hlt, _, rfl⟩
  have hs_lt : s.card < Fintype.card ι :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_univ)
  have hs_le : s.card ≤ Fintype.card ι - 1 := by omega
  have hs_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
  obtain ⟨u, hsu, hu_card⟩ := Finset.exists_superset_card_eq hs_le (by omega)
  have hrho_u : perronRoot (Matrix.submatrixClass B (u : Set ι)) < t := by
    rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (by omega) (by omega),
      EReal.coe_lt_coe_iff] at hlt
    exact (le_ciSup (Set.Finite.bddAbove (Set.finite_range _))
      (⟨u, hu_card⟩ : {s : Finset ι // s.card = Fintype.card ι - 1})).trans_lt hlt
  have hrho_s : perronRoot (Matrix.submatrixClass B (s : Set ι)) < t :=
    (perronRoot_submatrixClass_mono hB hsu).trans_lt hrho_u
  have ht_pos : 0 < t := lt_of_le_of_lt (perronRoot_nonneg _) hrho_s
  have hsub : Matrix.submatrixClass (t • (1 : Matrix ι ι ℝ) - B) (s : Set ι) =
      t • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) - Matrix.submatrixClass B (s : Set ι) := by
    ext r c; by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
  rw [hsub]
  exact ⟨t, Matrix.submatrixClass B (s : Set ι), ht_pos.le,
    fun r c ↦ hB.apply r.1 c.1, hrho_s, rfl⟩

/-- Every proper nonempty principal submatrix of an $N_0$-matrix is an $M$-matrix. -/
theorem IsN0Matrix.proper_isMMatrix {A : Matrix ι ι ℝ} (hA : IsN0Matrix A)
    {s : Finset ι} (_hs_ne : s.Nonempty) (hs_univ : s ≠ Finset.univ) :
    (Matrix.submatrixClass A (s : Set ι)).IsMMatrix := by
  rcases hA with ⟨hn, t, B, hB, hle, _, rfl⟩
  have hs_lt : s.card < Fintype.card ι :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_univ)
  have hs_le : s.card ≤ Fintype.card ι - 1 := by omega
  obtain ⟨u, hsu, hu_card⟩ := Finset.exists_superset_card_eq hs_le (by omega)
  have hrho_u : perronRoot (Matrix.submatrixClass B (u : Set ι)) ≤ t :=
    perronRoot_submatrixClass_le_of_coe_ge (by omega) (by omega) hle hu_card
  have hrho_s : perronRoot (Matrix.submatrixClass B (s : Set ι)) ≤ t :=
    (perronRoot_submatrixClass_mono hB hsu).trans hrho_u
  have ht_nonneg : 0 ≤ t := (perronRoot_nonneg _).trans hrho_s
  have hsub : Matrix.submatrixClass (t • (1 : Matrix ι ι ℝ) - B) (s : Set ι) =
      t • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) - Matrix.submatrixClass B (s : Set ι) := by
    ext r c; by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
  rw [hsub]
  exact ⟨t, Matrix.submatrixClass B (s : Set ι), ht_nonneg,
    fun r c ↦ hB.apply r.1 c.1, hrho_s, rfl⟩

/-- Every $N_0$-matrix has strictly negative determinant (and hence is invertible). -/
theorem IsN0Matrix.det_neg {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) : A.det < 0 := by
  rcases hA with ⟨hn, t, B, hB, hle, hlt_per, rfl⟩
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let M : Matrix ι ι ℝ := t • (1 : Matrix ι ι ℝ) - B
  let hN0 : IsN0Matrix M := ⟨hn, t, B, hB, hle, hlt_per, rfl⟩
  have hZ : M.IsZMatrix := hN0.isZMatrix
  by_contra hge
  push Not at hge
  have hM_mm : M.IsMMatrix := by
    rw [isMMatrix_iff_forall_principalMinor_nonneg]
    refine ⟨hZ, fun s ↦ ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · by_cases hs_univ : s = Finset.univ
      · subst hs_univ; simpa using hge
      · have hMs := hN0.proper_isMMatrix hs_ne hs_univ
        have hdet_s : 0 ≤ (Matrix.submatrixClass M (s : Set ι)).det := hMs.det_nonneg
        rwa [Matrix.principalMinor_def]
  have hInL : InLClass (Fintype.card ι) M := (inLClass_card_iff_isMMatrix M).mpr hM_mm
  have hbounds := hInL.perronRoot_bounds_of_eq le_rfl hB rfl
  rw [maxPrincipalPerronRoot_card, EReal.coe_le_coe_iff] at hbounds
  rw [EReal.coe_lt_coe_iff] at hlt_per
  linarith

/-- Every $N_0$-matrix is invertible (`IsUnit A`). -/
theorem IsN0Matrix.isUnit {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr hA.det_neg.ne.isUnit

/-- Every $N$-matrix has strictly negative determinant and is invertible. -/
theorem IsNMatrix.det_neg {A : Matrix ι ι ℝ} (hA : IsNMatrix A) : A.det < 0 :=
  hA.isN0Matrix.det_neg

/-- Every $N$-matrix is invertible (`IsUnit A`). -/
theorem IsNMatrix.isUnit {A : Matrix ι ι ℝ} (hA : IsNMatrix A) : IsUnit A :=
  hA.isN0Matrix.isUnit

/-- Every $N_0$-matrix is strongly connected (irreducible): if it were block-reducible, `A.det`
would factor as the product of two proper nonempty principal minors, both `≥ 0` since proper
submatrices are $M$-matrices, contradicting `A.det < 0`. -/
theorem IsN0Matrix.isStronglyConnectedMatrix {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) :
    IsStronglyConnectedMatrix A := by
  have hcard_pos : 0 < Fintype.card ι := lt_of_lt_of_le (by decide) hA.1
  have hne : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos
  rw [isStronglyConnectedMatrix_iff_isBlockIrreducible]
  refine ⟨hne, fun hred ↦ ?_⟩
  obtain ⟨s, hs_ne, hs_univ, hfac⟩ :=
    hred.exists_det_eq_principalMinor_mul_principalMinor_compl
  have hc_ne : sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hs_univ
  have hc_univ : sᶜ ≠ Finset.univ := fun heq ↦ by
    obtain ⟨x, hx⟩ := hs_ne
    have : x ∈ sᶜ := heq ▸ Finset.mem_univ x
    exact (Finset.mem_compl.mp this) hx
  have h1 : 0 ≤ A.principalMinor s := by
    rw [Matrix.principalMinor_def]
    exact (hA.proper_isMMatrix hs_ne hs_univ).det_nonneg
  have h2 : 0 ≤ A.principalMinor sᶜ := by
    rw [Matrix.principalMinor_def]
    exact (hA.proper_isMMatrix hc_ne hc_univ).det_nonneg
  have hdet_nonneg : 0 ≤ A.det := by rw [hfac]; exact mul_nonneg h1 h2
  linarith [hA.det_neg]

/-- **Fan's characterization of $N$-matrices**: for `2 ≤ Fintype.card ι`, `IsNMatrix A` holds if
and only if `A` is a Z-matrix with `A.det < 0` whose every proper nonempty principal submatrix is a
nonsingular $M$-matrix. -/
theorem isNMatrix_iff_isZMatrix_neg_det_and_proper_isNonsingularMMatrix {A : Matrix ι ι ℝ} :
    IsNMatrix A ↔
      2 ≤ Fintype.card ι ∧ A.IsZMatrix ∧ A.det < 0 ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
          (Matrix.submatrixClass A (s : Set ι)).IsNonsingularMMatrix := by
  constructor
  · intro hA
    exact ⟨hA.1, hA.isZMatrix, hA.det_neg, fun s hs hu ↦ hA.proper_isNonsingularMMatrix hs hu⟩
  · rintro ⟨hn, hZ, hdet, hprop⟩
    have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨α, hα_pos, _, hB⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let B : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    have hAB : A = α • (1 : Matrix ι ι ℝ) - B := by simp [B]
    have hlt_sub : maxPrincipalPerronRoot B (Fintype.card ι - 1) < (α : EReal) := by
      rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (by omega) (by omega),
        EReal.coe_lt_coe_iff]
      obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq (ι := ι) (r := Fintype.card ι - 1) (by omega)
      let _ : Nonempty {s : Finset ι // s.card = Fintype.card ι - 1} := ⟨⟨s₀, hs₀⟩⟩
      let f : {s : Finset ι // s.card = Fintype.card ι - 1} → ℝ :=
        fun s ↦ perronRoot (Matrix.submatrixClass B (s.1 : Set ι))
      obtain ⟨smax, hsmax⟩ := exists_eq_ciSup_of_finite (f := f)
      change maxPrincipalPerronRootReal B (Fintype.card ι - 1) < α
      have hsup_eq : maxPrincipalPerronRootReal B (Fintype.card ι - 1) = f smax := hsmax.symm
      rw [hsup_eq]
      have hs_ne : smax.1.Nonempty := Finset.card_pos.mp (by omega)
      have hs_univ : smax.1 ≠ Finset.univ := fun heq ↦ by
        have := congrArg Finset.card heq; simp only [smax.2, Finset.card_univ] at this; omega
      have hM : (Matrix.submatrixClass A (smax.1 : Set ι)).IsNonsingularMMatrix :=
        hprop smax.1 hs_ne hs_univ
      have hsub : Matrix.submatrixClass A (smax.1 : Set ι) =
          α • (1 : Matrix (smax.1 : Set ι) (smax.1 : Set ι) ℝ) -
            Matrix.submatrixClass B (smax.1 : Set ι) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [B]
        · simp [B, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
      rw [hsub] at hM
      let _ : Nonempty (smax.1 : Set ι) := hs_ne.coe_sort
      let _ : DecidableEq (smax.1 : Set ι) := Subtype.instDecidableEq
      have hBs : (Matrix.submatrixClass B (smax.1 : Set ι)).IsEntrywiseNonneg :=
        fun r c ↦ hB.apply r.1 c.1
      have hT := tfae_perronRoot_lt hBs hα_pos
      exact (hT.out 2 1).mp hM
    have hgt_per : (α : EReal) < (perronRoot B : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      by_contra hle; push Not at hle
      have hM : A.IsMMatrix := ⟨α, B, hα_pos.le, hB, hle, hAB⟩
      linarith [hM.det_nonneg]
    exact ⟨hn, α, B, hB, hlt_sub, hgt_per, hAB⟩

/-- **Characterization of $N_0$-matrices**: for `2 ≤ Fintype.card ι`, `IsN0Matrix A` holds if
and only if `A` is a Z-matrix with `A.det < 0` whose every proper nonempty principal submatrix is an
$M$-matrix. -/
theorem isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix {A : Matrix ι ι ℝ} :
    IsN0Matrix A ↔
      2 ≤ Fintype.card ι ∧ A.IsZMatrix ∧ A.det < 0 ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
          (Matrix.submatrixClass A (s : Set ι)).IsMMatrix := by
  constructor
  · intro hA
    exact ⟨hA.1, hA.isZMatrix, hA.det_neg, fun s hs hu ↦ hA.proper_isMMatrix hs hu⟩
  · rintro ⟨hn, hZ, hdet, hprop⟩
    have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨α, hα_pos, _, hB⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let B : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    have hAB : A = α • (1 : Matrix ι ι ℝ) - B := by simp [B]
    have hle_sub : maxPrincipalPerronRoot B (Fintype.card ι - 1) ≤ (α : EReal) := by
      rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (by omega) (by omega),
        EReal.coe_le_coe_iff]
      obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq (ι := ι) (r := Fintype.card ι - 1) (by omega)
      let _ : Nonempty {s : Finset ι // s.card = Fintype.card ι - 1} := ⟨⟨s₀, hs₀⟩⟩
      refine ciSup_le fun s ↦ ?_
      have hs_ne : s.1.Nonempty := Finset.card_pos.mp (by omega)
      have hs_univ : s.1 ≠ Finset.univ := fun heq ↦ by
        have := congrArg Finset.card heq; simp only [s.2, Finset.card_univ] at this; omega
      have hM : (Matrix.submatrixClass A (s.1 : Set ι)).IsMMatrix :=
        hprop s.1 hs_ne hs_univ
      have hsub : Matrix.submatrixClass A (s.1 : Set ι) =
          α • (1 : Matrix (s.1 : Set ι) (s.1 : Set ι) ℝ) -
            Matrix.submatrixClass B (s.1 : Set ι) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [B]
        · simp [B, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
      rw [hsub] at hM
      have _ : Nonempty (s.1 : Set ι) := hs_ne.coe_sort
      let Bs : Matrix (s.1 : Set ι) (s.1 : Set ι) ℝ := Matrix.submatrixClass B (s.1 : Set ι)
      have hBs : Bs.IsEntrywiseNonneg := fun r c ↦ hB.apply r.1 c.1
      have hInL := (inLClass_card_iff_isMMatrix (α • 1 - Bs)).mpr hM
      have hbounds := hInL.perronRoot_bounds_of_eq le_rfl hBs rfl
      rw [maxPrincipalPerronRoot_card Bs, EReal.coe_le_coe_iff] at hbounds
      exact hbounds.1
    have hgt_per : (α : EReal) < (perronRoot B : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      by_contra hle; push Not at hle
      have hM : A.IsMMatrix := ⟨α, B, hα_pos.le, hB, hle, hAB⟩
      linarith [hM.det_nonneg]
    exact ⟨hn, α, B, hB, hle_sub, hgt_per, hAB⟩

private lemma inv_diag_eq_principalMinor_div_det (A : Matrix ι ι ℝ) (i : ι) :
    A⁻¹ i i = A.principalMinor ({i}ᶜ) / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply, div_eq_inv_mul]
  congr 1
  let e : ↥({i}ᶜ : Finset ι) ⊕ Unit ≃ ι :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ i)
      invFun := fun x ↦ if hx : x = i then Sum.inr () else Sum.inl ⟨x, by simp [hx]⟩
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨⟩
        · simp [Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)]
        · simp
      right_inv := fun x ↦ by by_cases hx : x = i <;> simp [hx] }
  rw [← Matrix.det_submatrix_equiv_self e]
  have hblocks : (A.updateRow i (Pi.single i 1)).submatrix e e =
      Matrix.fromBlocks
        (A.submatrix (Subtype.val : ↥({i}ᶜ : Finset ι) → ι) Subtype.val)
        (Matrix.of fun (r : ({i}ᶜ : Finset ι)) (_ : Unit) ↦ A r.1 i)
        0 1 := by
    ext (r | ⟨⟩) (c | ⟨⟩)
    · have hr : r.1 ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2)
      change (A.updateRow i (Pi.single i 1)) r.1 c.1 = A r.1 c.1
      rw [Matrix.updateRow_ne hr]
    · have hr : r.1 ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2)
      change (A.updateRow i (Pi.single i 1)) r.1 i = A r.1 i
      rw [Matrix.updateRow_ne hr]
    · change (A.updateRow i (Pi.single i 1)) i c.1 = 0
      rw [Matrix.updateRow_self,
        Pi.single_eq_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp c.2))]
    · change (A.updateRow i (Pi.single i 1)) i i = 1
      rw [Matrix.updateRow_self, Pi.single_eq_same]
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    ← Matrix.principalMinor_def]

private lemma proper_nonempty_of_isN0_inv_nonpos
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hunit : IsUnit A)
    (hsc : IsStronglyConnectedMatrix A) (hnonpos : ∀ i j, A⁻¹ i j ≤ 0)
    {s : Finset ι} (hs_ne : s.Nonempty) (hs_univ : s ≠ Finset.univ) :
    (Matrix.submatrixClass A (s : Set ι)).IsMMatrix := by
  let _ : Nonempty (s : Set ι) := hs_ne.coe_sort
  let _ : DecidableEq (s : Set ι) := Subtype.instDecidableEq
  let As : Matrix (s : Set ι) (s : Set ι) ℝ := Matrix.submatrixClass A (s : Set ι)
  have hAsZ : As.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    exact fun r c hrc ↦ hZ.offDiag_nonpos (fun h ↦ hrc (Subtype.ext h))
  have hs_ne_compl : sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hs_univ
  obtain ⟨j₀, hj₀'⟩ := hs_ne_compl
  have hj₀ : j₀ ∉ s := Finset.mem_compl.mp hj₀'
  obtain ⟨α, hα_pos, _, hNs⟩ := exists_shift_nonneg_of_isZMatrix hAsZ
  let Ns : Matrix (s : Set ι) (s : Set ι) ℝ := α • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) - As
  have hAsNs : As = α • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) - Ns := by simp [Ns]
  obtain ⟨r, hr0, hspec, u, hu0, hune, hNsu⟩ :=
    exists_mulVec_eq_smul_of_nonneg (fun a b ↦ hNs.apply a b)
  have hρeq : perronRoot Ns = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  suffices hle : r ≤ α by
    exact ⟨α, Ns, hα_pos.le, hNs, hρeq ▸ hle, hAsNs⟩
  by_contra hgt; push Not at hgt
  let uhat : ι → ℝ := fun i ↦ if hi : i ∈ s then u ⟨i, hi⟩ else 0
  let P : Finset ι := Finset.univ.filter fun i : ι ↦ 0 < uhat i
  have hP_sub : P ⊆ s := fun i hi ↦ by
    have hpos : 0 < uhat i := (Finset.mem_filter.mp hi).2
    by_contra his
    simp [uhat, his] at hpos
  have hP_ne : P.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hune
    have hapos : 0 < u a := lt_of_le_of_ne (hu0 a) ha.symm
    exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [uhat, a.2] using hapos⟩⟩
  have hP_univ : P ≠ Finset.univ := fun heq ↦
    hj₀ (hP_sub (heq ▸ Finset.mem_univ j₀))
  have huhat_nonneg : ∀ i : ι, 0 ≤ uhat i := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [uhat, hi] using hu0 ⟨i, hi⟩
    · simp [uhat, hi]
  have huhat_zero_of_notMem : ∀ i ∉ P, uhat i = 0 := fun i hi ↦ by
    have hle0 : uhat i ≤ 0 := by simpa [P] using hi
    exact le_antisymm hle0 (huhat_nonneg i)
  let w : ι → ℝ := -(A *ᵥ uhat)
  have hw_pos_of_mem : ∀ k ∈ P, 0 < w k := fun k hk ↦ by
    have hks : k ∈ s := hP_sub hk
    have hpos : 0 < uhat k := (Finset.mem_filter.mp hk).2
    have hsum_eq : (A *ᵥ uhat) k = (As *ᵥ u) ⟨k, hks⟩ := by
      simp only [Matrix.mulVec, dotProduct, As, Matrix.submatrixClass_apply]
      have hterm : ∑ j : (s : Set ι), A k j.1 * u j = ∑ j ∈ s, A k j * uhat j := by
        calc ∑ j : (s : Set ι), A k j.1 * u j
            = ∑ j : (s : Set ι), A k j.1 * uhat j.1 :=
              Finset.sum_congr rfl fun j _ ↦ by simp [uhat]
          _ = ∑ j ∈ s, A k j * uhat j := Finset.sum_coe_sort s (fun j ↦ A k j * uhat j)
      rw [hterm]
      exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [uhat, hj]).symm
    have huk : u ⟨k, hks⟩ = uhat k := by simp [uhat, hks]
    have hval : (A *ᵥ uhat) k = (α - r) * uhat k := by
      rw [hsum_eq, hAsNs, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNsu,
        Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, huk]
      ring
    simp only [w, Pi.neg_apply, hval]
    nlinarith
  have hw_nonneg : ∀ i : ι, 0 ≤ w i := fun i ↦ by
    by_cases hi : i ∈ P
    · exact (hw_pos_of_mem i hi).le
    · have hi0 : uhat i = 0 := huhat_zero_of_notMem i hi
      have hle0 : (A *ᵥ uhat) i ≤ 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_nonpos fun k _ ↦ ?_
        by_cases hk : k ∈ P
        · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
          exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hik) (huhat_nonneg k)
        · rw [huhat_zero_of_notMem k hk, mul_zero]
      simpa [w] using neg_nonneg.mpr hle0
  have hne_ι : Nonempty ι := ⟨j₀⟩
  have hirr_negInv : (-A⁻¹).IsBlockIrreducible := by
    rw [← isStronglyConnectedMatrix_iff_isBlockIrreducible, isStronglyConnectedMatrix_neg_iff,
      isStronglyConnectedMatrix_inv_iff_of_isUnit hunit]
    exact hsc
  have hnot : ¬ (∀ i ∉ P, ∀ k ∈ P, (-A⁻¹) i k = 0) := fun hcut ↦
    hirr_negInv.not_isBlockReducible ⟨P, hP_ne, hP_univ, hcut⟩
  push Not at hnot
  obtain ⟨i, hi, k, hk, hik⟩ := hnot
  have hik_pos : 0 < (-A⁻¹) i k := lt_of_le_of_ne (neg_nonneg.mpr (hnonpos i k)) hik.symm
  have hrec : uhat i = ∑ m : ι, (-A⁻¹) i m * w m := by
    have h1 : (A⁻¹ *ᵥ (A *ᵥ uhat)) i = uhat i := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit),
        Matrix.one_mulVec]
    calc uhat i = ∑ m : ι, A⁻¹ i m * (A *ᵥ uhat) m := by
          simpa [Matrix.mulVec, dotProduct] using h1.symm
      _ = ∑ m : ι, (-A⁻¹) i m * w m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp [w]
  have hterm_pos : 0 < (-A⁻¹) i k * w k := mul_pos hik_pos (hw_pos_of_mem k hk)
  have hsum_pos : 0 < ∑ m : ι, (-A⁻¹) i m * w m :=
    Finset.sum_pos' (fun m _ ↦ mul_nonneg (neg_nonneg.mpr (hnonpos i m)) (hw_nonneg m))
      ⟨k, Finset.mem_univ k, hterm_pos⟩
  rw [← hrec, huhat_zero_of_notMem i hi] at hsum_pos
  exact lt_irrefl 0 hsum_pos

private lemma isN0Matrix_of_isZMatrix_isUnit_inv_nonpos_isStronglyConnected
    {A : Matrix ι ι ℝ}
    (hn : 2 ≤ Fintype.card ι) (hZ : A.IsZMatrix) (hunit : IsUnit A)
    (hsc : IsStronglyConnectedMatrix A) (hnonpos : ∀ i j, A⁻¹ i j ≤ 0) :
    IsN0Matrix A := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hprop : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
      (Matrix.submatrixClass A (s : Set ι)).IsMMatrix := fun s hs hu ↦
    proper_nonempty_of_isN0_inv_nonpos hZ hunit hsc hnonpos hs hu
  have hdet_neg : A.det < 0 := by
    by_contra hge; push Not at hge
    have hM : A.IsMMatrix := by
      rw [isMMatrix_iff_forall_principalMinor_nonneg]
      refine ⟨hZ, fun s ↦ ?_⟩
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simp
      · by_cases hs_univ : s = Finset.univ
        · subst hs_univ; simpa using hge
        · rw [Matrix.principalMinor_def]
          exact (hprop s hs_ne hs_univ).det_nonneg
    have hns : A.IsNonsingularMMatrix :=
      (isMMatrix_iff_isNonsingularMMatrix_of_isUnit hunit).mp hM
    have hpos := ((isNonsingularMMatrix_and_isStronglyConnected_iff hZ).mp ⟨hns, hsc⟩).2
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    linarith [hpos.apply i₀ i₀, hnonpos i₀ i₀]
  exact isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix.mpr ⟨hn, hZ, hdet_neg, hprop⟩

/-- **Johnson's characterization of $N$-matrices**: for `2 ≤ Fintype.card ι` and a real Z-matrix
`A`, `IsNMatrix A` holds if and only if `IsUnit A` and `IsEntrywiseNeg A⁻¹`. -/
theorem isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    IsNMatrix A ↔ 2 ≤ Fintype.card ι ∧ IsUnit A ∧ IsEntrywiseNeg A⁻¹ := by
  constructor
  · intro hA
    have _ : Nonempty ι := Fintype.card_pos_iff.mp (by have := hA.1; omega)
    have hunit : IsUnit A := hA.isUnit
    have hdet_neg : A.det < 0 := hA.det_neg
    have hdiag_neg : ∀ k : ι, A⁻¹ k k < 0 := fun k ↦ by
      have hc_ne : ({k}ᶜ : Finset ι).Nonempty := by
        have hc_card : ({k}ᶜ : Finset ι).card = Fintype.card ι - 1 := by
          rw [Finset.card_compl, Finset.card_singleton]
        exact Finset.card_pos.mp (by have := hA.1; omega)
      have hc_univ : ({k}ᶜ : Finset ι) ≠ Finset.univ := fun heq ↦ by
        have : k ∈ ({k}ᶜ : Finset ι) := heq ▸ Finset.mem_univ k
        simp at this
      have hminor_pos : 0 < A.principalMinor ({k}ᶜ) := by
        rw [Matrix.principalMinor_def]
        exact (hA.proper_isNonsingularMMatrix hc_ne hc_univ).det_pos
      rw [inv_diag_eq_principalMinor_div_det A k]
      exact div_neg_of_pos_of_neg hminor_pos hdet_neg
    have hcol_le : ∀ j i : ι, A⁻¹ i j ≤ 0 := fun j i ↦ by
      by_cases hij : i = j
      · subst hij; exact (hdiag_neg i).le
      · let S : Finset ι := {j}ᶜ
        have hS_ne : S.Nonempty := by
          have : S.card = Fintype.card ι - 1 := by
            simp [S, Finset.card_compl]
          exact Finset.card_pos.mp (by have := hA.1; omega)
        have hS_univ : S ≠ Finset.univ := fun heq ↦ by
          have : j ∈ S := heq ▸ Finset.mem_univ j
          simp [S] at this
        let As : Matrix (S : Set ι) (S : Set ι) ℝ := Matrix.submatrixClass A (S : Set ι)
        have hAs_ns : As.IsNonsingularMMatrix := hA.proper_isNonsingularMMatrix hS_ne hS_univ
        have hAs_inv : As⁻¹.IsEntrywiseNonneg :=
          ((isNonsingularMMatrix_iff_isUnit_and_inv_nonneg hAs_ns.isZMatrix).mp hAs_ns).2
        have hAs_unit : IsUnit As := hAs_ns.isUnit
        let x : ↥(S : Set ι) → ℝ := fun r ↦ A⁻¹ r.1 j
        let b : ↥(S : Set ι) → ℝ := fun r ↦ -(A r.1 j * A⁻¹ j j)
        have hb_le : ∀ r : ↥(S : Set ι), b r ≤ 0 := fun r ↦ by
          have hrj : r.1 ≠ j := Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2)
          have hArj : A r.1 j ≤ 0 := hZ.offDiag_nonpos hrj
          have hjj : A⁻¹ j j < 0 := hdiag_neg j
          have hmul : 0 ≤ A r.1 j * A⁻¹ j j := mul_nonneg_of_nonpos_of_nonpos hArj hjj.le
          simpa [b] using neg_nonpos.mpr hmul
        have hAs_x : As *ᵥ x = b := by
          ext r
          have hrj : r.1 ≠ j := Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2)
          have hdot : ∑ k : ι, A r.1 k * A⁻¹ k j = 0 := by
            have hmul := congrArg (fun M : Matrix ι ι ℝ ↦ M r.1 j)
              (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunit))
            simpa [Matrix.mul_apply, Matrix.one_apply, hrj] using hmul
          have hsplit : ∑ k : ι, A r.1 k * A⁻¹ k j =
              A r.1 j * A⁻¹ j j + ∑ k : ↥(S : Set ι), As r k * x k := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            congr 1
            have herase : Finset.univ.erase j = S := by
              ext k; simp [S, Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton]
            rw [herase, ← Finset.sum_coe_sort S (fun k ↦ A r.1 k * A⁻¹ k j)]
            rfl
          rw [hsplit] at hdot
          simp only [Matrix.mulVec, dotProduct, b]
          linarith
        have hx_eq : x = As⁻¹ *ᵥ b := by
          have hmul := congrArg (As⁻¹ *ᵥ ·) hAs_x
          rwa [Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul As ((Matrix.isUnit_iff_isUnit_det As).mp hAs_unit),
            Matrix.one_mulVec] at hmul
        have hiS : i ∈ (S : Set ι) := by simp [S, hij]
        have hx_le : x ⟨i, hiS⟩ ≤ 0 := by
          rw [hx_eq]
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonpos fun c _ ↦
            mul_nonpos_of_nonneg_of_nonpos (hAs_inv.apply ⟨i, hiS⟩ c) (hb_le c)
        simpa [x] using hx_le
    refine ⟨hA.1, hunit, fun i j ↦ ?_⟩
    refine lt_of_le_of_ne (hcol_le j i) ?_
    intro hij0
    let T : Finset ι := Finset.univ.filter fun k : ι ↦ A⁻¹ k j = 0
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij0⟩
    have hjT : j ∉ T := fun hj ↦ (hdiag_neg j).ne (Finset.mem_filter.mp hj).2
    have hT_ne : T.Nonempty := ⟨i, hiT⟩
    have hT_univ : T ≠ Finset.univ := fun heq ↦ hjT (heq ▸ Finset.mem_univ j)
    have hcut : ∀ r ∈ T, ∀ k ∉ T, A r k = 0 := fun r hr k hk ↦ by
      have hrj : r ≠ j := fun h ↦ hjT (h ▸ hr)
      have hdot : ∑ m : ι, A r m * A⁻¹ m j = 0 := by
        have hmul := congrArg (fun M : Matrix ι ι ℝ ↦ M r j)
          (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunit))
        simpa [Matrix.mul_apply, Matrix.one_apply, hrj] using hmul
      have hterm_nonneg : ∀ m : ι, 0 ≤ A r m * A⁻¹ m j := fun m ↦ by
        by_cases hm : m ∈ T
        · simp [(Finset.mem_filter.mp hm).2]
        · have hrm : r ≠ m := fun h ↦ hm (h ▸ hr)
          exact mul_nonneg_of_nonpos_of_nonpos (hZ.offDiag_nonpos hrm) (hcol_le j m)
      have hk_term : A r k * A⁻¹ k j = 0 := by
        have hle := Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) (Finset.mem_univ k)
        exact le_antisymm (hle.trans_eq hdot) (hterm_nonneg k)
      have hAk_ne : A⁻¹ k j ≠ 0 := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      exact (mul_eq_zero.mp hk_term).resolve_right hAk_ne
    have hirr : A.IsBlockIrreducible :=
      isStronglyConnectedMatrix_iff_isBlockIrreducible.mp hA.isN0Matrix.isStronglyConnectedMatrix
    have hred : A.IsBlockReducible := by
      refine ⟨Tᶜ, ?_, ?_, fun r hr k hk ↦ ?_⟩
      · rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hT_univ
      · intro heq; obtain ⟨x, hx⟩ := hT_ne
        have : x ∈ Tᶜ := heq ▸ Finset.mem_univ x
        exact (Finset.mem_compl.mp this) hx
      · exact hcut r (by simpa using hr) k (Finset.mem_compl.mp hk)
    exact hirr.not_isBlockReducible hred
  · rintro ⟨hn, hunit, hneg⟩
    have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hsc : IsStronglyConnectedMatrix A := by
      rw [← isStronglyConnectedMatrix_inv_iff_of_isUnit hunit]
      exact IsStronglyConnectedMatrix.of_isEntrywiseNeg hneg
    have hN0 := isN0Matrix_of_isZMatrix_isUnit_inv_nonpos_isStronglyConnected
      hn hZ hunit hsc (fun i j ↦ (hneg i j).le)
    rw [isNMatrix_iff_isZMatrix_neg_det_and_proper_isNonsingularMMatrix]
    refine ⟨hn, hZ, hN0.det_neg, fun s hs hu ↦ ?_⟩
    have hMs : (Matrix.submatrixClass A (s : Set ι)).IsMMatrix := hN0.proper_isMMatrix hs hu
    suffices hMs_unit : IsUnit (Matrix.submatrixClass A (s : Set ι)) by
      exact (isMMatrix_iff_isNonsingularMMatrix_of_isUnit hMs_unit).mp hMs
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra hnot
    have hdet0 : (Matrix.submatrixClass A (s : Set ι)).det = 0 := by simpa using hnot
    let _ : Nonempty (s : Set ι) := hs.coe_sort
    let _ : DecidableEq (s : Set ι) := Subtype.instDecidableEq
    let As : Matrix (s : Set ι) (s : Set ι) ℝ := Matrix.submatrixClass A (s : Set ι)
    obtain ⟨α, hα_pos, _, hNs⟩ := exists_shift_nonneg_of_isZMatrix hMs.isZMatrix
    let Ns : Matrix (s : Set ι) (s : Set ι) ℝ := α • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) - As
    have hAsNs : As = α • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) - Ns := by simp [Ns]
    have hρ_le : perronRoot Ns ≤ α := by
      have hInL := (inLClass_card_iff_isMMatrix As).mpr hMs
      have hbounds := hInL.perronRoot_bounds_of_eq le_rfl hNs hAsNs
      rw [maxPrincipalPerronRoot_card Ns, EReal.coe_le_coe_iff] at hbounds
      exact hbounds.1
    have hρ_eq : perronRoot Ns = α := by
      refine le_antisymm hρ_le ?_
      by_contra hlt; push Not at hlt
      have hns' : As.IsNonsingularMMatrix := ⟨α, Ns, hα_pos.le, hNs, hlt, hAsNs⟩
      exact hns'.det_ne_zero hdet0
    obtain ⟨r, hr0, hspec, u, hu0, hune, hNsu⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun a b ↦ hNs.apply a b)
    have hr_eq : r = α := by
      have : perronRoot Ns = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      linarith
    have hAsu : As *ᵥ u = 0 := by
      rw [hAsNs, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNsu, hr_eq, sub_self]
    have hs_ne_compl : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hu
    obtain ⟨j₀, hj₀'⟩ := hs_ne_compl
    have hj₀ : j₀ ∉ s := Finset.mem_compl.mp hj₀'
    let uhat : ι → ℝ := fun i ↦ if hi : i ∈ s then u ⟨i, hi⟩ else 0
    have huhat_ne : uhat ≠ 0 := by
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hune
      exact Function.ne_iff.mpr ⟨a.1, by simpa [uhat, a.2] using ha⟩
    have hAu_le : ∀ i : ι, (A *ᵥ uhat) i ≤ 0 := fun i ↦ by
      by_cases hi : i ∈ s
      · have hsum_eq : (A *ᵥ uhat) i = (As *ᵥ u) ⟨i, hi⟩ := by
          simp only [Matrix.mulVec, dotProduct, As, Matrix.submatrixClass_apply]
          have hterm : ∑ j : (s : Set ι), A i j.1 * u j = ∑ j ∈ s, A i j * uhat j := by
            calc ∑ j : (s : Set ι), A i j.1 * u j
                = ∑ j : (s : Set ι), A i j.1 * uhat j.1 :=
                  Finset.sum_congr rfl fun j _ ↦ by simp [uhat]
              _ = ∑ j ∈ s, A i j * uhat j := Finset.sum_coe_sort s (fun j ↦ A i j * uhat j)
          rw [hterm]
          exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [uhat, hj]).symm
        rw [hsum_eq, hAsu, Pi.zero_apply]
      · simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_nonpos fun k _ ↦ ?_
        by_cases hk : k ∈ s
        · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
          exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hik)
            (by simpa [uhat, hk] using hu0 ⟨k, hk⟩)
        · simp [uhat, hk]
    have hAu_ne : A *ᵥ uhat ≠ 0 := fun h0 ↦ by
      have hmul := congrArg (A⁻¹ *ᵥ ·) h0
      have hdetu := (Matrix.isUnit_iff_isUnit_det A).mp hunit
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact huhat_ne hmul
    obtain ⟨k₀, hk₀_ne⟩ := Function.ne_iff.mp hAu_ne
    have hk₀_neg : (A *ᵥ uhat) k₀ < 0 := lt_of_le_of_ne (hAu_le k₀) hk₀_ne
    have hrec : uhat j₀ = ∑ k : ι, A⁻¹ j₀ k * (A *ᵥ uhat) k := by
      have h1 : (A⁻¹ *ᵥ (A *ᵥ uhat)) j₀ = uhat j₀ := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit),
          Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using h1.symm
    have hterm_pos : 0 < A⁻¹ j₀ k₀ * (A *ᵥ uhat) k₀ :=
      mul_pos_of_neg_of_neg (hneg j₀ k₀) hk₀_neg
    have hsum_pos : 0 < ∑ k : ι, A⁻¹ j₀ k * (A *ᵥ uhat) k :=
      Finset.sum_pos' (fun k _ ↦ mul_nonneg_of_nonpos_of_nonpos (hneg j₀ k).le (hAu_le k))
        ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩
    have hj₀0 : uhat j₀ = 0 := by simp [uhat, hj₀]
    rw [← hrec, hj₀0] at hsum_pos
    exact lt_irrefl 0 hsum_pos

private lemma continuous_matrix_inv_of_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : IsUnit M) :
    ContinuousAt (Inv.inv : Matrix κ κ ℝ → Matrix κ κ ℝ) M := by
  have hdet0 : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  exact continuousAt_matrix_inv M
    ((continuousAt_inv₀ hdet0).congr (Filter.Eventually.of_forall fun x ↦ by simp))

/-- **Johnson's characterization of $N_0$-matrices**: for `2 ≤ Fintype.card ι` and a real
Z-matrix `A`, `IsN0Matrix A` holds if and only if `IsUnit A`, `A⁻¹ ≤ 0` entrywise, and
`IsStronglyConnectedMatrix A`. -/
theorem isN0Matrix_iff_isUnit_and_inv_nonpos_and_isStronglyConnected
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    IsN0Matrix A ↔
      2 ≤ Fintype.card ι ∧ IsUnit A ∧ (∀ i j, A⁻¹ i j ≤ 0) ∧ IsStronglyConnectedMatrix A := by
  constructor
  · intro hA
    have hunit := hA.isUnit
    have hsc := hA.isStronglyConnectedMatrix
    rcases hA with ⟨hn, t, B, hB, hle, hlt, rfl⟩
    have hnonpos : ∀ i j : ι, ((t • (1 : Matrix ι ι ℝ) - B)⁻¹) i j ≤ 0 := fun i j ↦ by
      rw [EReal.coe_lt_coe_iff] at hlt
      let M : Matrix ι ι ℝ := t • (1 : Matrix ι ι ℝ) - B
      have hcont_at : ContinuousAt (fun ε : ℝ ↦ (M + ε • (1 : Matrix ι ι ℝ))⁻¹) 0 := by
        have hcont_lin : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix ι ι ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hinv_at : ContinuousAt Inv.inv (M + (0 : ℝ) • (1 : Matrix ι ι ℝ)) := by
          rw [zero_smul, add_zero]
          exact continuous_matrix_inv_of_isUnit hunit
        exact hinv_at.comp (f := fun ε : ℝ ↦ M + ε • (1 : Matrix ι ι ℝ)) hcont_lin.continuousAt
      have hlim : Tendsto (fun ε : ℝ ↦ (M + ε • (1 : Matrix ι ι ℝ))⁻¹ i j)
          (𝓝[>] (0 : ℝ)) (𝓝 (M⁻¹ i j)) := by
        have hcomp : Continuous (fun X : Matrix ι ι ℝ ↦ X i j) :=
          (continuous_apply j).comp (continuous_apply i)
        have h0 : (fun ε : ℝ ↦ (M + ε • (1 : Matrix ι ι ℝ))⁻¹ i j) 0 = M⁻¹ i j := by simp
        rw [← h0]
        exact (hcomp.continuousAt.comp hcont_at).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      have hIoo : Set.Ioo (0 : ℝ) (perronRoot B - t) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (sub_pos.mpr hlt)
      filter_upwards [hIoo] with ε hε
      have hNε : IsNMatrix (M + ε • (1 : Matrix ι ι ℝ)) := by
        refine ⟨hn, t + ε, B, hB, ?_, ?_, ?_⟩
        · exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (by linarith [hε.1]))
        · rw [EReal.coe_lt_coe_iff]; linarith [hε.2]
        · ext a b; simp [M, add_smul]; ring
      have hZε : (M + ε • (1 : Matrix ι ι ℝ)).IsZMatrix := hNε.isZMatrix
      have hnegε := ((isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg hZε).mp hNε).2.2
      exact (hnegε i j).le
    exact ⟨hn, hunit, hnonpos, hsc⟩
  · rintro ⟨hn, hunit, hnonpos, hsc⟩
    exact isN0Matrix_of_isZMatrix_isUnit_inv_nonpos_isStronglyConnected hn hZ hunit hsc hnonpos

/-- Non-vacuity witness: the $2 \times 2$ matrix `![![1, -2], ![-2, 1]]` is an $N$-matrix (and hence
an $N_0$-matrix) with strictly negative inverse `![![-1/3, -2/3], ![-2/3, -1/3]]`. -/
def exampleNMatrixFin2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -2], ![-2, 1]]

/-- `exampleNMatrixFin2` is an $N$-matrix. -/
theorem exampleNMatrixFin2_isNMatrix : IsNMatrix exampleNMatrixFin2 := by
  have hZ : exampleNMatrixFin2.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [exampleNMatrixFin2]
  rw [isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg hZ]
  have hunit : IsUnit exampleNMatrixFin2 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : exampleNMatrixFin2.det = -3 := by
      rw [Matrix.det_fin_two]; norm_num [exampleNMatrixFin2]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hinv : exampleNMatrixFin2⁻¹ = ![![-(1 / 3), -(2 / 3)], ![-(2 / 3), -(1 / 3)]] := by
    let invM : Matrix (Fin 2) (Fin 2) ℝ := ![![-(1 / 3), -(2 / 3)], ![-(2 / 3), -(1 / 3)]]
    change exampleNMatrixFin2⁻¹ = invM
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [exampleNMatrixFin2, invM]; norm_num
  refine ⟨by decide, hunit, fun i j ↦ ?_⟩
  rw [hinv]
  fin_cases i <;> fin_cases j <;> norm_num

end FanAndJohnson

/-! ### 2. Chen's Characterization of $F_0$-Matrices and Counterexample -/

section ChenF0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private def submatrixSubsetEquiv (u : Finset ι) (v : Finset (u : Set ι)) :
    (v : Set (u : Set ι)) ≃ (v.map ⟨Subtype.val, Subtype.val_injective⟩ : Set ι) where
  toFun x := ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun x := by
    have hx := Finset.mem_map.mp x.2
    have h1 : hx.choose.1 = x.1 := hx.choose_spec.2
    have h2 : hx.choose ∈ v := hx.choose_spec.1
    have hxu : x.1 ∈ u := h1 ▸ hx.choose.2
    have hmem : (⟨x.1, hxu⟩ : (u : Set ι)) = hx.choose := Subtype.ext h1.symm
    exact ⟨⟨x.1, hxu⟩, by rw [hmem]; exact h2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] in
private lemma isMMatrix_nested_of_submatrix {M : Matrix ι ι ℝ} {u : Finset ι}
    {v : Finset (u : Set ι)}
    (hM : (Matrix.submatrixClass M
      (v.map ⟨Subtype.val, Subtype.val_injective⟩ : Set ι)).IsMMatrix) :
    (Matrix.submatrixClass (Matrix.submatrixClass M (u : Set ι))
      (v : Set (u : Set ι))).IsMMatrix := by
  let emb : (u : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let e := submatrixSubsetEquiv u v
  have hsub : Matrix.submatrixClass (Matrix.submatrixClass M (u : Set ι))
        (v : Set (u : Set ι)) =
      (Matrix.submatrixClass M (v.map emb : Set ι)).submatrix e e := by
    ext a b; rfl
  rw [hsub]
  obtain ⟨α, N, hα, hN, hρ, hEq⟩ := hM
  have hEq' : (Matrix.submatrixClass M (v.map emb : Set ι)).submatrix e e =
      α • (1 : Matrix (v : Set (u : Set ι)) (v : Set (u : Set ι)) ℝ) -
        N.submatrix e e := by
    ext a b
    have h1 := congrArg (fun X : Matrix _ _ ℝ ↦ X (e a) (e b)) hEq
    by_cases hab : a = b
    · subst hab
      simpa [Matrix.submatrix_apply] using h1
    · have heab : e a ≠ e b := fun h ↦ hab (e.injective h)
      simpa [Matrix.submatrix_apply, hab, heab] using h1
  exact ⟨α, N.submatrix e e, hα, fun a b ↦ hN.apply (e a) (e b),
    by rw [perronRoot_reindex]; exact hρ, hEq'⟩

/-- An $F_0$-matrix is equivalently characterized (for `3 ≤ #ι`) as a Z-matrix whose principal
submatrices of order at most `n - 2` are $M$-matrices and which contains at least one
`n - 1`-order principal submatrix that is an $N_0$-matrix. -/
theorem isF0Matrix_iff_proper_mmatrix_and_sub_n0 {A : Matrix ι ι ℝ} :
    IsF0Matrix A ↔
      3 ≤ Fintype.card ι ∧ A.IsZMatrix ∧
        (∀ s : Finset ι, s.Nonempty → s.card ≤ Fintype.card ι - 2 →
          (Matrix.submatrixClass A (s : Set ι)).IsMMatrix) ∧
        ∃ u : Finset ι, u.card = Fintype.card ι - 1 ∧
          IsN0Matrix (Matrix.submatrixClass A (u : Set ι)) := by
  constructor
  · rintro ⟨hn, t, B, hB, hle, hlt, rfl⟩
    let M : Matrix ι ι ℝ := t • (1 : Matrix ι ι ℝ) - B
    have hF0 : IsF0Matrix M := ⟨hn, t, B, hB, hle, hlt, rfl⟩
    refine ⟨hn, hF0.isZMatrix, ?_, ?_⟩
    · intro s hs_ne hs_card
      obtain ⟨u, hsu, hu_card⟩ := Finset.exists_superset_card_eq hs_card (by omega)
      have hrho_u : perronRoot (Matrix.submatrixClass B (u : Set ι)) ≤ t :=
        perronRoot_submatrixClass_le_of_coe_ge (by omega) (by omega) hle hu_card
      have hrho_s : perronRoot (Matrix.submatrixClass B (s : Set ι)) ≤ t :=
        (perronRoot_submatrixClass_mono hB hsu).trans hrho_u
      have ht0 : 0 ≤ t := (perronRoot_nonneg _).trans hrho_s
      have hsub : Matrix.submatrixClass M (s : Set ι) =
          t • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) - Matrix.submatrixClass B (s : Set ι) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [M]
        · simp [M, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
      rw [hsub]
      exact ⟨t, Matrix.submatrixClass B (s : Set ι), ht0,
        fun r c ↦ hB.apply r.1 c.1, hrho_s, rfl⟩
    · rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (by omega) (by omega),
        EReal.coe_lt_coe_iff] at hlt
      obtain ⟨u₀, hu₀⟩ := exists_finset_card_eq (ι := ι) (r := Fintype.card ι - 1) (by omega)
      let _ : Nonempty {u : Finset ι // u.card = Fintype.card ι - 1} := ⟨⟨u₀, hu₀⟩⟩
      obtain ⟨umax, humax⟩ := exists_eq_ciSup_of_finite
        (f := fun u : {u : Finset ι // u.card = Fintype.card ι - 1} ↦
          perronRoot (Matrix.submatrixClass B (u.1 : Set ι)))
      have humax_gt : t < perronRoot (Matrix.submatrixClass B (umax.1 : Set ι)) := by
        have hsup : maxPrincipalPerronRootReal B (Fintype.card ι - 1) =
            perronRoot (Matrix.submatrixClass B (umax.1 : Set ι)) := humax.symm
        linarith
      refine ⟨umax.1, umax.2, ?_⟩
      let _ : DecidableEq (umax.1 : Set ι) := Subtype.instDecidableEq
      have hcard_u : Fintype.card (umax.1 : Set ι) = Fintype.card ι - 1 := by
        simp [umax.2]
      have hsubM : Matrix.submatrixClass M (umax.1 : Set ι) =
          t • (1 : Matrix (umax.1 : Set ι) (umax.1 : Set ι) ℝ) -
            Matrix.submatrixClass B (umax.1 : Set ι) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [M]
        · simp [M, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
      refine ⟨by omega, t, Matrix.submatrixClass B (umax.1 : Set ι),
        fun r c ↦ hB.apply r.1 c.1, ?_, EReal.coe_lt_coe_iff.mpr humax_gt, hsubM⟩
      have hcard_sub : Fintype.card (umax.1 : Set ι) - 1 = Fintype.card ι - 2 := by omega
      rw [hcard_sub, maxPrincipalPerronRoot_eq_coe_of_pos_of_le _ (by omega) (by omega),
        EReal.coe_le_coe_iff]
      obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq (ι := (umax.1 : Set ι))
        (r := Fintype.card ι - 2) (by omega)
      let _ : Nonempty {s : Finset (umax.1 : Set ι) // s.card = Fintype.card ι - 2} :=
        ⟨⟨s₀, hs₀⟩⟩
      refine ciSup_le fun v ↦ ?_
      let emb : (umax.1 : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let vι : Finset ι := v.1.map emb
      have hvι_card : vι.card = Fintype.card ι - 2 := by rw [Finset.card_map, v.2]
      let e := submatrixSubsetEquiv umax.1 v.1
      have hsubB : Matrix.submatrixClass (Matrix.submatrixClass B (umax.1 : Set ι))
            (v.1 : Set (umax.1 : Set ι)) =
          (Matrix.submatrixClass B (vι : Set ι)).submatrix e e := by
        ext a b; rfl
      rw [hsubB, perronRoot_reindex]
      exact perronRoot_submatrixClass_le_of_coe_ge (by omega) (by omega) hle hvι_card
  · rintro ⟨hn, hZ, hm, u₀, hu₀_card, hu₀_n0⟩
    have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨α, hα_pos, _, hB⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let B : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    have hAB : A = α • (1 : Matrix ι ι ℝ) - B := by simp [B]
    have hle_sub : maxPrincipalPerronRoot B (Fintype.card ι - 2) ≤ (α : EReal) := by
      rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (by omega) (by omega),
        EReal.coe_le_coe_iff]
      obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq (ι := ι) (r := Fintype.card ι - 2) (by omega)
      let _ : Nonempty {s : Finset ι // s.card = Fintype.card ι - 2} := ⟨⟨s₀, hs₀⟩⟩
      refine ciSup_le fun s ↦ ?_
      have hs_ne : s.1.Nonempty := Finset.card_pos.mp (by omega)
      have hM := hm s.1 hs_ne (by omega)
      have hsub : Matrix.submatrixClass A (s.1 : Set ι) =
          α • (1 : Matrix (s.1 : Set ι) (s.1 : Set ι) ℝ) -
            Matrix.submatrixClass B (s.1 : Set ι) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [B]
        · simp [B, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
      rw [hsub] at hM
      have _ : Nonempty (s.1 : Set ι) := hs_ne.coe_sort
      let Bs : Matrix (s.1 : Set ι) (s.1 : Set ι) ℝ := Matrix.submatrixClass B (s.1 : Set ι)
      have hBs : Bs.IsEntrywiseNonneg := fun r c ↦ hB.apply r.1 c.1
      have hInL := (inLClass_card_iff_isMMatrix (α • 1 - Bs)).mpr hM
      have hbounds := hInL.perronRoot_bounds_of_eq le_rfl hBs rfl
      rw [maxPrincipalPerronRoot_card Bs, EReal.coe_le_coe_iff] at hbounds
      exact hbounds.1
    have hlt_sub : (α : EReal) < maxPrincipalPerronRoot B (Fintype.card ι - 1) := by
      rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (by omega) (by omega),
        EReal.coe_lt_coe_iff]
      let _ : DecidableEq (u₀ : Set ι) := Subtype.instDecidableEq
      have hu₀_ne : u₀.Nonempty := Finset.card_pos.mp (by omega)
      have _ : Nonempty (u₀ : Set ι) := hu₀_ne.coe_sort
      have hsubA : Matrix.submatrixClass A (u₀ : Set ι) =
          α • (1 : Matrix (u₀ : Set ι) (u₀ : Set ι) ℝ) -
            Matrix.submatrixClass B (u₀ : Set ι) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [B]
        · simp [B, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
      let Bu : Matrix (u₀ : Set ι) (u₀ : Set ι) ℝ := Matrix.submatrixClass B (u₀ : Set ι)
      have hBu : Bu.IsEntrywiseNonneg := fun r c ↦ hB.apply r.1 c.1
      have hInL := (isN0Matrix_iff_inLClass.mp hu₀_n0).2
      have hbounds := hInL.perronRoot_bounds_of_eq (Nat.sub_le _ _) hBu hsubA
      have hcard_u : Fintype.card (u₀ : Set ι) - 1 + 1 = Fintype.card (u₀ : Set ι) := by
        simp [hu₀_card]; omega
      rw [hcard_u, maxPrincipalPerronRoot_card Bu, EReal.coe_lt_coe_iff] at hbounds
      have hle_sup := le_ciSup (Set.Finite.bddAbove (Set.finite_range
        (fun u : {u : Finset ι // u.card = Fintype.card ι - 1} ↦
          perronRoot (Matrix.submatrixClass B (u.1 : Set ι))))) ⟨u₀, hu₀_card⟩
      exact hbounds.2.trans_le hle_sup
    exact ⟨hn, α, B, hB, hle_sub, hlt_sub, hAB⟩

/-- **Chen's characterization of nonsingular $F_0$-matrices** (repaired with explicit `IsUnit A`):
under `IsUnit A`, `IsF0Matrix A` is equivalent to `(1)` `A.det < 0`, `(2)` every principal
submatrix of order at most `n - 2` is an $M$-matrix, and `(3)` every `(n - 1) × (n - 1)` principal
submatrix is an $M$-matrix or an $N_0$-matrix with at least one being an $N_0$-matrix. -/
theorem isF0Matrix_and_isUnit_iff {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    (IsF0Matrix A ∧ IsUnit A) ↔
      3 ≤ Fintype.card ι ∧ IsUnit A ∧ A.det < 0 ∧
        (∀ s : Finset ι, s.Nonempty → s.card ≤ Fintype.card ι - 2 →
          (Matrix.submatrixClass A (s : Set ι)).IsMMatrix) ∧
        (∀ u : Finset ι, u.card = Fintype.card ι - 1 →
          (Matrix.submatrixClass A (u : Set ι)).IsMMatrix ∨
            IsN0Matrix (Matrix.submatrixClass A (u : Set ι))) ∧
        (∃ u : Finset ι, u.card = Fintype.card ι - 1 ∧
          IsN0Matrix (Matrix.submatrixClass A (u : Set ι))) := by
  constructor
  · rintro ⟨hF0, hunit⟩
    obtain ⟨hn, _, hm, u₀, hu₀_card, hu₀_n0⟩ := isF0Matrix_iff_proper_mmatrix_and_sub_n0.mp hF0
    have hdisj : ∀ u : Finset ι, u.card = Fintype.card ι - 1 →
        (Matrix.submatrixClass A (u : Set ι)).IsMMatrix ∨
          IsN0Matrix (Matrix.submatrixClass A (u : Set ι)) := fun u hu_card ↦ by
      let _ : DecidableEq (u : Set ι) := Subtype.instDecidableEq
      let Au := Matrix.submatrixClass A (u : Set ι)
      by_cases hdet_u : Au.det < 0
      · right
        rw [isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix]
        have hAuZ : Au.IsZMatrix := by
          rw [Matrix.isZMatrix_iff]
          exact fun r c hrc ↦ hZ.offDiag_nonpos (fun h ↦ hrc (Subtype.ext h))
        refine ⟨by simp [hu_card]; omega, hAuZ, hdet_u, fun v hv_ne hv_univ ↦ ?_⟩
        let emb : (u : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        let vι : Finset ι := v.map emb
        have hv_lt : v.card < Fintype.card (u : Set ι) :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hv_univ)
        have hv_lt' : v.card < Fintype.card u := hv_lt
        have hvι_card : vι.card ≤ Fintype.card ι - 2 := by
          rw [Finset.card_map]
          rw [Fintype.card_coe] at hv_lt'
          omega
        let e : (v : Set (u : Set ι)) ≃ (vι : Set ι) :=
          { toFun := fun x ↦ ⟨x.1.1, by simp [vι, emb]⟩
            invFun := fun x ↦ by
              have hx : x.1 ∈ vι := x.2
              simp only [vι, Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hx
              have h1 : hx.choose.1 = x.1 := hx.choose_spec.2
              have h2 : hx.choose ∈ v := hx.choose_spec.1
              have hxu : x.1 ∈ u := h1 ▸ hx.choose.2
              have hmem : (⟨x.1, hxu⟩ : (u : Set ι)) = hx.choose := Subtype.ext h1.symm
              exact ⟨⟨x.1, hxu⟩, by rw [hmem]; exact h2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hM := hm vι hv_ne.map hvι_card
        have hsub : Matrix.submatrixClass Au (v : Set (u : Set ι)) =
            (Matrix.submatrixClass A (vι : Set ι)).submatrix e e := by
          ext a b; rfl
        rw [hsub]
        obtain ⟨α, N, hα, hN, hρ, hEq⟩ := hM
        have hEq' : (Matrix.submatrixClass A (vι : Set ι)).submatrix e e =
            α • (1 : Matrix (v : Set (u : Set ι)) (v : Set (u : Set ι)) ℝ) -
              N.submatrix e e := by
          ext a b
          have h1 := congrArg (fun M : Matrix _ _ ℝ ↦ M (e a) (e b)) hEq
          by_cases hab : a = b
          · subst hab
            simpa [Matrix.submatrix_apply] using h1
          · have heab : e a ≠ e b := fun h ↦ hab (e.injective h)
            simpa [Matrix.submatrix_apply, hab, heab] using h1
        exact ⟨α, N.submatrix e e, hα, fun a b ↦ hN.apply (e a) (e b),
          by rw [perronRoot_reindex]; exact hρ, hEq'⟩
      · left
        push Not at hdet_u
        rw [isMMatrix_iff_forall_principalMinor_nonneg]
        have hAuZ : Au.IsZMatrix := by
          rw [Matrix.isZMatrix_iff]
          exact fun r c hrc ↦ hZ.offDiag_nonpos (fun h ↦ hrc (Subtype.ext h))
        refine ⟨hAuZ, fun v ↦ ?_⟩
        rcases v.eq_empty_or_nonempty with rfl | hv_ne
        · simp
        · by_cases hv_univ : v = Finset.univ
          · subst hv_univ
            rw [Matrix.principalMinor_def]
            let euniv : (Finset.univ : Finset (u : Set ι)) ≃ (u : Set ι) :=
              { toFun := Subtype.val
                invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            have hsub_u : Au.submatrix Subtype.val Subtype.val =
                Au.submatrix euniv euniv := rfl
            change 0 ≤ (Au.submatrix Subtype.val Subtype.val).det
            rw [hsub_u, Matrix.det_submatrix_equiv_self]
            exact hdet_u
          · let emb : (u : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
            let vι : Finset ι := v.map emb
            have hv_lt : v.card < Fintype.card (u : Set ι) :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hv_univ)
            have hv_lt' : v.card < Fintype.card u := hv_lt
            have hvι_card : vι.card ≤ Fintype.card ι - 2 := by
              rw [Finset.card_map]
              rw [Fintype.card_coe] at hv_lt'
              omega
            have hM := hm vι hv_ne.map hvι_card
            let e : (v : Set (u : Set ι)) ≃ (vι : Set ι) :=
              { toFun := fun x ↦ ⟨x.1.1, by simp [vι, emb]⟩
                invFun := fun x ↦ by
                  have hx : x.1 ∈ vι := x.2
                  simp only [vι, Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hx
                  have h1 : hx.choose.1 = x.1 := hx.choose_spec.2
                  have h2 : hx.choose ∈ v := hx.choose_spec.1
                  have hxu : x.1 ∈ u := h1 ▸ hx.choose.2
                  have hmem : (⟨x.1, hxu⟩ : (u : Set ι)) = hx.choose := Subtype.ext h1.symm
                  exact ⟨⟨x.1, hxu⟩, by rw [hmem]; exact h2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            have hsub : Au.submatrix (Subtype.val : v → (u : Set ι))
                  (Subtype.val : v → (u : Set ι)) =
                (Matrix.submatrixClass A (vι : Set ι)).submatrix e e := by
              ext a b; rfl
            rw [Matrix.principalMinor_def]
            change 0 ≤ (Au.submatrix (Subtype.val : v → (u : Set ι))
              (Subtype.val : v → (u : Set ι))).det
            rw [hsub, Matrix.det_submatrix_equiv_self]
            exact hM.det_nonneg
    have hdet_ne : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
    have hdet_neg : A.det < 0 := by
      have huc : u₀ᶜ.card = 1 := by rw [Finset.card_compl, hu₀_card]; omega
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp huc
      have hu₀_eq : u₀ = {i₀}ᶜ := by
        have : u₀ = (u₀ᶜ)ᶜ := (compl_compl u₀).symm
        rwa [hi₀_eq] at this
      subst hu₀_eq
      let _ : DecidableEq (({i₀}ᶜ : Finset ι) : Set ι) := Subtype.instDecidableEq
      let Au : Matrix (({i₀}ᶜ : Finset ι) : Set ι) (({i₀}ᶜ : Finset ι) : Set ι) ℝ :=
        Matrix.submatrixClass A (({i₀}ᶜ : Finset ι) : Set ι)
      let c : Matrix (({i₀}ᶜ : Finset ι) : Set ι) Unit ℝ := fun r _ ↦ A r.1 i₀
      let r : Matrix Unit (({i₀}ᶜ : Finset ι) : Set ι) ℝ := fun _ col ↦ A i₀ col.1
      let d : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ A i₀ i₀
      let e : ↥({i₀}ᶜ : Finset ι) ⊕ Unit ≃ ι :=
        { toFun := Sum.elim Subtype.val (fun _ ↦ i₀)
          invFun := fun x ↦ if hx : x = i₀ then Sum.inr () else Sum.inl ⟨x, by simp [hx]⟩
          left_inv := fun z ↦ by
            rcases z with ⟨x, hx⟩ | ⟨⟩
            · simp [Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)]
            · simp
          right_inv := fun x ↦ by by_cases hx : x = i₀ <;> simp [hx] }
      have hblocks : A.submatrix e e = Matrix.fromBlocks Au c r d := by
        ext (a | ⟨⟩) (b | ⟨⟩) <;> rfl
      have hAu_Z : Au.IsZMatrix := by
        rw [Matrix.isZMatrix_iff]
        exact fun a b hab ↦ hZ.offDiag_nonpos (fun h ↦ hab (Subtype.ext h))
      have hAu_johnson :=
        (isN0Matrix_iff_isUnit_and_inv_nonpos_and_isStronglyConnected hAu_Z).mp hu₀_n0
      have hAu_inv : ∀ a b, Au⁻¹ a b ≤ 0 := hAu_johnson.2.2.1
      have hAu_det_neg : Au.det < 0 := hu₀_n0.det_neg
      have hdet_eq : A.det = Au.det * (d - r * Au⁻¹ * c).det := by
        rw [← Matrix.det_submatrix_equiv_self e, hblocks]
        have hAu_det_unit : IsUnit Au.det := (Matrix.isUnit_iff_isUnit_det Au).mp hAu_johnson.2.1
        let _ : Invertible Au.det := hAu_det_unit.invertible
        let _ : Invertible Au := Matrix.invertibleOfDetInvertible Au
        simpa [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ Au c r d
      have hdiag_nonneg : 0 ≤ A i₀ i₀ := by
        have hM1 := hm {i₀} (Finset.singleton_nonempty i₀) (by simp; omega)
        have hpm := hM1.principalMinor_nonneg Finset.univ
        have hsub1 :
            (Matrix.submatrixClass A (({i₀} : Finset ι) : Set ι)).principalMinor Finset.univ =
              A i₀ i₀ := by
          rw [Matrix.principalMinor_def]
          let e1 : (Finset.univ : Finset (({i₀} : Finset ι) : Set ι)) ≃ Fin 1 :=
            { toFun := fun _ ↦ 0
              invFun := fun _ ↦ ⟨⟨i₀, Finset.mem_singleton_self i₀⟩, Finset.mem_univ _⟩
              left_inv := fun ⟨⟨x, hx⟩, _⟩ ↦ by
                have hx' : x = i₀ := Finset.mem_singleton.mp hx
                subst hx'; rfl
              right_inv := fun x ↦ (Fin.eq_zero x).symm }
          rw [← Matrix.det_submatrix_equiv_self e1.symm]
          simp [Matrix.det_unique]
          rfl
        rwa [hsub1] at hpm
      have hschur_nonneg : 0 ≤ (d - r * Au⁻¹ * c).det := by
        rw [Matrix.det_unique]
        change 0 ≤ d () () - (r * Au⁻¹ * c) () ()
        have hquad_nonpos : (r * Au⁻¹ * c) () () ≤ 0 := by
          have hmul : (r * Au⁻¹ * c) () () =
              ∑ b : ↥(({i₀}ᶜ : Finset ι) : Set ι),
                (∑ a : ↥(({i₀}ᶜ : Finset ι) : Set ι), A i₀ a.1 * Au⁻¹ a b) * A b.1 i₀ := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply]
          rw [hmul]
          refine Finset.sum_nonpos fun b _ ↦ ?_
          have hleft_nonneg : 0 ≤ ∑ a : (({i₀}ᶜ : Finset ι) : Set ι), A i₀ a.1 * Au⁻¹ a b := by
            refine Finset.sum_nonneg fun a _ ↦ ?_
            have hia : i₀ ≠ a.1 :=
              Ne.symm (Finset.notMem_singleton.mp (Finset.mem_compl.mp a.2))
            exact mul_nonneg_of_nonpos_of_nonpos (hZ.offDiag_nonpos hia) (hAu_inv a b)
          have hbi : b.1 ≠ i₀ := Finset.notMem_singleton.mp (Finset.mem_compl.mp b.2)
          exact mul_nonpos_of_nonneg_of_nonpos hleft_nonneg (hZ.offDiag_nonpos hbi)
        change 0 ≤ A i₀ i₀ - (r * Au⁻¹ * c) () ()
        linarith
      have hdet_nonpos : A.det ≤ 0 := by
        rw [hdet_eq]
        exact mul_nonpos_of_nonpos_of_nonneg hAu_det_neg.le hschur_nonneg
      exact lt_of_le_of_ne hdet_nonpos hdet_ne
    exact ⟨hn, hunit, hdet_neg, hm, hdisj, u₀, hu₀_card, hu₀_n0⟩
  · rintro ⟨hn, hunit, _, hm, _, u₀, hu₀_card, hu₀_n0⟩
    exact ⟨isF0Matrix_iff_proper_mmatrix_and_sub_n0.mpr ⟨hn, hZ, hm, u₀, hu₀_card, hu₀_n0⟩, hunit⟩

/-- Every $F_0$-matrix has nonpositive determinant (`A.det ≤ 0`). -/
theorem IsF0Matrix.det_nonpos {A : Matrix ι ι ℝ} (hA : IsF0Matrix A) : A.det ≤ 0 := by
  obtain ⟨hn, hZ, hm, u₀, hu₀_card, hu₀_n0⟩ := isF0Matrix_iff_proper_mmatrix_and_sub_n0.mp hA
  have huc : u₀ᶜ.card = 1 := by rw [Finset.card_compl, hu₀_card]; omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp huc
  have hu₀_eq : u₀ = {i₀}ᶜ := by
    have : u₀ = (u₀ᶜ)ᶜ := (compl_compl u₀).symm
    rwa [hi₀_eq] at this
  subst hu₀_eq
  let _ : DecidableEq (({i₀}ᶜ : Finset ι) : Set ι) := Subtype.instDecidableEq
  let Au : Matrix (({i₀}ᶜ : Finset ι) : Set ι) (({i₀}ᶜ : Finset ι) : Set ι) ℝ :=
    Matrix.submatrixClass A (({i₀}ᶜ : Finset ι) : Set ι)
  let c : Matrix (({i₀}ᶜ : Finset ι) : Set ι) Unit ℝ := fun r _ ↦ A r.1 i₀
  let r : Matrix Unit (({i₀}ᶜ : Finset ι) : Set ι) ℝ := fun _ col ↦ A i₀ col.1
  let d : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ A i₀ i₀
  let e : ↥({i₀}ᶜ : Finset ι) ⊕ Unit ≃ ι :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ i₀)
      invFun := fun x ↦ if hx : x = i₀ then Sum.inr () else Sum.inl ⟨x, by simp [hx]⟩
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨⟩
        · simp [Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)]
        · simp
      right_inv := fun x ↦ by by_cases hx : x = i₀ <;> simp [hx] }
  have hblocks : A.submatrix e e = Matrix.fromBlocks Au c r d := by
    ext (a | ⟨⟩) (b | ⟨⟩) <;> rfl
  have hAu_Z : Au.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    exact fun a b hab ↦ hZ.offDiag_nonpos (fun h ↦ hab (Subtype.ext h))
  have hAu_johnson := (isN0Matrix_iff_isUnit_and_inv_nonpos_and_isStronglyConnected hAu_Z).mp hu₀_n0
  have hAu_inv : ∀ a b, Au⁻¹ a b ≤ 0 := hAu_johnson.2.2.1
  have hAu_det_neg : Au.det < 0 := hu₀_n0.det_neg
  have hdet_eq : A.det = Au.det * (d - r * Au⁻¹ * c).det := by
    rw [← Matrix.det_submatrix_equiv_self e, hblocks]
    have hAu_det_unit : IsUnit Au.det := (Matrix.isUnit_iff_isUnit_det Au).mp hAu_johnson.2.1
    let _ : Invertible Au.det := hAu_det_unit.invertible
    let _ : Invertible Au := Matrix.invertibleOfDetInvertible Au
    simpa [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ Au c r d
  have hdiag_nonneg : 0 ≤ A i₀ i₀ := by
    have hM1 := hm {i₀} (Finset.singleton_nonempty i₀) (by simp; omega)
    have hpm := hM1.principalMinor_nonneg Finset.univ
    have hsub1 :
        (Matrix.submatrixClass A (({i₀} : Finset ι) : Set ι)).principalMinor Finset.univ =
          A i₀ i₀ := by
      rw [Matrix.principalMinor_def]
      let e1 : (Finset.univ : Finset (({i₀} : Finset ι) : Set ι)) ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨⟨i₀, Finset.mem_singleton_self i₀⟩, Finset.mem_univ _⟩
          left_inv := fun ⟨⟨x, hx⟩, _⟩ ↦ by
            have hx' : x = i₀ := Finset.mem_singleton.mp hx
            subst hx'; rfl
          right_inv := fun x ↦ (Fin.eq_zero x).symm }
      rw [← Matrix.det_submatrix_equiv_self e1.symm]
      simp [Matrix.det_unique]
      rfl
    rwa [hsub1] at hpm
  have hschur_nonneg : 0 ≤ (d - r * Au⁻¹ * c).det := by
    rw [Matrix.det_unique]
    change 0 ≤ d () () - (r * Au⁻¹ * c) () ()
    have hquad_nonpos : (r * Au⁻¹ * c) () () ≤ 0 := by
      have hmul : (r * Au⁻¹ * c) () () =
          ∑ b : ↥(({i₀}ᶜ : Finset ι) : Set ι),
            (∑ a : ↥(({i₀}ᶜ : Finset ι) : Set ι), A i₀ a.1 * Au⁻¹ a b) * A b.1 i₀ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mul_apply]
      rw [hmul]
      refine Finset.sum_nonpos fun b _ ↦ ?_
      have hleft_nonneg : 0 ≤ ∑ a : (({i₀}ᶜ : Finset ι) : Set ι), A i₀ a.1 * Au⁻¹ a b := by
        refine Finset.sum_nonneg fun a _ ↦ ?_
        have hia : i₀ ≠ a.1 := Ne.symm (Finset.notMem_singleton.mp (Finset.mem_compl.mp a.2))
        exact mul_nonneg_of_nonpos_of_nonpos (hZ.offDiag_nonpos hia) (hAu_inv a b)
      have hbi : b.1 ≠ i₀ := Finset.notMem_singleton.mp (Finset.mem_compl.mp b.2)
      exact mul_nonpos_of_nonneg_of_nonpos hleft_nonneg (hZ.offDiag_nonpos hbi)
    change 0 ≤ A i₀ i₀ - (r * Au⁻¹ * c) () ()
    linarith
  rw [hdet_eq]
  exact mul_nonpos_of_nonpos_of_nonneg hAu_det_neg.le hschur_nonneg

/-- Counterexample to the omitted nonsingularity hypothesis in Chen's $F_0$-matrix characterization:
the $3 \times 3$ symmetric Z-matrix `![![1, -2, 0], ![-2, 1, 0], ![0, 0, 0]]` is an
$F_0$-matrix (`ρ_1(B) ≤ t < ρ_2(B)`) yet is singular (`det = 0`, contradicting `det < 0`). -/
def singularF0Counterexample : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, -2, 0], ![-2, 1, 0], ![0, 0, 0]]

/-- `singularF0Counterexample` is singular (`det = 0`). -/
theorem singularF0Counterexample_det_eq_zero : singularF0Counterexample.det = 0 := by
  rw [Matrix.det_fin_three]; norm_num [singularF0Counterexample]

/-- `singularF0Counterexample` is an $F_0$-matrix. -/
theorem singularF0Counterexample_isF0Matrix : IsF0Matrix singularF0Counterexample := by
  rw [isF0Matrix_iff_proper_mmatrix_and_sub_n0]
  have hZ : singularF0Counterexample.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [singularF0Counterexample]
  refine ⟨by decide, hZ, ?_, ?_⟩
  · intro s hs_ne hs_card
    have hscard : s.card = 1 := by
      have : 0 < s.card := Finset.card_pos.mpr hs_ne
      have h3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hscard
    rw [isMMatrix_iff_forall_principalMinor_nonneg]
    have hsubZ : (Matrix.submatrixClass singularF0Counterexample (({i} : Finset (Fin 3)) :
        Set (Fin 3))).IsZMatrix := by
      rw [Matrix.isZMatrix_iff]
      exact fun a b hab ↦ hZ.offDiag_nonpos (fun h ↦ hab (Subtype.ext h))
    refine ⟨hsubZ, fun v ↦ ?_⟩
    rcases v.eq_empty_or_nonempty with rfl | hv_ne
    · simp
    · have hv_eq : v = Finset.univ := by
        have : v.card ≤ 1 := by simpa using Finset.card_le_univ v
        have : 0 < v.card := Finset.card_pos.mpr hv_ne
        exact Finset.eq_univ_of_card v (by simp; omega)
      subst hv_eq
      rw [Matrix.principalMinor_def]
      let e : (Finset.univ : Finset (({i} : Finset (Fin 3)) : Set (Fin 3))) ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨⟨i, Finset.mem_singleton_self i⟩, Finset.mem_univ _⟩
          left_inv := fun ⟨⟨x, hx⟩, _⟩ ↦ by
            have hx' : x = i := Finset.mem_singleton.mp hx
            subst hx'; rfl
          right_inv := fun x ↦ (Fin.eq_zero x).symm }
      rw [← Matrix.det_submatrix_equiv_self e.symm]
      simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply]
      change 0 ≤ singularF0Counterexample i i
      fin_cases i <;> norm_num [singularF0Counterexample]
  · refine ⟨{0, 1}, by decide, ?_⟩
    rw [isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix]
    have hsubZ : (Matrix.submatrixClass singularF0Counterexample (({0, 1} : Finset (Fin 3)) :
        Set (Fin 3))).IsZMatrix := by
      rw [Matrix.isZMatrix_iff]
      exact fun a b hab ↦ hZ.offDiag_nonpos (fun h ↦ hab (Subtype.ext h))
    let e : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · simp
          · have hx1' : x = 1 := Finset.mem_singleton.mp hx1
            subst hx1'; simp
        right_inv := fun i ↦ by fin_cases i <;> simp }
    have hsub_eq : (Matrix.submatrixClass singularF0Counterexample
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).submatrix e.symm e.symm =
        ![![1, -2], ![-2, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        · change singularF0Counterexample _ _ = _
          simp [e, singularF0Counterexample]
    refine ⟨by simp, hsubZ, ?_, ?_⟩
    · have hdet_eq : (Matrix.submatrixClass singularF0Counterexample
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).det =
          Matrix.det (![![1, -2], ![-2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [← Matrix.det_submatrix_equiv_self e.symm, hsub_eq]
      rw [hdet_eq]
      rw [Matrix.det_fin_two (![![1, -2], ![-2, 1]] : Matrix (Fin 2) (Fin 2) ℝ)]
      norm_num
    · intro v hv_ne hv_univ
      have hv_card : v.card = 1 := by
        have hlt : v.card < Fintype.card (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hv_univ)
        have hpos : 0 < v.card := Finset.card_pos.mpr hv_ne
        have h2 : Fintype.card (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) = 2 := by decide
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hv_card
      subst ha
      rw [isMMatrix_iff_forall_principalMinor_nonneg]
      have hvZ : ((Matrix.submatrixClass singularF0Counterexample
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).submatrixClass
            (({a} : Finset _) : Set _)).IsZMatrix := by
        rw [Matrix.isZMatrix_iff]
        exact fun x y hxy ↦ hsubZ.offDiag_nonpos (fun h ↦ hxy (Subtype.ext h))
      refine ⟨hvZ, fun w ↦ ?_⟩
      rcases w.eq_empty_or_nonempty with rfl | hw_ne
      · simp
      · have hw_eq : w = Finset.univ := by
          have : w.card ≤ 1 := by simpa using Finset.card_le_univ w
          have : 0 < w.card := Finset.card_pos.mpr hw_ne
          exact Finset.eq_univ_of_card w (by simp; omega)
        subst hw_eq
        rw [Matrix.principalMinor_def]
        let e1 : (Finset.univ : Finset (({a} : Finset _) :
            Set (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))) ≃ Fin 1 :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ ⟨⟨a, Finset.mem_singleton_self a⟩, Finset.mem_univ _⟩
            left_inv := fun ⟨⟨x, hx⟩, _⟩ ↦ by
              have hx' : x = a := Finset.mem_singleton.mp hx
              subst hx'; rfl
            right_inv := fun x ↦ (Fin.eq_zero x).symm }
        rw [← Matrix.det_submatrix_equiv_self e1.symm]
        simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply]
        change 0 ≤ singularF0Counterexample a.1 a.1
        rcases Finset.mem_insert.mp a.2 with ha0 | ha1
        · rw [ha0]; norm_num [singularF0Counterexample]
        · have ha1' : a.1 = 1 := Finset.mem_singleton.mp ha1
          rw [ha1']; norm_num [singularF0Counterexample]

/-- **Jacobi complementary principal-minor formula** for arbitrary finite index types: for any
invertible real square matrix `A` and index subset `s : Finset ι`,
`A⁻¹.principalMinor s = A.principalMinor sᶜ / A.det`. -/
theorem inv_principalMinor_compl_eq {A : Matrix ι ι ℝ} (hunit : IsUnit A) (s : Finset ι) :
    A⁻¹.principalMinor s = A.principalMinor sᶜ / A.det := by
  have hdet0 : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  let e : (s : Set ι) ⊕ (sᶜ : Set ι) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans (Equiv.Set.sumCompl (s : Set ι))
  let B : Matrix ((s : Set ι) ⊕ (sᶜ : Set ι)) ((s : Set ι) ⊕ (sᶜ : Set ι)) ℝ :=
    A.submatrix e e
  let Binv : Matrix ((s : Set ι) ⊕ (sᶜ : Set ι)) ((s : Set ι) ⊕ (sᶜ : Set ι)) ℝ :=
    A⁻¹.submatrix e e
  have hBunit : IsUnit B := (Matrix.isUnit_submatrix_equiv e e).mpr hunit
  have hBdet : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  have hBinv_eq : B⁻¹ = Binv := Matrix.inv_submatrix_equiv A e e
  have hmul : B * Binv = 1 := by
    rw [← hBinv_eq]
    exact Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hBunit)
  let Binv₁₁ : Matrix (s : Set ι) (s : Set ι) ℝ := Binv.toBlocks₁₁
  let Binv₂₁ : Matrix (sᶜ : Set ι) (s : Set ι) ℝ := Binv.toBlocks₂₁
  let B₂₁ : Matrix (sᶜ : Set ι) (s : Set ι) ℝ := B.toBlocks₂₁
  let B₂₂ : Matrix (sᶜ : Set ι) (sᶜ : Set ι) ℝ := B.toBlocks₂₂
  let M : Matrix ((s : Set ι) ⊕ (sᶜ : Set ι)) ((s : Set ι) ⊕ (sᶜ : Set ι)) ℝ :=
    Matrix.fromBlocks Binv₁₁ 0 Binv₂₁ 1
  have hprod : B * M = Matrix.fromBlocks 1 B.toBlocks₁₂ 0 B₂₂ := by
    have hmul_blocks := hmul
    rw [← Matrix.fromBlocks_toBlocks B, ← Matrix.fromBlocks_toBlocks Binv,
      Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hmul_blocks
    rw [← Matrix.fromBlocks_toBlocks B]
    change Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B₂₁ B₂₂ *
      Matrix.fromBlocks Binv₁₁ 0 Binv₂₁ 1 =
      Matrix.fromBlocks 1 B.toBlocks₁₂ 0 B₂₂
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    rw [hmul_blocks.1, hmul_blocks.2.2.1]
  have hdet_prod := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one, one_mul, hBdet] at hdet_prod
  have hBinv₁₁ : Binv₁₁.det = A⁻¹.principalMinor s := by
    rw [Matrix.principalMinor_def]
    rfl
  have hB₂₂ : B₂₂.det = A.principalMinor sᶜ := by
    let e2 : (sᶜ : Set ι) ≃ ↥sᶜ :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub2 : B₂₂ = (A.submatrix (Subtype.val : ↥sᶜ → ι) Subtype.val).submatrix e2 e2 := by
      ext a b; rfl
    rw [Matrix.principalMinor_def, hsub2, Matrix.det_submatrix_equiv_self]
  rw [hBinv₁₁, hB₂₂] at hdet_prod
  exact eq_div_of_mul_eq hdet0 ((mul_comm _ _).trans hdet_prod)

/-- **Chen's characterization of nonsingular $F_0$-matrices via inverse minors** (repaired with
explicit `IsUnit A` and `3 ≤ Fintype.card ι`): for a real Z-matrix `A`, `IsF0Matrix A ∧ IsUnit A`
holds if and only if `3 ≤ Fintype.card ι`, `IsUnit A`, `(1)` `A.det < 0`, `(2)` every principal
minor of `A⁻¹` of order at least two is nonpositive, and `(3)` at least one diagonal entry of
`A⁻¹` is strictly positive. -/
theorem isF0Matrix_and_isUnit_iff_inv_minors {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    (IsF0Matrix A ∧ IsUnit A) ↔
      3 ≤ Fintype.card ι ∧ IsUnit A ∧ A.det < 0 ∧
        (∀ s : Finset ι, 2 ≤ s.card → A⁻¹.principalMinor s ≤ 0) ∧
        (∃ i : ι, 0 < A⁻¹ i i) := by
  constructor
  · intro h
    obtain ⟨hn, hunit, hdet_neg, hm, _, u₀, hu₀_card, hu₀_n0⟩ :=
      (isF0Matrix_and_isUnit_iff hZ).mp h
    refine ⟨hn, hunit, hdet_neg, ?_, ?_⟩
    · intro s hs
      rw [inv_principalMinor_compl_eq hunit s]
      rcases eq_or_ne s Finset.univ with rfl | hs_univ
      · rw [Finset.compl_univ, Matrix.principalMinor_empty]
        exact (div_neg_of_pos_of_neg one_pos hdet_neg).le
      · have hsc_ne : sᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
          exact hs_univ
        have hsc_card : sᶜ.card ≤ Fintype.card ι - 2 := by
          rw [Finset.card_compl]
          omega
        have hm_sc : 0 ≤ A.principalMinor sᶜ := by
          rw [Matrix.principalMinor_def]
          exact (hm sᶜ hsc_ne hsc_card).det_nonneg
        exact div_nonpos_of_nonneg_of_nonpos hm_sc hdet_neg.le
    · have huc : u₀ᶜ.card = 1 := by rw [Finset.card_compl, hu₀_card]; omega
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp huc
      have hu₀_eq : u₀ = {i₀}ᶜ := by
        have : u₀ = (u₀ᶜ)ᶜ := (compl_compl u₀).symm
        rwa [hi₀_eq] at this
      have hminor_neg : A.principalMinor ({i₀}ᶜ) < 0 := by
        rw [Matrix.principalMinor_def]
        exact hu₀_eq ▸ hu₀_n0.det_neg
      refine ⟨i₀, ?_⟩
      rw [inv_diag_eq_principalMinor_div_det A i₀]
      exact div_pos_of_neg_of_neg hminor_neg hdet_neg
  · rintro ⟨hn, hunit, hdet_neg, hinv_minor, i₀, hi₀_pos⟩
    have hm : ∀ s : Finset ι, s.Nonempty → s.card ≤ Fintype.card ι - 2 →
        (Matrix.submatrixClass A (s : Set ι)).IsMMatrix := fun s hs_ne hs_card ↦ by
      rw [isMMatrix_iff_forall_principalMinor_nonneg]
      have hsZ : (Matrix.submatrixClass A (s : Set ι)).IsZMatrix := by
        rw [Matrix.isZMatrix_iff]
        exact fun r c hrc ↦ hZ.offDiag_nonpos (fun h ↦ hrc (Subtype.ext h))
      refine ⟨hsZ, fun v ↦ ?_⟩
      rcases v.eq_empty_or_nonempty with rfl | hv_ne
      · simp
      · let emb : (s : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        let vι : Finset ι := v.map emb
        have hvι_card : vι.card ≤ Fintype.card ι - 2 := by
          rw [Finset.card_map]
          have hle : v.card ≤ Fintype.card (s : Set ι) := Finset.card_le_univ v
          have hle' : v.card ≤ Fintype.card s := hle
          rw [Fintype.card_coe] at hle'
          omega
        have hcompl_card : 2 ≤ vιᶜ.card := by
          rw [Finset.card_compl]
          omega
        have hinv_le : A⁻¹.principalMinor vιᶜ ≤ 0 := hinv_minor vιᶜ hcompl_card
        rw [inv_principalMinor_compl_eq hunit vιᶜ, compl_compl] at hinv_le
        have hAvι_nonneg : 0 ≤ A.principalMinor vι := by
          by_contra hneg
          push Not at hneg
          have hpos : 0 < A.principalMinor vι / A.det := div_pos_of_neg_of_neg hneg hdet_neg
          linarith
        have hminor_eq : (Matrix.submatrixClass A (s : Set ι)).principalMinor v =
            A.principalMinor vι := by
          rw [← Matrix.principalMinor_submatrix A emb v]
          rfl
        rwa [hminor_eq]
    let u₀ : Finset ι := {i₀}ᶜ
    have hu₀_card : u₀.card = Fintype.card ι - 1 := by
      rw [Finset.card_compl, Finset.card_singleton]
    have hu₀_n0 : IsN0Matrix (Matrix.submatrixClass A (u₀ : Set ι)) := by
      let _ : DecidableEq (u₀ : Set ι) := Subtype.instDecidableEq
      rw [isN0Matrix_iff_isZMatrix_neg_det_and_proper_isMMatrix]
      have hu₀Z : (Matrix.submatrixClass A (u₀ : Set ι)).IsZMatrix := by
        rw [Matrix.isZMatrix_iff]
        exact fun r c hrc ↦ hZ.offDiag_nonpos (fun h ↦ hrc (Subtype.ext h))
      have hu₀_det_neg : (Matrix.submatrixClass A (u₀ : Set ι)).det < 0 := by
        rw [inv_diag_eq_principalMinor_div_det A i₀] at hi₀_pos
        have hminor_neg : A.principalMinor u₀ < 0 := by
          by_contra hge
          push Not at hge
          have hle0 : A.principalMinor u₀ / A.det ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hge hdet_neg.le
          linarith
        rwa [Matrix.principalMinor_def] at hminor_neg
      refine ⟨by simp [hu₀_card]; omega, hu₀Z, hu₀_det_neg, fun v hv_ne hv_univ ↦ ?_⟩
      let emb : (u₀ : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let vι : Finset ι := v.map emb
      have hv_lt : v.card < Fintype.card (u₀ : Set ι) :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hv_univ)
      have hv_lt' : v.card < Fintype.card u₀ := hv_lt
      have hvι_card : vι.card ≤ Fintype.card ι - 2 := by
        rw [Finset.card_map]
        rw [Fintype.card_coe] at hv_lt'
        omega
      exact isMMatrix_nested_of_submatrix (hm vι hv_ne.map hvι_card)
    exact ⟨isF0Matrix_iff_proper_mmatrix_and_sub_n0.mpr ⟨hn, hZ, hm, u₀, hu₀_card, hu₀_n0⟩, hunit⟩

end ChenF0

end Papers.arxiv_2412_00003
