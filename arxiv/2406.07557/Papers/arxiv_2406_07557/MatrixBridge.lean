module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.HeisenbergAlgebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.Lie.Derivation.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Congruence Bridge and Invariant Dimension Formulas for Heisenberg Algebras

This module establishes the isomorphism and Zariski orbit-closure equivalences between
$(n + 1)$-dimensional noncommutative Heisenberg algebras `heisenbergStructOfMatrix M` and
$n \times n$ matrices under congruence over algebraically closed fields, together with exact
rank-nullity formulas for the dimensions of their derivation Lie algebras and $\xi$-twisted
centers, from Ivan Kaygorodov and Yury Volkov, *Degenerations of noncommutative Heisenberg
algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`).

## Main declarations

* `Papers.arxiv_2406_07557.isomorphic_heisenbergStructOfMatrix_iff`: over an algebraically
  closed field $K$, $\mathfrak{H}(M) \cong \mathfrak{H}(N)$ if and only if $M$ and $N$ are
  congruent.
* `Papers.arxiv_2406_07557.degeneratesTo_heisenbergStructOfMatrix_iff`: over an algebraically
  closed field $K$, $\mathfrak{H}(M) \to \mathfrak{H}(N)$ if and only if $M \to_{\mathrm{cong}} N$.
* `Papers.arxiv_2406_07557.matrixDerivMap`,
  `Papers.arxiv_2406_07557.finrank_derivationLieAlgebra_heisenbergStructOfMatrix`: exact
  dimension formula $\dim_K \mathfrak{Der}(\mathfrak{H}(M)) = n + \dim_K \ker(A, \alpha \mapsto
  A^T M + M A - \alpha M)$ for $M \ne 0$.
* `Papers.arxiv_2406_07557.finrank_twistedCenter_heisenbergStructOfMatrix`: exact dimension
  formula $\dim_K Z_\xi(\mathfrak{H}(M)) = (n + 1) - \mathrm{rank}(M^T - \xi M)$ for $M \ne 0$.

## Source correspondence

* `main.tex`, lines 257–262 (congruence correspondence for
  isomorphisms and degenerations), lines 398–480 (derivation dimensions), and lines 234–237,
  944–969 (twisted center obstructions).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Conjugation Action and Isomorphism-Congruence Equivalence -/

section ConjActionMatrix

/-- Top-left $n \times n$ submatrix of an $(n + 1) \times (n + 1)$ matrix. -/
def topLeftSubmatrix {R : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦ A i.castSucc j.castSucc

@[simp, grind =] lemma topLeftSubmatrix_apply {R : Type*} {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    topLeftSubmatrix A i j = A i.castSucc j.castSucc := rfl

/-- Embed an $n \times n$ matrix $A$ into $(n + 1) \times (n + 1)$ matrices with bottom-right
entry $1$ and zero border entries. -/
def embedTopLeftMat {R : Type*} [Zero R] [One R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun a b ↦
    if ha : a.1 < n then
      if hb : b.1 < n then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
    else if b.1 = n then 1 else 0

@[simp, grind =] lemma embedTopLeftMat_castSucc_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    embedTopLeftMat A i.castSucc j.castSucc = A i j := by
  simp [embedTopLeftMat, i.isLt, j.isLt]

@[simp, grind =] lemma embedTopLeftMat_castSucc_last {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    embedTopLeftMat A i.castSucc (Fin.last n) = 0 := by
  simp [embedTopLeftMat, i.isLt]

@[simp, grind =] lemma embedTopLeftMat_last_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    embedTopLeftMat A (Fin.last n) j.castSucc = 0 := by
  simp [embedTopLeftMat, j.isLt.ne]

@[simp, grind =] lemma embedTopLeftMat_last_last {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    embedTopLeftMat A (Fin.last n) (Fin.last n) = 1 := by
  simp [embedTopLeftMat]

lemma embedTopLeftMat_mul {R : Type*} [Semiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    embedTopLeftMat A * embedTopLeftMat B = embedTopLeftMat (A * B) := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
    simp [Matrix.mul_apply]

/-- Embed $Q \in \mathrm{GL}_n(R)$ into $\mathrm{GL}_{n+1}(R)$ by fixing $e_{n+1}$. -/
def embedTopLeftGL {R : Type*} [CommRing R] {n : ℕ} (Q : GL (Fin n) R) :
    GL (Fin (n + 1)) R where
  val := embedTopLeftMat Q.val
  inv := embedTopLeftMat (Q⁻¹).val
  val_inv := by
    rw [embedTopLeftMat_mul, show Q.val * (Q⁻¹).val = 1 from Q.val_inv]
    ext a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
      simp [Matrix.one_apply, (Fin.castSucc_ne_last _).symm, Fin.castSucc_ne_last]
  inv_val := by
    rw [embedTopLeftMat_mul, show (Q⁻¹).val * Q.val = 1 from Q.inv_val]
    ext a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
      simp [Matrix.one_apply, (Fin.castSucc_ne_last _).symm, Fin.castSucc_ne_last]

/-- General formula for `conjAction g (heisenbergStructOfMatrix M)` on basis indices
`(a.castSucc, b.castSucc, k)`. -/
theorem conjAction_heisenbergStructOfMatrix_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (g : GL (Fin (n + 1)) R) (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) (k : Fin (n + 1)) :
    conjAction g (heisenbergStructOfMatrix M) (a.castSucc, b.castSucc, k) =
      g.val k (Fin.last n) *
        ((topLeftSubmatrix (g⁻¹).val)ᵀ * M * topLeftSubmatrix (g⁻¹).val) a b := by
  rw [conjAction_apply, Fin.sum_univ_castSucc]
  simp only [heisenbergStructOfMatrix_last_left, mul_zero, Finset.sum_const_zero, add_zero]
  have hinner : ∀ i : Fin n,
      (∑ y : Fin (n + 1), ∑ z : Fin (n + 1),
        g.val k z * (g⁻¹).val i.castSucc a.castSucc * (g⁻¹).val y b.castSucc *
          heisenbergStructOfMatrix M (i.castSucc, y, z)) =
      g.val k (Fin.last n) *
        ∑ j : Fin n, (g⁻¹).val i.castSucc a.castSucc * M i j * (g⁻¹).val j.castSucc b.castSucc := by
    intro i
    rw [Fin.sum_univ_castSucc]
    simp only [heisenbergStructOfMatrix_last_right, mul_zero, Finset.sum_const_zero, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    simp only [heisenbergStructOfMatrix_of_ne_last _ _ _ (Fin.castSucc_ne_last _),
      mul_zero, Finset.sum_const_zero, zero_add, heisenbergStructOfMatrix_castSucc_castSucc_last]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, topLeftSubmatrix_apply]

/-- Transpose of an invertible matrix $Q \in \mathrm{GL}_n(R)$. -/
def transposeGL {R : Type*} [CommRing R] {n : ℕ} (Q : GL (Fin n) R) : GL (Fin n) R where
  val := Q.valᵀ
  inv := (Q⁻¹).valᵀ
  val_inv := by
    rw [← Matrix.transpose_mul]
    have h : (Q⁻¹).val * Q.val = 1 := Units.inv_mul Q
    rw [h, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul]
    have h : Q.val * (Q⁻¹).val = 1 := Units.mul_inv Q
    rw [h, Matrix.transpose_one]

/-- Conjugating `heisenbergStructOfMatrix M` by `embedTopLeftGL (transposeGL P)⁻¹` acts on $M$ by
congruence $P M P^T$. -/
theorem conjAction_embedTopLeftGL_transpose_inv {R : Type*} [CommRing R] {n : ℕ}
    (P : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    conjAction (embedTopLeftGL (transposeGL P)⁻¹) (heisenbergStructOfMatrix M) =
      heisenbergStructOfMatrix (P.val * M * P.valᵀ) := by
  have hinv : ((embedTopLeftGL (transposeGL P)⁻¹)⁻¹).val = embedTopLeftMat P.valᵀ := by
    change embedTopLeftMat (((transposeGL P)⁻¹)⁻¹).val = embedTopLeftMat P.valᵀ
    rw [inv_inv]; rfl
  ext ⟨a, b, k⟩
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · rw [conjAction_apply, Fin.sum_univ_castSucc]
    simp only [heisenbergStructOfMatrix_last_left, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : ((embedTopLeftGL (transposeGL P)⁻¹)⁻¹).val i.castSucc (Fin.last n) = 0 := by
      rw [hinv, embedTopLeftMat_castSucc_last]
    simp [h0]
  · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · rw [conjAction_apply, Fin.sum_univ_castSucc]
      simp only [heisenbergStructOfMatrix_last_left, mul_zero, Finset.sum_const_zero, add_zero,
        heisenbergStructOfMatrix_last_right]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [heisenbergStructOfMatrix_last_right, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ((embedTopLeftGL (transposeGL P)⁻¹)⁻¹).val j.castSucc (Fin.last n) = 0 := by
        rw [hinv, embedTopLeftMat_castSucc_last]
      simp [h0]
    · rw [conjAction_heisenbergStructOfMatrix_castSucc]
      have htop : topLeftSubmatrix ((embedTopLeftGL (transposeGL P)⁻¹)⁻¹).val = P.valᵀ := by
        ext i j; rw [topLeftSubmatrix_apply, hinv, embedTopLeftMat_castSucc_castSucc]
      rw [htop, Matrix.transpose_transpose]
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · simp [embedTopLeftGL]
      · simp [embedTopLeftGL]

/-- Determinant identity $\det(\mathrm{topLeftSubmatrix}(g^{-1})) = g_{n+1, n+1} \det(g^{-1})$. -/
theorem det_topLeftSubmatrix_inv {K : Type*} [Field K] {n : ℕ} (g : GL (Fin (n + 1)) K) :
    (topLeftSubmatrix (g⁻¹).val).det =
      g.val (Fin.last n) (Fin.last n) * (g⁻¹).val.det := by
  have hadj : (g⁻¹).val * (g⁻¹).val.adjugate = (g⁻¹).val.det • (1 : Matrix _ _ K) :=
    Matrix.mul_adjugate (g⁻¹).val
  have hmul_g : g.val * ((g⁻¹).val * (g⁻¹).val.adjugate) =
      g.val * ((g⁻¹).val.det • (1 : Matrix _ _ K)) := congrArg (g.val * ·) hadj
  rw [← Matrix.mul_assoc, show g.val * (g⁻¹).val = 1 from g.val_inv, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at hmul_g
  have hentry := congrFun (congrFun hmul_g (Fin.last n)) (Fin.last n)
  simp only [Matrix.smul_apply, smul_eq_mul] at hentry
  have hcof : (g⁻¹).val.adjugate (Fin.last n) (Fin.last n) =
      (topLeftSubmatrix (g⁻¹).val).det := by
    rw [Matrix.adjugate_apply, Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
    simp only [Matrix.updateRow_self, Fin.succAbove_last, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul, Pi.single_apply, ↓reduceIte]
    have hsum0 : (∑ x : Fin n,
        ((-1 : K) ^ ((Fin.last n : Fin (n + 1)).1 + x.castSucc.1) *
          if x.castSucc = Fin.last n then (1 : K) else 0) *
        (((g⁻¹).val.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)).submatrix
          Fin.castSucc x.castSucc.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [Fin.castSucc_ne_last x]
    rw [hsum0, zero_add]
    congr 1; ext i j
    simp [topLeftSubmatrix]
  rw [← hcof, hentry, mul_comm]

/-- Over an algebraically closed field $K$, two $(n + 1)$-dimensional matrix Heisenberg algebras
$\mathfrak{H}(M)$ and $\mathfrak{H}(N)$ are isomorphic if and only if $M$ and $N$ are
congruent. -/
theorem isomorphic_heisenbergStructOfMatrix_iff {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) K) :
    Isomorphic (heisenbergStructOfMatrix M) (heisenbergStructOfMatrix N) ↔
      Matrix.IsCongruent M N := by
  constructor
  · rintro ⟨g, hg⟩
    change conjAction g (heisenbergStructOfMatrix M) = heisenbergStructOfMatrix N at hg
    by_cases hM : M = 0
    · subst hM
      rw [heisenbergStructOfMatrix_zero, conjAction_zero] at hg
      have hN : N = 0 :=
        heisenbergStructOfMatrix_injective (hg.symm.trans (heisenbergStructOfMatrix_zero n).symm)
      subst hN; exact Matrix.IsCongruent.refl 0
    · have hN_ne : N ≠ 0 := by
        intro hN; subst hN
        have hM0 : heisenbergStructOfMatrix M = 0 := by
          calc
            heisenbergStructOfMatrix M
                = conjAction g⁻¹ (conjAction g (heisenbergStructOfMatrix M)) :=
              (conjAction_inv_conjAction g _).symm
            _ = conjAction g⁻¹ (heisenbergStructOfMatrix 0) := by rw [hg]
            _ = 0 := by rw [heisenbergStructOfMatrix_zero, conjAction_zero]
        exact hM
          (heisenbergStructOfMatrix_injective (hM0.trans (heisenbergStructOfMatrix_zero n).symm))
      obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b, N a b ≠ 0 := by
        by_contra hall; push Not at hall; exact hN_ne (Matrix.ext hall)
      let B : Matrix (Fin n) (Fin n) K := topLeftSubmatrix (g⁻¹).val
      have hlast : ∀ a b : Fin n,
          N a b = g.val (Fin.last n) (Fin.last n) * (Bᵀ * M * B) a b := by
        intro a b
        have hc := congrFun hg (a.castSucc, b.castSucc, Fin.last n)
        simpa [conjAction_heisenbergStructOfMatrix_castSucc, B] using hc.symm
      have hs_ne : g.val (Fin.last n) (Fin.last n) ≠ 0 := by
        intro hs0
        have h0 := hlast a₀ b₀
        rw [hs0, zero_mul] at h0
        exact hab₀ h0
      have hdetB : B.det ≠ 0 := by
        rw [det_topLeftSubmatrix_inv]
        refine mul_ne_zero hs_ne ?_
        rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
        exact (g⁻¹).isUnit
      let uB : GL (Fin n) K := Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hdetB)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
        (Polynomial.X ^ 2 - Polynomial.C (g.val (Fin.last n) (Fin.last n)))
        (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
      have ht_sq : t ^ 2 = g.val (Fin.last n) (Fin.last n) := by
        simpa [sub_eq_zero] using ht
      have ht_ne : t ≠ 0 := by
        intro ht0; rw [ht0] at ht_sq; norm_num at ht_sq; exact hs_ne ht_sq.symm
      let P : GL (Fin n) K := Units.mk0 t ht_ne • transposeGL uB
      refine ⟨P, ?_⟩
      ext a b
      have hP : P.val * M * P.valᵀ = (t ^ 2) • (Bᵀ * M * B) := by
        have hPval : P.val = t • Bᵀ := rfl
        rw [hPval, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
      rw [hP, ht_sq, Matrix.smul_apply, smul_eq_mul, hlast a b]
  · rintro ⟨P, rfl⟩
    exact ⟨embedTopLeftGL (transposeGL P)⁻¹, conjAction_embedTopLeftGL_transpose_inv P M⟩

end ConjActionMatrix

/-! ### Zariski Degeneration Correspondence Between $\mathfrak{H}(M)$ and $M$ -/

section DegenerationBridge

/-- Over an algebraically closed field $K$, $\mathfrak{H}(M) \to \mathfrak{H}(N)$ if and only if
$M$ congruence-degenerates to $N$. -/
theorem degeneratesTo_heisenbergStructOfMatrix_iff {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) K) :
    DegeneratesTo (heisenbergStructOfMatrix M) (heisenbergStructOfMatrix N) ↔
      Matrix.CongruenceDegeneratesTo M N := by
  constructor
  · intro hdeg
    by_cases hM : M = 0
    · subst hM
      rw [degeneratesTo_def, heisenbergStructOfMatrix_zero, orbit_zero,
        MvPolynomial.mem_zariskiClosure_iff] at hdeg
      have hN0 : heisenbergStructOfMatrix N = 0 := by
        ext idx
        have hidx := hdeg (MvPolynomial.X idx) (by simp)
        simpa using hidx
      have hN : N = 0 :=
        heisenbergStructOfMatrix_injective (hN0.trans (heisenbergStructOfMatrix_zero n).symm)
      subst hN; exact Matrix.CongruenceDegeneratesTo.refl 0
    · by_cases hN : N = 0
      · subst hN; exact Matrix.congruenceDegeneratesTo_zero M
      · obtain ⟨i₀, j₀, hNij₀⟩ : ∃ i j, N i j ≠ 0 := by
          by_contra hall; push Not at hall; exact hN (Matrix.ext hall)
        obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root
          (Polynomial.X ^ 2 - Polynomial.C (N i₀ j₀))
          (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
        have ht₀_sq : t₀ ^ 2 = N i₀ j₀ := by simpa [sub_eq_zero] using ht₀
        have ht₀_ne : t₀ ≠ 0 := by
          intro h0; rw [h0] at ht₀_sq; norm_num at ht₀_sq; exact hNij₀ ht₀_sq.symm
        let R : GL (Fin n) K := Units.mk0 t₀⁻¹ (inv_ne_zero ht₀_ne) • 1
        have hR1 : (R.val * N * R.valᵀ) i₀ j₀ = 1 := by
          have hv : R.val = t₀⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := rfl
          rw [hv, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul,
            ← mul_inv_rev, ← sq, ht₀_sq, inv_mul_cancel₀ hNij₀]
        suffices hsuff : Matrix.CongruenceDegeneratesTo M (R.val * N * R.valᵀ) by
          have hback : Matrix.CongruenceDegeneratesTo (R.val * N * R.valᵀ) N :=
            Matrix.CongruenceDegeneratesTo.of_isCongruent ⟨R⁻¹, by
              change (R⁻¹).val * (R.val * N * R.valᵀ) * ((R⁻¹).val)ᵀ = N
              have hinv_val : (R⁻¹).val * R.val = 1 := R.inv_val
              calc
                (R⁻¹).val * (R.val * N * R.valᵀ) * ((R⁻¹).val)ᵀ
                    = ((R⁻¹).val * R.val) * N * ((R⁻¹).val * R.val)ᵀ := by
                      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
                _ = 1 * N * (1 : Matrix (Fin n) (Fin n) K)ᵀ := by rw [hinv_val]
                _ = N := by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]⟩
          exact hsuff.trans hback
        have hdeg' : DegeneratesTo (heisenbergStructOfMatrix M)
            (heisenbergStructOfMatrix (R.val * N * R.valᵀ)) :=
          hdeg.trans (DegeneratesTo.of_isomorphic
            ((isomorphic_heisenbergStructOfMatrix_iff N (R.val * N * R.valᵀ)).mpr ⟨R, rfl⟩))
        set N' : Matrix (Fin n) (Fin n) K := R.val * N * R.valᵀ
        rw [Matrix.congruenceDegeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]
        intro P hP
        let d : ℕ := P.totalDegree
        let emb : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
          fun ij ↦ (ij.1.castSucc, ij.2.castSucc, Fin.last n)
        let p₀ : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
          (i₀.castSucc, j₀.castSucc, Fin.last n)
        let Q : MvPolynomial (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) K :=
          ∑ m ∈ P.support,
            MvPolynomial.monomial (m.mapDomain emb + Finsupp.single p₀ (d - m.degree)) (P.coeff m)
        have haeval_Q (c : AlgStruct K (n + 1)) :
            MvPolynomial.aeval c Q =
              ∑ m ∈ P.support, P.coeff m *
                (∏ ij ∈ m.support, c (emb ij) ^ m ij) * c p₀ ^ (d - m.degree) := by
          simp only [Q, map_sum, MvPolynomial.aeval_monomial]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          have hsing : ((Finsupp.single p₀ (d - m.degree)).prod fun i k ↦ c i ^ k) =
              c p₀ ^ (d - m.degree) := Finsupp.prod_single_index (pow_zero _)
          rw [hsing, mul_assoc]
          rfl
        have hQ_vanish : ∀ c ∈ orbit (heisenbergStructOfMatrix M), MvPolynomial.aeval c Q = 0 := by
          rintro _ ⟨g, rfl⟩
          rw [haeval_Q]
          let s : K := g.val (Fin.last n) (Fin.last n)
          let B : Matrix (Fin n) (Fin n) K := topLeftSubmatrix (g⁻¹).val
          let W : Matrix (Fin n) (Fin n) K := Bᵀ * M * B
          have hcentry (i j : Fin n) :
              conjAction g (heisenbergStructOfMatrix M) (emb (i, j)) = s * W i j :=
            conjAction_heisenbergStructOfMatrix_castSucc g M i j (Fin.last n)
          have hterm (m : Fin n × Fin n →₀ ℕ) (hm : m ∈ P.support) :
              P.coeff m *
                  (∏ ij ∈ m.support, conjAction g (heisenbergStructOfMatrix M) (emb ij) ^ m ij) *
                conjAction g (heisenbergStructOfMatrix M) p₀ ^ (d - m.degree) =
              s ^ d *
                (P.coeff m * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                  W i₀ j₀ ^ (d - m.degree)) := by
            have hm_le : m.degree ≤ d := MvPolynomial.le_totalDegree hm
            have hprod :
                (∏ ij ∈ m.support, conjAction g (heisenbergStructOfMatrix M) (emb ij) ^ m ij) =
                s ^ m.degree * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) := by
              simp_rw [hcentry, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
              rfl
            have hp0 : conjAction g (heisenbergStructOfMatrix M) p₀ ^ (d - m.degree) =
                s ^ (d - m.degree) * W i₀ j₀ ^ (d - m.degree) := by
              rw [hcentry i₀ j₀, mul_pow]
            rw [hprod, hp0]
            calc
              P.coeff m * (s ^ m.degree * ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                  (s ^ (d - m.degree) * W i₀ j₀ ^ (d - m.degree))
                  = (s ^ m.degree * s ^ (d - m.degree)) *
                      (P.coeff m * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                        W i₀ j₀ ^ (d - m.degree)) := by ring
              _ = s ^ d *
                    (P.coeff m * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                      W i₀ j₀ ^ (d - m.degree)) := by
                rw [← pow_add, Nat.add_sub_of_le hm_le]
          rw [Finset.sum_congr rfl fun m hm ↦ hterm m hm, ← Finset.mul_sum]
          by_cases hs0 : s = 0
          · by_cases hd0 : d = 0
            · have hP0 : P = 0 := by
                have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
                have hval0 := hP (Matrix.uncurryLinearEquiv K n M) ⟨M, ⟨1, by simp⟩, rfl⟩
                rw [hconst, MvPolynomial.aeval_C] at hval0
                change P.coeff 0 = 0 at hval0
                rw [hconst, hval0, map_zero]
              simp [hP0]
            · rw [hs0, zero_pow hd0, zero_mul]
          · have hdetB : B.det ≠ 0 := by
              rw [det_topLeftSubmatrix_inv]
              refine mul_ne_zero hs0 ?_
              rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
              exact (g⁻¹).isUnit
            let uB : GL (Fin n) K := Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hdetB)
            by_cases hW0 : W i₀ j₀ = 0
            · have hhom_top :
                  (∑ m ∈ P.support, P.coeff m * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                    W i₀ j₀ ^ (d - m.degree)) =
                  ∑ m ∈ P.support with m.degree = d,
                    P.coeff m * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                by_cases hmd : m.degree = d
                · simp [hmd, hW0]
                · have hpos : d - m.degree ≠ 0 := Nat.sub_ne_zero_of_lt
                    (lt_of_le_of_ne (MvPolynomial.le_totalDegree ‹_›) hmd)
                  simp [hmd, hW0, zero_pow hpos]
              rw [hhom_top]
              let polyT : Polynomial K := ∑ m ∈ P.support,
                Polynomial.monomial (2 * m.degree)
                  (P.coeff m * ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij)
              have hpolyT_zero : ∀ r : K, r ≠ 0 → polyT.eval r = 0 := by
                intro r hr0
                have hsmul_orb : Matrix.uncurryLinearEquiv K n ((r ^ 2) • W) ∈
                    Matrix.uncurryLinearEquiv K n '' Matrix.congruenceOrbit M := by
                  refine ⟨(r ^ 2) • W, ⟨Units.mk0 r hr0 • transposeGL uB, ?_⟩, rfl⟩
                  ext i j
                  have hmat : ((Units.mk0 r hr0 • transposeGL uB).val * M *
                      (Units.mk0 r hr0 • transposeGL uB).valᵀ) = (r ^ 2) • W := by
                    have hv : (Units.mk0 r hr0 • transposeGL uB).val = r • Bᵀ := rfl
                    rw [hv, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
                      Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
                  exact congrFun (congrFun hmat i) j
                have hvan := hP _ hsmul_orb
                rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hvan
                have hev : polyT.eval r = ∑ m ∈ P.support,
                    (P.coeff m * ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) * r ^ (2 * m.degree) := by
                  dsimp only [polyT]
                  rw [← Polynomial.coe_evalRingHom, map_sum]
                  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
                rw [hev, ← hvan]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                simp only [Matrix.uncurryLinearEquiv_apply, Matrix.smul_apply, smul_eq_mul,
                  mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
                change (P.coeff m * ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) * r ^ (2 * m.degree) =
                  P.coeff m * ((r ^ 2) ^ m.degree * ∏ x ∈ m.support, W x.1 x.2 ^ m x)
                ring
              have hpolyT_eq0 : polyT = 0 := Polynomial.eq_zero_of_infinite_isRoot polyT
                ((Set.finite_singleton (0 : K)).infinite_compl.mono fun r hr ↦ hpolyT_zero r hr)
              have hcoeff_2d := congrArg (Polynomial.lcoeff K (2 * d)) hpolyT_eq0
              simp only [polyT, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
                map_zero] at hcoeff_2d
              have heq_sum : (∑ m ∈ P.support with m.degree = d,
                  P.coeff m * ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) = 0 := by
                rw [← hcoeff_2d, Finset.sum_filter]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finsupp.single_apply]
                split_ifs with h₁ h₂
                · rfl
                · exfalso; exact h₂ (by omega)
                · exfalso; exact h₁ (by omega)
                · rfl
              rw [heq_sum, mul_zero]
            · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
                (Polynomial.X ^ 2 - Polynomial.C (W i₀ j₀))
                (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
              have ht_sq : t ^ 2 = W i₀ j₀ := by simpa [sub_eq_zero] using ht
              have ht_ne : t ≠ 0 := by
                intro ht0; rw [ht0] at ht_sq; norm_num at ht_sq; exact hW0 ht_sq.symm
              have hW_scaled : Matrix.uncurryLinearEquiv K n ((W i₀ j₀)⁻¹ • W) ∈
                  Matrix.uncurryLinearEquiv K n '' Matrix.congruenceOrbit M := by
                refine ⟨(W i₀ j₀)⁻¹ • W,
                  ⟨Units.mk0 t⁻¹ (inv_ne_zero ht_ne) • transposeGL uB, ?_⟩, rfl⟩
                ext i j
                have hmat : ((Units.mk0 t⁻¹ (inv_ne_zero ht_ne) • transposeGL uB).val * M *
                    (Units.mk0 t⁻¹ (inv_ne_zero ht_ne) • transposeGL uB).valᵀ) =
                    (W i₀ j₀)⁻¹ • W := by
                  have hv :
                      (Units.mk0 t⁻¹ (inv_ne_zero ht_ne) • transposeGL uB).val = t⁻¹ • Bᵀ := rfl
                  rw [hv, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
                    Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_inv_rev, ← sq, ht_sq]
                exact congrFun (congrFun hmat i) j
              have hvan := hP _ hW_scaled
              rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hvan
              have hrel : (∑ m ∈ P.support, P.coeff m * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                  W i₀ j₀ ^ (d - m.degree)) =
                  W i₀ j₀ ^ d * (∑ m ∈ P.support, P.coeff m *
                    ∏ ij ∈ m.support, (((W i₀ j₀)⁻¹ • W) ij.1 ij.2) ^ m ij) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                have hm_le : m.degree ≤ d := MvPolynomial.le_totalDegree hm
                simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
                rw [Finset.prod_pow_eq_pow_sum, inv_pow]
                change (P.coeff m * ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                    W i₀ j₀ ^ (d - m.degree) =
                  W i₀ j₀ ^ d * (P.coeff m * ((W i₀ j₀ ^ m.degree)⁻¹ *
                    ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij))
                have hpow_cancel : W i₀ j₀ ^ d * ((W i₀ j₀ ^ m.degree)⁻¹ *
                    ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) =
                    (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) * W i₀ j₀ ^ (d - m.degree) := by
                  have hsplit : W i₀ j₀ ^ d = W i₀ j₀ ^ m.degree * W i₀ j₀ ^ (d - m.degree) := by
                    rw [← pow_add, Nat.add_sub_of_le hm_le]
                  rw [hsplit]
                  have hne_pow : W i₀ j₀ ^ m.degree ≠ 0 := pow_ne_zero _ hW0
                  field_simp [hne_pow]
                calc
                  (P.coeff m * ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) * W i₀ j₀ ^ (d - m.degree)
                      = P.coeff m * ((∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                          W i₀ j₀ ^ (d - m.degree)) := by ring
                  _ = P.coeff m * (W i₀ j₀ ^ d * ((W i₀ j₀ ^ m.degree)⁻¹ *
                        ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij)) := by rw [← hpow_cancel]
                  _ = W i₀ j₀ ^ d * (P.coeff m * ((W i₀ j₀ ^ m.degree)⁻¹ *
                        ∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij)) := by ring
              have hsum0 : (∑ m ∈ P.support, P.coeff m * (∏ ij ∈ m.support, W ij.1 ij.2 ^ m ij) *
                  W i₀ j₀ ^ (d - m.degree)) = 0 := by
                rw [hrel]
                change W i₀ j₀ ^ d * (∑ d ∈ P.support, algebraMap K K (P.coeff d) *
                    ∏ i ∈ d.support,
                      ((Matrix.uncurryLinearEquiv K n ((W i₀ j₀)⁻¹ • W)) i) ^ d i) = 0
                rw [hvan, mul_zero]
              rw [hsum0, mul_zero]
        rw [degeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff] at hdeg'
        have hQN' := hdeg' Q hQ_vanish
        rw [haeval_Q] at hQN'
        have hp0_eq : p₀ = emb (i₀, j₀) := rfl
        have hN'_entry (i j : Fin n) :
            heisenbergStructOfMatrix N' (emb (i, j)) = N' i j :=
          heisenbergStructOfMatrix_castSucc_castSucc_last N' i j
        rw [hp0_eq] at hQN'
        simp_rw [hN'_entry, hR1, one_pow, mul_one] at hQN'
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
        exact hQN'
  · intro hdeg
    rw [degeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]
    intro P hP
    let Q : MvPolynomial (Fin n × Fin n) K :=
      MvPolynomial.aeval
        (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦
          if h1 : p.1.1 < n then
            if h2 : p.2.1.1 < n then
              if p.2.2 = Fin.last n then MvPolynomial.X (⟨p.1.1, h1⟩, ⟨p.2.1.1, h2⟩) else 0
            else 0
          else 0) P
    have haeval_Q (X : Matrix (Fin n) (Fin n) K) :
        MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ X ij.1 ij.2) Q =
          MvPolynomial.aeval (heisenbergStructOfMatrix X) P := by
      have hcomp := congrArg (· P)
        (MvPolynomial.comp_aeval (R := K)
          (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦
            if h1 : p.1.1 < n then
              if h2 : p.2.1.1 < n then
                if p.2.2 = Fin.last n then MvPolynomial.X (⟨p.1.1, h1⟩, ⟨p.2.1.1, h2⟩) else 0
              else 0
            else 0)
          (MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ X ij.1 ij.2)))
      simp only [AlgHom.comp_apply] at hcomp
      refine (show MvPolynomial.aeval (fun ij ↦ X ij.1 ij.2) Q = _ from hcomp).trans ?_
      congr 1; ext p; rcases p with ⟨a, b, k⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · simp
        · refine Fin.lastCases ?_ (fun r ↦ ?_) k
          · simp [i.isLt, j.isLt]
          · simp [Fin.castSucc_ne_last r]
    rw [← haeval_Q N]
    rw [Matrix.congruenceDegeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff] at hdeg
    refine hdeg Q fun X hX ↦ ?_
    rcases hX with ⟨Xm, hXm, rfl⟩
    change MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ Xm ij.1 ij.2) Q = 0
    rw [haeval_Q Xm]
    apply hP
    rw [mem_orbit_iff]
    exact (isomorphic_heisenbergStructOfMatrix_iff M Xm).mpr hXm

end DegenerationBridge

end Papers.arxiv_2406_07557
