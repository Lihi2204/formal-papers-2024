module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Yu Tian, Renaud
   Lambiotte, "Strong and Weak Random Walks on Signed Networks", arXiv:2406.08034 (v1),
   https://arxiv.org/abs/2406.08034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08034.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Strong Random Walks and Signed Similarity Kernels

Formalizes Sections III–IV of Babul, Tian, and Lambiotte (`arXiv:2406.08034v1`) under standard
Lean axioms: strong-walk decoupling, $2|V| \times 2|V|$ walk matrices $(A, T)$, characteristic
polynomial $\chi_T = \chi_{T_s}\chi_{T_u}$, expected walk length $1/(1-p_s)$, and strong RWR
kernels $\kappa_+, \kappa_-, S = \kappa_+ - \kappa_-$.

## Main declarations

* `strongWalkStep`, `strongWalkStep_add`, `strongWalkStep_sub`: single-step strong-walk dynamics.
* `strongAdj`, `strongTrans`, `strongChangeMat`, `strongChangeInv`, `det_finTwo_strongChange`,
  `charpoly_strongTrans_eq`, `strongTrans_pow`: $2|V|\times 2|V|$ matrices, similarity,
  determinant of the $2 \times 2$ change-of-variables matrix, and powers (Sec. III, Eqs. 6–16).
* `hasSum_strongWalkLength`, `tsum_strongWalkLength`, `sum_resolvent_strongTrans_row_eq`:
  expected walk length $1/(1-p_s)$ (Sec. III.B).
* `strongRwrIter`, `strongRwrStationary`, `strongPosSimilarity`, `strongNegSimilarity`,
  `strongSignedSimilarity`, `strongSymmSignedSimilarity`,
  `strongSignedSimilarity_eq_signedResolvent`,
  `degMat_mul_strongPos_add_strongNeg_eq_unsignedRwrKernel`,
  `strongBalanced_signedSimilarity_sign_of_simpleGraph`: strong RWR (Sec. IV, Eqs. 17–18).

## Source correspondence

* `main-new.tex`, Sec. III (lines 138–205), Eqs. (6)–(16): `strongWalkStep` through
  `sum_resolvent_strongTrans_row_eq`.
* `main-new.tex`, Sec. IV (lines 208–237), Eqs. (17)–(18): `strongRwrIter` through
  `strongBalanced_signedSimilarity_sign_of_simpleGraph`.
-/

public section

open Filter Matrix ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2406_08034

section StrongWalkDynamics

variable {V : Type*} [Fintype V]

/-- Single-step strong random walk update `(n_+(t+1), n_-(t+1))`. -/
noncomputable def strongWalkStep (Apos Aneg : Matrix V V ℝ) (nPos nNeg : V → ℝ) :
    (V → ℝ) × (V → ℝ) :=
  (nPos ᵥ* posTrans Apos Aneg + nNeg ᵥ* negTrans Apos Aneg,
    nNeg ᵥ* posTrans Apos Aneg + nPos ᵥ* negTrans Apos Aneg)

/-- Definitional formula for `strongWalkStep`. -/
lemma strongWalkStep_def (Apos Aneg : Matrix V V ℝ) (nPos nNeg : V → ℝ) :
    strongWalkStep Apos Aneg nPos nNeg =
      (nPos ᵥ* posTrans Apos Aneg + nNeg ᵥ* negTrans Apos Aneg,
        nNeg ᵥ* posTrans Apos Aneg + nPos ᵥ* negTrans Apos Aneg) := by rfl

/-- Positive-walker component of `strongWalkStep`. -/
@[simp, grind =] lemma strongWalkStep_fst (Apos Aneg : Matrix V V ℝ) (nPos nNeg : V → ℝ) :
    (strongWalkStep Apos Aneg nPos nNeg).1 =
      nPos ᵥ* posTrans Apos Aneg + nNeg ᵥ* negTrans Apos Aneg := by rfl

/-- Negative-walker component of `strongWalkStep`. -/
@[simp, grind =] lemma strongWalkStep_snd (Apos Aneg : Matrix V V ℝ) (nPos nNeg : V → ℝ) :
    (strongWalkStep Apos Aneg nPos nNeg).2 =
      nNeg ᵥ* posTrans Apos Aneg + nPos ᵥ* negTrans Apos Aneg := by rfl

/-- Total walker density $n(t) = n_+(t) + n_-(t)$ evolves under $T_u = T_+ + T_-$. -/
theorem strongWalkStep_add (Apos Aneg : Matrix V V ℝ) (nPos nNeg : V → ℝ) :
    (strongWalkStep Apos Aneg nPos nNeg).1 + (strongWalkStep Apos Aneg nPos nNeg).2 =
      (nPos + nNeg) ᵥ* unsignedTrans Apos Aneg := by
  ext j
  simp only [strongWalkStep_fst, strongWalkStep_snd, Pi.add_apply, Matrix.vecMul, dotProduct,
    unsignedTrans_apply, posTrans_apply, negTrans_apply, unsignedAdj_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Signed walker charge $\Delta(t) = n_+(t) - n_-(t)$ evolves under $T_s = T_+ - T_-$. -/
theorem strongWalkStep_sub (Apos Aneg : Matrix V V ℝ) (nPos nNeg : V → ℝ) :
    (strongWalkStep Apos Aneg nPos nNeg).1 - (strongWalkStep Apos Aneg nPos nNeg).2 =
      (nPos - nNeg) ᵥ* signedTrans Apos Aneg := by
  ext j
  simp only [strongWalkStep_fst, strongWalkStep_snd, Pi.sub_apply, Pi.add_apply, Matrix.vecMul,
    dotProduct, signedTrans_apply, posTrans_apply, negTrans_apply, signedAdj_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end StrongWalkDynamics

section EnlargedWalk

variable {V : Type*}

/-- Enlarged $2|V| \times 2|V|$ adjacency matrix
$A = \begin{pmatrix} A_+ & A_- \\ A_- & A_+ \end{pmatrix}$ on $V \oplus V$. -/
def strongAdj (Apos Aneg : Matrix V V ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks Apos Aneg Aneg Apos

/-- Definitional formula for `strongAdj`. -/
lemma strongAdj_def (Apos Aneg : Matrix V V ℝ) :
    strongAdj Apos Aneg = Matrix.fromBlocks Apos Aneg Aneg Apos := by rfl

/-- Upper-left (`inl`, `inl`) entry of `strongAdj`. -/
@[simp, grind =] lemma strongAdj_apply_inl_inl (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongAdj Apos Aneg (Sum.inl i) (Sum.inl j) = Apos i j := by rfl

/-- Upper-right (`inl`, `inr`) entry of `strongAdj`. -/
@[simp, grind =] lemma strongAdj_apply_inl_inr (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongAdj Apos Aneg (Sum.inl i) (Sum.inr j) = Aneg i j := by rfl

/-- Lower-left (`inr`, `inl`) entry of `strongAdj`. -/
@[simp, grind =] lemma strongAdj_apply_inr_inl (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongAdj Apos Aneg (Sum.inr i) (Sum.inl j) = Aneg i j := by rfl

/-- Lower-right (`inr`, `inr`) entry of `strongAdj`. -/
@[simp, grind =] lemma strongAdj_apply_inr_inr (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongAdj Apos Aneg (Sum.inr i) (Sum.inr j) = Apos i j := by rfl

/-- `strongAdj Apos Aneg` is symmetric whenever `Apos` and `Aneg` are symmetric. -/
theorem strongAdj_isSymm {Apos Aneg : Matrix V V ℝ} (hpos : Apos.IsSymm) (hneg : Aneg.IsSymm) :
    (strongAdj Apos Aneg).IsSymm := by
  rw [Matrix.IsSymm, strongAdj_def, Matrix.fromBlocks_transpose, hpos.eq, hneg.eq]

/-- Every row sum of `strongAdj Apos Aneg` equals `nodeDeg Apos Aneg`. -/
theorem strongAdj_rowSum_eq_nodeDeg [Fintype V] (Apos Aneg : Matrix V V ℝ) (a : V ⊕ V) :
    ∑ b : V ⊕ V, strongAdj Apos Aneg a b = Sum.elim (nodeDeg Apos Aneg) (nodeDeg Apos Aneg) a := by
  rcases a with i | i <;>
    simp [Fintype.sum_sum_type, nodeDeg_def, Finset.sum_add_distrib, add_comm]

/-- Enlarged $2|V| \times 2|V|$ strong-walk transition matrix
$T = \begin{pmatrix} T_+ & T_- \\ T_- & T_+ \end{pmatrix}$ on $V \oplus V$. -/
noncomputable def strongTrans [Fintype V] (Apos Aneg : Matrix V V ℝ) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks (posTrans Apos Aneg) (negTrans Apos Aneg)
    (negTrans Apos Aneg) (posTrans Apos Aneg)

/-- Definitional formula for `strongTrans`. -/
lemma strongTrans_def [Fintype V] (Apos Aneg : Matrix V V ℝ) :
    strongTrans Apos Aneg =
      Matrix.fromBlocks (posTrans Apos Aneg) (negTrans Apos Aneg)
        (negTrans Apos Aneg) (posTrans Apos Aneg) := by rfl

/-- Upper-left (`inl`, `inl`) entry of `strongTrans`. -/
@[simp, grind =] lemma strongTrans_apply_inl_inl [Fintype V] (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongTrans Apos Aneg (Sum.inl i) (Sum.inl j) = posTrans Apos Aneg i j := by rfl

/-- Upper-right (`inl`, `inr`) entry of `strongTrans`. -/
@[simp, grind =] lemma strongTrans_apply_inl_inr [Fintype V] (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongTrans Apos Aneg (Sum.inl i) (Sum.inr j) = negTrans Apos Aneg i j := by rfl

/-- Lower-left (`inr`, `inl`) entry of `strongTrans`. -/
@[simp, grind =] lemma strongTrans_apply_inr_inl [Fintype V] (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongTrans Apos Aneg (Sum.inr i) (Sum.inl j) = negTrans Apos Aneg i j := by rfl

/-- Lower-right (`inr`, `inr`) entry of `strongTrans`. -/
@[simp, grind =] lemma strongTrans_apply_inr_inr [Fintype V] (Apos Aneg : Matrix V V ℝ) (i j : V) :
    strongTrans Apos Aneg (Sum.inr i) (Sum.inr j) = posTrans Apos Aneg i j := by rfl

/-- Degree-matrix normalization $T = \mathrm{diag}(K, K)^{-1} A$ when node degrees are nonzero. -/
theorem strongTrans_eq_inv_degMat_mul_strongAdj [Fintype V] [DecidableEq V]
    {Apos Aneg : Matrix V V ℝ} (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    strongTrans Apos Aneg =
      (Matrix.fromBlocks (degMat Apos Aneg) 0 0 (degMat Apos Aneg))⁻¹ * strongAdj Apos Aneg := by
  have hinv : (Matrix.fromBlocks (degMat Apos Aneg) 0 0 (degMat Apos Aneg))⁻¹ =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ (nodeDeg Apos Aneg i)⁻¹) 0 0
        (Matrix.diagonal fun i ↦ (nodeDeg Apos Aneg i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      simp [degMat_def, Matrix.diagonal_mul_diagonal, hk, Matrix.one_apply]
  rw [hinv, strongTrans_def, strongAdj_def, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_mul, div_eq_inv_mul]

/-- Right multiplication of `Sum.elim nPos nNeg` by `strongTrans` matches `strongWalkStep`. -/
theorem sumElim_vecMul_strongTrans [Fintype V] (Apos Aneg : Matrix V V ℝ) (nPos nNeg : V → ℝ) :
    Sum.elim nPos nNeg ᵥ* strongTrans Apos Aneg =
      Sum.elim (strongWalkStep Apos Aneg nPos nNeg).1
        (strongWalkStep Apos Aneg nPos nNeg).2 := by
  ext (j | j) <;> simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, add_comm]

/-- When $A_+, A_- \ge 0$ and all degrees are positive, `strongTrans` is row-stochastic. -/
theorem isStochasticMatrix_strongTrans [Fintype V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    IsStochasticMatrix (strongTrans Apos Aneg) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rcases a with i | i <;> rcases b with j | j <;> simp [div_nonneg, hpos, hneg, le_of_lt (hk _)]
  · rcases a with i | i <;>
      simp only [Fintype.sum_sum_type, strongTrans_apply_inl_inl, strongTrans_apply_inl_inr,
        strongTrans_apply_inr_inl, strongTrans_apply_inr_inr, posTrans_apply, negTrans_apply,
        ← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
    · rw [← nodeDeg_def]; exact div_self (ne_of_gt (hk i))
    · simp_rw [add_comm (Aneg i _), ← nodeDeg_def]; exact div_self (ne_of_gt (hk i))

/-- Change-of-variables matrix $J = \begin{pmatrix} I & I \\ -I & I \end{pmatrix}$. -/
def strongChangeMat [DecidableEq V] : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks 1 1 (-1) 1

/-- Definitional formula for `strongChangeMat`. -/
lemma strongChangeMat_def [DecidableEq V] :
    (strongChangeMat : Matrix (V ⊕ V) (V ⊕ V) ℝ) = Matrix.fromBlocks 1 1 (-1) 1 := by rfl

/-- Upper-left (`inl`, `inl`) entry of `strongChangeMat`. -/
@[simp, grind =] lemma strongChangeMat_apply_inl_inl [DecidableEq V] (i j : V) :
    strongChangeMat (Sum.inl i) (Sum.inl j) = if i = j then (1 : ℝ) else 0 := by
  simp [strongChangeMat_def, Matrix.one_apply]

/-- Upper-right (`inl`, `inr`) entry of `strongChangeMat`. -/
@[simp, grind =] lemma strongChangeMat_apply_inl_inr [DecidableEq V] (i j : V) :
    strongChangeMat (Sum.inl i) (Sum.inr j) = if i = j then (1 : ℝ) else 0 := by
  simp [strongChangeMat_def, Matrix.one_apply]

/-- Lower-left (`inr`, `inl`) entry of `strongChangeMat`. -/
@[simp, grind =] lemma strongChangeMat_apply_inr_inl [DecidableEq V] (i j : V) :
    strongChangeMat (Sum.inr i) (Sum.inl j) = if i = j then (-1 : ℝ) else 0 := by
  by_cases h : i = j <;> simp [strongChangeMat_def, h]

/-- Lower-right (`inr`, `inr`) entry of `strongChangeMat`. -/
@[simp, grind =] lemma strongChangeMat_apply_inr_inr [DecidableEq V] (i j : V) :
    strongChangeMat (Sum.inr i) (Sum.inr j) = if i = j then (1 : ℝ) else 0 := by
  simp [strongChangeMat_def, Matrix.one_apply]

/-- Variable transformation $(n_+, n_-) J = (n_+ - n_-, n_+ + n_-)$. -/
theorem sumElim_vecMul_strongChangeMat [Fintype V] [DecidableEq V] (nPos nNeg : V → ℝ) :
    Sum.elim nPos nNeg ᵥ* strongChangeMat = Sum.elim (nPos - nNeg) (nPos + nNeg) := by
  ext (j | j) <;> simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Inverse matrix $J^{-1} = \frac{1}{2} \begin{pmatrix} I & -I \\ I & I \end{pmatrix}$. -/
noncomputable def strongChangeInv [DecidableEq V] : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  ((1 / 2 : ℝ)) • Matrix.fromBlocks 1 (-1) 1 1

/-- Definitional formula for `strongChangeInv`. -/
lemma strongChangeInv_def [DecidableEq V] :
    (strongChangeInv : Matrix (V ⊕ V) (V ⊕ V) ℝ) =
      ((1 / 2 : ℝ)) • Matrix.fromBlocks 1 (-1) 1 1 := by rfl

/-- Upper-left (`inl`, `inl`) entry of `strongChangeInv`. -/
@[simp, grind =] lemma strongChangeInv_apply_inl_inl [DecidableEq V] (i j : V) :
    strongChangeInv (Sum.inl i) (Sum.inl j) = if i = j then (1 / 2 : ℝ) else 0 := by
  by_cases h : i = j <;> simp [strongChangeInv_def, h]

/-- Upper-right (`inl`, `inr`) entry of `strongChangeInv`. -/
@[simp, grind =] lemma strongChangeInv_apply_inl_inr [DecidableEq V] (i j : V) :
    strongChangeInv (Sum.inl i) (Sum.inr j) = if i = j then -(1 / 2 : ℝ) else 0 := by
  by_cases h : i = j <;> simp [strongChangeInv_def, h]

/-- Lower-left (`inr`, `inl`) entry of `strongChangeInv`. -/
@[simp, grind =] lemma strongChangeInv_apply_inr_inl [DecidableEq V] (i j : V) :
    strongChangeInv (Sum.inr i) (Sum.inl j) = if i = j then (1 / 2 : ℝ) else 0 := by
  by_cases h : i = j <;> simp [strongChangeInv_def, h]

/-- Lower-right (`inr`, `inr`) entry of `strongChangeInv`. -/
@[simp, grind =] lemma strongChangeInv_apply_inr_inr [DecidableEq V] (i j : V) :
    strongChangeInv (Sum.inr i) (Sum.inr j) = if i = j then (1 / 2 : ℝ) else 0 := by
  by_cases h : i = j <;> simp [strongChangeInv_def, h]

/-- Scalar $2 \times 2$ determinant $\det \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix} = 2$. -/
theorem det_finTwo_strongChange :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ℝ) else if j = 0 then -1 else 1).det = 2 := by
  simp [Matrix.det_fin_two]; norm_num

/-- Right inverse identity $J J^{-1} = I$ on $V \oplus V$. -/
theorem strongChangeMat_mul_strongChangeInv [Fintype V] [DecidableEq V] :
    strongChangeMat (V := V) * strongChangeInv = 1 := by
  rw [strongChangeMat_def, strongChangeInv_def, Matrix.mul_smul, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> norm_num

/-- Left inverse identity $J^{-1} J = I$ on $V \oplus V$. -/
theorem strongChangeInv_mul_strongChangeMat [Fintype V] [DecidableEq V] :
    strongChangeInv (V := V) * strongChangeMat = 1 := by
  rw [strongChangeMat_def, strongChangeInv_def, Matrix.smul_mul, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> norm_num

/-- Block diagonalization $J^{-1} T J = \begin{pmatrix} T_s & 0 \\ 0 & T_u \end{pmatrix}$. -/
theorem strongChangeInv_mul_strongTrans_mul_strongChangeMat [Fintype V] [DecidableEq V]
    (Apos Aneg : Matrix V V ℝ) :
    strongChangeInv * strongTrans Apos Aneg * strongChangeMat =
      Matrix.fromBlocks (signedTrans Apos Aneg) 0 0 (unsignedTrans Apos Aneg) := by
  rw [strongChangeInv_def, strongTrans_def, strongChangeMat_def, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [signedAdj_apply, unsignedAdj_apply] <;> ring

/-- Characteristic polynomial factorization $\chi_T(t) = \chi_{T_s}(t)\,\chi_{T_u}(t)$. -/
theorem charpoly_strongTrans_eq [Fintype V] [DecidableEq V] (Apos Aneg : Matrix V V ℝ) :
    (strongTrans Apos Aneg).charpoly =
      (signedTrans Apos Aneg).charpoly * (unsignedTrans Apos Aneg).charpoly := by
  have hsim : (strongChangeInv * strongTrans Apos Aneg * strongChangeMat).charpoly =
      (strongTrans Apos Aneg).charpoly := by
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      strongChangeMat_mul_strongChangeInv, Matrix.mul_one]
  rw [← hsim, strongChangeInv_mul_strongTrans_mul_strongChangeMat,
    Matrix.charpoly_fromBlocks_zero₁₂]

/-- Block diagonalization $J^{-1} T^n J = \mathrm{diag}(T_s^n, T_u^n)$ for $n \in \mathbb{N}$. -/
theorem strongChangeInv_mul_strongTrans_pow_mul_strongChangeMat [Fintype V] [DecidableEq V]
    (Apos Aneg : Matrix V V ℝ) :
    ∀ n : ℕ, strongChangeInv * strongTrans Apos Aneg ^ n * strongChangeMat =
      Matrix.fromBlocks (signedTrans Apos Aneg ^ n) 0 0 (unsignedTrans Apos Aneg ^ n)
  | 0 => by
    rw [pow_zero, pow_zero, pow_zero, Matrix.mul_one, strongChangeInv_mul_strongChangeMat,
      Matrix.fromBlocks_one]
  | n + 1 => by
    have ih := strongChangeInv_mul_strongTrans_pow_mul_strongChangeMat Apos Aneg n
    have hb := strongChangeInv_mul_strongTrans_mul_strongChangeMat Apos Aneg
    have hmul : strongChangeInv * strongTrans Apos Aneg ^ (n + 1) * strongChangeMat =
        (strongChangeInv * strongTrans Apos Aneg ^ n * strongChangeMat) *
          (strongChangeInv * strongTrans Apos Aneg * strongChangeMat) := by
      simp only [pow_succ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc strongChangeMat, strongChangeMat_mul_strongChangeInv, Matrix.one_mul]
    rw [hmul, ih, hb, Matrix.fromBlocks_multiply]; simp [← pow_succ]

/-- Closed-form $T^n = \frac{1}{2}\begin{pmatrix} T_u^n + T_s^n & T_u^n - T_s^n \\
T_u^n - T_s^n & T_u^n + T_s^n \end{pmatrix}$. -/
theorem strongTrans_pow [Fintype V] [DecidableEq V] (Apos Aneg : Matrix V V ℝ) (n : ℕ) :
    strongTrans Apos Aneg ^ n =
      ((1 / 2 : ℝ)) • Matrix.fromBlocks
        (unsignedTrans Apos Aneg ^ n + signedTrans Apos Aneg ^ n)
        (unsignedTrans Apos Aneg ^ n - signedTrans Apos Aneg ^ n)
        (unsignedTrans Apos Aneg ^ n - signedTrans Apos Aneg ^ n)
        (unsignedTrans Apos Aneg ^ n + signedTrans Apos Aneg ^ n) := by
  have hconj : strongTrans Apos Aneg ^ n = strongChangeMat *
      (strongChangeInv * strongTrans Apos Aneg ^ n * strongChangeMat) * strongChangeInv := by
    simp only [Matrix.mul_assoc, strongChangeMat_mul_strongChangeInv, Matrix.mul_one]
    rw [← Matrix.mul_assoc strongChangeMat, strongChangeMat_mul_strongChangeInv, Matrix.one_mul]
  rw [hconj, strongChangeInv_mul_strongTrans_pow_mul_strongChangeMat, strongChangeMat_def,
    strongChangeInv_def, Matrix.mul_smul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp <;> ring

end EnlargedWalk

section WalkLengths

/-- Walk-length series $\sum_{k=0}^\infty (k + 1) p_s^k (1 - p_s) = (1 - p_s)^{-1}$. -/
theorem hasSum_strongWalkLength {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (p_s ^ k * (1 - p_s))) (1 / (1 - p_s)) := by
  have hmul := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (by rwa [Real.norm_of_nonneg hp₀])).mul_right (1 - p_s)
  rw [show 1 / (1 - p_s) ^ (1 + 1) * (1 - p_s) = 1 / (1 - p_s) by
    field_simp [sub_ne_zero.mpr (ne_of_gt hp₁)]] at hmul
  exact hmul.congr_fun fun k ↦ by
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]; ring

/-- Expected walk length $\frac{p_s}{1 - p_s} + 1 = \frac{1}{1 - p_s}$ for $0 \le p_s < 1$. -/
theorem tsum_strongWalkLength {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (p_s ^ k * (1 - p_s))) = p_s / (1 - p_s) + 1 ∧
      p_s / (1 - p_s) + 1 = 1 / (1 - p_s) := by
  have hsplit : p_s / (1 - p_s) + 1 = 1 / (1 - p_s) := by
    field_simp [sub_ne_zero.mpr (ne_of_gt hp₁)]; ring
  exact ⟨(hasSum_strongWalkLength hp₀ hp₁).tsum_eq.trans hsplit.symm, hsplit⟩

end WalkLengths

section StrongRWR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Iterative strong RWR state $\mathbf{u}_k$ on $V \oplus V$ pinned at positive node `i`. -/
noncomputable def strongRwrIter (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i : V) :
    ℕ → (V ⊕ V → ℝ)
  | 0 => Pi.single (Sum.inl i) (1 : ℝ)
  | k + 1 => (1 - p_s) • Pi.single (Sum.inl i) (1 : ℝ) +
      p_s • (strongRwrIter Apos Aneg p_s i k ᵥ* strongTrans Apos Aneg)

/-- Initial state $\mathbf{u}_0 = \mathbf{e}_{\mathrm{inl}\, i}$ of `strongRwrIter`. -/
@[simp, grind =] lemma strongRwrIter_zero (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i : V) :
    strongRwrIter Apos Aneg p_s i 0 = Pi.single (Sum.inl i) (1 : ℝ) := by rfl

/-- Single-step recurrence for `strongRwrIter`. -/
@[simp, grind =] lemma strongRwrIter_succ (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i : V) (k : ℕ) :
    strongRwrIter Apos Aneg p_s i (k + 1) =
      (1 - p_s) • Pi.single (Sum.inl i) (1 : ℝ) +
        p_s • (strongRwrIter Apos Aneg p_s i k ᵥ* strongTrans Apos Aneg) := by rfl

/-- Stationary strong RWR distribution
$\mathbf{n}_i = (1 - p_s)\mathbf{e}_{\mathrm{inl}\, i}(I - p_s T)^{-1}$ on $V \oplus V$. -/
noncomputable def strongRwrStationary (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i : V) : V ⊕ V → ℝ :=
  (1 - p_s) • (Pi.single (Sum.inl i) (1 : ℝ) ᵥ* (1 - p_s • strongTrans Apos Aneg)⁻¹)

/-- Definitional formula for `strongRwrStationary`. -/
lemma strongRwrStationary_def (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i : V) :
    strongRwrStationary Apos Aneg p_s i =
      (1 - p_s) • (Pi.single (Sum.inl i) (1 : ℝ) ᵥ* (1 - p_s • strongTrans Apos Aneg)⁻¹) := by rfl

/-- Entrywise evaluation of `strongRwrStationary`. -/
@[simp, grind =]
lemma strongRwrStationary_apply (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i : V) (y : V ⊕ V) :
    strongRwrStationary Apos Aneg p_s i y =
      (1 - p_s) * ((1 - p_s • strongTrans Apos Aneg)⁻¹ (Sum.inl i) y) := by
  simp [strongRwrStationary_def]

/-- Positive-walk similarity matrix $\kappa_+$ from the $\mathrm{inl}$ block of $\mathbf{n}_i$. -/
noncomputable def strongPosSimilarity (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ strongRwrStationary Apos Aneg p_s i (Sum.inl j)

/-- Definitional formula for `strongPosSimilarity`. -/
lemma strongPosSimilarity_def (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) :
    strongPosSimilarity Apos Aneg p_s =
      Matrix.of fun i j ↦ strongRwrStationary Apos Aneg p_s i (Sum.inl j) := by rfl

/-- Entrywise evaluation of `strongPosSimilarity`. -/
@[simp, grind =] lemma strongPosSimilarity_apply (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i j : V) :
    strongPosSimilarity Apos Aneg p_s i j =
      strongRwrStationary Apos Aneg p_s i (Sum.inl j) := by rfl

/-- Negative-walk matrix $\kappa_-$ from the $\mathrm{inr}$ block of $\mathbf{n}_i$. -/
noncomputable def strongNegSimilarity (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ strongRwrStationary Apos Aneg p_s i (Sum.inr j)

/-- Definitional formula for `strongNegSimilarity`. -/
lemma strongNegSimilarity_def (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) :
    strongNegSimilarity Apos Aneg p_s =
      Matrix.of fun i j ↦ strongRwrStationary Apos Aneg p_s i (Sum.inr j) := by rfl

/-- Entrywise evaluation of `strongNegSimilarity`. -/
@[simp, grind =] lemma strongNegSimilarity_apply (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i j : V) :
    strongNegSimilarity Apos Aneg p_s i j =
      strongRwrStationary Apos Aneg p_s i (Sum.inr j) := by rfl

/-- Signed similarity matrix $S = \kappa_+ - \kappa_-$. -/
noncomputable def strongSignedSimilarity (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) : Matrix V V ℝ :=
  strongPosSimilarity Apos Aneg p_s - strongNegSimilarity Apos Aneg p_s

/-- Definitional formula for `strongSignedSimilarity`. -/
lemma strongSignedSimilarity_def (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) :
    strongSignedSimilarity Apos Aneg p_s =
      strongPosSimilarity Apos Aneg p_s - strongNegSimilarity Apos Aneg p_s := by rfl

/-- Entrywise evaluation of `strongSignedSimilarity`. -/
@[simp, grind =]
lemma strongSignedSimilarity_apply (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i j : V) :
    strongSignedSimilarity Apos Aneg p_s i j =
      strongPosSimilarity Apos Aneg p_s i j - strongNegSimilarity Apos Aneg p_s i j := by rfl

/-- Symmetrized signed similarity kernel $S_{\mathrm{sym}} = S + S^{\mathsf{T}}$. -/
noncomputable def strongSymmSignedSimilarity (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) : Matrix V V ℝ :=
  strongSignedSimilarity Apos Aneg p_s + (strongSignedSimilarity Apos Aneg p_s)ᵀ

/-- Definitional formula for `strongSymmSignedSimilarity`. -/
lemma strongSymmSignedSimilarity_def (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) :
    strongSymmSignedSimilarity Apos Aneg p_s =
      strongSignedSimilarity Apos Aneg p_s + (strongSignedSimilarity Apos Aneg p_s)ᵀ := by rfl

/-- Entrywise evaluation of `strongSymmSignedSimilarity`. -/
@[simp, grind =]
lemma strongSymmSignedSimilarity_apply (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) (i j : V) :
    strongSymmSignedSimilarity Apos Aneg p_s i j =
      strongSignedSimilarity Apos Aneg p_s i j +
        strongSignedSimilarity Apos Aneg p_s j i := by rfl

/-- The symmetrized signed similarity kernel $S + S^{\mathsf{T}}$ is symmetric. -/
theorem strongSymmSignedSimilarity_isSymm (Apos Aneg : Matrix V V ℝ) (p_s : ℝ) :
    (strongSymmSignedSimilarity Apos Aneg p_s).IsSymm := by
  ext i j; simp [add_comm]

/-- Fixed-point equation for the stationary strong RWR state $\mathbf{n}_i$. -/
theorem strongRwrStationary_fixedPoint {Apos Aneg : Matrix V V ℝ}
    (hT : IsStochasticMatrix (strongTrans Apos Aneg))
    {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) (i : V) :
    strongRwrStationary Apos Aneg p_s i =
      (1 - p_s) • Pi.single (Sum.inl i) (1 : ℝ) +
        p_s • (strongRwrStationary Apos Aneg p_s i ᵥ* strongTrans Apos Aneg) := by
  let M := strongTrans Apos Aneg
  have hM : M.IsRowSubstochastic := isRowSubstochastic_of_isStochasticMatrix hT
  have hinv : (1 - p_s • M)⁻¹ * (1 - p_s • M) = 1 := by
    rw [inv_one_sub_smul_eq_neumannSeries hM hp₀ hp₁]
    exact mul_eq_one_comm.mp (one_sub_smul_mul_neumannSeries hM hp₀ hp₁)
  have hsplit : (1 - p_s • M)⁻¹ = 1 + p_s • ((1 - p_s • M)⁻¹ * M) := by
    calc (1 - p_s • M)⁻¹ = (1 - p_s • M)⁻¹ * (1 - p_s • M + p_s • M) := by simp
      _ = 1 + p_s • ((1 - p_s • M)⁻¹ * M) := by rw [Matrix.mul_add, hinv, Matrix.mul_smul]
  simp only [strongRwrStationary_def]
  conv_lhs =>
    change (1 - p_s) • (Pi.single (Sum.inl i) (1 : ℝ) ᵥ* (1 - p_s • M)⁻¹)
    rw [hsplit]
  simp [M, Matrix.vecMul_add, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, smul_add, smul_smul,
    mul_comm, Matrix.smul_vecMul]

/-- Error propagation $\mathbf{u}_k - \mathbf{n}_i = p_s^k ((\mathbf{u}_0 - \mathbf{n}_i) T^k)$. -/
theorem strongRwrIter_sub_strongRwrStationary {Apos Aneg : Matrix V V ℝ}
    (hT : IsStochasticMatrix (strongTrans Apos Aneg))
    {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) (i : V) :
    ∀ k : ℕ, strongRwrIter Apos Aneg p_s i k - strongRwrStationary Apos Aneg p_s i =
      p_s ^ k • ((strongRwrIter Apos Aneg p_s i 0 - strongRwrStationary Apos Aneg p_s i) ᵥ*
        strongTrans Apos Aneg ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := strongRwrIter_sub_strongRwrStationary hT hp₀ hp₁ i k
    conv_lhs => rw [strongRwrIter_succ, strongRwrStationary_fixedPoint hT hp₀ hp₁ i]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_vecMul, ih, Matrix.smul_vecMul,
      smul_smul, ← pow_succ', Matrix.vecMul_vecMul, ← pow_succ]

/-- Geometric convergence $\lim_{k \to \infty} \mathbf{u}_k = \mathbf{n}_i$ for $0 \le p_s < 1$. -/
theorem strongRwrIter_tendsto_strongRwrStationary {Apos Aneg : Matrix V V ℝ}
    (hT : IsStochasticMatrix (strongTrans Apos Aneg))
    {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) (i : V) :
    Tendsto (fun k ↦ strongRwrIter Apos Aneg p_s i k) atTop
      (nhds (strongRwrStationary Apos Aneg p_s i)) := by
  rw [tendsto_pi_nhds]; intro y; rw [← tendsto_sub_nhds_zero_iff]
  set d := strongRwrIter Apos Aneg p_s i 0 - strongRwrStationary Apos Aneg p_s i
  set C := ∑ x : V ⊕ V, |d x|
  have hsub := isRowSubstochastic_of_isStochasticMatrix hT
  have hbound : ∀ k : ℕ, |strongRwrIter Apos Aneg p_s i k y -
      strongRwrStationary Apos Aneg p_s i y| ≤ p_s ^ k * C := fun k ↦ by
    rw [← Pi.sub_apply, congrFun (strongRwrIter_sub_strongRwrStationary hT hp₀ hp₁ i k) y]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hp₀ k),
      Matrix.vecMul, dotProduct]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_nonneg hp₀ k)
    calc ∑ x : V ⊕ V, |d x * (strongTrans Apos Aneg ^ k) x y|
        ≤ ∑ x : V ⊕ V, |d x| * 1 := Finset.sum_le_sum fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg ((isStochasticMatrix_pow hT k).1 x y)]
          exact mul_le_mul_of_nonneg_left ((hsub.pow k).le_one x y) (abs_nonneg _)
      _ = C := by simp [C]
  have hlim0 : Tendsto (fun k : ℕ ↦ p_s ^ k * C) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp₀ hp₁).mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim0.neg) hlim0
    (fun k ↦ (abs_le.mp (hbound k)).1) (fun k ↦ (abs_le.mp (hbound k)).2)

private lemma abs_signedTrans_pow_le_unsignedTrans_pow {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 ≤ nodeDeg Apos Aneg i) :
    ∀ n : ℕ, ∀ i j : V, |(signedTrans Apos Aneg ^ n) i j| ≤ (unsignedTrans Apos Aneg ^ n) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
    have ih := abs_signedTrans_pow_le_unsignedTrans_pow hpos hneg hk n
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul]
    have h1 : |signedTrans Apos Aneg r j| ≤ unsignedTrans Apos Aneg r j := by
      simp only [signedTrans_apply, unsignedTrans_apply, signedAdj_apply, unsignedAdj_apply,
        abs_div, abs_of_nonneg (hk r)]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (hpos r j), abs_of_nonneg (hneg r j)])) (hk r)
    exact mul_le_mul (ih i r) h1 (abs_nonneg _) (le_trans (abs_nonneg _) (ih i r))

private lemma summable_signedTrans_neumann {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) (i j : V) :
    Summable fun n : ℕ ↦ p_s ^ n * (signedTrans Apos Aneg ^ n) i j := by
  refine Summable.of_norm_bounded (summable_neumannSeries_entry
    (isRowSubstochastic_of_isStochasticMatrix (isStochasticMatrix_unsignedTrans hpos hneg hk))
    hp₀ hp₁ i j) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hp₀ n)]
  exact mul_le_mul_of_nonneg_left
    (abs_signedTrans_pow_le_unsignedTrans_pow hpos hneg (fun r ↦ le_of_lt (hk r)) n i j)
    (pow_nonneg hp₀ n)

private lemma inv_one_sub_smul_signedTrans_eq_neumann {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    (1 - p_s • signedTrans Apos Aneg)⁻¹ = neumannSeries (signedTrans Apos Aneg) p_s := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  have hsum := summable_signedTrans_neumann hpos hneg hk hp₀ hp₁ i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    neumannSeries_apply]
  have htail : p_s * ∑ r, signedTrans Apos Aneg i r *
      (∑' n : ℕ, p_s ^ n * (signedTrans Apos Aneg ^ n) r j) =
      ∑' n : ℕ, p_s ^ (n + 1) * (signedTrans Apos Aneg ^ (n + 1)) i j := by
    rw [Finset.mul_sum]; simp_rw [← mul_assoc p_s, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum
      (fun r _ ↦ (summable_signedTrans_neumann hpos hneg hk hp₀ hp₁ r j).mul_left _)]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', pow_succ', Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htail, hsum.tsum_eq_zero_add]; simp [pow_zero]

private lemma strongPos_add_smul_strongNeg_apply {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1)
    (c : ℝ) (i j : V) :
    strongPosSimilarity Apos Aneg p_s i j + c * strongNegSimilarity Apos Aneg p_s i j =
      (1 - p_s) * ∑' n : ℕ, p_s ^ n *
        ((strongTrans Apos Aneg ^ n) (Sum.inl i) (Sum.inl j) +
          c * (strongTrans Apos Aneg ^ n) (Sum.inl i) (Sum.inr j)) := by
  have hsub :=
    isRowSubstochastic_of_isStochasticMatrix (isStochasticMatrix_strongTrans hpos hneg hk)
  simp only [strongPosSimilarity_apply, strongNegSimilarity_apply, strongRwrStationary_apply,
    inv_one_sub_smul_eq_neumannSeries hsub hp₀ hp₁, neumannSeries_apply]
  rw [← mul_assoc, mul_comm c, mul_assoc, ← mul_add, ← tsum_mul_left,
    ← (summable_neumannSeries_entry hsub hp₀ hp₁ (Sum.inl i) (Sum.inl j)).tsum_add
      ((summable_neumannSeries_entry hsub hp₀ hp₁ (Sum.inl i) (Sum.inr j)).mul_left c)]
  exact congrArg ((1 - p_s) * ·) (tsum_congr fun n ↦ by ring)

/-- Neumann-series identity $\kappa_+ - \kappa_- = (1 - p_s)\sum_{n=0}^\infty p_s^n T_s^n$. -/
theorem strongSignedSimilarity_eq_neumann {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    strongSignedSimilarity Apos Aneg p_s =
      (1 - p_s) • neumannSeries (signedTrans Apos Aneg) p_s := by
  ext i j
  rw [strongSignedSimilarity_apply, sub_eq_add_neg, ← neg_one_mul,
    strongPos_add_smul_strongNeg_apply hpos hneg hk hp₀ hp₁ (-1) i j]
  simp only [Matrix.smul_apply, smul_eq_mul, neumannSeries_apply]
  refine congrArg ((1 - p_s) * ·) (tsum_congr fun n ↦ ?_)
  simp only [strongTrans_pow, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.sub_apply]; ring

/-- Resolvent identity $\kappa_+ - \kappa_- = (1 - p_s)(I - p_s T_s)^{-1}$. -/
theorem strongSignedSimilarity_eq_signedResolvent {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    strongSignedSimilarity Apos Aneg p_s =
      (1 - p_s) • (1 - p_s • signedTrans Apos Aneg)⁻¹ := by
  rw [strongSignedSimilarity_eq_neumann hpos hneg hk hp₀ hp₁,
    inv_one_sub_smul_signedTrans_eq_neumann hpos hneg hk hp₀ hp₁]

/-- Unsigned sum identity $\kappa_+ + \kappa_- = (1 - p_s)(I - p_s T_u)^{-1}$. -/
theorem strongPosSimilarity_add_strongNegSimilarity {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    strongPosSimilarity Apos Aneg p_s + strongNegSimilarity Apos Aneg p_s =
      (1 - p_s) • (1 - p_s • unsignedTrans Apos Aneg)⁻¹ := by
  have hTu := isStochasticMatrix_unsignedTrans hpos hneg hk
  rw [inv_one_sub_smul_eq_neumannSeries (isRowSubstochastic_of_isStochasticMatrix hTu) hp₀ hp₁]
  ext i j
  rw [Matrix.add_apply, ← one_mul (strongNegSimilarity Apos Aneg p_s i j),
    strongPos_add_smul_strongNeg_apply hpos hneg hk hp₀ hp₁ 1 i j]
  simp only [Matrix.smul_apply, smul_eq_mul, neumannSeries_apply]
  refine congrArg ((1 - p_s) * ·) (tsum_congr fun n ↦ ?_)
  simp only [strongTrans_pow, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.sub_apply]; ring

/-- Degree-weighted recovery $K(\kappa_+ + \kappa_-) = \kappa(p_s)$ of `unsignedRwrKernel`. -/
theorem degMat_mul_strongPos_add_strongNeg_eq_unsignedRwrKernel {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    degMat Apos Aneg * (strongPosSimilarity Apos Aneg p_s + strongNegSimilarity Apos Aneg p_s) =
      unsignedRwrKernel Apos Aneg p_s := by
  rw [strongPosSimilarity_add_strongNegSimilarity hpos hneg hk hp₀ hp₁, Matrix.mul_smul,
    ← unsignedRwrKernel_def]

/-- Row sum of the resolvent $(I - p_s T)^{-1}$ equals $1 / (1 - p_s)$. -/
theorem sum_resolvent_strongTrans_row_eq {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) (i : V) :
    ∑ b : V ⊕ V, (1 - p_s • strongTrans Apos Aneg)⁻¹ (Sum.inl i) b = 1 / (1 - p_s) := by
  have hT := isStochasticMatrix_strongTrans hpos hneg hk
  have hsub := isRowSubstochastic_of_isStochasticMatrix hT
  rw [inv_one_sub_smul_eq_neumannSeries hsub hp₀ hp₁]
  simp_rw [neumannSeries_apply]
  rw [← Summable.tsum_finsetSum
    (fun b _ ↦ summable_neumannSeries_entry hsub hp₀ hp₁ (Sum.inl i) b)]
  have hrow (n : ℕ) : ∑ b, p_s ^ n * (strongTrans Apos Aneg ^ n) (Sum.inl i) b = p_s ^ n := by
    rw [← Finset.mul_sum, (isStochasticMatrix_pow hT n).row_sum (Sum.inl i), mul_one]
  simp_rw [hrow, tsum_geometric_of_lt_one hp₀ hp₁, one_div]

/-- Row-sum conservation $\sum_j (\kappa_{+,ij} + \kappa_{-,ij}) = 1$. -/
theorem sum_strongPos_add_strongNeg_row {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) (i : V) :
    ∑ j : V, (strongPosSimilarity Apos Aneg p_s i j + strongNegSimilarity Apos Aneg p_s i j) =
      1 := by
  calc ∑ j : V, (strongPosSimilarity Apos Aneg p_s i j + strongNegSimilarity Apos Aneg p_s i j)
      = (1 - p_s) * ∑ b : V ⊕ V, (1 - p_s • strongTrans Apos Aneg)⁻¹ (Sum.inl i) b := by
        simp only [strongPosSimilarity_apply, strongNegSimilarity_apply, strongRwrStationary_apply,
          Fintype.sum_sum_type, Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_add]
    _ = 1 := by
        rw [sum_resolvent_strongTrans_row_eq hpos hneg hk hp₀ hp₁ i,
          mul_one_div_cancel (sub_ne_zero.mpr (ne_of_gt hp₁))]

/-- Under strong structural balance with 2-coloring $\sigma : V \to \mathrm{Bool}$, $(T_s^n)_{ij}$
is nonnegative when $\sigma(i) = \sigma(j)$ and nonpositive when $\sigma(i) \ne \sigma(j)$. -/
theorem strongBalanced_signedTrans_pow_sign {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    {σ : V → Bool} (hbalPos : ∀ i j, Apos i j ≠ 0 → σ i = σ j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → σ i ≠ σ j) :
    ∀ n : ℕ, ∀ i j : V,
      (σ i = σ j → 0 ≤ (signedTrans Apos Aneg ^ n) i j) ∧
        (σ i ≠ σ j → (signedTrans Apos Aneg ^ n) i j ≤ 0)
  | 0, i, j => ⟨fun _ ↦ by by_cases h : i = j <;> simp [h],
      fun hne ↦ by have hij : i ≠ j := fun h ↦ hne (congrArg σ h); simp [hij]⟩
  | n + 1, i, j => by
    have ih := strongBalanced_signedTrans_pow_sign hpos hneg hbalPos hbalNeg n
    have hk : ∀ r : V, 0 ≤ nodeDeg Apos Aneg r := fun r ↦ by
      rw [nodeDeg_def]; exact Finset.sum_nonneg fun s _ ↦ add_nonneg (hpos r s) (hneg r s)
    have hstep (r s : V) : (σ r = σ s → 0 ≤ signedTrans Apos Aneg r s) ∧
        (σ r ≠ σ s → signedTrans Apos Aneg r s ≤ 0) :=
      ⟨fun heq ↦ by
        simp only [signedTrans_apply, signedAdj_apply,
          by_contra fun h ↦ hbalNeg r s h heq, sub_zero]
        exact div_nonneg (hpos r s) (hk r),
      fun hne ↦ by
        simp only [signedTrans_apply, signedAdj_apply,
          by_contra fun h ↦ hne (hbalPos r s h), zero_sub, neg_div]
        exact neg_nonpos.mpr (div_nonneg (hneg r s) (hk r))⟩
    rw [pow_succ, Matrix.mul_apply]
    refine ⟨fun heq ↦ Finset.sum_nonneg fun r _ ↦ ?_,
      fun hne ↦ Finset.sum_nonpos fun r _ ↦ ?_⟩
    · by_cases hri : σ i = σ r
      · exact mul_nonneg ((ih i r).1 hri) ((hstep r j).1 (hri.symm.trans heq))
      · exact mul_nonneg_of_nonpos_of_nonpos ((ih i r).2 hri)
          ((hstep r j).2 fun h ↦ hri (heq.trans h.symm))
    · by_cases hri : σ i = σ r
      · exact mul_nonpos_of_nonneg_of_nonpos ((ih i r).1 hri)
          ((hstep r j).2 fun h ↦ hne (hri.trans h))
      · exact mul_nonpos_of_nonpos_of_nonneg ((ih i r).2 hri) ((hstep r j).1 (by
          cases hσi : σ i <;> cases hσr : σ r <;> cases hσj : σ j <;> simp_all))

/-- Sign consistency of $(\kappa_+ - \kappa_-)_{ij}$ under strong structural balance. -/
theorem strongBalanced_signedSimilarity_sign {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1)
    {σ : V → Bool} (hbalPos : ∀ i j, Apos i j ≠ 0 → σ i = σ j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → σ i ≠ σ j) (i j : V) :
    (σ i = σ j → 0 ≤ strongSignedSimilarity Apos Aneg p_s i j) ∧
      (σ i ≠ σ j → strongSignedSimilarity Apos Aneg p_s i j ≤ 0) := by
  have hpow := strongBalanced_signedTrans_pow_sign hpos hneg hbalPos hbalNeg
  rw [strongSignedSimilarity_eq_neumann hpos hneg hk hp₀ hp₁]
  simp only [Matrix.smul_apply, smul_eq_mul, neumannSeries_apply]
  have h1p : 0 ≤ 1 - p_s := sub_nonneg.mpr (le_of_lt hp₁)
  refine ⟨fun heq ↦ mul_nonneg h1p (tsum_nonneg fun n ↦
      mul_nonneg (pow_nonneg hp₀ n) ((hpow n i j).1 heq)),
    fun hne ↦ mul_nonpos_of_nonneg_of_nonpos h1p (tsum_nonpos fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp₀ n) ((hpow n i j).2 hne))⟩

/-- Sign consistency of the strong RWR signed similarity matrix from
`IsStronglyBalanced G isPos` on a simple graph `G`. -/
theorem strongBalanced_signedSimilarity_sign_of_simpleGraph (G : SimpleGraph V)
    (isPos : V → V → Prop) (hbal : IsStronglyBalanced G isPos)
    (hk : ∀ i, 0 < nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i)
    {p_s : ℝ} (hp₀ : 0 ≤ p_s) (hp₁ : p_s < 1) :
    ∃ σ : V → Bool, (∀ ⦃i j : V⦄, G.Adj i j → (isPos i j ↔ σ i = σ j)) ∧
      ∀ i j : V,
        (σ i = σ j → 0 ≤ strongSignedSimilarity (simpleSignedPosAdj G isPos)
          (simpleSignedNegAdj G isPos) p_s i j) ∧
        (σ i ≠ σ j → strongSignedSimilarity (simpleSignedPosAdj G isPos)
          (simpleSignedNegAdj G isPos) p_s i j ≤ 0) := by
  classical
  rw [isStronglyBalanced_iff] at hbal
  obtain ⟨σ, hσ⟩ := hbal
  refine ⟨σ, hσ, strongBalanced_signedSimilarity_sign (simpleSignedPosAdj_nonneg G isPos)
    (simpleSignedNegAdj_nonneg G isPos) hk hp₀ hp₁ (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)⟩
  · rw [simpleSignedPosAdj_apply] at hij
    split_ifs at hij with h <;> [exact (hσ h.1).mp h.2; exact absurd rfl hij]
  · rw [simpleSignedNegAdj_apply] at hij
    split_ifs at hij with h <;> [exact (hσ h.1).not.mp h.2; exact absurd rfl hij]

end StrongRWR

end Papers.arxiv_2406_08034
