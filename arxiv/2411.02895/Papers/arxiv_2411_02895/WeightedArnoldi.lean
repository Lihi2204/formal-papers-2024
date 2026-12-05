module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Semi-Inner-Product Weight and Constructive Weighted Arnoldi Iteration (Section 3)

Defines the semi-inner-product weight matrix $M_B = \mathrm{diag}(I_n, 0_p)$ of
`\eqref{eq:innerproductAGEP}` and develops the sequential weighted Modified Gram–Schmidt sweep and
constructive $M$-orthogonal Arnoldi iteration used in Section 3 of Meerbergen & Wang
(`arXiv:2411.02895`).

## Main declarations

* `augArnoldiWeight`, `augArnoldiWeight_eq_conjTranspose_mul_self`, `augArnoldiWeight_isHermitian`,
  `augArnoldiWeight_posSemidef`, `augArnoldiWeight_weightedInner_eq`,
  `augArnoldiWeight_energyNorm_eq`: the semi-inner-product weight $M_B = \mathrm{diag}(I_n, 0_p)$
  (`\eqref{eq:innerproductAGEP}`).
* `weightedMgsRes`, `weightedMgsCoeff`, `weightedMgsFinalRes`,
  `eq_sum_weightedMgsCoeff_smul_add_weightedMgsFinalRes`,
  `weightedInner_weightedMgsFinalRes_eq_zero`: MGS sweep for a general weight matrix `M`.
* `mArnoldiVec`, `mArnoldiColCoeff`, `mArnoldiRes`, `mArnoldiSubdiag`, `mArnoldiQ`, `mArnoldiH`,
  `isUpperHessenberg_mArnoldiH`, `mul_mArnoldiQ_eq_of_subdiag_ne_zero`,
  `mul_mul_mArnoldiQ_eq_of_posSemidef`, `isWeightedOrthonormalCols_mArnoldiQ`,
  `conjTranspose_mul_mul_mArnoldiQ`: constructive `M`-orthogonal Arnoldi iteration.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 3
  (`\label{sec:arnoldi}`, `\eqref{eq:innerproductAGEP}`, lines 639--727).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

section SemiInnerProductWeight

variable (n p 𝕜 : Type*)

/-- Semi-inner-product weight matrix $M_B = \mathrm{diag}(I_n, 0_p)$ of
`\eqref{eq:innerproductAGEP}`. -/
def augArnoldiWeight [DecidableEq n] [Zero 𝕜] [One 𝕜] : Matrix (n ⊕ p) (n ⊕ p) 𝕜 :=
  fromBlocks 1 0 0 0

/-- Definitional expansion of `augArnoldiWeight`. -/
theorem augArnoldiWeight_def [DecidableEq n] [Zero 𝕜] [One 𝕜] :
    augArnoldiWeight n p 𝕜 = fromBlocks 1 0 0 0 :=
  rfl

@[simp] theorem augArnoldiWeight_apply_inl_inl [DecidableEq n] [Zero 𝕜] [One 𝕜] (i j : n) :
    augArnoldiWeight n p 𝕜 (Sum.inl i) (Sum.inl j) = (1 : Matrix n n 𝕜) i j := rfl

@[simp] theorem augArnoldiWeight_apply_inl_inr [DecidableEq n] [Zero 𝕜] [One 𝕜] (i : n) (j : p) :
    augArnoldiWeight n p 𝕜 (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp] theorem augArnoldiWeight_apply_inr_inl [DecidableEq n] [Zero 𝕜] [One 𝕜] (i : p) (j : n) :
    augArnoldiWeight n p 𝕜 (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp] theorem augArnoldiWeight_apply_inr_inr [DecidableEq n] [Zero 𝕜] [One 𝕜] (i j : p) :
    augArnoldiWeight n p 𝕜 (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Gram factorization `M_B = [I_n, 0]ᴴ * [I_n, 0]` of `augArnoldiWeight`. -/
theorem augArnoldiWeight_eq_conjTranspose_mul_self [Fintype n] [DecidableEq n]
    [Semiring 𝕜] [StarRing 𝕜] :
    augArnoldiWeight n p 𝕜 =
      (fromCols (1 : Matrix n n 𝕜) (0 : Matrix n p 𝕜))ᴴ *
        fromCols (1 : Matrix n n 𝕜) (0 : Matrix n p 𝕜) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `augArnoldiWeight` is Hermitian. -/
theorem augArnoldiWeight_isHermitian [DecidableEq n] [NonAssocSemiring 𝕜] [StarRing 𝕜] :
    (augArnoldiWeight n p 𝕜).IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp only [conjTranspose_apply,
    augArnoldiWeight_apply_inl_inl, augArnoldiWeight_apply_inl_inr,
    augArnoldiWeight_apply_inr_inl, augArnoldiWeight_apply_inr_inr, star_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `augArnoldiWeight` is positive semidefinite. -/
theorem augArnoldiWeight_posSemidef [Finite n] [Finite p] [DecidableEq n] [RCLike 𝕜] :
    (augArnoldiWeight n p 𝕜).PosSemidef := by
  let _ := Fintype.ofFinite n
  rw [augArnoldiWeight_eq_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable {n p 𝕜}

private lemma fromCols_one_zero_toEuclideanLin [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [RCLike 𝕜] (v : EuclideanSpace 𝕜 (n ⊕ p)) :
    (fromCols (1 : Matrix n n 𝕜) (0 : Matrix n p 𝕜)).toEuclideanLin v =
      WithLp.toLp 2 (v.ofLp ∘ Sum.inl) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toEuclideanLin, toLpLin_apply, Matrix.fromCols_mulVec]

/-- On `EuclideanSpace 𝕜 (n ⊕ p)`, `(augArnoldiWeight n p 𝕜).weightedInner u v` equals the
Euclidean inner product of the top $n$-blocks (`\eqref{eq:innerproductAGEP}`). -/
theorem augArnoldiWeight_weightedInner_eq [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [RCLike 𝕜] (u v : EuclideanSpace 𝕜 (n ⊕ p)) :
    (augArnoldiWeight n p 𝕜).weightedInner u v =
      ⟪WithLp.toLp 2 (u.ofLp ∘ Sum.inl), WithLp.toLp 2 (v.ofLp ∘ Sum.inl)⟫_𝕜 := by
  rw [Matrix.weightedInner_eq_inner_conjTranspose_mul_self
    (augArnoldiWeight_eq_conjTranspose_mul_self n p 𝕜), fromCols_one_zero_toEuclideanLin,
    fromCols_one_zero_toEuclideanLin]

/-- The `augArnoldiWeight` energy seminorm equals the Euclidean norm of the top $n$-block. -/
theorem augArnoldiWeight_energyNorm_eq [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [RCLike 𝕜] (v : EuclideanSpace 𝕜 (n ⊕ p)) :
    (augArnoldiWeight n p 𝕜).energyNorm v = ‖WithLp.toLp 2 (v.ofLp ∘ Sum.inl)‖ := by
  rw [Matrix.energyNorm_conjTranspose_mul_self (augArnoldiWeight_eq_conjTranspose_mul_self n p 𝕜),
    fromCols_one_zero_toEuclideanLin]

end SemiInnerProductWeight

section WeightedMGS

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma weightedInner_sub_right (M : Matrix I I 𝕜) (u v₁ v₂ : EuclideanSpace 𝕜 I) :
    M.weightedInner u (v₁ - v₂) = M.weightedInner u v₁ - M.weightedInner u v₂ := by
  rw [sub_eq_add_neg, Matrix.weightedInner_add_right, ← neg_one_smul 𝕜 v₂,
    Matrix.weightedInner_smul_right, neg_one_mul, ← sub_eq_add_neg]

private lemma weightedInner_sum_right {ι : Type*} (M : Matrix I I 𝕜) (u : EuclideanSpace 𝕜 I)
    (s : Finset ι) (f : ι → EuclideanSpace 𝕜 I) :
    M.weightedInner u (∑ i ∈ s, f i) = ∑ i ∈ s, M.weightedInner u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.weightedInner_add_right, ih]

/-- Intermediate residuals of the sequential MGS sweep against `q` under `M.weightedInner`. -/
def weightedMgsRes (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) : Fin (j + 1) → EuclideanSpace 𝕜 I :=
  Fin.induction w fun i r ↦ r - M.weightedInner (q i) r • q i

/-- Definitional expansion of `weightedMgsRes`. -/
theorem weightedMgsRes_def (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) :
    weightedMgsRes M q w = Fin.induction w fun i r ↦ r - M.weightedInner (q i) r • q i := rfl

@[simp] theorem weightedMgsRes_zero (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) : weightedMgsRes M q w 0 = w := Fin.induction_zero _ _

/-- Projection coefficients $h_i = \langle q_i, r_i \rangle_M$ during the weighted MGS sweep. -/
def weightedMgsCoeff (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) (i : Fin j) : 𝕜 :=
  M.weightedInner (q i) (weightedMgsRes M q w i.castSucc)

/-- Definitional expansion of `weightedMgsCoeff`. -/
theorem weightedMgsCoeff_def (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) (i : Fin j) :
    weightedMgsCoeff M q w i = M.weightedInner (q i) (weightedMgsRes M q w i.castSucc) := rfl

@[simp] theorem weightedMgsRes_succ (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) (i : Fin j) :
    weightedMgsRes M q w i.succ =
      weightedMgsRes M q w i.castSucc - weightedMgsCoeff M q w i • q i :=
  Fin.induction_succ _ _ i

/-- Final post-sweep weighted Modified Gram–Schmidt residual $r_j$. -/
def weightedMgsFinalRes (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  weightedMgsRes M q w (Fin.last j)

/-- Definitional expansion of `weightedMgsFinalRes`. -/
theorem weightedMgsFinalRes_def (M : Matrix I I 𝕜) {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) :
    weightedMgsFinalRes M q w = weightedMgsRes M q w (Fin.last j) := rfl

@[simp] theorem weightedMgsFinalRes_zero_length (M : Matrix I I 𝕜)
    (q : Fin 0 → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) :
    weightedMgsFinalRes M q w = w := weightedMgsRes_zero M q w

theorem weightedMgsRes_comp_castSucc (M : Matrix I I 𝕜) {j : ℕ}
    (q : Fin (j + 1) → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) (k : Fin (j + 1)) :
    weightedMgsRes M (q ∘ Fin.castSucc) w k = weightedMgsRes M q w k.castSucc := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [weightedMgsRes_succ, weightedMgsCoeff_def, ih, ← Fin.succ_castSucc, weightedMgsRes_succ,
      weightedMgsCoeff_def]
    rfl

@[simp] theorem weightedMgsCoeff_castSucc (M : Matrix I I 𝕜) {j : ℕ}
    (q : Fin (j + 1) → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) (i : Fin j) :
    weightedMgsCoeff M q w i.castSucc = weightedMgsCoeff M (q ∘ Fin.castSucc) w i := by
  rw [weightedMgsCoeff_def, ← weightedMgsRes_comp_castSucc, weightedMgsCoeff_def]; rfl

theorem weightedMgsCoeff_last (M : Matrix I I 𝕜) {j : ℕ}
    (q : Fin (j + 1) → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) :
    weightedMgsCoeff M q w (Fin.last j) =
      M.weightedInner (q (Fin.last j)) (weightedMgsFinalRes M (q ∘ Fin.castSucc) w) := by
  rw [weightedMgsCoeff_def, ← weightedMgsRes_comp_castSucc, weightedMgsFinalRes_def]

theorem weightedMgsFinalRes_succ (M : Matrix I I 𝕜) {j : ℕ}
    (q : Fin (j + 1) → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) :
    weightedMgsFinalRes M q w =
      weightedMgsFinalRes M (q ∘ Fin.castSucc) w -
        weightedMgsCoeff M q w (Fin.last j) • q (Fin.last j) := by
  rw [weightedMgsFinalRes_def, ← Fin.succ_last, weightedMgsRes_succ,
    ← weightedMgsRes_comp_castSucc, weightedMgsFinalRes_def]

/-- Exact linear expansion $w = \sum_{i < j} h_i q_i + r_j$ for weighted MGS. -/
theorem eq_sum_weightedMgsCoeff_smul_add_weightedMgsFinalRes (M : Matrix I I 𝕜) {j : ℕ}
    (q : Fin j → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) :
    w = ∑ i : Fin j, weightedMgsCoeff M q w i • q i + weightedMgsFinalRes M q w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc, weightedMgsFinalRes_succ]
    simp only [weightedMgsCoeff_castSucc]
    conv_lhs => rw [ih (q ∘ Fin.castSucc)]
    simp only [Function.comp_apply]
    abel

/-- Subtractive form of the weighted MGS expansion: $r_j = w - \sum_{i < j} h_i q_i$. -/
theorem weightedMgsFinalRes_eq_sub_sum (M : Matrix I I 𝕜) {j : ℕ}
    (q : Fin j → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) :
    weightedMgsFinalRes M q w = w - ∑ i : Fin j, weightedMgsCoeff M q w i • q i := by
  rw [eq_sub_iff_add_eq', ← eq_sum_weightedMgsCoeff_smul_add_weightedMgsFinalRes]

/-- Under pairwise `M`-orthogonality, weighted MGS coefficients equal `M.weightedInner (q i) w`. -/
theorem weightedMgsCoeff_eq_weightedInner_of_pairwise {M : Matrix I I 𝕜} {j : ℕ}
    {q : Fin j → EuclideanSpace 𝕜 I} (hq : Pairwise fun a b ↦ M.weightedInner (q a) (q b) = 0)
    (w : EuclideanSpace 𝕜 I) (i : Fin j) :
    weightedMgsCoeff M q w i = M.weightedInner (q i) w := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    have hq' : Pairwise fun a b : Fin j ↦
        M.weightedInner ((q ∘ Fin.castSucc) a) ((q ∘ Fin.castSucc) b) = 0 :=
      fun _ _ hab ↦ hq ((Fin.castSucc_injective j).ne hab)
    cases i using Fin.lastCases with
    | cast s => rw [weightedMgsCoeff_castSucc, ih hq' s]; rfl
    | last =>
      rw [weightedMgsCoeff_last, weightedMgsFinalRes_eq_sub_sum, weightedInner_sub_right,
        weightedInner_sum_right]
      suffices ∑ s : Fin j, M.weightedInner (q (Fin.last j))
          (weightedMgsCoeff M (q ∘ Fin.castSucc) w s • (q ∘ Fin.castSucc) s) = 0 by
        rw [this, sub_zero]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Matrix.weightedInner_smul_right, hq (Fin.castSucc_lt_last s).ne', mul_zero]

/-- For an `M`-orthonormal family, the final weighted MGS residual is `M`-orthogonal to `q i`. -/
theorem weightedInner_weightedMgsFinalRes_eq_zero {M : Matrix I I 𝕜} {j : ℕ}
    {q : Fin j → EuclideanSpace 𝕜 I} (hq_diag : ∀ i : Fin j, M.weightedInner (q i) (q i) = 1)
    (hq_orth : Pairwise fun a b ↦ M.weightedInner (q a) (q b) = 0)
    (w : EuclideanSpace 𝕜 I) (i : Fin j) :
    M.weightedInner (q i) (weightedMgsFinalRes M q w) = 0 := by
  rw [weightedMgsFinalRes_eq_sub_sum, weightedInner_sub_right, weightedInner_sum_right]
  simp_rw [weightedMgsCoeff_eq_weightedInner_of_pairwise hq_orth]
  have hsum : ∑ s : Fin j, M.weightedInner (q i) (M.weightedInner (q s) w • q s) =
      M.weightedInner (q i) w := by
    rw [Finset.sum_eq_single i]
    · rw [Matrix.weightedInner_smul_right, hq_diag i, mul_one]
    · intro s _ hsi; rw [Matrix.weightedInner_smul_right, hq_orth hsi.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, sub_self]

theorem weightedMgsRes_one {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I) :
    weightedMgsRes (1 : Matrix I I 𝕜) q w = InnerProductSpace.mgsRes 𝕜 q w := by
  funext k; induction k using Fin.induction with
  | zero => simp [InnerProductSpace.mgsRes_zero]
  | succ i ih =>
    rw [weightedMgsRes_succ, weightedMgsCoeff_def, InnerProductSpace.mgsRes_succ,
      InnerProductSpace.mgsCoeff_def, Matrix.weightedInner_one, ih]

theorem weightedMgsCoeff_one {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 I)
    (i : Fin j) :
    weightedMgsCoeff (1 : Matrix I I 𝕜) q w i = InnerProductSpace.mgsCoeff 𝕜 q w i := by
  rw [weightedMgsCoeff_def, weightedMgsRes_one, Matrix.weightedInner_one,
    InnerProductSpace.mgsCoeff_def]

theorem weightedMgsFinalRes_one {j : ℕ} (q : Fin j → EuclideanSpace 𝕜 I)
    (w : EuclideanSpace 𝕜 I) :
    weightedMgsFinalRes (1 : Matrix I I 𝕜) q w = InnerProductSpace.mgsFinalRes 𝕜 q w := by
  rw [weightedMgsFinalRes_def, weightedMgsRes_one, InnerProductSpace.mgsFinalRes_def]

end WeightedMGS

section WeightedArnoldi

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Constructive `M`-orthogonal MGS Arnoldi vector sequence $(q_r)_{r \in \mathbb{N}}$. -/
noncomputable def mArnoldiVec (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ℕ → EuclideanSpace 𝕜 I
  | 0 => (M.energyNorm v : 𝕜)⁻¹ • v
  | r + 1 =>
    let res := weightedMgsFinalRes M (fun s : Fin (r + 1) ↦ mArnoldiVec M A v s)
      (A.toEuclideanLin (mArnoldiVec M A v r))
    (M.energyNorm res : 𝕜)⁻¹ • res
termination_by k => k
decreasing_by all_goals omega

@[simp] theorem mArnoldiVec_zero (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    mArnoldiVec M A v 0 = (M.energyNorm v : 𝕜)⁻¹ • v := by rw [mArnoldiVec]

/-- Unnormalized `M`-orthogonal Arnoldi residual $r_r$ at step $r$. -/
noncomputable def mArnoldiRes (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    EuclideanSpace 𝕜 I :=
  weightedMgsFinalRes M (fun s : Fin (r + 1) ↦ mArnoldiVec M A v s)
    (A.toEuclideanLin (mArnoldiVec M A v r))

theorem mArnoldiRes_def (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    mArnoldiRes M A v r =
      weightedMgsFinalRes M (fun s : Fin (r + 1) ↦ mArnoldiVec M A v s)
        (A.toEuclideanLin (mArnoldiVec M A v r)) := rfl

/-- `M`-Arnoldi projection column $h_{\bullet, r} \in \mathbb{K}^{r+1}$ at step $r$. -/
noncomputable def mArnoldiColCoeff (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    Fin (r + 1) → 𝕜 :=
  weightedMgsCoeff M (fun s : Fin (r + 1) ↦ mArnoldiVec M A v s)
    (A.toEuclideanLin (mArnoldiVec M A v r))

theorem mArnoldiColCoeff_def (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    mArnoldiColCoeff M A v r =
      weightedMgsCoeff M (fun s : Fin (r + 1) ↦ mArnoldiVec M A v s)
        (A.toEuclideanLin (mArnoldiVec M A v r)) := rfl

@[simp] theorem mArnoldiColCoeff_apply (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ)
    (s : Fin (r + 1)) :
    mArnoldiColCoeff M A v r s =
      weightedMgsCoeff M (fun t : Fin (r + 1) ↦ mArnoldiVec M A v t)
        (A.toEuclideanLin (mArnoldiVec M A v r)) s := rfl

/-- `M`-Arnoldi subdiagonal seminorm $h_{r+1, r} = \|r_r\|_M \in \mathbb{R}$ at step $r$. -/
noncomputable def mArnoldiSubdiag (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) : ℝ :=
  M.energyNorm (mArnoldiRes M A v r)

theorem mArnoldiSubdiag_def (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    mArnoldiSubdiag M A v r = M.energyNorm (mArnoldiRes M A v r) := rfl

theorem mArnoldiSubdiag_nonneg (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    0 ≤ mArnoldiSubdiag M A v r := M.energyNorm_nonneg _

@[simp] theorem mArnoldiVec_succ (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    mArnoldiVec M A v (r + 1) = (mArnoldiSubdiag M A v r : 𝕜)⁻¹ • mArnoldiRes M A v r := by
  rw [mArnoldiVec]; rfl

/-- Matrix $Q_j \in M_{I \times j}(\mathbb{K})$ whose columns are the first $j$ `M`-Arnoldi
vectors. -/
noncomputable def mArnoldiQ (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    Matrix I (Fin j) 𝕜 :=
  Matrix.of fun i r ↦ (mArnoldiVec M A v r).ofLp i

theorem mArnoldiQ_def (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    mArnoldiQ M A v j = Matrix.of fun (i : I) (r : Fin j) ↦ (mArnoldiVec M A v r).ofLp i := rfl

@[simp] theorem mArnoldiQ_apply (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ)
    (i : I) (r : Fin j) : mArnoldiQ M A v j i r = (mArnoldiVec M A v r).ofLp i := rfl

/-- Square upper-Hessenberg matrix $H_j \in M_{j \times j}(\mathbb{K})$ for `M`-Arnoldi. -/
noncomputable def mArnoldiH (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    Matrix (Fin j) (Fin j) 𝕜 :=
  Matrix.of fun s c ↦
    if h : (s : ℕ) ≤ (c : ℕ) then mArnoldiColCoeff M A v c ⟨s, Nat.lt_succ_of_le h⟩
    else if (s : ℕ) = (c : ℕ) + 1 then (mArnoldiSubdiag M A v c : 𝕜)
    else 0

theorem mArnoldiH_def (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    mArnoldiH M A v j = Matrix.of fun (s c : Fin j) ↦
      if h : (s : ℕ) ≤ (c : ℕ) then mArnoldiColCoeff M A v c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (mArnoldiSubdiag M A v c : 𝕜)
      else 0 := rfl

theorem mArnoldiH_apply (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) (s c : Fin j) :
    mArnoldiH M A v j s c =
      if h : (s : ℕ) ≤ (c : ℕ) then mArnoldiColCoeff M A v c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (mArnoldiSubdiag M A v c : 𝕜)
      else 0 := rfl

@[simp] theorem mArnoldiH_castSucc_castSucc (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (j : ℕ) (s c : Fin j) :
    mArnoldiH M A v (j + 1) s.castSucc c.castSucc = mArnoldiH M A v j s c := by
  simp [mArnoldiH_apply]

@[simp] theorem mArnoldiH_last_castSucc (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (j : ℕ) (c : Fin j) :
    mArnoldiH M A v (j + 1) (Fin.last j) c.castSucc =
      if (c : ℕ) + 1 = j then (mArnoldiSubdiag M A v (j - 1) : 𝕜) else 0 := by
  have hnot : ¬ j ≤ (c : ℕ) := Nat.not_le_of_gt c.2
  simp only [mArnoldiH_apply, Fin.val_last, Fin.val_castSucc, hnot, ↓reduceDIte]
  split_ifs with h1 h2
  · congr 2; omega
  · omega
  · omega
  · rfl

@[simp] theorem mArnoldiH_last_right (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (j : ℕ) (s : Fin (j + 1)) :
    mArnoldiH M A v (j + 1) s (Fin.last j) = mArnoldiColCoeff M A v j s := by
  have hs : (s : ℕ) ≤ j := Nat.lt_succ_iff.mp s.2
  simp [mArnoldiH_apply, hs]

/-- For every $j \in \mathbb{N}$, `mArnoldiH M A v j` is upper Hessenberg unconditionally. -/
theorem isUpperHessenberg_mArnoldiH (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    (mArnoldiH M A v j).IsUpperHessenberg := by
  rw [isUpperHessenberg_fin_iff]
  intro s c hsc
  have hnot : ¬ (s : ℕ) ≤ (c : ℕ) := by omega
  have hne : (s : ℕ) ≠ (c : ℕ) + 1 := by omega
  simp [mArnoldiH_apply, hnot, hne]

theorem mArnoldiVec_one (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ∀ r : ℕ, mArnoldiVec (1 : Matrix I I 𝕜) A v r = arnoldiVec A v r
  | 0 => by simp [Matrix.energyNorm_one]
  | r + 1 => by
    have ih : (fun s : Fin (r + 1) ↦ mArnoldiVec (1 : Matrix I I 𝕜) A v s) =
        fun s : Fin (r + 1) ↦ arnoldiVec A v s := funext fun s ↦ mArnoldiVec_one A v s
    rw [mArnoldiVec_succ, mArnoldiSubdiag_def, mArnoldiRes_def, arnoldiVec_succ,
      arnoldiSubdiag_def, arnoldiRes_def, weightedMgsFinalRes_one, Matrix.energyNorm_one, ih,
      mArnoldiVec_one A v r]

theorem mArnoldiColCoeff_one (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    mArnoldiColCoeff (1 : Matrix I I 𝕜) A v r = arnoldiColCoeff A v r := by
  ext s
  rw [mArnoldiColCoeff_apply, arnoldiColCoeff_apply, weightedMgsCoeff_one]
  simp_rw [mArnoldiVec_one]

theorem mArnoldiSubdiag_one (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    mArnoldiSubdiag (1 : Matrix I I 𝕜) A v r = arnoldiSubdiag A v r := by
  rw [mArnoldiSubdiag_def, mArnoldiRes_def, weightedMgsFinalRes_one, Matrix.energyNorm_one,
    arnoldiSubdiag_def, arnoldiRes_def]
  simp_rw [mArnoldiVec_one]

theorem mArnoldiQ_one (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    mArnoldiQ (1 : Matrix I I 𝕜) A v j = arnoldiQ A v j := by
  ext i r; simp [mArnoldiVec_one]

theorem mArnoldiH_one (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    mArnoldiH (1 : Matrix I I 𝕜) A v j = arnoldiH A v j := by
  ext s c
  rw [mArnoldiH_apply, arnoldiH_apply]
  split_ifs
  · rw [mArnoldiColCoeff_one]
  · rw [mArnoldiSubdiag_one]
  · rfl

private lemma subdiag_smul_mArnoldiVec_succ {M A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {r : ℕ}
    (hr : mArnoldiSubdiag M A v r ≠ 0) :
    (mArnoldiSubdiag M A v r : 𝕜) • mArnoldiVec M A v (r + 1) = mArnoldiRes M A v r := by
  rw [mArnoldiVec_succ, smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hr)]

/-- Unconditional vector-form `M`-Arnoldi step identity with residual `mArnoldiRes`. -/
theorem toEuclideanLin_mArnoldiVec_eq (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    A.toEuclideanLin (mArnoldiVec M A v r) =
      (∑ s : Fin (r + 1), mArnoldiColCoeff M A v r s • mArnoldiVec M A v s) +
        mArnoldiRes M A v r :=
  eq_sum_weightedMgsCoeff_smul_add_weightedMgsFinalRes M _ _

omit [Fintype I] [DecidableEq I] in
private lemma sum_smul_ofLp {j : ℕ} (f : Fin j → 𝕜) (q : Fin j → EuclideanSpace 𝕜 I) (i : I) :
    (∑ s : Fin j, f s • q s).ofLp i = ∑ s : Fin j, f s * (q s).ofLp i := by
  change (WithLp.linearEquiv 2 𝕜 (I → 𝕜) (∑ s : Fin j, f s • q s)) i = _
  rw [map_sum, Finset.sum_apply]; rfl

/-- Exact $j$-step `M`-Arnoldi factorization $A Q_j = Q_j H_j + r_{j-1} e_{j-1}^T$ whenever no
prior breakdown occurs ($h_{r+1, r} \ne 0$ for $r + 1 < j$). -/
theorem mul_mArnoldiQ_eq_of_subdiag_ne_zero (M A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ)
    (hnb : ∀ r : ℕ, r + 1 < j → mArnoldiSubdiag M A v r ≠ 0) :
    A * mArnoldiQ M A v j = mArnoldiQ M A v j * mArnoldiH M A v j +
      Matrix.of fun i (c : Fin j) ↦
        if (c : ℕ) + 1 = j then (mArnoldiRes M A v (j - 1)).ofLp i else 0 := by
  induction j with
  | zero => ext i c; exact c.elim0
  | succ j ih =>
    ext i c
    cases c using Fin.lastCases with
    | last =>
      have hcol : (A * mArnoldiQ M A v (j + 1)) i (Fin.last j) =
          (A.toEuclideanLin (mArnoldiVec M A v j)).ofLp i := by
        simp [Matrix.mul_apply, mulVec, dotProduct, toEuclideanLin, toLpLin_apply]
      rw [hcol, toEuclideanLin_mArnoldiVec_eq]
      simp only [PiLp.add_apply, sum_smul_ofLp, Matrix.add_apply, Matrix.mul_apply,
        mArnoldiQ_apply, mArnoldiH_last_right, Matrix.of_apply, Fin.val_last, ↓reduceIte,
        Nat.add_sub_cancel]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    | cast c' =>
      have hleft : (A * mArnoldiQ M A v (j + 1)) i c'.castSucc = (A * mArnoldiQ M A v j) i c' := by
        simp [Matrix.mul_apply]
      have hne : (c' : ℕ) + 1 ≠ j + 1 := by omega
      rw [hleft, ih fun r hr ↦ hnb r (Nat.lt_succ_of_lt hr)]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, mArnoldiQ_apply,
        Fin.val_castSucc, mArnoldiH_castSucc_castSucc, Fin.val_last, mArnoldiH_last_castSucc,
        Matrix.of_apply, hne, ↓reduceIte, add_zero]
      congr 1
      split_ifs with hc
      · have hstep := subdiag_smul_mArnoldiVec_succ (hnb (j - 1) (by omega))
        rw [show (j - 1) + 1 = j by omega] at hstep
        have heq := congr_fun (congr_arg WithLp.ofLp hstep) i
        simp only [PiLp.smul_apply, smul_eq_mul] at heq
        rw [mul_comm, heq]
      · simp

private lemma toEuclideanLin_eq_zero_of_energyNorm_eq_zero {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    {x : EuclideanSpace 𝕜 I} (hx : M.energyNorm x = 0) : M.toEuclideanLin x = 0 := by
  have hS : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have hSx : (CFC.sqrt M).toEuclideanLin x = 0 :=
    norm_eq_zero.mp ((Matrix.energyNorm_conjTranspose_mul_self hS.symm x).symm.trans hx)
  calc
    M.toEuclideanLin x = ((CFC.sqrt M)ᴴ * CFC.sqrt M).toEuclideanLin x := by rw [hS]
    _ = (CFC.sqrt M)ᴴ.toEuclideanLin ((CFC.sqrt M).toEuclideanLin x) := by
      apply WithLp.ofLp_injective 2
      simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hSx, map_zero]

private lemma toEuclideanLin_subdiag_smul_eq_res {M A : Matrix I I 𝕜} (hM : M.PosSemidef)
    (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    M.toEuclideanLin ((mArnoldiSubdiag M A v r : 𝕜) • mArnoldiVec M A v (r + 1)) =
      M.toEuclideanLin (mArnoldiRes M A v r) := by
  rcases eq_or_ne (mArnoldiSubdiag M A v r) 0 with h0 | hne
  · rw [h0, RCLike.ofReal_zero, zero_smul, map_zero,
      toEuclideanLin_eq_zero_of_energyNorm_eq_zero hM h0]
  · rw [subdiag_smul_mArnoldiVec_succ hne]

/-- Unconditional $M$-weighted $j$-step Arnoldi factorization for any positive semidefinite
weight $M \ge 0$:
$M (A Q_j) = M (Q_j H_j + h_{j, j-1} q_j e_{j-1}^T)$. -/
theorem mul_mul_mArnoldiQ_eq_of_posSemidef {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    M * (A * mArnoldiQ M A v j) = M * (mArnoldiQ M A v j * mArnoldiH M A v j +
      Matrix.of fun i (c : Fin j) ↦
        if (c : ℕ) + 1 = j then (mArnoldiSubdiag M A v (j - 1) : 𝕜) * (mArnoldiVec M A v j).ofLp i
        else 0) := by
  ext i c
  have hL : (M * (A * mArnoldiQ M A v j)) i c =
      (M.toEuclideanLin (A.toEuclideanLin (mArnoldiVec M A v c))).ofLp i := by
    rw [← Matrix.mul_assoc]
    simp [Matrix.mul_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
  have hstep : M.toEuclideanLin (A.toEuclideanLin (mArnoldiVec M A v c)) =
      (∑ s : Fin (c + 1), mArnoldiColCoeff M A v c s • M.toEuclideanLin (mArnoldiVec M A v s)) +
      M.toEuclideanLin ((mArnoldiSubdiag M A v c : 𝕜) • mArnoldiVec M A v (c + 1)) := by
    rw [toEuclideanLin_mArnoldiVec_eq, map_add, map_sum,
      toEuclideanLin_subdiag_smul_eq_res (A := A) hM v c]
    simp_rw [map_smul]
  have hR_col : ∀ k : I, (mArnoldiQ M A v j * mArnoldiH M A v j) k c +
      (if (c : ℕ) + 1 = j then (mArnoldiSubdiag M A v (j - 1) : 𝕜) * (mArnoldiVec M A v j).ofLp k
        else 0) =
      (∑ s : Fin (c + 1), mArnoldiColCoeff M A v c s * (mArnoldiVec M A v s).ofLp k) +
      (mArnoldiSubdiag M A v c : 𝕜) * (mArnoldiVec M A v (c + 1)).ofLp k := by
    intro k
    rw [Matrix.mul_apply]
    have hsplit : ∑ s : Fin j, mArnoldiQ M A v j k s * mArnoldiH M A v j s c =
        (∑ s : Fin (c + 1), mArnoldiColCoeff M A v c s * (mArnoldiVec M A v s).ofLp k) +
        (if hlt : (c : ℕ) + 1 < j then
          (mArnoldiSubdiag M A v c : 𝕜) * (mArnoldiVec M A v (c + 1)).ofLp k else 0) := by
      have hle_sum : ∑ s : Fin j, mArnoldiQ M A v j k s * mArnoldiH M A v j s c =
          (∑ s ∈ Finset.univ.filter (fun s : Fin j ↦ (s : ℕ) ≤ (c : ℕ)),
            mArnoldiQ M A v j k s * mArnoldiH M A v j s c) +
          (∑ s ∈ Finset.univ.filter (fun s : Fin j ↦ ¬ (s : ℕ) ≤ (c : ℕ)),
            mArnoldiQ M A v j k s * mArnoldiH M A v j s c) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s : Fin j ↦ (s : ℕ) ≤ (c : ℕ)) _).symm
      rw [hle_sum]
      congr 1
      · refine Finset.sum_bij
          (fun s hs ↦ ⟨s.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b _ ↦ ⟨⟨b.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp b.isLt) c.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp b.isLt⟩, rfl⟩)
          fun s hs ↦ ?_
        have hsle : (s : ℕ) ≤ (c : ℕ) := (Finset.mem_filter.mp hs).2
        simp only [mArnoldiQ_apply, mArnoldiH_apply, hsle, ↓reduceDIte]
        ring
      · split_ifs with hlt
        · let s0 : Fin j := ⟨(c : ℕ) + 1, hlt⟩
          have hmem : s0 ∈ Finset.univ.filter (fun s : Fin j ↦ ¬ (s : ℕ) ≤ (c : ℕ)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s0]⟩
          rw [Finset.sum_eq_single s0]
          · have hnot : ¬ (s0 : ℕ) ≤ (c : ℕ) := by simp [s0]
            simp only [mArnoldiQ_apply, mArnoldiH_apply, hnot, ↓reduceDIte, s0]
            simp [mul_comm]
          · intro s hs hne
            have hs_gt : ¬ (s : ℕ) ≤ (c : ℕ) := (Finset.mem_filter.mp hs).2
            have hs_ne : (s : ℕ) ≠ (c : ℕ) + 1 := fun h ↦ hne (Fin.ext h)
            simp [mArnoldiQ_apply, mArnoldiH_apply, hs_gt, hs_ne]
          · intro hnot; exact absurd hmem hnot
        · refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hs_gt : ¬ (s : ℕ) ≤ (c : ℕ) := (Finset.mem_filter.mp hs).2
          have hs_ne : (s : ℕ) ≠ (c : ℕ) + 1 := fun h ↦ hlt (h ▸ s.isLt)
          simp [mArnoldiQ_apply, mArnoldiH_apply, hs_gt, hs_ne]
    rw [hsplit, add_assoc]
    congr 1
    by_cases hlt : (c : ℕ) + 1 < j
    · have hne : (c : ℕ) + 1 ≠ j := Nat.ne_of_lt hlt
      simp [hlt, hne]
    · have hc_lt := c.isLt
      have heq : (c : ℕ) + 1 = j := by omega
      have hsub_idx : j - 1 = (c : ℕ) := by omega
      simp [heq, hsub_idx]
  rw [hL, hstep]
  simp only [PiLp.add_apply, sum_smul_ofLp]
  conv_rhs =>
    rw [Matrix.mul_apply]
    arg 2; ext k
    rw [Matrix.add_apply, Matrix.of_apply, hR_col k, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  have hterm1 : ∑ s : Fin (c + 1), mArnoldiColCoeff M A v c s *
      (M.toEuclideanLin (mArnoldiVec M A v s)).ofLp i =
      ∑ k : I, ∑ s : Fin (c + 1),
        M i k * (mArnoldiColCoeff M A v c s * (mArnoldiVec M A v s).ofLp k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_toLp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm2 : (M.toEuclideanLin ((mArnoldiSubdiag M A v c : 𝕜) •
      mArnoldiVec M A v (c + 1))).ofLp i =
      ∑ k : I, M i k * ((mArnoldiSubdiag M A v c : 𝕜) * (mArnoldiVec M A v (c + 1)).ofLp k) := by
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_toLp,
      PiLp.smul_apply, smul_eq_mul]
  rw [hterm1, hterm2]

private lemma weightedInner_smul_inv_energyNorm {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    {x : EuclideanSpace 𝕜 I} (hx : M.energyNorm x ≠ 0) :
    M.weightedInner ((M.energyNorm x : 𝕜)⁻¹ • x) ((M.energyNorm x : 𝕜)⁻¹ • x) = 1 := by
  rw [Matrix.weightedInner_smul_left, Matrix.weightedInner_smul_right,
    Matrix.weightedInner_self_eq_energyNorm_sq hM, RCLike.star_def, RCLike.conj_inv,
    RCLike.conj_ofReal]
  have hxK : (M.energyNorm x : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hx
  push_cast; field_simp [hxK]

/-- Under `M.PosSemidef`, `M.energyNorm v ≠ 0`, and non-breakdown, the first `j` `M`-Arnoldi
vectors are `M`-orthonormal. -/
theorem mArnoldiVec_weightedOrthonormal_of_posSemidef {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    (A : Matrix I I 𝕜) {v : EuclideanSpace 𝕜 I} (hv : M.energyNorm v ≠ 0) {j : ℕ}
    (hnb : ∀ r : ℕ, r + 1 < j → mArnoldiSubdiag M A v r ≠ 0) :
    (∀ s : Fin j, M.weightedInner (mArnoldiVec M A v s) (mArnoldiVec M A v s) = 1) ∧
      Pairwise fun a b : Fin j ↦
        M.weightedInner (mArnoldiVec M A v a) (mArnoldiVec M A v b) = 0 := by
  induction j with
  | zero => exact ⟨fun s ↦ s.elim0, fun a ↦ a.elim0⟩
  | succ j ih =>
    obtain ⟨ih_diag, ih_orth⟩ := ih fun r hr ↦ hnb r (Nat.lt_succ_of_lt hr)
    have hdiag_j : ∀ s : Fin (j + 1),
        M.weightedInner (mArnoldiVec M A v s) (mArnoldiVec M A v s) = 1 := fun s ↦ by
      cases s using Fin.lastCases with
      | cast s' => exact ih_diag s'
      | last =>
        rcases j with _ | j
        · rw [Fin.val_last, mArnoldiVec_zero]; exact weightedInner_smul_inv_energyNorm hM hv
        · rw [Fin.val_last, mArnoldiVec_succ, mArnoldiSubdiag_def]
          exact weightedInner_smul_inv_energyNorm hM (hnb j (Nat.lt_succ_self (j + 1)))
    have horth_lt : ∀ {a b : Fin (j + 1)}, a < b →
        M.weightedInner (mArnoldiVec M A v a) (mArnoldiVec M A v b) = 0 := by
      intro a b hab
      cases b using Fin.lastCases with
      | cast b' =>
        cases a using Fin.lastCases with
        | cast a' => exact ih_orth fun h ↦ hab.ne (congrArg Fin.castSucc h)
        | last => exact absurd hab (Fin.castSucc_lt_last b').not_gt
      | last =>
        rcases j with _ | j
        · exact absurd (hab : (a : ℕ) < 0) (Nat.not_lt_zero _)
        · let a' : Fin (j + 1) := ⟨a, hab⟩
          have horth_res := weightedInner_weightedMgsFinalRes_eq_zero ih_diag ih_orth
            (A.toEuclideanLin (mArnoldiVec M A v j)) a'
          rw [Fin.val_last, mArnoldiVec_succ, Matrix.weightedInner_smul_right, mArnoldiRes_def]
          change _ * M.weightedInner (mArnoldiVec M A v a') _ = 0
          rw [horth_res, mul_zero]
    refine ⟨hdiag_j, fun {a b} hab ↦ ?_⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact horth_lt hlt
    · have hconj := Matrix.weightedInner_conj_symm hM.isHermitian
        (mArnoldiVec M A v b) (mArnoldiVec M A v a)
      rw [horth_lt hgt, star_zero] at hconj; exact hconj.symm

/-- Under `M.PosSemidef`, `M.energyNorm v ≠ 0`, and non-breakdown, `mArnoldiQ M A v j` has
`M`-orthonormal columns (`Q_jᴴ * M * Q_j = 1`). -/
theorem isWeightedOrthonormalCols_mArnoldiQ {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    (A : Matrix I I 𝕜) {v : EuclideanSpace 𝕜 I} (hv : M.energyNorm v ≠ 0) {j : ℕ}
    (hnb : ∀ r : ℕ, r + 1 < j → mArnoldiSubdiag M A v r ≠ 0) :
    M.IsWeightedOrthonormalCols (mArnoldiQ M A v j) := by
  rw [Matrix.isWeightedOrthonormalCols_iff_weightedInner]
  obtain ⟨hdiag, horth⟩ := mArnoldiVec_weightedOrthonormal_of_posSemidef hM A hv hnb
  intro r s
  have hr : (WithLp.toLp 2 fun k ↦ mArnoldiQ M A v j k r) = mArnoldiVec M A v r := by ext k; rfl
  have hs : (WithLp.toLp 2 fun k ↦ mArnoldiQ M A v j k s) = mArnoldiVec M A v s := by ext k; rfl
  rw [hr, hs]
  split_ifs with hrs
  · subst hrs; exact hdiag r
  · exact horth hrs

/-- Weighted Galerkin compression identity for constructive `M`-Arnoldi:
$Q_j^* M A Q_j = H_j$. -/
theorem conjTranspose_mul_mul_mArnoldiQ {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    (A : Matrix I I 𝕜) {v : EuclideanSpace 𝕜 I} (hv : M.energyNorm v ≠ 0) {j : ℕ}
    (hnb : ∀ r : ℕ, r + 1 < j → mArnoldiSubdiag M A v r ≠ 0) :
    (mArnoldiQ M A v j)ᴴ * M * A * mArnoldiQ M A v j = mArnoldiH M A v j := by
  have hQ : (mArnoldiQ M A v j)ᴴ * M * mArnoldiQ M A v j = 1 :=
    (Matrix.isWeightedOrthonormalCols_iff _ _).mp
      (isWeightedOrthonormalCols_mArnoldiQ hM A hv hnb)
  have hAQ := mul_mArnoldiQ_eq_of_subdiag_ne_zero M A v j hnb
  obtain ⟨hdiag, horth⟩ := mArnoldiVec_weightedOrthonormal_of_posSemidef hM A hv hnb
  have hres0 : (mArnoldiQ M A v j)ᴴ * M * (Matrix.of fun i (c : Fin j) ↦
      if (c : ℕ) + 1 = j then (mArnoldiRes M A v (j - 1)).ofLp i else 0) = 0 := by
    ext s c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with hc
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hw := weightedInner_weightedMgsFinalRes_eq_zero hdiag horth
        (A.toEuclideanLin (mArnoldiVec M A v m)) s
      rw [← mArnoldiRes_def, Matrix.weightedInner_def, PiLp.inner_apply] at hw
      simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_toLp,
        RCLike.inner_apply] at hw
      simp only [mArnoldiQ_apply, Nat.succ_sub_one, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, mul_comm (star _)]
      simpa only [← RCLike.star_def] using hw
    · simp
  rw [Matrix.mul_assoc ((mArnoldiQ M A v j)ᴴ * M) A, hAQ, Matrix.mul_add, ← Matrix.mul_assoc,
    hQ, Matrix.one_mul, hres0, add_zero]

end WeightedArnoldi

end Papers.arxiv_2411_02895
