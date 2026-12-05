module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahel Vahedi Noori, Bin Hu, Geir Dullerud, Peter Seiler, "A Complete Set of Quadratic Constraints
for Repeated ReLU and Generalizations", arXiv:2407.06888 (v1), https://arxiv.org/abs/2407.06888.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_06888.Defs

/-!
# Complete Set of Quadratic Constraints for Repeated ReLU (`arXiv:2407.06888v1`)

Formalizes the quadratic constraint (QC) results for repeated ReLU (`repeatedRelu`) and flipped
ReLU (`flippedRelu`) in `Papers.arxiv_2407_06888` under standard Lean axioms.

## Main declarations

- **Existing QC families**: soundness of $\mathcal{M}_1$ (`relu_satisfiesQCSet_qcSet1`),
  $\mathcal{M}_2$ (`relu_satisfiesQCSet_qcSet2`), and Zames–Falb doubly hyperdominant multipliers
  $\mathcal{M}_3$ (`relu_satisfiesQCSet_qcSet3`).
- **Complete QC characterization**: sign-diagonal orthant decomposition
  (`sumElim_repeatedRelu_eq_completeQCLift_mulVec`,
  `completeQCLift_mulVec_eq_sumElim_repeatedRelu`, `dotProduct_completeQCBlock_mulVec`) and
  necessity/sufficiency of $\mathcal{M}_c$ (`relu_satisfiesQC_iff_mem_completeQCSet`,
  `completeQCSet_eq_setOf_satisfiesQC`).
- **Block reductions and inclusions**: block simplifications on $\mathcal{M}_1, \mathcal{M}_2,
  \mathcal{M}_3$ (`completeQCBlock_mem_qcSet1_eq_zero`, `completeQCBlock_mem_qcSet2_eq`,
  `completeQCBlock_mem_qcSet3_nonneg`) and inclusions $\mathcal{M}_1, \mathcal{M}_2, \mathcal{M}_3
  \subseteq \mathcal{M}_c$ (`qcSet1_subset_completeQCSet`, `qcSet2_subset_completeQCSet`,
  `qcSet3_subset_completeQCSet`, `relu_satisfiesQCSet_existing`).
- **Sign invariance and function characterization**: equivalence between $\Phi$ and
  $\Phi^{\mathrm{flip}}$ (`satisfiesQC_flippedRelu_iff`, `satisfiesQCSet_flippedRelu_iff`), the
  exact pointwise characterization $F \in QC(\mathcal{M}_c) \iff \forall v,\, F(v) \in \{\Phi(v),
  \Phi^{\mathrm{flip}}(v)\}$ (`satisfiesQCSet_completeQCSet_iff_forall_eq_or`), the $n = 1$
  characterization (`satisfiesQCSet_completeQCSet_fin_one_iff`), counterexamples for all $n \ge 1$
  without coordinatewise or continuity hypotheses (`not_thm_ReLUQCs2_fin_one`,
  `not_thm_ReLUQCs2_fin_two`, `not_thm_ReLUQCs2_of_one_le`), repaired characterizations for
  $n \ne 1$ under coordinatewise (`satisfiesQCSet_completeQCSet_of_coordinatewise_iff`) or
  continuous (`satisfiesQCSet_completeQCSet_of_continuous_iff`) hypotheses, and a nontrivial
  $n = 2$ witness (`exists_nontrivial_mem_completeQCSet_fin_two`).

## Source correspondence

- Section 2.2, Lemma 1: `relu_satisfiesQC_of_mem_qcSet1`,
  `relu_satisfiesQCSet_qcSet1`, `relu_satisfiesQC_of_mem_qcSet2`, `relu_satisfiesQCSet_qcSet2`.
- Section 2.2, Lemma 2: `relu_satisfiesQCSet_qcSet3`.
- Section 3.1, Theorem 1: `relu_satisfiesQC_iff_mem_completeQCSet`,
  `completeQCSet_eq_setOf_satisfiesQC`.
- Section 3.1 & Appendix A, Lemma 3:
  `completeQCBlock_mem_qcSet1_eq_zero`, `completeQCBlock_mem_qcSet2_eq`,
  `completeQCBlock_mem_qcSet3_nonneg`, `qcSet1_subset_completeQCSet`,
  `qcSet2_subset_completeQCSet`, `qcSet3_subset_completeQCSet`.
- Section 3.1, Corollary 1: `relu_satisfiesQCSet_existing`.
- Section 3.2, Proposition 1: `satisfiesQC_flippedRelu_iff`, `satisfiesQCSet_flippedRelu_iff`.
- Section 3.2, Theorem 2:
  `satisfiesQCSet_completeQCSet_iff_forall_eq_or`, `satisfiesQCSet_completeQCSet_fin_one_iff`,
  `not_thm_ReLUQCs2_fin_one`, `not_thm_ReLUQCs2_of_one_le`, `not_thm_ReLUQCs2_fin_two`,
  `satisfiesQCSet_completeQCSet_of_two_le_coordinatewise_iff`,
  `satisfiesQCSet_completeQCSet_of_coordinatewise_iff`,
  `satisfiesQCSet_completeQCSet_of_two_le_continuous_iff`,
  `satisfiesQCSet_completeQCSet_of_continuous_iff`.

## Formalization Notes

Theorem 2 (`main.tex:585–593` in `arXiv:2407.06888v1`) requires $n_v \ne 1$ together with a
coordinatewise or continuity assumption on $F$; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2407_06888

open Matrix

public section

/-! ### Private Linear-Algebra Helpers -/

private lemma sumElim_dotProduct_sumElim {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by simp [dotProduct]

private lemma dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * B * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma sumElim_neg {α β R : Type*} [Neg R] (u : α → R) (v : β → R) :
    Sum.elim (-u) (-v) = -Sum.elim u v := by ext x; cases x <;> rfl

private lemma transpose_fromRows {l m n R : Type*} (A : Matrix l n R) (B : Matrix m n R) :
    (Matrix.fromRows A B)ᵀ = Matrix.fromCols Aᵀ Bᵀ := by ext i j; cases j <;> rfl

private lemma fromBlocks_zero_diag_quadForm {n : ℕ} (Q₁ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₁ : Q₁.IsDiag) (v w : Fin n → ℝ) :
    Sum.elim v w ⬝ᵥ (Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) *ᵥ Sum.elim v w) =
      2 * ∑ i : Fin n, Q₁ i i * (w i * (v i - w i)) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hsymm : v ⬝ᵥ (Q₁ *ᵥ w) = w ⬝ᵥ (Q₁ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ₁.isSymm, dotProduct_comm]
  rw [hsymm, ← hQ₁.diagonal_diag]
  simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma qcLiftMatrix_mulVec_sumElim {n : ℕ} (v w : Fin n → ℝ) :
    qcLiftMatrix n *ᵥ Sum.elim v w = Sum.elim (w - v) w := by
  rw [qcLiftMatrix_def, Matrix.fromBlocks_mulVec]
  ext x
  cases x with
  | inl i => simp [Matrix.neg_mulVec, sub_eq_add_neg, add_comm]
  | inr i => simp

/-! ### Complementarity and Copositivity QC Families ($\mathcal{M}_1$ and $\mathcal{M}_2$) -/

/-- Every matrix in $\mathcal{M}_1$ defines a valid quadratic constraint for `repeatedRelu`. -/
theorem relu_satisfiesQC_of_mem_qcSet1 {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ qcSet1 n) :
    SatisfiesQC M (repeatedRelu n) := by
  rcases mem_qcSet1_iff.mp hM with ⟨Q₁, hQ₁, rfl⟩
  intro v
  rw [fromBlocks_zero_diag_quadForm Q₁ hQ₁ v (repeatedRelu n v)]
  have hzero : ∑ i : Fin n, Q₁ i i * (repeatedRelu n v i * (v i - repeatedRelu n v i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [repeatedRelu_complementarity, mul_zero]
  rw [hzero, mul_zero]

/-- Repeated ReLU satisfies all quadratic constraints in $\mathcal{M}_1$. -/
theorem relu_satisfiesQCSet_qcSet1 (n : ℕ) :
    SatisfiesQCSet (qcSet1 n) (repeatedRelu n) :=
  fun _ hM ↦ relu_satisfiesQC_of_mem_qcSet1 hM

/-- Every matrix in $\mathcal{M}_2$ defines a valid quadratic constraint for `repeatedRelu`. -/
theorem relu_satisfiesQC_of_mem_qcSet2 {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ qcSet2 n) :
    SatisfiesQC M (repeatedRelu n) := by
  rcases mem_qcSet2_iff.mp hM with ⟨Q₂, _, hQ₂_cop, rfl⟩
  intro v
  rw [dotProduct_transpose_mul_mul_mulVec, qcLiftMatrix_mulVec_sumElim]
  refine hQ₂_cop _ fun x ↦ ?_
  cases x with
  | inl i => exact sub_nonneg.mpr (le_repeatedRelu n v i)
  | inr i => exact repeatedRelu_nonneg n v i

/-- Repeated ReLU satisfies all quadratic constraints in $\mathcal{M}_2$. -/
theorem relu_satisfiesQCSet_qcSet2 (n : ℕ) :
    SatisfiesQCSet (qcSet2 n) (repeatedRelu n) :=
  fun _ hM ↦ relu_satisfiesQC_of_mem_qcSet2 hM

/-! ### Sign-Diagonal Orthant Decomposition and Complete QC Characterization -/

/-- Any input-output pair `(v, repeatedRelu n v)` factors through `completeQCLift D *ᵥ x` for a
sign-diagonal matrix $D \in D_{\pm 1}^n$ and entrywise nonnegative
$x \in \mathbb{R}_{\ge 0}^n$. -/
theorem sumElim_repeatedRelu_eq_completeQCLift_mulVec {n : ℕ} (v : Fin n → ℝ) :
    ∃ D : Matrix (Fin n) (Fin n) ℝ, ∃ x : Fin n → ℝ,
      IsSignDiag D ∧ (∀ i, 0 ≤ x i) ∧
        Sum.elim v (repeatedRelu n v) = completeQCLift D *ᵥ x := by
  classical
  refine ⟨Matrix.diagonal fun i ↦ if 0 ≤ v i then (1 : ℝ) else -1, fun i ↦ |v i|,
    isSignDiag_diagonal fun i ↦ by split_ifs <;> simp, fun i ↦ abs_nonneg (v i), ?_⟩
  rw [completeQCLift_def, Matrix.fromRows_mulVec]
  ext z
  cases z with
  | inl i =>
    simp only [Sum.elim_inl, Matrix.mulVec_diagonal]
    split_ifs with hv
    · rw [abs_of_nonneg hv, one_mul]
    · rw [abs_of_neg (not_le.mp hv)]
      ring
  | inr i =>
    simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs with hv
    · rw [repeatedRelu_of_nonneg hv, abs_of_nonneg hv]
      ring
    · rw [repeatedRelu_of_nonpos (not_le.mp hv).le]
      ring

/-- Conversely, for any $D \in D_{\pm 1}^n$ and entrywise nonnegative
$x \in \mathbb{R}_{\ge 0}^n$, `completeQCLift D *ᵥ x` lies on the graph of `repeatedRelu n` at
input `D *ᵥ x`. -/
theorem completeQCLift_mulVec_eq_sumElim_repeatedRelu {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsSignDiag D)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    completeQCLift D *ᵥ x = Sum.elim (D *ᵥ x) (repeatedRelu n (D *ᵥ x)) := by
  rcases isSignDiag_iff.mp hD with ⟨s, hs, rfl⟩
  rw [completeQCLift_def, Matrix.fromRows_mulVec]
  ext z
  cases z with
  | inl i => rfl
  | inr i =>
    simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rcases hs i with h1 | h1
    · have hnonneg : 0 ≤ (Matrix.diagonal s *ᵥ x) i := by
        simpa [Matrix.mulVec_diagonal, h1] using hx i
      rw [repeatedRelu_of_nonneg hnonneg]
      simp only [Matrix.mulVec_diagonal, h1, one_mul]
      ring
    · have hnonpos : (Matrix.diagonal s *ᵥ x) i ≤ 0 := by
        simpa [Matrix.mulVec_diagonal, h1] using neg_nonpos.mpr (hx i)
      rw [repeatedRelu_of_nonpos hnonpos]
      simp [h1]

/-- Congruence identity relating the quadratic form of `completeQCBlock M D` on `x` to the
quadratic form of `M` on `completeQCLift D *ᵥ x`. -/
theorem dotProduct_completeQCBlock_mulVec {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (completeQCBlock M D *ᵥ x) =
      (completeQCLift D *ᵥ x) ⬝ᵥ (M *ᵥ (completeQCLift D *ᵥ x)) := by
  rw [completeQCBlock_def, dotProduct_transpose_mul_mul_mulVec]

/-- Repeated ReLU satisfies the quadratic constraint defined by a symmetric matrix $M$ if and
only if $M \in \mathcal{M}_c$. -/
theorem relu_satisfiesQC_iff_mem_completeQCSet {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm) :
    SatisfiesQC M (repeatedRelu n) ↔ M ∈ completeQCSet n := by
  rw [mem_completeQCSet_iff]
  refine ⟨fun hQC ↦ ⟨hM, fun D hD x hx ↦ ?_⟩, fun ⟨_, hMc⟩ v ↦ ?_⟩
  · rw [dotProduct_completeQCBlock_mulVec, completeQCLift_mulVec_eq_sumElim_repeatedRelu hD hx]
    exact hQC (D *ᵥ x)
  · rcases sumElim_repeatedRelu_eq_completeQCLift_mulVec v with ⟨D, x, hD, hx, hEq⟩
    rw [hEq, ← dotProduct_completeQCBlock_mulVec]
    exact hMc D hD x hx

/-- Set characterization of $\mathcal{M}_c$ as the set of symmetric matrices defining valid QCs
for `repeatedRelu n`. -/
theorem completeQCSet_eq_setOf_satisfiesQC (n : ℕ) :
    completeQCSet n = { M | M.IsSymm ∧ SatisfiesQC M (repeatedRelu n) } := by
  ext M
  rw [Set.mem_ofPred_eq]
  exact ⟨fun hM ↦ ⟨hM.1, (relu_satisfiesQC_iff_mem_completeQCSet hM.1).mpr hM⟩,
    fun ⟨hSymm, hQC⟩ ↦ (relu_satisfiesQC_iff_mem_completeQCSet hSymm).mp hQC⟩

/-! ### Block Reductions and Inclusions into $\mathcal{M}_c$ -/

private lemma half_one_add_diagonal_eq {n : ℕ} (s : Fin n → ℝ) :
    (1 / 2 : ℝ) • (1 + Matrix.diagonal s) =
      Matrix.diagonal (fun k ↦ (1 / 2 : ℝ) * (1 + s k)) := by
  ext a b
  by_cases hab : a = b <;> simp [hab]

/-- For every $M_1 \in \mathcal{M}_1$ and $D \in D_{\pm 1}^n$, the congruence block $M_{1,D}$
vanishes identically. -/
theorem completeQCBlock_mem_qcSet1_eq_zero {n : ℕ}
    {M₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM₁ : M₁ ∈ qcSet1 n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsSignDiag D) :
    completeQCBlock M₁ D = 0 := by
  rcases mem_qcSet1_iff.mp hM₁ with ⟨Q₁, hQ₁, rfl⟩
  rcases isSignDiag_iff.mp hD with ⟨s, hs, rfl⟩
  rw [completeQCBlock_def, completeQCLift_def, half_one_add_diagonal_eq, ← hQ₁.diagonal_diag,
    transpose_fromRows, Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.diagonal_mul_diagonal,
      Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply]
    rcases hs i with h1 | h1
    · simp [h1]
      ring
    · simp [h1]
  · simp [Matrix.diagonal_mul_diagonal, hij]

/-- Congruence block identity for $M_2 = E_2^\top Q_2 E_2$ under $D \in D_{\pm 1}^n$. -/
theorem completeQCBlock_mem_qcSet2_eq {n : ℕ}
    {M₂ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM₂ : M₂ = (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    completeQCBlock M₂ D =
      (Matrix.fromRows ((1 / 2 : ℝ) • (1 - D)) ((1 / 2 : ℝ) • (1 + D)))ᵀ * Q₂ *
        Matrix.fromRows ((1 / 2 : ℝ) • (1 - D)) ((1 / 2 : ℝ) • (1 + D)) := by
  have hprod : qcLiftMatrix n * completeQCLift D =
      Matrix.fromRows ((1 / 2 : ℝ) • (1 - D)) ((1 / 2 : ℝ) • (1 + D)) := by
    rw [qcLiftMatrix_def, completeQCLift_def, Matrix.fromBlocks_mul_fromRows]
    congr 1
    · ext i j
      simp [sub_eq_add_neg]
      ring
    · simp
  rw [completeQCBlock_def, hM₂]
  have hassoc : (completeQCLift D)ᵀ * ((qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n) *
      completeQCLift D =
      (qcLiftMatrix n * completeQCLift D)ᵀ * Q₂ * (qcLiftMatrix n * completeQCLift D) := by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul]
  rw [hassoc, hprod]

/-- For every $M_3 \in \mathcal{M}_3$ and $D \in D_{\pm 1}^n$, the congruence block $M_{3,D}$ is
entrywise nonnegative. -/
theorem completeQCBlock_mem_qcSet3_nonneg {n : ℕ}
    {M₃ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM₃ : M₃ ∈ qcSet3 n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsSignDiag D) :
    ∀ i j : Fin n, 0 ≤ completeQCBlock M₃ D i j := by
  rcases mem_qcSet3_iff.mp hM₃ with ⟨Q₃, hQ₃, rfl⟩
  rcases isSignDiag_iff.mp hD with ⟨s, hs, rfl⟩
  set Ip : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k ↦ (1 / 2 : ℝ) * (1 + s k)
  set Im : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k ↦ (1 / 2 : ℝ) * (1 - s k)
  have hsub : Matrix.diagonal s - Ip = -Im := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Ip, Im]
      ring
    · simp [Ip, Im, hab]
  have hblock : completeQCBlock (Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ))) (Matrix.diagonal s) =
      -(Ip * Q₃ * Im + Im * Q₃ᵀ * Ip) := by
    rw [completeQCBlock_def, completeQCLift_def, half_one_add_diagonal_eq]
    change (Matrix.fromRows (Matrix.diagonal s) Ip)ᵀ *
        Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ)) *
        Matrix.fromRows (Matrix.diagonal s) Ip =
      -(Ip * Q₃ * Im + Im * Q₃ᵀ * Ip)
    rw [transpose_fromRows, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.zero_mul, zero_add]
    change diagonal s * (Q₃ᵀ * Ip) + Ip * (Q₃ * diagonal s + -(Q₃ + Q₃ᵀ) * Ip) =
      -(Ip * Q₃ * Im + Im * Q₃ᵀ * Ip)
    have hIm : diagonal s - Ip = -Im := hsub
    have h1 : diagonal s * (Q₃ᵀ * Ip) + Ip * (Q₃ * diagonal s + -(Q₃ + Q₃ᵀ) * Ip) =
        Ip * Q₃ * (diagonal s - Ip) + (diagonal s - Ip) * Q₃ᵀ * Ip := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, neg_add]
      abel
    rw [h1, hIm]
    simp only [Matrix.mul_neg, Matrix.neg_mul]
    abel
  intro i j
  rw [hblock]
  simp only [Ip, Im, Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply]
  rcases hs i with hi | hi <;> rcases hs j with hj | hj
  · simp [hi, hj]
  · have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; norm_num at hj
    have hle := hQ₃.offDiag_nonpos hij
    simp [hi, hj]
    linarith
  · have hji : j ≠ i := fun h ↦ by subst h; rw [hi] at hj; norm_num at hj
    have hle := hQ₃.offDiag_nonpos hji
    simp [hi, hj]
    linarith
  · simp [hi, hj]

/-- $\mathcal{M}_1 \subseteq \mathcal{M}_c$. -/
theorem qcSet1_subset_completeQCSet (n : ℕ) : qcSet1 n ⊆ completeQCSet n := by
  intro M₁ hM₁
  rw [mem_completeQCSet_iff]
  refine ⟨isSymm_of_mem_qcSet1 hM₁, fun D hD ↦ ?_⟩
  rw [completeQCBlock_mem_qcSet1_eq_zero hM₁ hD]
  intro x _
  simp

/-- $\mathcal{M}_2 \subseteq \mathcal{M}_c$. -/
theorem qcSet2_subset_completeQCSet (n : ℕ) : qcSet2 n ⊆ completeQCSet n := by
  intro M₂ hM₂
  rw [mem_completeQCSet_iff]
  refine ⟨isSymm_of_mem_qcSet2 hM₂, fun D hD ↦ ?_⟩
  rcases mem_qcSet2_iff.mp hM₂ with ⟨Q₂, _, hQ₂_cop, hEq⟩
  rw [completeQCBlock_mem_qcSet2_eq hEq D]
  rcases isSignDiag_iff.mp hD with ⟨s, hs, rfl⟩
  intro x hx
  rw [dotProduct_transpose_mul_mul_mulVec]
  refine hQ₂_cop _ fun z ↦ ?_
  rw [Matrix.fromRows_mulVec]
  cases z with
  | inl i =>
    simp only [Sum.elim_inl, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rcases hs i with h1 | h1 <;> simp [h1, hx i]
  | inr i =>
    simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rcases hs i with h1 | h1 <;> simp [h1, hx i]

/-- $\mathcal{M}_3 \subseteq \mathcal{M}_c$. -/
theorem qcSet3_subset_completeQCSet (n : ℕ) : qcSet3 n ⊆ completeQCSet n := by
  intro M₃ hM₃
  rw [mem_completeQCSet_iff]
  refine ⟨isSymm_of_mem_qcSet3 hM₃, fun D hD x hx ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i)
    (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (completeQCBlock_mem_qcSet3_nonneg hM₃ hD i j) (hx j))

/-! ### Zames–Falb QCs ($\mathcal{M}_3$) and Combined Existing QC Soundness -/

/-- Repeated ReLU satisfies all Zames–Falb quadratic constraints in $\mathcal{M}_3$. -/
theorem relu_satisfiesQCSet_qcSet3 (n : ℕ) :
    SatisfiesQCSet (qcSet3 n) (repeatedRelu n) :=
  fun _ hM ↦ (relu_satisfiesQC_iff_mem_completeQCSet (isSymm_of_mem_qcSet3 hM)).mpr
    (qcSet3_subset_completeQCSet n hM)

/-- Repeated ReLU satisfies all quadratic constraints in $\mathcal{M}_1$, $\mathcal{M}_2$, and
$\mathcal{M}_3$. -/
theorem relu_satisfiesQCSet_existing (n : ℕ) :
    SatisfiesQCSet (qcSet1 n) (repeatedRelu n) ∧
      SatisfiesQCSet (qcSet2 n) (repeatedRelu n) ∧
      SatisfiesQCSet (qcSet3 n) (repeatedRelu n) :=
  ⟨fun _ hM ↦ (relu_satisfiesQC_iff_mem_completeQCSet (isSymm_of_mem_qcSet1 hM)).mpr
    (qcSet1_subset_completeQCSet n hM),
   fun _ hM ↦ (relu_satisfiesQC_iff_mem_completeQCSet (isSymm_of_mem_qcSet2 hM)).mpr
    (qcSet2_subset_completeQCSet n hM),
   relu_satisfiesQCSet_qcSet3 n⟩

/-! ### Sign Invariance and Functions Characterized by $\mathcal{M}_c$ -/

/-- For any matrix $M$, `flippedRelu n` satisfies the QC defined by $M$ if and only if
`repeatedRelu n` does. -/
theorem satisfiesQC_flippedRelu_iff {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    SatisfiesQC M (flippedRelu n) ↔ SatisfiesQC M (repeatedRelu n) := by
  have heq : ∀ v : Fin n → ℝ,
      Sum.elim v (flippedRelu n v) ⬝ᵥ (M *ᵥ Sum.elim v (flippedRelu n v)) =
        Sum.elim (-v) (repeatedRelu n (-v)) ⬝ᵥ (M *ᵥ Sum.elim (-v) (repeatedRelu n (-v))) := by
    intro v
    have hvec : Sum.elim v (flippedRelu n v) = -Sum.elim (-v) (repeatedRelu n (-v)) := by
      rw [← sumElim_neg, neg_neg, flippedRelu_def]
    rw [hvec, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  simp only [satisfiesQC_iff, heq]
  exact ⟨fun h v ↦ by simpa using h (-v), fun h v ↦ h (-v)⟩

/-- For any QC family $\mathcal{M}$, `flippedRelu n` satisfies $QC(\mathcal{M})$ if and only if
`repeatedRelu n` does. -/
theorem satisfiesQCSet_flippedRelu_iff {n : ℕ}
    (ℳ : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
    SatisfiesQCSet ℳ (flippedRelu n) ↔ SatisfiesQCSet ℳ (repeatedRelu n) :=
  forall₂_congr fun M _ ↦ satisfiesQC_flippedRelu_iff M

private def symmBasisPair {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j 1) +
    Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single i 1)

private lemma symmBasisPair_isSymm {n : ℕ} (i j : Fin n) : (symmBasisPair i j).IsSymm := by
  rw [Matrix.IsSymm, symmBasisPair, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, add_comm]

private lemma symmBasisPair_nonneg {n : ℕ} (i j a b : Fin n) :
    0 ≤ symmBasisPair i j a b := by
  classical
  simp only [symmBasisPair, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  split_ifs <;> norm_num

private lemma dotProduct_vecMulVec_single {n : ℕ} (i j : Fin n) (u w : Fin n → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j 1) *ᵥ w) = u i * w j := by
  classical
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [Pi.single_eq_of_ne hai])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j (fun b _ hbj ↦ by simp [Pi.single_eq_of_ne hbj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

private lemma dotProduct_symmBasisPair_mulVec {n : ℕ} (i j : Fin n) (u w : Fin n → ℝ) :
    u ⬝ᵥ (symmBasisPair i j *ᵥ w) = u i * w j + u j * w i := by
  rw [symmBasisPair, Matrix.add_mulVec, dotProduct_add,
    dotProduct_vecMulVec_single, dotProduct_vecMulVec_single]

private lemma quadForm_fromBlocks_offDiag {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    Sum.elim a b ⬝ᵥ (Matrix.fromBlocks 0 B B 0 *ᵥ Sum.elim a b) =
      a ⬝ᵥ (B *ᵥ b) + b ⬝ᵥ (B *ᵥ a) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]; simp

private lemma quadForm_fromBlocks_topLeft {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    Sum.elim a b ⬝ᵥ (Matrix.fromBlocks B 0 0 0 *ᵥ Sum.elim a b) = a ⬝ᵥ (B *ᵥ a) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]; simp

private lemma quadForm_fromBlocks_botRight {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    Sum.elim a b ⬝ᵥ (Matrix.fromBlocks 0 0 0 B *ᵥ Sum.elim a b) = b ⬝ᵥ (B *ᵥ b) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]; simp

private lemma mem_completeQCSet_of_qcLift {n : ℕ}
    (Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hSymm : Q₂.IsSymm) (hNonneg : ∀ a b, 0 ≤ Q₂ a b) :
    (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n ∈ completeQCSet n :=
  qcSet2_subset_completeQCSet n
    (mem_qcSet2_iff.mpr ⟨Q₂, hSymm, by
      intro x hx
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hNonneg i j) (hx j)), rfl⟩)

private lemma pointwise_dichotomy_of_satisfiesQCSet {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hQC : SatisfiesQCSet (completeQCSet n) F)
    (v : Fin n → ℝ) :
    F v = repeatedRelu n v ∨ F v = flippedRelu n v := by
  classical
  have hcoord : ∀ i : Fin n, F v i = 0 ∨ F v i = v i := by
    intro i
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Pi.single i (1 : ℝ))
    have hEp : Matrix.fromBlocks 0 E E (-(2 : ℝ) • E) ∈ completeQCSet n :=
      qcSet1_subset_completeQCSet n
        (mem_qcSet1_iff.mpr ⟨E, Matrix.isDiag_diagonal _, rfl⟩)
    have hEm : Matrix.fromBlocks 0 (-E) (-E) (-(2 : ℝ) • (-E)) ∈ completeQCSet n :=
      qcSet1_subset_completeQCSet n
        (mem_qcSet1_iff.mpr ⟨-E, (Matrix.isDiag_diagonal _).neg, rfl⟩)
    have hp := hQC _ hEp v
    have hm := hQC _ hEm v
    rw [fromBlocks_zero_diag_quadForm E (Matrix.isDiag_diagonal _) v (F v)] at hp
    rw [fromBlocks_zero_diag_quadForm (-E) (Matrix.isDiag_diagonal _).neg v (F v)] at hm
    have hsum_p : ∑ k : Fin n, E k k * (F v k * (v k - F v k)) =
        F v i * (v i - F v i) := by
      simp [E, Pi.single_apply]
    have hsum_m : ∑ k : Fin n, (-E) k k * (F v k * (v k - F v k)) =
        -(F v i * (v i - F v i)) := by
      simp [E, Pi.single_apply]
    rw [hsum_p] at hp
    rw [hsum_m] at hm
    have hprod : F v i * (v i - F v i) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | hsub
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hsub).symm
  have hBB : ∀ i j : Fin n, 0 ≤ F v i * F v j := fun i j ↦ by
    have hM₂ := mem_completeQCSet_of_qcLift
      (Matrix.fromBlocks 0 0 0 (symmBasisPair i j))
      (by rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        (symmBasisPair_isSymm i j).eq])
      (fun a b ↦ by cases a <;> cases b <;> simp [symmBasisPair_nonneg])
    have hq := hQC _ hM₂ v
    rw [dotProduct_transpose_mul_mul_mulVec, qcLiftMatrix_mulVec_sumElim,
      quadForm_fromBlocks_botRight, dotProduct_symmBasisPair_mulVec] at hq
    linarith
  have hAA : ∀ i j : Fin n, 0 ≤ (F v i - v i) * (F v j - v j) := fun i j ↦ by
    have hM₂ := mem_completeQCSet_of_qcLift
      (Matrix.fromBlocks (symmBasisPair i j) 0 0 0)
      (by rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        (symmBasisPair_isSymm i j).eq])
      (fun a b ↦ by cases a <;> cases b <;> simp [symmBasisPair_nonneg])
    have hq := hQC _ hM₂ v
    rw [dotProduct_transpose_mul_mul_mulVec, qcLiftMatrix_mulVec_sumElim,
      quadForm_fromBlocks_topLeft, dotProduct_symmBasisPair_mulVec] at hq
    simp only [Pi.sub_apply] at hq
    linarith
  have hAB : ∀ i j : Fin n, 0 ≤ (F v i - v i) * F v j + (F v j - v j) * F v i := fun i j ↦ by
    have hM₂ := mem_completeQCSet_of_qcLift
      (Matrix.fromBlocks 0 (symmBasisPair i j) (symmBasisPair i j) 0)
      (by rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        (symmBasisPair_isSymm i j).eq])
      (fun a b ↦ by cases a <;> cases b <;> simp [symmBasisPair_nonneg])
    have hq := hQC _ hM₂ v
    rw [dotProduct_transpose_mul_mul_mulVec, qcLiftMatrix_mulVec_sumElim,
      quadForm_fromBlocks_offDiag, dotProduct_symmBasisPair_mulVec,
      dotProduct_symmBasisPair_mulVec] at hq
    simp only [Pi.sub_apply] at hq
    linarith
  by_contra! hne
  rcases hne with ⟨hne_relu, hne_flip⟩
  have hi_ex : ∃ i : Fin n, F v i ≠ repeatedRelu n v i := by
    by_contra! hall
    exact hne_relu (funext hall)
  have hj_ex : ∃ j : Fin n, F v j ≠ flippedRelu n v j := by
    by_contra! hall
    exact hne_flip (funext hall)
  rcases hi_ex with ⟨i, hi⟩
  rcases hj_ex with ⟨j, hj⟩
  have hi_case : (F v i = 0 ∧ 0 < v i) ∨ (F v i = v i ∧ v i < 0) := by
    rcases hcoord i with h0 | hv
    · exact Or.inl ⟨h0, lt_of_not_ge fun hle ↦ hi (by rw [h0, repeatedRelu_of_nonpos hle])⟩
    · exact Or.inr ⟨hv, lt_of_not_ge fun hle ↦ hi (by rw [hv, repeatedRelu_of_nonneg hle])⟩
  have hj_case : (F v j = 0 ∧ v j < 0) ∨ (F v j = v j ∧ 0 < v j) := by
    rcases hcoord j with h0 | hv
    · exact Or.inl ⟨h0, lt_of_not_ge fun hle ↦ hj (by rw [h0, flippedRelu_of_nonneg hle])⟩
    · exact Or.inr ⟨hv, lt_of_not_ge fun hle ↦ hj (by rw [hv, flippedRelu_of_nonpos hle])⟩
  rcases hi_case with ⟨hFi, hvi⟩ | ⟨hFi, hvi⟩ <;> rcases hj_case with ⟨hFj, hvj⟩ | ⟨hFj, hvj⟩
  · have h1 := hAA i j
    rw [hFi, hFj] at h1
    nlinarith
  · have h1 := hAB i j
    rw [hFi, hFj] at h1
    nlinarith
  · have h1 := hAB i j
    rw [hFi, hFj] at h1
    nlinarith
  · have h1 := hBB i j
    rw [hFi, hFj] at h1
    nlinarith

/-- Exact unconditional characterization of $QC(\mathcal{M}_c)$ for every dimension $n$:
$F \in QC(\mathcal{M}_c)$ if and only if $F(v) \in \{\Phi(v), \Phi^{\mathrm{flip}}(v)\}$ for every
input $v \in \mathbb{R}^n$. -/
theorem satisfiesQCSet_completeQCSet_iff_forall_eq_or {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    SatisfiesQCSet (completeQCSet n) F ↔
      ∀ v : Fin n → ℝ, F v = repeatedRelu n v ∨ F v = flippedRelu n v := by
  refine ⟨pointwise_dichotomy_of_satisfiesQCSet, fun hpt M hM v ↦ ?_⟩
  have hM_symm : M.IsSymm := (mem_completeQCSet_iff.mp hM).1
  have hRelu : SatisfiesQC M (repeatedRelu n) :=
    (relu_satisfiesQC_iff_mem_completeQCSet hM_symm).mpr hM
  have hFlip : SatisfiesQC M (flippedRelu n) :=
    (satisfiesQC_flippedRelu_iff M).mpr hRelu
  rcases hpt v with hv | hv
  · rw [hv]; exact hRelu v
  · rw [hv]; exact hFlip v

/-- Exact characterization of $QC(\mathcal{M}_c)$ in dimension $n = 1$: $F \in QC(\mathcal{M}_c)$
if and only if $F(v)_0 \in \{0, v_0\}$ for every $v \in \mathbb{R}^1$. -/
theorem satisfiesQCSet_completeQCSet_fin_one_iff (F : (Fin 1 → ℝ) → (Fin 1 → ℝ)) :
    SatisfiesQCSet (completeQCSet 1) F ↔
      ∀ v : Fin 1 → ℝ, F v 0 = 0 ∨ F v 0 = v 0 := by
  rw [satisfiesQCSet_completeQCSet_iff_forall_eq_or]
  refine forall_congr' fun v ↦ ?_
  have hExt : ∀ a b : Fin 1 → ℝ, a = b ↔ a 0 = b 0 := fun a b ↦
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [hExt, hExt, repeatedRelu_apply, flippedRelu_apply]
  rcases le_total 0 (v 0) with hv | hv
  · rw [Real.relu_of_nonneg hv, Real.relu_of_nonpos (neg_nonpos.mpr hv), neg_zero, or_comm]
  · rw [Real.relu_of_nonpos hv, Real.relu_of_nonneg (neg_nonneg.mpr hv), neg_neg]

private lemma relu_one : Real.relu (1 : ℝ) = 1 := Real.relu_of_nonneg zero_le_one

private lemma relu_neg_one : Real.relu (-1 : ℝ) = 0 := Real.relu_of_nonpos (by norm_num)

/-- Counterexample to the unguarded global dichotomy $QC(\mathcal{M}_c) = \{\Phi,
\Phi^{\mathrm{flip}}\}$ in dimension $n = 1$: the identity function satisfies all QCs in
$\mathcal{M}_c$ yet equals neither `repeatedRelu 1` nor `flippedRelu 1`. -/
theorem not_thm_ReLUQCs2_fin_one :
    ∃ F : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      SatisfiesQCSet (completeQCSet 1) F ∧ F ≠ repeatedRelu 1 ∧ F ≠ flippedRelu 1 := by
  refine ⟨id, (satisfiesQCSet_completeQCSet_fin_one_iff id).mpr fun v ↦ Or.inr rfl, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h (fun _ ↦ (-1 : ℝ))) 0
    simp only [id_eq, repeatedRelu_apply, relu_neg_one] at h0
    norm_num at h0
  · intro h
    have h0 := congrFun (congrFun h (fun _ ↦ (1 : ℝ))) 0
    simp only [id_eq, flippedRelu_apply, relu_neg_one] at h0
    norm_num at h0

/-- Counterexample to the unguarded global dichotomy $QC(\mathcal{M}_c) = \{\Phi,
\Phi^{\mathrm{flip}}\}$ in any positive dimension $n \ge 1$: switching between `repeatedRelu n` and
`flippedRelu n` according to the sign of $v_0$ satisfies all QCs in $\mathcal{M}_c$ yet equals
neither `repeatedRelu n` nor `flippedRelu n`. -/
theorem not_thm_ReLUQCs2_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : (Fin n → ℝ) → (Fin n → ℝ),
      SatisfiesQCSet (completeQCSet n) F ∧ F ≠ repeatedRelu n ∧ F ≠ flippedRelu n := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let F : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun v ↦ if 0 ≤ v i₀ then repeatedRelu n v else flippedRelu n v
  refine ⟨F, (satisfiesQCSet_completeQCSet_iff_forall_eq_or F).mpr fun v ↦ ?_, ?_, ?_⟩
  · dsimp only [F]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · intro h
    have h0 := congrFun (congrFun h (fun _ ↦ (-1 : ℝ))) i₀
    have hneg : ¬ ((0 : ℝ) ≤ -1) := by norm_num
    simp only [F, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hneg), flippedRelu_apply,
      repeatedRelu_apply, neg_neg, relu_one, relu_neg_one] at h0
    norm_num at h0
  · intro h
    have h0 := congrFun (congrFun h (fun _ ↦ (1 : ℝ))) i₀
    have hpos : (0 : ℝ) ≤ 1 := by norm_num
    simp only [F, ite_eq_left_iff.mpr (fun hle ↦ absurd hpos hle), repeatedRelu_apply,
      flippedRelu_apply, relu_one, relu_neg_one] at h0
    norm_num at h0

/-- Counterexample to the unguarded global dichotomy $QC(\mathcal{M}_c) = \{\Phi,
\Phi^{\mathrm{flip}}\}$ in dimension $n = 2$. -/
theorem not_thm_ReLUQCs2_fin_two :
    ∃ F : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      SatisfiesQCSet (completeQCSet 2) F ∧ F ≠ repeatedRelu 2 ∧ F ≠ flippedRelu 2 :=
  not_thm_ReLUQCs2_of_one_le (by omega)

/-- Repaired characterization of $QC(\mathcal{M}_c)$ for coordinatewise maps when $2 \le n$:
a coordinatewise map $F(v)_i = f_i(v_i)$ satisfies $QC(\mathcal{M}_c)$ if and only if
$F = \Phi$ or $F = \Phi^{\mathrm{flip}}$. -/
theorem satisfiesQCSet_completeQCSet_of_two_le_coordinatewise_iff {n : ℕ} (hn : 2 ≤ n)
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcoord : ∃ f : Fin n → ℝ → ℝ, ∀ v i, F v i = f i (v i)) :
    SatisfiesQCSet (completeQCSet n) F ↔ F = repeatedRelu n ∨ F = flippedRelu n := by
  classical
  rw [satisfiesQCSet_completeQCSet_iff_forall_eq_or]
  refine ⟨fun hpt ↦ ?_, ?_⟩
  · rcases hcoord with ⟨f, hf⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [i₀, i₁] at hv
    have hother : ∀ i : Fin n, ∃ j : Fin n, j ≠ i := fun i ↦
      if h : i = i₀ then ⟨i₁, fun h' ↦ hi₀₁ (h.symm.trans h'.symm)⟩
      else ⟨i₀, fun h' ↦ h h'.symm⟩
    rcases hpt (fun _ ↦ (1 : ℝ)) with h1 | h1
    · left
      ext v i
      rcases hother i with ⟨j, hji⟩
      let w : Fin n → ℝ := fun k ↦ if k = i then v i else 1
      have hwj : w j = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hji
      have hwi_eq : w i = v i := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hw_ne : F w ≠ flippedRelu n w := by
        intro hflip
        have hFj : F w j = f j 1 := by rw [hf w j, hwj]
        have hF1 : F (fun _ ↦ (1 : ℝ)) j = f j 1 := hf (fun _ ↦ (1 : ℝ)) j
        have h1j := congrFun h1 j
        have hflipj := congrFun hflip j
        rw [hF1, repeatedRelu_apply, relu_one] at h1j
        rw [hFj, flippedRelu_apply, hwj, relu_neg_one] at hflipj
        linarith
      have hw_eq : F w = repeatedRelu n w := (hpt w).resolve_right hw_ne
      have hwi := congrFun hw_eq i
      rw [hf w i, hwi_eq, ← hf v i, repeatedRelu_apply, hwi_eq, ← repeatedRelu_apply] at hwi
      exact hwi
    · right
      ext v i
      rcases hother i with ⟨j, hji⟩
      let w : Fin n → ℝ := fun k ↦ if k = i then v i else 1
      have hwj : w j = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hji
      have hwi_eq : w i = v i := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hw_ne : F w ≠ repeatedRelu n w := by
        intro hrelu
        have hFj : F w j = f j 1 := by rw [hf w j, hwj]
        have hF1 : F (fun _ ↦ (1 : ℝ)) j = f j 1 := hf (fun _ ↦ (1 : ℝ)) j
        have h1j := congrFun h1 j
        have hreluj := congrFun hrelu j
        rw [hF1, flippedRelu_apply, relu_neg_one] at h1j
        rw [hFj, repeatedRelu_apply, hwj, relu_one] at hreluj
        linarith
      have hw_eq : F w = flippedRelu n w := (hpt w).resolve_left hw_ne
      have hwi := congrFun hw_eq i
      rw [hf w i, hwi_eq, ← hf v i, flippedRelu_apply, hwi_eq, ← flippedRelu_apply] at hwi
      exact hwi
  · rintro (rfl | rfl) v <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Repaired characterization of $QC(\mathcal{M}_c)$ for coordinatewise maps when $n \ne 1$. -/
theorem satisfiesQCSet_completeQCSet_of_coordinatewise_iff {n : ℕ} (hn : n ≠ 1)
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcoord : ∃ f : Fin n → ℝ → ℝ, ∀ v i, F v i = f i (v i)) :
    SatisfiesQCSet (completeQCSet n) F ↔ F = repeatedRelu n ∨ F = flippedRelu n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨fun _ ↦ Or.inl (funext fun _ ↦ funext fun i ↦ Fin.elim0 i), fun _ M _ v ↦ ?_⟩
    have hz : Sum.elim v (F v) = 0 :=
      funext fun x ↦ by rcases x with i | i <;> exact Fin.elim0 i
    simp [hz]
  · exact satisfiesQCSet_completeQCSet_of_two_le_coordinatewise_iff (by omega) hcoord

private lemma repeatedRelu_ne_flippedRelu_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    repeatedRelu n v ≠ flippedRelu n v := by
  intro h
  apply hv
  ext i
  have hi := congrFun h i
  rw [repeatedRelu_apply, flippedRelu_apply] at hi
  have h1 : 0 ≤ Real.relu (v i) := Real.relu_nonneg (v i)
  have h2 : 0 ≤ Real.relu (-v i) := Real.relu_nonneg (-v i)
  have hr1 : Real.relu (v i) = 0 := by linarith
  have hr2 : Real.relu (-v i) = 0 := by linarith
  have hpos : v i ≤ 0 := by
    by_contra! hlt
    rw [Real.relu_of_nonneg hlt.le] at hr1
    linarith
  have hneg : -v i ≤ 0 := by
    by_contra! hlt
    rw [Real.relu_of_nonneg hlt.le] at hr2
    linarith
  simp only [Pi.zero_apply]
  linarith

private lemma continuous_repeatedRelu (n : ℕ) : Continuous (repeatedRelu n) := by
  rw [continuous_pi_iff]
  intro i
  simp only [repeatedRelu_apply]
  exact Real.continuous_relu.comp (continuous_apply i)

private lemma continuous_flippedRelu (n : ℕ) : Continuous (flippedRelu n) := by
  rw [flippedRelu_def]
  exact (continuous_repeatedRelu n).neg.comp continuous_neg

private lemma eq_along_path {n : ℕ} {F G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hpt : ∀ v : Fin n → ℝ, F v = G v ∨ F v = H v)
    (hne : ∀ v : Fin n → ℝ, v ≠ 0 → G v ≠ H v)
    (γ : ℝ → Fin n → ℝ) (hγ_cont : Continuous γ)
    (hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0)
    (h0 : F (γ 0) = G (γ 0)) :
    F (γ 1) = G (γ 1) := by
  let U₁ : Set ℝ := {t : ℝ | F (γ t) = H (γ t)}ᶜ
  let U₂ : Set ℝ := {t : ℝ | F (γ t) = G (γ t)}ᶜ
  have hU₁ : IsOpen U₁ := (isClosed_eq (hF.comp hγ_cont) (hH.comp hγ_cont)).isOpen_compl
  have hU₂ : IsOpen U₂ := (isClosed_eq (hF.comp hγ_cont) (hG.comp hγ_cont)).isOpen_compl
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro t h1 h2
    rcases hpt (γ t) with hg | hh
    · exact h2 hg
    · exact h1 hh
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro t ht
    by_cases h1 : F (γ t) = H (γ t)
    · right
      intro h2
      exact hne (γ t) (hγ_ne t ht) (h2.symm.trans h1)
    · exact Or.inl h1
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 ∩ U₁ :=
    ⟨Set.left_mem_Icc.mpr zero_le_one, by
      change F (γ 0) ≠ H (γ 0)
      rw [h0]
      exact hne (γ 0) (hγ_ne 0 (Set.left_mem_Icc.mpr zero_le_one))⟩
  have h1_mem : (1 : ℝ) ∈ U₁ :=
    isPreconnected_Icc.subset_left_of_subset_union hU₁ hU₂ hdisj hsub ⟨0, h0_mem⟩
      (Set.right_mem_Icc.mpr zero_le_one)
  exact (hpt (γ 1)).resolve_right h1_mem

private lemma lineSegment_ne_zero_of_disjoint_coords {n : ℕ} {u v : Fin n → ℝ}
    {i j : Fin n} (hui : u i ≠ 0) (huj : u j = 0) (hvj : v j ≠ 0) (t : ℝ) :
    (1 - t) • u + t • v ≠ 0 := by
  intro h0
  have hj := congrFun h0 j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, huj, mul_zero, zero_add,
    Pi.zero_apply] at hj
  rcases mul_eq_zero.mp hj with rfl | h
  · have hi := congrFun h0 i
    simp [hui] at hi
  · exact hvj h

private lemma continuous_lineSegment {n : ℕ} (u v : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦ (1 - t) • u + t • v) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma eq_of_eq_on_basis_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {F G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hpt : ∀ v : Fin n → ℝ, F v = G v ∨ F v = H v)
    (hne : ∀ v : Fin n → ℝ, v ≠ 0 → G v ≠ H v)
    (hzero : H 0 = G 0)
    (hbasis : F (Pi.single ⟨0, by omega⟩ 1) = G (Pi.single ⟨0, by omega⟩ 1)) :
    F = G := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let e₀ : Fin n → ℝ := Pi.single i₀ 1
  let e₁ : Fin n → ℝ := Pi.single i₁ 1
  have he₀_i₀ : e₀ i₀ ≠ 0 := by simp [e₀]
  have he₀_i₁ : e₀ i₁ = 0 := by simp [e₀, hi₀₁.symm]
  have he₁_i₁ : e₁ i₁ ≠ 0 := by simp [e₁]
  have he₁_i₀ : e₁ i₀ = 0 := by simp [e₁, hi₀₁]
  funext v
  by_cases hv : v = 0
  · subst hv
    rcases hpt 0 with h0 | h0
    · exact h0
    · exact h0.trans hzero
  · have hex : ∃ k : Fin n, v k ≠ 0 := by
      by_contra! hall
      exact hv (funext hall)
    rcases hex with ⟨k, hvk⟩
    by_cases hk : k = i₀
    · subst hk
      have he₁_eq : F e₁ = G e₁ := by
        simpa using eq_along_path hF hG hH hpt hne
          (fun t : ℝ ↦ (1 - t) • e₀ + t • e₁) (continuous_lineSegment e₀ e₁)
          (fun t _ ↦ lineSegment_ne_zero_of_disjoint_coords he₀_i₀ he₀_i₁ he₁_i₁ t)
          (by simpa [e₀] using hbasis)
      simpa using eq_along_path hF hG hH hpt hne
        (fun t : ℝ ↦ (1 - t) • e₁ + t • v) (continuous_lineSegment e₁ v)
        (fun t _ ↦ lineSegment_ne_zero_of_disjoint_coords he₁_i₁ he₁_i₀ hvk t)
        (by simpa using he₁_eq)
    · simpa using eq_along_path hF hG hH hpt hne
        (fun t : ℝ ↦ (1 - t) • e₀ + t • v) (continuous_lineSegment e₀ v)
        (fun t _ ↦ lineSegment_ne_zero_of_disjoint_coords
          he₀_i₀ (by simp [e₀, hk]) hvk t)
        (by simpa [e₀] using hbasis)

/-- Repaired characterization of $QC(\mathcal{M}_c)$ for continuous maps when $2 \le n$:
a continuous map $F : \mathbb{R}^n \to \mathbb{R}^n$ satisfies $QC(\mathcal{M}_c)$ if and only if
$F = \Phi$ or $F = \Phi^{\mathrm{flip}}$. -/
theorem satisfiesQCSet_completeQCSet_of_two_le_continuous_iff {n : ℕ} (hn : 2 ≤ n)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : Continuous F) :
    SatisfiesQCSet (completeQCSet n) F ↔ F = repeatedRelu n ∨ F = flippedRelu n := by
  classical
  rw [satisfiesQCSet_completeQCSet_iff_forall_eq_or]
  refine ⟨fun hpt ↦ ?_, ?_⟩
  · have hzero : flippedRelu n 0 = repeatedRelu n 0 := by
      ext k
      simp [repeatedRelu_apply, flippedRelu_apply]
    rcases hpt (Pi.single ⟨0, by omega⟩ 1) with h0 | h0
    · exact Or.inl (eq_of_eq_on_basis_of_two_le hn hcont (continuous_repeatedRelu n)
        (continuous_flippedRelu n) hpt
        (fun _ hv ↦ repeatedRelu_ne_flippedRelu_of_ne_zero hv) hzero h0)
    · exact Or.inr (eq_of_eq_on_basis_of_two_le hn hcont (continuous_flippedRelu n)
        (continuous_repeatedRelu n) (fun v ↦ (hpt v).symm)
        (fun _ hv ↦ (repeatedRelu_ne_flippedRelu_of_ne_zero hv).symm) hzero.symm h0)
  · rintro (rfl | rfl) v <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Repaired characterization of $QC(\mathcal{M}_c)$ for continuous maps when $n \ne 1$. -/
theorem satisfiesQCSet_completeQCSet_of_continuous_iff {n : ℕ} (hn : n ≠ 1)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : Continuous F) :
    SatisfiesQCSet (completeQCSet n) F ↔ F = repeatedRelu n ∨ F = flippedRelu n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨fun _ ↦ Or.inl (funext fun _ ↦ funext fun i ↦ Fin.elim0 i), fun _ M _ v ↦ ?_⟩
    have hz : Sum.elim v (F v) = 0 :=
      funext fun x ↦ by rcases x with i | i <;> exact Fin.elim0 i
    simp [hz]
  · exact satisfiesQCSet_completeQCSet_of_two_le_continuous_iff (by omega) hcont

/-- Nontrivial intended-domain witness in $\mathcal{M}_c \setminus \mathcal{M}_1$ at $n = 2$
satisfied by both `repeatedRelu 2` and `flippedRelu 2`. -/
theorem exists_nontrivial_mem_completeQCSet_fin_two :
    ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      M ∈ completeQCSet 2 ∧ M ∉ qcSet1 2 ∧
        SatisfiesQC M (repeatedRelu 2) ∧ SatisfiesQC M (flippedRelu 2) := by
  let Q₃ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]
  have hQ₃_dh : IsDoublyHyperdominant Q₃ := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Q₃] at hij ⊢
    · fin_cases i <;> simp [Q₃, Fin.sum_univ_two]
    · fin_cases j <;> simp [Q₃, Fin.sum_univ_two]
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ))
  have hM_qc3 : M ∈ qcSet3 2 := mem_qcSet3_iff.mpr ⟨Q₃, hQ₃_dh, rfl⟩
  have hM_qc : M ∈ completeQCSet 2 := qcSet3_subset_completeQCSet 2 hM_qc3
  have hM_not_qc1 : M ∉ qcSet1 2 := by
    rintro h1
    rcases mem_qcSet1_iff.mp h1 with ⟨Q₁, hQ₁, hEq⟩
    have hentry := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inr 1)
    dsimp only [M] at hentry
    rw [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply] at hentry
    have hdiag0 : Q₁ 0 1 = 0 := hQ₁ (by decide)
    rw [hdiag0] at hentry
    simp [Q₃] at hentry
  have hRelu : SatisfiesQC M (repeatedRelu 2) :=
    (relu_satisfiesQC_iff_mem_completeQCSet (isSymm_of_mem_qcSet3 hM_qc3)).mpr hM_qc
  exact ⟨M, hM_qc, hM_not_qc1, hRelu, (satisfiesQC_flippedRelu_iff M).mpr hRelu⟩

end

end Papers.arxiv_2407_06888
