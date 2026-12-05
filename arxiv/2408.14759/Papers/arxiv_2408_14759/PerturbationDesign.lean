module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2408_14759.Model
public import Papers.arxiv_2408_14759.TerminalConstraints

/-!
# Perturbation Variable Design and Attracting-Domain LMIs (Section 4.1)

This module formalizes the augmented closed-loop Takagi-Sugeno fuzzy Markovian jump system and
the perturbation variable design LMI conditions in Section 4.1 of the paper under standard Lean
axioms: the augmented invariant ellipsoid $\Sigma_{\xi, \imath}$, the matrix factorization and
variable substitution transforming the non-convex attracting-domain inequalities into linear matrix
inequalities (LMIs), the automatic positive definiteness and invertibility consequences of the
strict dynamic LMI, and the repaired statement and proof of Lemma 3 together with a counterexample
to the non-strict printed inequality. The projected initial feasible region $\Sigma_{x\xi,\imath}$,
Lemma 4, **OP3**, Lemma 5, **OP4**, and **OP5** are formalized in `OnlineOptimization.lean`.

## Main declarations

* `augState`, `rowBlocks`, `augQuadNormSq`, `augRuleXi`, `blendedAugXi`, `augStateProj`,
  `augControlGain`, `blendedAugControlGain`, `blendedAugXi_mulVec_augState`: Augmented closed-loop
  system.
* `blendedCalP`, `augmentedEllipsoid`, `blendedAttractingCond`, `blendedInputLMICond`,
  `blendedStateLMICond`, `ruleAttractingCond`, `ruleInputLMICond`, `ruleStateLMICond`,
  `rule_attracting_implies_blended_attracting`, `satisfiesInputConstraint_of_blendedInputLMICond`,
  `satisfiesStateConstraint_of_blendedStateLMICond`: Attracting-domain and constraint LMIs.
* `factorizedCalP`, `factorizedCalPInv`, `matrixTheta`, `matrixThetaInv`, `matrixDelta`,
  `matrixGamma`, `congruence_factorizedCalP_eq_matrixDelta`, `factorizedCalP_mul_factorizedCalPInv`,
  `congruence_augRuleXi_eq_matrixGamma`, `recoveredAEta_eq`, `recoveredC_eq`, `lemma3DynLMI`,
  `lemma3InputLMI`, `lemma3StateLMI`, `eq47LMI`, `matrixDelta_posDef_of_lemma3DynLMI`,
  `sub_posDef_of_matrixDelta_posDef`, `isUnit_det_of_factorization`,
  `factorizedCalP_posDef_of_lemma3DynLMI`, `lemma3_perturbation_design`,
  `lemma3_nonstrict_counterexample`: Matrix factorization, perturbation design LMIs, and
  non-strict counterexample.

## Source correspondence

* Section 4.1, equations (31)–(35) (`\label{eq:4-1}`–`\label{eq:4-5}`): `augState`, `augRuleXi`,
  `blendedAugXi`, `augStateProj`, `augControlGain`, `blendedAugControlGain`, `blendedCalP`,
  `augmentedEllipsoid`, `blendedAttractingCond`, `blendedInputLMICond`, `blendedStateLMICond`.
* Section 4.1, equations (36)–(47) (`\label{eq:4-6}`–`\label{eq:4-21}`) and Lemma 3:
  `factorizedCalP`, `factorizedCalPInv`, `matrixTheta`, `matrixDelta`, `matrixGamma`,
  `lemma3DynLMI`, `lemma3InputLMI`, `lemma3StateLMI`, `eq47LMI`, `lemma3_perturbation_design`.

## Formalization notes

* In Lemma 3, equation (40) is printed with $\le 0$, whereas
  strict inequality (33) and Schur complement step (47)
  require $< 0$ (`lemma3_perturbation_design`, `lemma3_nonstrict_counterexample`).
* In equations (35), (42), and (46), $[\mathbf{X}]_{ff} \le [\breve{x}]_e^2$ is a typographical
  index mismatch for $[\breve{x}]_f^2$.
-/

@[expose] public section
namespace Papers.arxiv_2408_14759
open Matrix BigOperators
/-- Real $n \times n$ square matrix over $\mathbb{R}$. -/
abbrev SqMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ
/-- Augmented state vector in $\mathbb{R}^{n_x} \oplus \mathbb{R}^{n_x}$. -/
abbrev AugVec (n_x : ℕ) : Type := Fin n_x ⊕ Fin n_x → ℝ
/-- Real $2n_x \times 2n_x$ augmented block matrix. -/
abbrev AugMat (n_x : ℕ) : Type := Matrix (Fin n_x ⊕ Fin n_x) (Fin n_x ⊕ Fin n_x) ℝ
/-- Mode-indexed augmented vector index $\mathcal{I}_N \times (\mathcal{I}_{n_x} \oplus
\mathcal{I}_{n_x})$. -/
abbrev ModeAugIdx (N n_x : ℕ) : Type := Fin N × (Fin n_x ⊕ Fin n_x)
/-- Row and column index type for the multi-mode dynamic LMI block matrix. -/
abbrev DynIdx (N n_x : ℕ) : Type := (Fin n_x ⊕ Fin n_x) ⊕ ModeAugIdx N n_x
/-- Block matrix indexed by `DynIdx N n_x`. -/
abbrev DynMat (N n_x : ℕ) : Type := Matrix (DynIdx N n_x) (DynIdx N n_x) ℝ
/-! ### 1. Augmented Closed-Loop System -/
/-- Augmented state vector $\xi = [x^T, \eta^T]^T \in \mathbb{R}^{2n_x}$. -/
def augState {n_x : ℕ} (x η : Fin n_x → ℝ) : AugVec n_x := Sum.elim x η
theorem augState_def {n_x : ℕ} (x η : Fin n_x → ℝ) : augState x η = Sum.elim x η := rfl
@[simp] theorem augState_inl {n_x : ℕ} (x η : Fin n_x → ℝ) (i : Fin n_x) : augState x η (Sum.inl i)
    = x i := rfl
@[simp] theorem augState_inr {n_x : ℕ} (x η : Fin n_x → ℝ) (i : Fin n_x) : augState x η (Sum.inr i)
    = η i := rfl
@[simp] theorem augState_comp_inl {n_x : ℕ} (x η : Fin n_x → ℝ) : augState x η ∘ Sum.inl = x := rfl
@[simp] theorem augState_comp_inr {n_x : ℕ} (x η : Fin n_x → ℝ) : augState x η ∘ Sum.inr = η := rfl
@[simp] theorem augState_zero_zero {n_x : ℕ} : augState (0 : Fin n_x → ℝ) 0 = 0 := by
  ext (i | i) <;> rfl
theorem augState_add {n_x : ℕ} (x₁ η₁ x₂ η₂ : Fin n_x → ℝ) : augState (x₁ + x₂) (η₁ + η₂) = augState
    x₁ η₁ + augState x₂ η₂ := by ext (i | i) <;> rfl
theorem augState_sub {n_x : ℕ} (x₁ η₁ x₂ η₂ : Fin n_x → ℝ) : augState (x₁ - x₂) (η₁ - η₂) = augState
    x₁ η₁ - augState x₂ η₂ := by ext (i | i) <;> rfl
theorem augState_smul {n_x : ℕ} (c : ℝ) (x η : Fin n_x → ℝ) : augState (c • x) (c • η) = c •
    augState x η := by ext (i | i) <;> rfl
theorem dotProduct_augState {n_x : ℕ} (x₁ η₁ x₂ η₂ : Fin n_x → ℝ) : augState x₁ η₁ ⬝ᵥ augState x₂ η₂
    = x₁ ⬝ᵥ x₂ + η₁ ⬝ᵥ η₂ := by
  rw [dotProduct_block, augState_comp_inl, augState_comp_inl, augState_comp_inr, augState_comp_inr]
private theorem dotProduct_mulVec_symm {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) (u v
    : n → ℝ) : u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]
/-- Weighted quadratic form $\|\xi\|_S^2 = \xi^T S \xi$ on the augmented state space. -/
def augQuadNormSq {n_x : ℕ} (S : AugMat n_x) (ξ : AugVec n_x) : ℝ := ξ ⬝ᵥ (S *ᵥ ξ)
theorem augQuadNormSq_def {n_x : ℕ} (S : AugMat n_x) (ξ : AugVec n_x) : augQuadNormSq S ξ = ξ ⬝ᵥ (S
    *ᵥ ξ) := rfl
@[simp] theorem augQuadNormSq_zero {n_x : ℕ} (S : AugMat n_x) : augQuadNormSq S 0 = 0 := by
  simp [augQuadNormSq]
@[simp] theorem augQuadNormSq_zero_matrix {n_x : ℕ} (ξ : AugVec n_x) : augQuadNormSq (0 : AugMat
    n_x) ξ = 0 := by
  simp [augQuadNormSq]
theorem augQuadNormSq_add_matrix {n_x : ℕ} (S₁ S₂ : AugMat n_x) (ξ : AugVec n_x) : augQuadNormSq (S₁
    + S₂) ξ = augQuadNormSq S₁ ξ + augQuadNormSq S₂ ξ := by
  simp [augQuadNormSq, add_mulVec, dotProduct_add]
theorem augQuadNormSq_sub_matrix {n_x : ℕ} (S₁ S₂ : AugMat n_x) (ξ : AugVec n_x) : augQuadNormSq (S₁
    - S₂) ξ = augQuadNormSq S₁ ξ - augQuadNormSq S₂ ξ := by
  simp [augQuadNormSq, sub_mulVec, dotProduct_sub]
theorem augQuadNormSq_neg_matrix {n_x : ℕ} (S : AugMat n_x) (ξ : AugVec n_x) : augQuadNormSq (-S) ξ
    = -augQuadNormSq S ξ := by
  simp [augQuadNormSq, neg_mulVec, dotProduct_neg]
theorem augQuadNormSq_smul_matrix {n_x : ℕ} (c : ℝ) (S : AugMat n_x) (ξ : AugVec n_x) :
    augQuadNormSq (c • S) ξ = c * augQuadNormSq S ξ := by
  simp only [augQuadNormSq, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
theorem augQuadNormSq_sum_matrix {ι : Type*} [Fintype ι] {n_x : ℕ} (S : ι → AugMat n_x) (ξ : AugVec
    n_x) : augQuadNormSq (∑ i : ι, S i) ξ = ∑ i : ι, augQuadNormSq (S i) ξ := by
  classical
  unfold augQuadNormSq; induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, ih]
theorem augQuadNormSq_mulVec {n_x : ℕ} (S M : AugMat n_x) (ξ : AugVec n_x) : augQuadNormSq S (M *ᵥ
    ξ) = augQuadNormSq (Mᵀ * S * M) ξ := by
  simp only [augQuadNormSq, ← mulVec_mulVec]; rw [dotProduct_mulVec ξ Mᵀ, vecMul_transpose]
theorem augQuadNormSq_nonneg {n_x : ℕ} {S : AugMat n_x} (hS : S.PosSemidef) (ξ : AugVec n_x) : 0 ≤
    augQuadNormSq S ξ := by
  simpa [augQuadNormSq] using (posSemidef_iff_dotProduct_mulVec.mp hS).2 ξ
theorem augQuadNormSq_pos {n_x : ℕ} {S : AugMat n_x} (hS : S.PosDef) {ξ : AugVec n_x} (hξ : ξ ≠ 0) :
    0 < augQuadNormSq S ξ := by
  simpa [augQuadNormSq] using (posDef_iff_dotProduct_mulVec.mp hS).2 hξ
theorem augQuadNormSq_fromBlocks_diag {n_x : ℕ} (A D : SqMat n_x) (x η : Fin n_x → ℝ) :
    augQuadNormSq (Matrix.fromBlocks A 0 0 D) (augState x η) = quadNormSq A x + quadNormSq D η := by
  simp [augQuadNormSq, quadNormSq_def, augState, fromBlocks_mulVec, dotProduct_block]
/-- Horizontal $1 \times 2$ block row matrix $\begin{bmatrix} A & B \end{bmatrix}$. -/
def rowBlocks {m l n α : Type*} (A : Matrix m l α) (B : Matrix m n α) : Matrix m (l ⊕ n) α :=
    Matrix.of fun r c => Sum.elim (A r) (B r) c
theorem rowBlocks_def {m l n α : Type*} (A : Matrix m l α) (B : Matrix m n α) :
    rowBlocks A B = Matrix.of fun r c => Sum.elim (A r) (B r) c := rfl
@[simp] theorem rowBlocks_apply_inl {m l n α : Type*} (A : Matrix m l α) (B : Matrix m n α) (r : m)
    (c : l) : rowBlocks A B r (Sum.inl c) = A r c := rfl
@[simp] theorem rowBlocks_apply_inr {m l n α : Type*} (A : Matrix m l α) (B : Matrix m n α) (r : m)
    (c : n) : rowBlocks A B r (Sum.inr c) = B r c := rfl
@[simp] theorem rowBlocks_zero {m l n α : Type*} [Zero α] : rowBlocks (0 : Matrix m l α) (0 : Matrix
    m n α) = 0 := by ext r (c | c) <;> rfl
theorem rowBlocks_add {m l n α : Type*} [Add α] (A₁ : Matrix m l α) (B₁ : Matrix m n α) (A₂ : Matrix
    m l α) (B₂ : Matrix m n α) : rowBlocks A₁ B₁ + rowBlocks A₂ B₂ = rowBlocks (A₁ + A₂) (B₁ + B₂)
    := by ext r (c | c) <;> rfl
theorem rowBlocks_smul {m l n R α : Type*} [SMul R α] (c : R) (A : Matrix m l α) (B : Matrix m n α)
    : c • rowBlocks A B = rowBlocks (c • A) (c • B) := by ext r (j | j) <;> rfl
theorem rowBlocks_sum {ι m l n α : Type*} [AddCommMonoid α] (s : Finset ι) (A : ι → Matrix m l α) (B
    : ι → Matrix m n α) : (∑ i ∈ s, rowBlocks (A i) (B i)) = rowBlocks (∑ i ∈ s, A i) (∑ i ∈ s, B i)
    := by
  classical
  induction s using Finset.induction_on with
  | empty => ext r (c | c) <;> simp [rowBlocks]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, rowBlocks_add]
theorem mul_rowBlocks {k m l n α : Type*} [Fintype m] [NonUnitalNonAssocSemiring α] (M : Matrix k m
    α) (A : Matrix m l α) (B : Matrix m n α) : M * rowBlocks A B = rowBlocks (M * A) (M * B) := by
  ext r (c | c) <;> simp [rowBlocks, Matrix.mul_apply]
theorem rowBlocks_mul_fromBlocks {m l n p q α : Type*} [Fintype l] [Fintype n]
    [NonUnitalNonAssocSemiring α] (A : Matrix m l α) (B : Matrix m n α) (C₁₁ : Matrix l p α) (C₁₂ :
    Matrix l q α) (C₂₁ : Matrix n p α) (C₂₂ : Matrix n q α) : rowBlocks A B * Matrix.fromBlocks C₁₁
    C₁₂ C₂₁ C₂₂ = rowBlocks (A * C₁₁ + B * C₂₁) (A * C₁₂ + B * C₂₂) := by
  ext r (c | c) <;> simp [rowBlocks, fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type]
theorem rowBlocks_mulVec_augState {m n_x : ℕ} (A B : Matrix (Fin m) (Fin n_x) ℝ) (x η : Fin n_x → ℝ)
    : rowBlocks A B *ᵥ augState x η = A *ᵥ x + B *ᵥ η := by
  ext r; simp [rowBlocks, augState, mulVec, dotProduct, Fintype.sum_sum_type]
/-- Rule-pair augmented closed-loop state transition matrix $\Xi_{\imath, \hbar\upsilon}$. -/
def augRuleXi {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x n_u) (i :
    Fin N) (ħ : Fin t) (υ : Fin v) : AugMat n_x := Matrix.fromBlocks (sys.tildePi ctrl.K i ħ υ)
    (sys.B i ħ * ctrl.C i υ) 0 (ctrl.A_eta i υ)
theorem augRuleXi_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x
    n_u) (i : Fin N) (ħ : Fin t) (υ : Fin v) : augRuleXi sys ctrl i ħ υ = Matrix.fromBlocks
    (sys.tildePi ctrl.K i ħ υ) (sys.B i ħ * ctrl.C i υ) 0 (ctrl.A_eta i υ) := rfl
/-- Blended augmented closed-loop state transition matrix $\Xi_{\imath\theta\vartheta}$. -/
def blendedAugXi {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x n_u) (i
    : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) : AugMat n_x := ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) •
    augRuleXi sys ctrl i ħ υ
theorem blendedAugXi_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x
    n_u) (i : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) : blendedAugXi sys ctrl i θ ϑ = ∑ ħ : Fin t, ∑
    υ : Fin v, (θ ħ * ϑ υ) • augRuleXi sys ctrl i ħ υ := rfl
/-- State extraction matrix $\mathbb{E} = \begin{bmatrix} I_{n_x} & 0 \end{bmatrix}$. -/
def augStateProj {n_x : ℕ} : Matrix (Fin n_x) (Fin n_x ⊕ Fin n_x) ℝ := rowBlocks 1 0
theorem augStateProj_def {n_x : ℕ} : (augStateProj : Matrix (Fin n_x) (Fin n_x ⊕ Fin n_x) ℝ) =
    rowBlocks 1 0 := rfl
/-- Rule-level augmented control gain matrix $\Lambda_{\imath, \upsilon}$. -/
def augControlGain {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (i : Fin N) (υ : Fin v) :
    Matrix (Fin n_u) (Fin n_x ⊕ Fin n_x) ℝ := rowBlocks (ctrl.K i υ) (ctrl.C i υ)
theorem augControlGain_def {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (i : Fin N) (υ : Fin
    v) : augControlGain ctrl i υ = rowBlocks (ctrl.K i υ) (ctrl.C i υ) := rfl
/-- Blended augmented control gain matrix $\Lambda_{\imath\vartheta}$. -/
def blendedAugControlGain {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (i : Fin N) (ϑ : Fin
    v → ℝ) : Matrix (Fin n_u) (Fin n_x ⊕ Fin n_x) ℝ := ∑ υ : Fin v, ϑ υ • augControlGain ctrl i υ
theorem blendedAugControlGain_def {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (i : Fin N)
    (ϑ : Fin v → ℝ) : blendedAugControlGain ctrl i ϑ = ∑ υ : Fin v, ϑ υ • augControlGain ctrl i υ :=
    rfl
theorem blendedAugControlGain_eq_rowBlocks {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (i :
    Fin N) (ϑ : Fin v → ℝ) : blendedAugControlGain ctrl i ϑ = rowBlocks (ctrl.blendedK i ϑ)
    (ctrl.blendedC i ϑ) := by
  simp only [blendedAugControlGain, augControlGain, rowBlocks_smul, rowBlocks_sum]; rfl
/-- Multiplying $\xi = [x^T, \eta^T]^T$ by $\mathbb{E}$ extracts the plant state $x$. -/
@[simp] theorem augStateProj_mulVec_augState {n_x : ℕ} (x η : Fin n_x → ℝ) : augStateProj *ᵥ
    augState x η = x := by
  rw [augStateProj, rowBlocks_mulVec_augState, one_mulVec, zero_mulVec, add_zero]
/-- Applying $\Lambda_{\imath\vartheta}$ to $\xi = [x^T, \eta^T]^T$ yields the DPO control input. -/
@[simp] theorem blendedAugControlGain_mulVec_augState {N v n_x n_u : ℕ} (ctrl : DPOController N v
    n_x n_u) (i : Fin N) (ϑ : Fin v → ℝ) (x η : Fin n_x → ℝ) : blendedAugControlGain ctrl i ϑ *ᵥ
    augState x η = ctrl.controlInput i ϑ x η := by
  rw [blendedAugControlGain_eq_rowBlocks, rowBlocks_mulVec_augState]; rfl
/-- Applying $\Lambda_{\imath, \upsilon}$ to $\xi$ yields the rule-level control input. -/
@[simp] theorem augControlGain_mulVec_augState {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (υ : Fin v) (x η : Fin n_x → ℝ) : augControlGain ctrl i υ *ᵥ augState x η =
    ctrl.ruleControlInput i υ x η := by
  rw [augControlGain, rowBlocks_mulVec_augState]; rfl
/-- Block form of the blended augmented transition matrix $\Xi_{\imath\theta\vartheta}$. -/
theorem blendedAugXi_eq_fromBlocks {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl :
    DPOController N v n_x n_u) (i : Fin N) {θ : Fin t → ℝ} (hθ : IsMembershipWeight θ) (ϑ : Fin v →
    ℝ) : blendedAugXi sys ctrl i θ ϑ = Matrix.fromBlocks (sys.blendedTildeA ctrl.K i θ ϑ)
    (sys.blendedB i θ * ctrl.blendedC i ϑ) 0 (ctrl.blendedAEta i ϑ) := by
  ext (r | r) (c | c)
  · simp [blendedAugXi, augRuleXi, FMJS.blendedTildeA_def, Matrix.sum_apply]
  · have h12 : (∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) • (sys.B i ħ * ctrl.C i υ)) =
        sys.blendedB i θ * ctrl.blendedC i ϑ := by
      change (∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) • (sys.B i ħ * ctrl.C i υ)) =
        (∑ ħ : Fin t, θ ħ • sys.B i ħ) * (∑ υ : Fin v, ϑ υ • ctrl.C i υ)
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl (fun ħ _ => ?_)
      rw [Matrix.mul_sum]; refine Finset.sum_congr rfl (fun υ _ => ?_)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [blendedAugXi, augRuleXi, Matrix.sum_apply, ← h12]
  · simp [blendedAugXi, augRuleXi, Matrix.sum_apply]
  · change (∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) • augRuleXi sys ctrl i ħ υ) (Sum.inr r)
        (Sum.inr c) = (∑ υ : Fin v, ϑ υ • ctrl.A_eta i υ) r c
    simp only [augRuleXi, Matrix.sum_apply, Matrix.smul_apply, fromBlocks_apply₂₂, smul_eq_mul]
    calc ∑ ħ : Fin t, ∑ υ : Fin v, θ ħ * ϑ υ * ctrl.A_eta i υ r c
        = (∑ ħ : Fin t, θ ħ) * (∑ υ : Fin v, ϑ υ * ctrl.A_eta i υ r c) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun ħ _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun υ _ => by ring)
      _ = ∑ υ : Fin v, ϑ υ * ctrl.A_eta i υ r c := by rw [hθ.sum_eq_one, one_mul]
/-- Closed-loop augmented state update under $\Xi_{\imath\theta\vartheta}$. -/
theorem blendedAugXi_mulVec_augState {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl :
    DPOController N v n_x n_u) (i : Fin N) {θ : Fin t → ℝ} {ϑ : Fin v → ℝ} (hθ : IsMembershipWeight
    θ) (hϑ : IsMembershipWeight ϑ) (x η : Fin n_x → ℝ) : blendedAugXi sys ctrl i θ ϑ *ᵥ augState x η
    = augState (sys.stepState i θ x (ctrl.controlInput i ϑ x η)) (ctrl.stepEta i ϑ η) := by
  rw [blendedAugXi_eq_fromBlocks sys ctrl i hθ ϑ, augState, fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
  congr 1
  · rw [sys.blendedTildeA_eq ctrl.K i hϑ]
    change (sys.blendedA i θ + sys.blendedB i θ * ctrl.blendedK i ϑ) *ᵥ x + (sys.blendedB i θ *
        ctrl.blendedC i ϑ) *ᵥ η = sys.blendedA i θ *ᵥ x + sys.blendedB i θ *ᵥ (ctrl.blendedK i ϑ *ᵥ
        x + ctrl.blendedC i ϑ *ᵥ η)
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, add_assoc]
  · rw [zero_mulVec, zero_add]; rfl
/-! ### 2. Augmented Ellipsoid $\Sigma_{\xi, \imath}$ and Attracting Domain Conditions -/
/-- Fuzzy-blended augmented Lyapunov matrix $\mathcal{P}_{\imath\vartheta}$. -/
def blendedCalP {N v n_x : ℕ} (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin N) (ϑ : Fin v → ℝ) :
    AugMat n_x := ∑ υ : Fin v, ϑ υ • calP_fam i υ
theorem blendedCalP_def {N v n_x : ℕ} (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin N) (ϑ : Fin v
    → ℝ) : blendedCalP calP_fam i ϑ = ∑ υ : Fin v, ϑ υ • calP_fam i υ := rfl
theorem augQuadNormSq_blendedCalP {N v n_x : ℕ} (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) (ξ : AugVec n_x) : augQuadNormSq (blendedCalP calP_fam i ϑ) ξ = ∑ υ : Fin v, ϑ υ
    * augQuadNormSq (calP_fam i υ) ξ := by
  simp only [blendedCalP, augQuadNormSq_sum_matrix, augQuadNormSq_smul_matrix]
theorem blendedCalP_posSemidef {N v n_x : ℕ} {calP_fam : Fin N → Fin v → AugMat n_x} {i : Fin N} {ϑ
    : Fin v → ℝ} (hϑ : IsMembershipWeight ϑ) (hP : ∀ υ : Fin v, (calP_fam i υ).PosSemidef) :
    (blendedCalP calP_fam i ϑ).PosSemidef := posSemidef_sum Finset.univ (fun υ _ => (hP υ).smul
    (hϑ.nonneg υ))
theorem blendedCalP_posDef {N v n_x : ℕ} {calP_fam : Fin N → Fin v → AugMat n_x} {i : Fin N} {ϑ :
    Fin v → ℝ} (hϑ : IsMembershipWeight ϑ) (hP : ∀ υ : Fin v, (calP_fam i υ).PosDef) : (blendedCalP
    calP_fam i ϑ).PosDef := by
  have h_herm : (blendedCalP calP_fam i ϑ).IsHermitian := (blendedCalP_posSemidef hϑ (fun υ => (hP
      υ).posSemidef)).isHermitian
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun ξ hξ => ?_⟩
  change 0 < augQuadNormSq (blendedCalP calP_fam i ϑ) ξ; rw [augQuadNormSq_blendedCalP]
  rcases hϑ.exists_pos with ⟨υ₀, hυ₀⟩
  exact lt_of_lt_of_le (mul_pos hυ₀ (augQuadNormSq_pos (hP υ₀) hξ)) (Finset.single_le_sum (fun υ _
      => mul_nonneg (hϑ.nonneg υ) (augQuadNormSq_nonneg (hP υ).posSemidef ξ)) (Finset.mem_univ υ₀))
/-- Augmented invariant ellipsoid $\Sigma_{\xi, \imath}$. -/
def augmentedEllipsoid {N v n_x : ℕ} (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin N) (ϑ : Fin v
    → ℝ) : Set (AugVec n_x) := {ξ | augQuadNormSq (blendedCalP calP_fam i ϑ) ξ ≤ 1}
@[simp, grind =] theorem mem_augmentedEllipsoid_iff {N v n_x : ℕ} {calP_fam : Fin N → Fin v → AugMat
    n_x} {i : Fin N} {ϑ : Fin v → ℝ} {ξ : AugVec n_x} : ξ ∈ augmentedEllipsoid calP_fam i ϑ ↔
    augQuadNormSq (blendedCalP calP_fam i ϑ) ξ ≤ 1 := Iff.rfl
theorem zero_mem_augmentedEllipsoid {N v n_x : ℕ} (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin
    N) (ϑ : Fin v → ℝ) : (0 : AugVec n_x) ∈ augmentedEllipsoid calP_fam i ϑ := by
  simp [augmentedEllipsoid]
/-- Blended attracting-domain strict contractivity condition on $\mathcal{P}_{\imath\vartheta}$. -/
def blendedAttractingCond {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x
    n_u) (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin N) (θ : Fin t → ℝ) (ϑ ϑ_next : Fin v → ℝ)
    : Prop := (-((blendedAugXi sys ctrl i θ ϑ)ᵀ * (∑ j : Fin N, sys.P i j • blendedCalP calP_fam j
    ϑ_next) * blendedAugXi sys ctrl i θ ϑ - blendedCalP calP_fam i ϑ)).PosDef
/-- Blended hard input constraint LMI condition on $\Sigma_{\xi, \imath}$. -/
def blendedInputLMICond {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (calP_fam : Fin N → Fin
    v → AugMat n_x) (U_bold : SqMat n_u) (u_max : Fin n_u → ℝ) (i : Fin N) (ϑ : Fin v → ℝ) : Prop :=
    (-Matrix.fromBlocks (-U_bold) (blendedAugControlGain ctrl i ϑ) (blendedAugControlGain ctrl i ϑ)ᵀ
    (-blendedCalP calP_fam i ϑ)).PosSemidef ∧ ∀ e : Fin n_u, U_bold e e ≤ (u_max e) ^ 2
/-- Blended hard state constraint LMI condition on $\Sigma_{\xi, \imath}$. -/
def blendedStateLMICond {N v n_x : ℕ} (calP_fam : Fin N → Fin v → AugMat n_x) (X_bold Φ : SqMat n_x)
    (x_max : Fin n_x → ℝ) (i : Fin N) (ϑ : Fin v → ℝ) : Prop := (-Matrix.fromBlocks (-X_bold) (Φ *
    augStateProj) (Φ * augStateProj)ᵀ (-blendedCalP calP_fam i ϑ)).PosSemidef ∧ ∀ f : Fin n_x,
    X_bold f f ≤ (x_max f) ^ 2
/-- Rule-level attracting-domain strict contractivity condition. -/
def ruleAttractingCond {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x
    n_u) (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin N) (ħ : Fin t) (υ ω : Fin v) : Prop :=
    (-((augRuleXi sys ctrl i ħ υ)ᵀ * (∑ j : Fin N, sys.P i j • calP_fam j ω) * augRuleXi sys ctrl i
    ħ υ - calP_fam i υ)).PosDef
/-- Rule-level hard input constraint LMI condition on $\mathcal{P}_{\imath, \upsilon}$. -/
def ruleInputLMICond {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (calP_fam : Fin N → Fin v
    → AugMat n_x) (U_bold : SqMat n_u) (u_max : Fin n_u → ℝ) (i : Fin N) (υ : Fin v) : Prop :=
    (-Matrix.fromBlocks (-U_bold) (augControlGain ctrl i υ) (augControlGain ctrl i υ)ᵀ (-calP_fam i
    υ)).PosSemidef ∧ ∀ e : Fin n_u, U_bold e e ≤ (u_max e) ^ 2
/-- Rule-level hard state constraint LMI condition on $\mathcal{P}_{\imath, \upsilon}$. -/
def ruleStateLMICond {N v n_x : ℕ} (calP_fam : Fin N → Fin v → AugMat n_x) (X_bold Φ : SqMat n_x)
    (x_max : Fin n_x → ℝ) (i : Fin N) (υ : Fin v) : Prop := (-Matrix.fromBlocks (-X_bold) (Φ *
    augStateProj) (Φ * augStateProj)ᵀ (-calP_fam i υ)).PosSemidef ∧ ∀ f : Fin n_x, X_bold f f ≤
    (x_max f) ^ 2
/-- Jensen inequality for a positive semidefinite quadratic form over a simplex. -/
theorem dotProduct_mulVec_convex_sum_le {ι n : Type*} [Fintype ι] [Fintype n] {Q : Matrix n n ℝ} (hQ
    : Q.PosSemidef) {w : ι → ℝ} (hw_nonneg : ∀ a : ι, 0 ≤ w a) (hw_sum : ∑ a : ι, w a = 1) (z : ι →
    n → ℝ) : (∑ a : ι, w a • z a) ⬝ᵥ (Q *ᵥ (∑ a : ι, w a • z a)) ≤ ∑ a : ι, w a * (z a ⬝ᵥ (Q *ᵥ z
    a)) := by
  let z_bar : n → ℝ := ∑ a : ι, w a • z a; have hQT : Qᵀ = Q := by
    have h1 := hQ.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hQ_symm : ∀ u v : n → ℝ, u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := dotProduct_mulVec_symm hQT
  have h_sum_zbar : (∑ a : ι, w a * (z a ⬝ᵥ (Q *ᵥ z_bar))) = z_bar ⬝ᵥ (Q *ᵥ z_bar) := by
    simp only [z_bar, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => by ring))
  have h_diff_nonneg : 0 ≤ ∑ a : ι, w a * ((z a - z_bar) ⬝ᵥ (Q *ᵥ (z a - z_bar))) := by
    refine Finset.sum_nonneg (fun a _ => mul_nonneg (hw_nonneg a) ?_)
    simpa using (posSemidef_iff_dotProduct_mulVec.mp hQ).2 (z a - z_bar)
  have h_expand : (∑ a : ι, w a * ((z a - z_bar) ⬝ᵥ (Q *ᵥ (z a - z_bar)))) = (∑ a : ι, w a * (z a ⬝ᵥ
      (Q *ᵥ z a))) - z_bar ⬝ᵥ (Q *ᵥ z_bar) := by
    have h_term : ∀ a : ι, (z a - z_bar) ⬝ᵥ (Q *ᵥ (z a - z_bar)) = z a ⬝ᵥ (Q *ᵥ z a) - 2 * (z a ⬝ᵥ
        (Q *ᵥ z_bar)) + z_bar ⬝ᵥ (Q *ᵥ z_bar) := fun a => by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQ_symm z_bar (z a)]; ring
    simp_rw [h_term, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h_mid : (∑ a : ι, w a * (2 * (z a ⬝ᵥ (Q *ᵥ z_bar)))) = 2 * (z_bar ⬝ᵥ (Q *ᵥ z_bar)) := by
      rw [← h_sum_zbar, Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
    have h_last : (∑ a : ι, w a * (z_bar ⬝ᵥ (Q *ᵥ z_bar))) = z_bar ⬝ᵥ (Q *ᵥ z_bar) := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [h_mid, h_last]; ring
  linarith
private theorem triple_sum_weight_mul_of_middle {t v : ℕ} {θ : Fin t → ℝ} {ϑ ϑ_next : Fin v → ℝ} (hθ
    : IsMembershipWeight θ) (hϑ_next : IsMembershipWeight ϑ_next) (f : Fin v → ℝ) : (∑ υ : Fin v, ϑ
    υ * f υ) = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * f υ := by
  have h : ∀ ħ : Fin t, ∀ υ : Fin v, (∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * f υ) = θ ħ * (ϑ υ * f υ)
      := fun ħ υ => by
    calc ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * f υ = ∑ ω : Fin v, (θ ħ * (ϑ υ * f υ)) * ϑ_next ω :=
        Finset.sum_congr rfl (fun ω _ => by ring)
      _ = θ ħ * (ϑ υ * f υ) := by rw [← Finset.mul_sum, hϑ_next.sum_eq_one, mul_one]
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, hθ.sum_eq_one, one_mul]
theorem augQuadNormSq_expected_blendedAugXi_le {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl :
    DPOController N v n_x n_u) (Phi_fam : Fin N → Fin v → AugMat n_x) (i : Fin N) {θ : Fin t → ℝ} {ϑ
    ϑ_next : Fin v → ℝ} (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) (hϑ_next :
    IsMembershipWeight ϑ_next) (hPhi : ∀ j ω, (Phi_fam j ω).PosSemidef) (ξ : AugVec n_x) :
    let Q_rule := fun ω => ∑ j : Fin N, sys.P i j • Phi_fam j ω;
    let Q := ∑ j : Fin N, sys.P i j • (∑ ω : Fin v, ϑ_next ω • Phi_fam j ω); Q.PosSemidef ∧
      augQuadNormSq Q (blendedAugXi sys ctrl i θ ϑ *ᵥ ξ) ≤
        ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v,
          (θ ħ * ϑ υ * ϑ_next ω) *
            augQuadNormSq
              ((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule ω * augRuleXi sys ctrl i ħ υ) ξ := by
  intro Q_rule Q; have hQ_eq : Q = ∑ ω : Fin v, ϑ_next ω • Q_rule ω := by
    simp only [Q, Q_rule, Finset.smul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun j _ => smul_comm _ _ _))
  have hQ_rule_psd : ∀ ω : Fin v, (Q_rule ω).PosSemidef := fun ω => posSemidef_sum Finset.univ (fun
      j _ => (hPhi j ω).smul (sys.entry_nonneg i j))
  have hQ_psd : Q.PosSemidef := by
    rw [hQ_eq]
    exact posSemidef_sum Finset.univ (fun ω _ => (hQ_rule_psd ω).smul (hϑ_next.nonneg ω))
  refine ⟨hQ_psd, ?_⟩
  let w : Fin t × Fin v → ℝ := fun p => θ p.1 * ϑ p.2
  have hw_nonneg : ∀ p : Fin t × Fin v, 0 ≤ w p := fun p => mul_nonneg (hθ.nonneg p.1) (hϑ.nonneg
      p.2)
  have hw_sum : ∑ p : Fin t × Fin v, w p = 1 := by
    rw [Fintype.sum_prod_type]; exact hθ.sum_mul_eq_one hϑ
  have hXi_mulVec : blendedAugXi sys ctrl i θ ϑ *ᵥ ξ = ∑ p : Fin t × Fin v, w p • (augRuleXi sys
      ctrl i p.1 p.2 *ᵥ ξ) := by
    have h_blended : blendedAugXi sys ctrl i θ ϑ = ∑ p : Fin t × Fin v, w p • augRuleXi sys ctrl i
        p.1 p.2 := (Fintype.sum_prod_type (fun p : Fin t × Fin v => w p • augRuleXi sys ctrl i p.1
        p.2)).symm
    rw [h_blended, sum_smul_matrix_mulVec]
  have h_jensen : augQuadNormSq Q (blendedAugXi sys ctrl i θ ϑ *ᵥ ξ) ≤ ∑ p : Fin t × Fin v, w p *
      augQuadNormSq Q (augRuleXi sys ctrl i p.1 p.2 *ᵥ ξ) := by
    rw [hXi_mulVec]
    exact dotProduct_mulVec_convex_sum_le hQ_psd hw_nonneg hw_sum (fun p => augRuleXi sys ctrl i p.1
        p.2 *ᵥ ξ)
  have h_triple_Q : (∑ p : Fin t × Fin v, w p * augQuadNormSq Q (augRuleXi sys ctrl i p.1 p.2 *ᵥ ξ))
      = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * augQuadNormSq ((augRuleXi
      sys ctrl i ħ υ)ᵀ * Q_rule ω * augRuleXi sys ctrl i ħ υ) ξ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ħ _ => Finset.sum_congr rfl (fun υ _ => ?_))
    rw [hQ_eq, augQuadNormSq_sum_matrix, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [augQuadNormSq_smul_matrix, augQuadNormSq_mulVec]; dsimp [w]; ring
  linarith
/-- Rule-level attracting-domain inequalities imply the blended attracting-domain condition. -/
theorem rule_attracting_implies_blended_attracting {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {ctrl : DPOController N v n_x n_u} {calP_fam : Fin N → Fin v → AugMat n_x} {i : Fin N} {θ : Fin
    t → ℝ} {ϑ ϑ_next : Fin v → ℝ} (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) (hϑ_next :
    IsMembershipWeight ϑ_next) (hP : ∀ j ω, (calP_fam j ω).PosDef) (h_rule : ∀ ħ υ ω,
    ruleAttractingCond sys ctrl calP_fam i ħ υ ω) : blendedAttractingCond sys ctrl calP_fam i θ ϑ
    ϑ_next := by
  unfold blendedAttractingCond; let Q_rule := fun ω => ∑ j : Fin N, sys.P i j • calP_fam j ω
  let Q := ∑ j : Fin N, sys.P i j • blendedCalP calP_fam j ϑ_next
  have hQ_psd : Q.PosSemidef := (augQuadNormSq_expected_blendedAugXi_le sys ctrl calP_fam i hθ hϑ
      hϑ_next (fun j ω => (hP j ω).posSemidef) 0).1
  have h_herm : (-((blendedAugXi sys ctrl i θ ϑ)ᵀ * Q * blendedAugXi sys ctrl i θ ϑ - blendedCalP
      calP_fam i ϑ)).IsHermitian := by
    rw [neg_sub]; refine (blendedCalP_posDef hϑ (hP i)).isHermitian.sub ?_
    simpa [conjTranspose_eq_transpose_of_trivial] using (hQ_psd.conjTranspose_mul_mul_same
        (blendedAugXi sys ctrl i θ ϑ)).isHermitian
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun ξ hξ => ?_⟩
  change 0 < augQuadNormSq (-((blendedAugXi sys ctrl i θ ϑ)ᵀ * Q * blendedAugXi sys ctrl i θ ϑ -
      blendedCalP calP_fam i ϑ)) ξ
  rw [neg_sub, augQuadNormSq_sub_matrix, ← augQuadNormSq_mulVec]
  have h_jensen := (augQuadNormSq_expected_blendedAugXi_le sys ctrl calP_fam i hθ hϑ hϑ_next (fun j
      ω => (hP j ω).posSemidef) ξ).2
  have h_triple_P : augQuadNormSq (blendedCalP calP_fam i ϑ) ξ = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin
      v, (θ ħ * ϑ υ * ϑ_next ω) * augQuadNormSq (calP_fam i υ) ξ := by
    rw [augQuadNormSq_blendedCalP]
    exact triple_sum_weight_mul_of_middle hθ hϑ_next (fun υ => augQuadNormSq (calP_fam i υ) ξ)
  have h_combine : (∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * augQuadNormSq
      (-((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule ω * augRuleXi sys ctrl i ħ υ - calP_fam i υ)) ξ) =
      augQuadNormSq (blendedCalP calP_fam i ϑ) ξ - ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ
      * ϑ_next ω) * augQuadNormSq ((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule ω * augRuleXi sys ctrl i ħ
      υ) ξ := by
    rw [h_triple_P]; simp_rw [neg_sub, augQuadNormSq_sub_matrix, mul_sub, Finset.sum_sub_distrib]
  rcases hθ.exists_pos with ⟨ħ₀, hħ₀⟩; rcases hϑ.exists_pos with ⟨υ₀, hυ₀⟩
  rcases hϑ_next.exists_pos with ⟨ω₀, hω₀⟩
  have h_pos₀ : 0 < (θ ħ₀ * ϑ υ₀ * ϑ_next ω₀) * augQuadNormSq (-((augRuleXi sys ctrl i ħ₀ υ₀)ᵀ *
      Q_rule ω₀ * augRuleXi sys ctrl i ħ₀ υ₀ - calP_fam i υ₀)) ξ := mul_pos (mul_pos (mul_pos hħ₀
      hυ₀) hω₀) (augQuadNormSq_pos (h_rule ħ₀ υ₀ ω₀) hξ)
  have h_term_nonneg : ∀ ħ υ ω, 0 ≤ (θ ħ * ϑ υ * ϑ_next ω) * augQuadNormSq (-((augRuleXi sys ctrl i
      ħ υ)ᵀ * Q_rule ω * augRuleXi sys ctrl i ħ υ - calP_fam i υ)) ξ := fun ħ υ ω => mul_nonneg
      (mul_nonneg (mul_nonneg (hθ.nonneg ħ) (hϑ.nonneg υ)) (hϑ_next.nonneg ω)) (augQuadNormSq_nonneg
      (h_rule ħ υ ω).posSemidef ξ)
  have h_sum_pos : 0 < ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * augQuadNormSq
      (-((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule ω * augRuleXi sys ctrl i ħ υ - calP_fam i υ)) ξ := by
    refine lt_of_lt_of_le h_pos₀ ?_
    refine le_trans (Finset.single_le_sum (fun ω _ => h_term_nonneg ħ₀ υ₀ ω) (Finset.mem_univ ω₀))
        ?_
    refine le_trans (Finset.single_le_sum (fun υ _ => Finset.sum_nonneg (fun ω _ => h_term_nonneg ħ₀
        υ ω)) (Finset.mem_univ υ₀)) ?_
    exact Finset.single_le_sum (fun ħ _ => Finset.sum_nonneg (fun υ _ => Finset.sum_nonneg (fun ω _
        => h_term_nonneg ħ υ ω))) (Finset.mem_univ ħ₀)
  dsimp only [Q, Q_rule, blendedCalP] at h_jensen h_combine h_sum_pos ⊢; linarith
/-- Rule-level hard input constraint LMIs imply the blended input constraint LMI. -/
theorem rule_input_lmi_implies_blended_input_lmi {N v n_x n_u : ℕ} {ctrl : DPOController N v n_x
    n_u} {calP_fam : Fin N → Fin v → AugMat n_x} {U_bold : SqMat n_u} {u_max : Fin n_u → ℝ} {i : Fin
    N} {ϑ : Fin v → ℝ} (hϑ : IsMembershipWeight ϑ) (h_rule : ∀ υ : Fin v, ruleInputLMICond ctrl
    calP_fam U_bold u_max i υ) : blendedInputLMICond ctrl calP_fam U_bold u_max i ϑ := by
  rcases hϑ.exists_pos with ⟨υ₀, _⟩; refine ⟨?_, (h_rule υ₀).2⟩
  have h_eq : -Matrix.fromBlocks (-U_bold) (blendedAugControlGain ctrl i ϑ) (blendedAugControlGain
      ctrl i ϑ)ᵀ (-blendedCalP calP_fam i ϑ) = ∑ υ : Fin v, ϑ υ • (-Matrix.fromBlocks (-U_bold)
      (augControlGain ctrl i υ) (augControlGain ctrl i υ)ᵀ (-calP_fam i υ)) := by
    ext (r | r) (c | c)
    · simp only [fromBlocks_neg, neg_neg, fromBlocks_apply₁₁, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, ← Finset.sum_mul, hϑ.sum_eq_one, one_mul]
    · simp [fromBlocks_neg, blendedAugControlGain, Matrix.sum_apply]
    · simp [fromBlocks_neg, blendedAugControlGain, Matrix.sum_apply]
    · simp [fromBlocks_neg, blendedCalP, Matrix.sum_apply]
  rw [h_eq]; exact posSemidef_sum Finset.univ (fun υ _ => ((h_rule υ).1).smul (hϑ.nonneg υ))
/-- Rule-level hard state constraint LMIs imply the blended state constraint LMI. -/
theorem rule_state_lmi_implies_blended_state_lmi {N v n_x : ℕ} {calP_fam : Fin N → Fin v → AugMat
    n_x} {X_bold Φ : SqMat n_x} {x_max : Fin n_x → ℝ} {i : Fin N} {ϑ : Fin v → ℝ} (hϑ :
    IsMembershipWeight ϑ) (h_rule : ∀ υ : Fin v, ruleStateLMICond calP_fam X_bold Φ x_max i υ) :
    blendedStateLMICond calP_fam X_bold Φ x_max i ϑ := by
  rcases hϑ.exists_pos with ⟨υ₀, _⟩; refine ⟨?_, (h_rule υ₀).2⟩
  have h_eq : -Matrix.fromBlocks (-X_bold) (Φ * augStateProj) (Φ * augStateProj)ᵀ (-blendedCalP
      calP_fam i ϑ) = ∑ υ : Fin v, ϑ υ • (-Matrix.fromBlocks (-X_bold) (Φ * augStateProj) (Φ *
      augStateProj)ᵀ (-calP_fam i υ)) := by
    ext (r | r) (c | c)
    · simp only [fromBlocks_neg, neg_neg, fromBlocks_apply₁₁, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, ← Finset.sum_mul, hϑ.sum_eq_one, one_mul]
    · simp only [fromBlocks_neg, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, hϑ.sum_eq_one, one_mul]
    · simp only [fromBlocks_neg, fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, hϑ.sum_eq_one, one_mul]
    · simp [fromBlocks_neg, blendedCalP, Matrix.sum_apply]
  rw [h_eq]; exact posSemidef_sum Finset.univ (fun υ _ => ((h_rule υ).1).smul (hϑ.nonneg υ))
/-- Expected one-step contractivity under the blended attracting-domain condition. -/
theorem expected_contractivity_of_blendedAttractingCond {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {ctrl : DPOController N v n_x n_u} {calP_fam : Fin N → Fin v → AugMat n_x} {i : Fin N} {θ : Fin
    t → ℝ} {ϑ ϑ_next : Fin v → ℝ} (h_attr : blendedAttractingCond sys ctrl calP_fam i θ ϑ ϑ_next) (ξ
    : AugVec n_x) : (∑ j : Fin N, sys.P i j * augQuadNormSq (blendedCalP calP_fam j ϑ_next)
    (blendedAugXi sys ctrl i θ ϑ *ᵥ ξ)) ≤ augQuadNormSq (blendedCalP calP_fam i ϑ) ξ := by
  have h_nonneg := augQuadNormSq_nonneg h_attr.posSemidef ξ
  rw [neg_sub, augQuadNormSq_sub_matrix, ← augQuadNormSq_mulVec,
      augQuadNormSq_sum_matrix] at h_nonneg
  simp only [augQuadNormSq_smul_matrix] at h_nonneg; linarith
theorem expected_next_le_one_of_mem_augmentedEllipsoid {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {ctrl : DPOController N v n_x n_u} {calP_fam : Fin N → Fin v → AugMat n_x} {i : Fin N} {θ : Fin
    t → ℝ} {ϑ ϑ_next : Fin v → ℝ} (h_attr : blendedAttractingCond sys ctrl calP_fam i θ ϑ ϑ_next) {ξ
    : AugVec n_x} (hξ : ξ ∈ augmentedEllipsoid calP_fam i ϑ) : (∑ j : Fin N, sys.P i j *
    augQuadNormSq (blendedCalP calP_fam j ϑ_next) (blendedAugXi sys ctrl i θ ϑ *ᵥ ξ)) ≤ 1 :=
    le_trans (expected_contractivity_of_blendedAttractingCond h_attr ξ) hξ
private theorem sq_mulVec_le_diag_of_fromBlocks_posSemidef {m n_x : ℕ} {W : Matrix (Fin m) (Fin m)
    ℝ} {Λ : Matrix (Fin m) (Fin n_x ⊕ Fin n_x) ℝ} {P : AugMat n_x} (h_psd : (-Matrix.fromBlocks (-W)
    Λ Λᵀ (-P)).PosSemidef) {ξ : AugVec n_x} (hξ : augQuadNormSq P ξ ≤ 1) (e : Fin m) : ((Λ *ᵥ ξ) e)
    ^ 2 ≤ W e e := by
  let y : ℝ := (Λ *ᵥ ξ) e; let e₁ : Fin m → ℝ := Pi.single e 1
  let v : Fin m ⊕ (Fin n_x ⊕ Fin n_x) → ℝ := Sum.elim e₁ (y • ξ)
  have h_quad : 0 ≤ v ⬝ᵥ ((-Matrix.fromBlocks (-W) Λ Λᵀ (-P)) *ᵥ v) := by
    simpa using (posSemidef_iff_dotProduct_mulVec.mp h_psd).2 v
  have h_e₁_W : e₁ ⬝ᵥ (W *ᵥ e₁) = W e e := by simp [e₁]
  have h_e₁_Λ : e₁ ⬝ᵥ (Λ *ᵥ (y • ξ)) = y ^ 2 := by
    rw [mulVec_smul, single_dotProduct, one_mul, Pi.smul_apply, smul_eq_mul]; dsimp [y]; ring
  have h_ΛT_e₁ : (y • ξ) ⬝ᵥ (Λᵀ *ᵥ e₁) = y ^ 2 := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]; exact h_e₁_Λ
  have h_P_yξ : (y • ξ) ⬝ᵥ (P *ᵥ (y • ξ)) = y ^ 2 * augQuadNormSq P ξ := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    dsimp [augQuadNormSq]; ring
  have h_eval : v ⬝ᵥ ((-Matrix.fromBlocks (-W) Λ Λᵀ (-P)) *ᵥ v) = W e e - y ^ 2 * (2 - augQuadNormSq
      P ξ) := by
    rw [fromBlocks_neg, neg_neg, neg_neg]; dsimp [v]; rw [fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg,
        h_e₁_W, h_e₁_Λ, h_ΛT_e₁, h_P_yξ]
    ring
  rw [h_eval] at h_quad
  have h_y2_le : y ^ 2 * 1 ≤ y ^ 2 * (2 - augQuadNormSq P ξ) := mul_le_mul_of_nonneg_left (by
      linarith) (sq_nonneg y)
  linarith
/-- Hard input constraint satisfaction on the augmented ellipsoid $\Sigma_{\xi, \imath}$. -/
theorem satisfiesInputConstraint_of_blendedInputLMICond {N v n_x n_u : ℕ} {ctrl : DPOController N v
    n_x n_u} {calP_fam : Fin N → Fin v → AugMat n_x} {U_bold : SqMat n_u} {u_max : Fin n_u → ℝ}
    (hu_nonneg : ∀ e : Fin n_u, 0 ≤ u_max e) {i : Fin N} {ϑ : Fin v → ℝ} (h_in : blendedInputLMICond
    ctrl calP_fam U_bold u_max i ϑ) {x η : Fin n_x → ℝ} (hξ : augState x η ∈ augmentedEllipsoid
    calP_fam i ϑ) : satisfiesInputConstraint u_max (ctrl.controlInput i ϑ x η) := by
  intro e; rw [← blendedAugControlGain_mulVec_augState]
  have h_sq := le_trans (sq_mulVec_le_diag_of_fromBlocks_posSemidef h_in.1 hξ e) (h_in.2 e)
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_sq (hu_nonneg e))
/-- Hard state constraint satisfaction on the augmented ellipsoid $\Sigma_{\xi, \imath}$. -/
theorem satisfiesStateConstraint_of_blendedStateLMICond {N v n_x : ℕ} {calP_fam : Fin N → Fin v →
    AugMat n_x} {X_bold Φ : SqMat n_x} {x_max : Fin n_x → ℝ} (hx_nonneg : ∀ f : Fin n_x, 0 ≤ x_max
    f) {i : Fin N} {ϑ : Fin v → ℝ} (h_st : blendedStateLMICond calP_fam X_bold Φ x_max i ϑ) {x η :
    Fin n_x → ℝ} (hξ : augState x η ∈ augmentedEllipsoid calP_fam i ϑ) : satisfiesStateConstraint Φ
    x_max x := by
  intro f; have h_proj : ((Φ * augStateProj) *ᵥ augState x η) f = (Φ *ᵥ x) f := by
    rw [← mulVec_mulVec, augStateProj_mulVec_augState]
  rw [← h_proj]
  have h_sq := le_trans (sq_mulVec_le_diag_of_fromBlocks_posSemidef h_st.1 hξ f) (h_st.2 f)
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_sq (hx_nonneg f))
/-! ### 3. Matrix Factorization, Variable Transformation, and Lemma 3 -/
private theorem transpose_mul_inv_transpose {n_x : ℕ} {F : SqMat n_x} (hF : IsUnit F.det) : Fᵀ *
    (F⁻¹)ᵀ = 1 := by
  rw [← transpose_mul, nonsing_inv_mul F hF, transpose_one]
private theorem inv_transpose_mul_transpose {n_x : ℕ} {F : SqMat n_x} (hF : IsUnit F.det) : (F⁻¹)ᵀ *
    Fᵀ = 1 := by
  rw [← transpose_mul, mul_nonsing_inv F hF, transpose_one]
/-- Partitioned factorized augmented matrix $\mathcal{P}_{\imath, \upsilon}$. -/
noncomputable def factorizedCalP {n_x : ℕ} (M L E F : SqMat n_x) : AugMat n_x := Matrix.fromBlocks
    M⁻¹ (M⁻¹ * E) (Eᵀ * M⁻¹) (-(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ))
theorem factorizedCalP_def {n_x : ℕ} (M L E F : SqMat n_x) : factorizedCalP M L E F =
    Matrix.fromBlocks M⁻¹ (M⁻¹ * E) (Eᵀ * M⁻¹) (-(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ)) := rfl
/-- Partitioned inverse augmented matrix $\mathcal{P}_{\imath, \upsilon}^{-1}$. -/
noncomputable def factorizedCalPInv {n_x : ℕ} (L E F : SqMat n_x) : AugMat n_x := Matrix.fromBlocks
    L F Fᵀ (-(E⁻¹ * F))
theorem factorizedCalPInv_def {n_x : ℕ} (L E F : SqMat n_x) : factorizedCalPInv L E F =
    Matrix.fromBlocks L F Fᵀ (-(E⁻¹ * F)) := rfl
/-- Congruence transformation matrix $\Theta_{\imath, \upsilon}$. -/
def matrixTheta {n_x : ℕ} (L M F : SqMat n_x) : AugMat n_x := Matrix.fromBlocks L M Fᵀ 0
theorem matrixTheta_def {n_x : ℕ} (L M F : SqMat n_x) : matrixTheta L M F = Matrix.fromBlocks L M Fᵀ
    0 := rfl
/-- Explicit two-sided inverse of $\Theta_{\imath, \upsilon}$. -/
noncomputable def matrixThetaInv {n_x : ℕ} (M L F : SqMat n_x) : AugMat n_x := Matrix.fromBlocks 0
    (F⁻¹)ᵀ M⁻¹ (-(M⁻¹ * L * (F⁻¹)ᵀ))
theorem matrixThetaInv_def {n_x : ℕ} (M L F : SqMat n_x) : matrixThetaInv M L F = Matrix.fromBlocks
    0 (F⁻¹)ᵀ M⁻¹ (-(M⁻¹ * L * (F⁻¹)ᵀ)) := rfl
/-- Transformed diagonal block matrix $\Delta_{\imath, \upsilon}$. -/
def matrixDelta {n_x : ℕ} (L M : SqMat n_x) : AugMat n_x := Matrix.fromBlocks L M M M
theorem matrixDelta_def {n_x : ℕ} (L M : SqMat n_x) : matrixDelta L M = Matrix.fromBlocks L M M M :=
    rfl
/-- Transformed dynamic block matrix $\Gamma_{\imath\jmath, \hbar\upsilon\omega}$. -/
def matrixGamma {n_x n_u : ℕ} (tildePi_mat : SqMat n_x) (B_mat : Matrix (Fin n_x) (Fin n_u) ℝ) (L M
    : SqMat n_x) (X : Matrix (Fin n_u) (Fin n_x) ℝ) (Y : SqMat n_x) : AugMat n_x :=
    Matrix.fromBlocks (tildePi_mat * L + B_mat * X) (tildePi_mat * M) (tildePi_mat * L + B_mat * X +
    Y) (tildePi_mat * M)
theorem matrixGamma_def {n_x n_u : ℕ} (tildePi_mat : SqMat n_x) (B_mat : Matrix (Fin n_x) (Fin n_u)
    ℝ) (L M : SqMat n_x) (X : Matrix (Fin n_u) (Fin n_x) ℝ) (Y : SqMat n_x) : matrixGamma
    tildePi_mat B_mat L M X Y = Matrix.fromBlocks (tildePi_mat * L + B_mat * X) (tildePi_mat * M)
    (tildePi_mat * L + B_mat * X + Y) (tildePi_mat * M) := rfl
/-- Symmetry identity $F E^T = M - L$ from $E F^T = M - L$ for symmetric $M, L$. -/
theorem mul_transpose_eq_sub_of_factorization {n_x : ℕ} {M L E F : SqMat n_x} (hM_symm : Mᵀ = M)
    (hL_symm : Lᵀ = L) (hEF : E * Fᵀ = M - L) : F * Eᵀ = M - L := by
  calc F * Eᵀ = (E * Fᵀ)ᵀ := by rw [transpose_mul, transpose_transpose]
    _ = (M - L)ᵀ := by rw [hEF]
    _ = M - L := by rw [transpose_sub, hM_symm, hL_symm]
/-- Right-inverse identity $\Theta_{\imath, \upsilon} \Theta_{\imath, \upsilon}^{-1} = I$. -/
theorem matrixTheta_mul_matrixThetaInv {n_x : ℕ} (L : SqMat n_x) {M F : SqMat n_x} (hM_unit : IsUnit
    M.det) (hF_unit : IsUnit F.det) : matrixTheta L M F * matrixThetaInv M L F = 1 := by
  rw [matrixTheta, matrixThetaInv, fromBlocks_multiply]
  have h11 : L * 0 + M * M⁻¹ = 1 := by rw [Matrix.mul_zero, zero_add, mul_nonsing_inv M hM_unit]
  have h12 : L * (F⁻¹)ᵀ + M * -(M⁻¹ * L * (F⁻¹)ᵀ) = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv M hM_unit,
        Matrix.one_mul, add_neg_cancel]
  have h21 : Fᵀ * 0 + 0 * M⁻¹ = (0 : SqMat n_x) := by simp
  have h22 : Fᵀ * (F⁻¹)ᵀ + 0 * -(M⁻¹ * L * (F⁻¹)ᵀ) = 1 := by
    rw [Matrix.zero_mul, add_zero, transpose_mul_inv_transpose hF_unit]
  rw [h11, h12, h21, h22, fromBlocks_one]
/-- Left-inverse identity $\Theta_{\imath, \upsilon}^{-1} \Theta_{\imath, \upsilon} = I$. -/
theorem matrixThetaInv_mul_matrixTheta {n_x : ℕ} (L : SqMat n_x) {M F : SqMat n_x} (hM_unit : IsUnit
    M.det) (hF_unit : IsUnit F.det) : matrixThetaInv M L F * matrixTheta L M F = 1 := by
  rw [matrixThetaInv, matrixTheta, fromBlocks_multiply]; have h11 : 0 * L + (F⁻¹)ᵀ * Fᵀ = 1 := by
    rw [Matrix.zero_mul, zero_add, inv_transpose_mul_transpose hF_unit]
  have h12 : 0 * M + (F⁻¹)ᵀ * 0 = (0 : SqMat n_x) := by simp
  have h21 : M⁻¹ * L + -(M⁻¹ * L * (F⁻¹)ᵀ) * Fᵀ = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, inv_transpose_mul_transpose hF_unit, Matrix.mul_one,
        add_neg_cancel]
  have h22 : M⁻¹ * M + -(M⁻¹ * L * (F⁻¹)ᵀ) * 0 = 1 := by
    rw [Matrix.mul_zero, add_zero, nonsing_inv_mul M hM_unit]
  rw [h11, h12, h21, h22, fromBlocks_one]
/-- Product identity for $\mathcal{P}_{\imath, \upsilon} \Theta_{\imath, \upsilon}$. -/
theorem factorizedCalP_mul_matrixTheta {n_x : ℕ} {M L E F : SqMat n_x} (hEF : E * Fᵀ = M - L)
    (hM_unit : IsUnit M.det) (hF_unit : IsUnit F.det) : factorizedCalP M L E F * matrixTheta L M F =
    Matrix.fromBlocks 1 1 0 Eᵀ := by
  rw [factorizedCalP, matrixTheta, fromBlocks_multiply]; have h11 : M⁻¹ * L + M⁻¹ * E * Fᵀ = 1 := by
    rw [Matrix.mul_assoc, hEF, ← Matrix.mul_add, add_sub_cancel, nonsing_inv_mul M hM_unit]
  have h12 : M⁻¹ * M + M⁻¹ * E * 0 = 1 := by
    rw [Matrix.mul_zero, add_zero, nonsing_inv_mul M hM_unit]
  have h21 : Eᵀ * M⁻¹ * L + -(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ) * Fᵀ = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc (Eᵀ * M⁻¹ * L), inv_transpose_mul_transpose hF_unit,
        Matrix.mul_one, add_neg_cancel]
  have h22 : Eᵀ * M⁻¹ * M + -(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ) * 0 = Eᵀ := by
    rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc, nonsing_inv_mul M hM_unit, Matrix.mul_one]
  rw [h11, h12, h21, h22]
/-- Congruence identity transforming $\mathcal{P}_{\imath, \upsilon}$ to $\Delta$. -/
theorem congruence_factorizedCalP_eq_matrixDelta {n_x : ℕ} {M L E F : SqMat n_x} (hM_symm : Mᵀ = M)
    (hL_symm : Lᵀ = L) (hEF : E * Fᵀ = M - L) (hM_unit : IsUnit M.det) (hF_unit : IsUnit F.det) :
    (matrixTheta L M F)ᵀ * factorizedCalP M L E F * matrixTheta L M F = matrixDelta L M := by
  have hFE := mul_transpose_eq_sub_of_factorization hM_symm hL_symm hEF
  rw [Matrix.mul_assoc, factorizedCalP_mul_matrixTheta hEF hM_unit hF_unit]
  rw [matrixTheta, fromBlocks_transpose, transpose_transpose, transpose_zero, fromBlocks_multiply,
      matrixDelta]
  simp only [hL_symm, hM_symm, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, hFE,
      add_sub_cancel]
private theorem inv_congruence_eq {m : Type*} [Fintype m] [DecidableEq m] {T T_inv A B : Matrix m m
    ℝ} (hT : T * T_inv = 1) (h_cong : Tᵀ * A * T = B) : A = T_invᵀ * B * T_inv := by
  have hT_T : T_invᵀ * Tᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  rw [← h_cong]
  calc A = (T_invᵀ * Tᵀ) * A * (T * T_inv) := by rw [hT_T, hT, Matrix.one_mul, Matrix.mul_one]
    _ = T_invᵀ * (Tᵀ * A * T) * T_inv := by simp only [Matrix.mul_assoc]
private theorem neg_eq_conjTranspose_mul_of_congruence {m : Type*} [Fintype m] [DecidableEq m] {T
    T_inv A B : Matrix m m ℝ} (hT : T * T_inv = 1) (h_cong : Tᵀ * A * T = B) : -A = T_invᴴ * (-B) *
    T_inv := by
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
  exact inv_congruence_eq hT h_cong
/-- Inverse congruence identity from $\Delta_{\imath, \upsilon}$ to $\mathcal{P}$. -/
theorem congruence_matrixDelta_eq_factorizedCalP {n_x : ℕ} {M L E F : SqMat n_x} (hM_symm : Mᵀ = M)
    (hL_symm : Lᵀ = L) (hEF : E * Fᵀ = M - L) (hM_unit : IsUnit M.det) (hF_unit : IsUnit F.det) :
    (matrixThetaInv M L F)ᵀ * matrixDelta L M * matrixThetaInv M L F = factorizedCalP M L E F :=
    (inv_congruence_eq (matrixTheta_mul_matrixThetaInv L hM_unit hF_unit)
    (congruence_factorizedCalP_eq_matrixDelta hM_symm hL_symm hEF hM_unit hF_unit)).symm
/-- Symmetry of the factorized matrix $\mathcal{P}_{\imath, \upsilon}$. -/
theorem factorizedCalP_transpose {n_x : ℕ} {M L E F : SqMat n_x} (hM_symm : Mᵀ = M) (hL_symm : Lᵀ =
    L) (hEF : E * Fᵀ = M - L) (hM_unit : IsUnit M.det) (hF_unit : IsUnit F.det) : (factorizedCalP M
    L E F)ᵀ = factorizedCalP M L E F := by
  have hDelta_symm : (matrixDelta L M)ᵀ = matrixDelta L M := by
    simp [matrixDelta, fromBlocks_transpose, hL_symm, hM_symm]
  rw [← congruence_matrixDelta_eq_factorizedCalP hM_symm hL_symm hEF hM_unit hF_unit, transpose_mul,
      transpose_mul, transpose_transpose, hDelta_symm, Matrix.mul_assoc]
/-- Left product identity for $\Theta_{\imath, \upsilon}^T \mathcal{P}_{\imath, \upsilon}$. -/
theorem matrixTheta_transpose_mul_factorizedCalP {n_x : ℕ} {M L E F : SqMat n_x} (hM_symm : Mᵀ = M)
    (hL_symm : Lᵀ = L) (hEF : E * Fᵀ = M - L) (hM_unit : IsUnit M.det) (hF_unit : IsUnit F.det) :
    (matrixTheta L M F)ᵀ * factorizedCalP M L E F = Matrix.fromBlocks 1 0 1 E := by
  calc (matrixTheta L M F)ᵀ * factorizedCalP M L E F = ((factorizedCalP M L E F)ᵀ * matrixTheta L M
      F)ᵀ := by rw [transpose_mul, transpose_transpose]
    _ = (factorizedCalP M L E F * matrixTheta L M F)ᵀ := by
        rw [factorizedCalP_transpose hM_symm hL_symm hEF hM_unit hF_unit]
    _ = (Matrix.fromBlocks 1 1 0 Eᵀ)ᵀ := by rw [factorizedCalP_mul_matrixTheta hEF hM_unit hF_unit]
    _ = Matrix.fromBlocks 1 0 1 E := by simp [fromBlocks_transpose]
/-- Two-block matrix inverse identity under the factorization $E F^T = M - L$. -/
theorem factorizedCalP_mul_factorizedCalPInv {n_x : ℕ} {M L E F : SqMat n_x} (hM_symm : Mᵀ = M)
    (hL_symm : Lᵀ = L) (hEF : E * Fᵀ = M - L) (hM_unit : IsUnit M.det) (hE_unit : IsUnit E.det)
    (hF_unit : IsUnit F.det) : factorizedCalP M L E F * factorizedCalPInv L E F = 1 := by
  have hFE := mul_transpose_eq_sub_of_factorization hM_symm hL_symm hEF
  rw [factorizedCalP, factorizedCalPInv, fromBlocks_multiply]
  have h11 : M⁻¹ * L + M⁻¹ * E * Fᵀ = 1 := by
    rw [Matrix.mul_assoc, hEF, ← Matrix.mul_add, add_sub_cancel, nonsing_inv_mul M hM_unit]
  have h12 : M⁻¹ * F + M⁻¹ * E * -(E⁻¹ * F) = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_assoc (M⁻¹), ← Matrix.mul_assoc E, mul_nonsing_inv E hE_unit,
        Matrix.one_mul, add_neg_cancel]
  have h21 : Eᵀ * M⁻¹ * L + -(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ) * Fᵀ = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc (Eᵀ * M⁻¹ * L), inv_transpose_mul_transpose hF_unit,
        Matrix.mul_one, add_neg_cancel]
  let R : SqMat n_x := (F⁻¹)ᵀ * E⁻¹ * F; have hML_R : (M - L) * R = F := by
    dsimp [R]
    calc (M - L) * ((F⁻¹)ᵀ * E⁻¹ * F) = E * (Fᵀ * (F⁻¹)ᵀ) * (E⁻¹ * F) := by rw [← hEF]; simp only
        [Matrix.mul_assoc]
      _ = (E * E⁻¹) * F := by
          rw [transpose_mul_inv_transpose hF_unit, Matrix.mul_one, Matrix.mul_assoc]
      _ = F := by rw [mul_nonsing_inv E hE_unit, Matrix.one_mul]
  have hET_R : Eᵀ * R = 1 := by
    have hF_ET_R : F * (Eᵀ * R) = F := by rw [← Matrix.mul_assoc, hFE, hML_R]
    calc Eᵀ * R = (F⁻¹ * F) * (Eᵀ * R) := by rw [nonsing_inv_mul F hF_unit, Matrix.one_mul]
      _ = F⁻¹ * (F * (Eᵀ * R)) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [hF_ET_R, nonsing_inv_mul F hF_unit]
  have h22 : Eᵀ * M⁻¹ * F + -(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ) * -(E⁻¹ * F) = 1 := by
    rw [neg_mul_neg]; have h_assoc : (Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ) * (E⁻¹ * F) = Eᵀ * M⁻¹ * L * R := by
      dsimp [R]; simp only [Matrix.mul_assoc]
    rw [h_assoc]
    calc Eᵀ * M⁻¹ * F + Eᵀ * M⁻¹ * L * R = Eᵀ * M⁻¹ * ((M - L) * R) + Eᵀ * M⁻¹ * (L * R) := by
          rw [hML_R, Matrix.mul_assoc (Eᵀ * M⁻¹) L R]
      _ = (Eᵀ * (M⁻¹ * M)) * R := by
          rw [← Matrix.mul_add, ← add_mul, sub_add_cancel]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul M hM_unit, Matrix.mul_one, hET_R]
  rw [h11, h12, h21, h22, fromBlocks_one]
/-- Dynamic congruence identity $\Theta_+^T \mathcal{P}_+ \Xi \Theta = \Gamma$. -/
theorem congruence_augRuleXi_eq_matrixGamma {n_x n_u : ℕ} {M L F M_next L_next E_next F_next : SqMat
    n_x} (tildePi_mat : SqMat n_x) (B_mat : Matrix (Fin n_x) (Fin n_u) ℝ) (C_mat : Matrix (Fin n_u)
    (Fin n_x) ℝ) (A_eta : SqMat n_x) (hM_next_symm : M_nextᵀ = M_next) (hL_next_symm : L_nextᵀ =
    L_next) (hEF_next : E_next * F_nextᵀ = M_next - L_next) (hM_next_unit : IsUnit M_next.det)
    (hF_next_unit : IsUnit F_next.det) : (matrixTheta L_next M_next F_next)ᵀ * factorizedCalP M_next
    L_next E_next F_next * Matrix.fromBlocks tildePi_mat (B_mat * C_mat) 0 A_eta * matrixTheta L M F
    = matrixGamma tildePi_mat B_mat L M (C_mat * Fᵀ) (E_next * A_eta * Fᵀ) := by
  rw [matrixTheta_transpose_mul_factorizedCalP hM_next_symm hL_next_symm hEF_next hM_next_unit
      hF_next_unit]
  rw [matrixTheta, fromBlocks_multiply, fromBlocks_multiply, matrixGamma]
  simp [Matrix.mul_assoc, Matrix.add_mul, add_assoc]
theorem augControlGain_mul_matrixTheta {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (i : Fin
    N) (υ : Fin v) (L M F : SqMat n_x) : augControlGain ctrl i υ * matrixTheta L M F = rowBlocks
    (ctrl.K i υ * L + ctrl.C i υ * Fᵀ) (ctrl.K i υ * M) := by
  rw [augControlGain, matrixTheta, rowBlocks_mul_fromBlocks, Matrix.mul_zero, add_zero]
theorem mul_augStateProj_mul_matrixTheta {n_x : ℕ} (Φ L M F : SqMat n_x) : (Φ * augStateProj) *
    matrixTheta L M F = rowBlocks (Φ * L) (Φ * M) := by
  rw [augStateProj, mul_rowBlocks, Matrix.mul_one, Matrix.mul_zero, matrixTheta,
      rowBlocks_mul_fromBlocks, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
/-- Controller state matrix recovery formula for $\mathcal{A}_{\imath, \upsilon}$. -/
theorem recoveredAEta_eq {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x
    n_u) (E F : Fin N → Fin v → SqMat n_x) (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x) (i : Fin
    N) (υ : Fin v) (hY : ∀ j : Fin N, Y i j υ υ = E j υ * ctrl.A_eta i υ * (F i υ)ᵀ) (hE : ∀ j : Fin
    N, IsUnit (E j υ).det) (hF : IsUnit (F i υ).det) : (∑ j : Fin N, sys.P i j • ((E j υ)⁻¹ * Y i j
    υ υ * ((F i υ)⁻¹)ᵀ)) = ctrl.A_eta i υ := by
  have h_term : ∀ j : Fin N, (E j υ)⁻¹ * Y i j υ υ * ((F i υ)⁻¹)ᵀ = ctrl.A_eta i υ := fun j => by
    rw [hY j, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul (E j υ) (hE j),
        Matrix.one_mul, Matrix.mul_assoc, transpose_mul_inv_transpose hF, Matrix.mul_one]
  simp_rw [h_term, ← Finset.sum_smul, sys.row_sum_eq_one i, one_smul]
/-- Perturbation gain recovery formula for $\mathcal{C}_{\imath, \upsilon}$. -/
theorem recoveredC_eq {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u) (F : Fin N → Fin v →
    SqMat n_x) (X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ) (i : Fin N) (υ : Fin v) (hX : X i
    υ = ctrl.C i υ * (F i υ)ᵀ) (hF : IsUnit (F i υ).det) : X i υ * ((F i υ)⁻¹)ᵀ = ctrl.C i υ := by
  rw [hX, Matrix.mul_assoc, transpose_mul_inv_transpose hF, Matrix.mul_one]
/-- Block-diagonal matrix assembling mode-indexed $2n_x \times 2n_x$ blocks along the diagonal. -/
def modeBlockDiag {N n_x : ℕ} (D : Fin N → AugMat n_x) : Matrix (ModeAugIdx N n_x) (ModeAugIdx N
    n_x) ℝ := Matrix.of fun p q => if p.1 = q.1 then D p.1 p.2 q.2 else 0
theorem modeBlockDiag_apply {N n_x : ℕ} (D : Fin N → AugMat n_x) (p q : ModeAugIdx N n_x) :
    modeBlockDiag D p q = if p.1 = q.1 then D p.1 p.2 q.2 else 0 := rfl
/-- Block-column matrix stacking mode-indexed $2n_x \times 2n_x$ blocks vertically. -/
def modeBlockCol {N n_x : ℕ} (B : Fin N → AugMat n_x) : Matrix (ModeAugIdx N n_x) (Fin n_x ⊕ Fin
    n_x) ℝ := Matrix.of fun p c => B p.1 p.2 c
theorem modeBlockCol_apply {N n_x : ℕ} (B : Fin N → AugMat n_x) (p : ModeAugIdx N n_x)
    (c : Fin n_x ⊕ Fin n_x) : modeBlockCol B p c = B p.1 p.2 c := rfl
theorem modeBlockDiag_transpose {N n_x : ℕ} (D : Fin N → AugMat n_x) : (modeBlockDiag D)ᵀ =
    modeBlockDiag (fun j => (D j)ᵀ) := by
  ext ⟨j₁, r⟩ ⟨j₂, c⟩; by_cases h : j₁ = j₂
  · subst h; simp [modeBlockDiag]
  · have h' : j₂ ≠ j₁ := Ne.symm h; simp [modeBlockDiag, h, h']
theorem modeBlockDiag_neg {N n_x : ℕ} (D : Fin N → AugMat n_x) : -modeBlockDiag D = modeBlockDiag
    (fun j => -D j) := by
  ext ⟨j₁, r⟩ ⟨j₂, c⟩; simp only [Matrix.neg_apply, modeBlockDiag, of_apply]; split_ifs <;> simp
theorem modeBlockDiag_mul {N n_x : ℕ} (D₁ D₂ : Fin N → AugMat n_x) : modeBlockDiag D₁ *
    modeBlockDiag D₂ = modeBlockDiag (fun j => D₁ j * D₂ j) := by
  ext ⟨j₁, r⟩ ⟨j₂, c⟩; simp only [Matrix.mul_apply, modeBlockDiag, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j₁]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h]
  · intro k _ hk; refine Finset.sum_eq_zero (fun x _ => ?_)
    have h' : j₁ ≠ k := Ne.symm hk; simp [h']
  · intro hj₁; exact (hj₁ (Finset.mem_univ j₁)).elim
theorem modeBlockDiag_mul_modeBlockCol {N n_x : ℕ} (D B : Fin N → AugMat n_x) : modeBlockDiag D *
    modeBlockCol B = modeBlockCol (fun j => D j * B j) := by
  ext ⟨j, r⟩ c
  simp only [Matrix.mul_apply, modeBlockDiag, modeBlockCol, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; refine Finset.sum_eq_zero (fun x _ => ?_)
    have h' : j ≠ k := Ne.symm hk; simp [h']
  · intro hj; exact (hj (Finset.mem_univ j)).elim
theorem modeBlockCol_mul {N n_x : ℕ} (B : Fin N → AugMat n_x) (T : AugMat n_x) : modeBlockCol B * T
    = modeBlockCol (fun j => B j * T) := by
  ext ⟨j, r⟩ c; simp [Matrix.mul_apply, modeBlockCol]
theorem modeBlockDiag_one {N n_x : ℕ} : modeBlockDiag (fun _ : Fin N => (1 : AugMat n_x)) = 1 := by
  ext ⟨j₁, r⟩ ⟨j₂, c⟩; by_cases hj : j₁ = j₂ <;> by_cases hrc : r = c <;>
    simp [modeBlockDiag, Matrix.one_apply, hj, hrc]
theorem modeBlockCol_mulVec {N n_x : ℕ} (B : Fin N → AugMat n_x) (ξ : AugVec n_x) (p : ModeAugIdx N
    n_x) : (modeBlockCol B *ᵥ ξ) p = (B p.1 *ᵥ ξ) p.2 := rfl
theorem modeBlockDiag_mulVec {N n_x : ℕ} (D : Fin N → AugMat n_x) (y : Fin N → AugVec n_x) (p :
    ModeAugIdx N n_x) : (modeBlockDiag D *ᵥ fun q => y q.1 q.2) p = (D p.1 *ᵥ y p.1) p.2 := by
  rcases p with ⟨j, r⟩
  simp only [modeBlockDiag, mulVec, dotProduct, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; refine Finset.sum_eq_zero (fun c _ => ?_)
    have h' : j ≠ k := Ne.symm hk; simp [h']
  · intro hj; exact (hj (Finset.mem_univ j)).elim
theorem dotProduct_modeBlockDiag_mulVec {N n_x : ℕ} (D : Fin N → AugMat n_x) (y : Fin N → AugVec
    n_x) : (fun q : ModeAugIdx N n_x => y q.1 q.2) ⬝ᵥ (modeBlockDiag D *ᵥ fun q => y q.1 q.2) = ∑ j
    : Fin N, augQuadNormSq (D j) (y j) := by
  simp_rw [dotProduct, Fintype.sum_prod_type, modeBlockDiag_mulVec]; rfl
/-- Untransformed Schur-complement block matrix for the attracting-domain condition. -/
noncomputable def eq47LMI {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x
    n_u) (calP_fam : Fin N → Fin v → AugMat n_x) (i : Fin N) (ħ : Fin t) (υ ω : Fin v) : DynMat N
    n_x :=
  let B := modeBlockCol (fun j => Real.sqrt (sys.P i j) • (calP_fam j ω * augRuleXi sys ctrl i ħ υ))
  Matrix.fromBlocks (-calP_fam i υ) Bᵀ B (modeBlockDiag (fun j => -calP_fam j ω))
/-- Transformed dynamic LMI block matrix for perturbation variable design. -/
noncomputable def lemma3DynLMI {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (K : Fin N → Fin v →
    Matrix (Fin n_u) (Fin n_x) ℝ) (L M : Fin N → Fin v → SqMat n_x) (X : Fin N → Fin v → Matrix (Fin
    n_u) (Fin n_x) ℝ) (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x) (i : Fin N) (ħ : Fin t) (υ ω :
    Fin v) : DynMat N n_x :=
  let B := modeBlockCol (fun j => Real.sqrt (sys.P i j) • matrixGamma (sys.tildePi K i ħ υ) (sys.B i
      ħ) (L i υ) (M i υ) (X i υ) (Y i j υ ω))
  Matrix.fromBlocks (-matrixDelta (L i υ) (M i υ)) Bᵀ B
    (modeBlockDiag (fun j => -matrixDelta (L j ω) (M j ω)))
theorem lemma3DynLMI_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (K : Fin N → Fin v → Matrix
    (Fin n_u) (Fin n_x) ℝ) (L M : Fin N → Fin v → SqMat n_x) (X : Fin N → Fin v → Matrix (Fin n_u)
    (Fin n_x) ℝ) (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x) (i : Fin N) (ħ : Fin t) (υ ω : Fin
    v) : lemma3DynLMI sys K L M X Y i ħ υ ω = Matrix.fromBlocks (-matrixDelta (L i υ) (M i υ))
    (modeBlockCol (fun j => Real.sqrt (sys.P i j) • matrixGamma (sys.tildePi K i ħ υ) (sys.B i ħ)
      (L i υ) (M i υ) (X i υ) (Y i j υ ω)))ᵀ
    (modeBlockCol (fun j => Real.sqrt (sys.P i j) • matrixGamma (sys.tildePi K i ħ υ) (sys.B i ħ)
      (L i υ) (M i υ) (X i υ) (Y i j υ ω)))
    (modeBlockDiag (fun j => -matrixDelta (L j ω) (M j ω))) := rfl
/-- Transformed input constraint LMI block matrix for perturbation variable design. -/
def lemma3InputLMI {n_x n_u : ℕ} (U_bold : SqMat n_u) (K_mat : Matrix (Fin n_u) (Fin n_x) ℝ) (L M :
    SqMat n_x) (X : Matrix (Fin n_u) (Fin n_x) ℝ) : Matrix (Fin n_u ⊕ (Fin n_x ⊕ Fin n_x)) (Fin n_u
    ⊕ (Fin n_x ⊕ Fin n_x)) ℝ :=
  let B := rowBlocks (K_mat * L + X) (K_mat * M)
  Matrix.fromBlocks (-U_bold) B Bᵀ (-matrixDelta L M)
theorem lemma3InputLMI_def {n_x n_u : ℕ} (U_bold : SqMat n_u) (K_mat : Matrix (Fin n_u) (Fin n_x)
    ℝ) (L M : SqMat n_x) (X : Matrix (Fin n_u) (Fin n_x) ℝ) : lemma3InputLMI U_bold K_mat L M X =
    Matrix.fromBlocks (-U_bold) (rowBlocks (K_mat * L + X) (K_mat * M))
      (rowBlocks (K_mat * L + X) (K_mat * M))ᵀ (-matrixDelta L M) := rfl
/-- Transformed state constraint LMI block matrix for perturbation variable design. -/
def lemma3StateLMI {n_x : ℕ} (X_bold Φ L M : SqMat n_x) : Matrix (Fin n_x ⊕ (Fin n_x ⊕ Fin n_x))
    (Fin n_x ⊕ (Fin n_x ⊕ Fin n_x)) ℝ :=
  let B := rowBlocks (Φ * L) (Φ * M); Matrix.fromBlocks (-X_bold) B Bᵀ (-matrixDelta L M)
theorem lemma3StateLMI_def {n_x : ℕ} (X_bold Φ L M : SqMat n_x) : lemma3StateLMI X_bold Φ L M =
    Matrix.fromBlocks (-X_bold) (rowBlocks (Φ * L) (Φ * M)) (rowBlocks (Φ * L) (Φ * M))ᵀ
      (-matrixDelta L M) := rfl
/-- Block-diagonal congruence matrix
$\mathrm{diag}\{\Theta_{\imath,\upsilon}, \Theta_{1,\omega}, \ldots, \Theta_{N,\omega}\}$. -/
def lemma3DynCongMatrix {N v n_x : ℕ} (L M F : Fin N → Fin v → SqMat n_x) (i : Fin N) (υ ω : Fin v)
    : DynMat N n_x := Matrix.fromBlocks (matrixTheta (L i υ) (M i υ) (F i υ)) 0 0 (modeBlockDiag
    (fun j => matrixTheta (L j ω) (M j ω) (F j ω)))
/-- Inverse block-diagonal congruence transformation matrix for the dynamic LMI. -/
noncomputable def lemma3DynCongMatrixInv {N v n_x : ℕ} (M L F : Fin N → Fin v → SqMat n_x) (i : Fin
    N) (υ ω : Fin v) : DynMat N n_x := Matrix.fromBlocks (matrixThetaInv (M i υ) (L i υ) (F i υ)) 0
    0 (modeBlockDiag (fun j => matrixThetaInv (M j ω) (L j ω) (F j ω)))
theorem lemma3DynCongMatrix_mul_inv {N v n_x : ℕ} {M L F : Fin N → Fin v → SqMat n_x} (hM_unit : ∀ j
    υ, IsUnit (M j υ).det) (hF_unit : ∀ j υ, IsUnit (F j υ).det) (i : Fin N) (υ ω : Fin v) :
    lemma3DynCongMatrix L M F i υ ω * lemma3DynCongMatrixInv M L F i υ ω = 1 := by
  rw [lemma3DynCongMatrix, lemma3DynCongMatrixInv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, matrixTheta_mul_matrixThetaInv (L
      i υ) (hM_unit i υ) (hF_unit i υ), modeBlockDiag_mul, matrixTheta_mul_matrixThetaInv (L _ ω)
      (hM_unit _ ω) (hF_unit _ ω), modeBlockDiag_one, fromBlocks_one]
theorem congruence_eq47LMI_eq_lemma3DynLMI {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl :
    DPOController N v n_x n_u) (M L E F : Fin N → Fin v → SqMat n_x) (X : Fin N → Fin v → Matrix
    (Fin n_u) (Fin n_x) ℝ) (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x) (hM_symm : ∀ j υ, (M j
    υ)ᵀ = M j υ) (hL_symm : ∀ j υ, (L j υ)ᵀ = L j υ) (hEF : ∀ j υ, E j υ * (F j υ)ᵀ = M j υ - L j υ)
    (hM_unit : ∀ j υ, IsUnit (M j υ).det) (hF_unit : ∀ j υ, IsUnit (F j υ).det) (hX : ∀ j υ, X j υ =
    ctrl.C j υ * (F j υ)ᵀ) (hY : ∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) (i : Fin
    N) (ħ : Fin t) (υ ω : Fin v) :
    let calP_fam := fun j υ' => factorizedCalP (M j υ') (L j υ') (E j υ') (F j υ');
    (lemma3DynCongMatrix L M F i υ ω)ᵀ * eq47LMI sys ctrl calP_fam i ħ υ ω *
    lemma3DynCongMatrix L M F i υ ω = lemma3DynLMI sys ctrl.K L M X Y i ħ υ ω := by
  intro calP_fam
  rw [lemma3DynCongMatrix, eq47LMI, lemma3DynLMI, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h11 : (matrixTheta (L i υ) (M i υ) (F i υ))ᵀ * (-calP_fam i υ) * matrixTheta (L i υ) (M i υ)
      (F i υ) = -matrixDelta (L i υ) (M i υ) := by
    rw [Matrix.mul_neg, Matrix.neg_mul,
      congruence_factorizedCalP_eq_matrixDelta (hM_symm i υ) (hL_symm i υ) (hEF i υ)
        (hM_unit i υ) (hF_unit i υ)]
  have h22 : (modeBlockDiag (fun j => matrixTheta (L j ω) (M j ω) (F j ω)))ᵀ * modeBlockDiag (fun j
      => -calP_fam j ω) * modeBlockDiag (fun j => matrixTheta (L j ω) (M j ω) (F j ω)) =
      modeBlockDiag (fun j => -matrixDelta (L j ω) (M j ω)) := by
    rw [modeBlockDiag_transpose, modeBlockDiag_mul, modeBlockDiag_mul]
    refine congr_arg modeBlockDiag (funext fun j => ?_)
    rw [Matrix.mul_neg, Matrix.neg_mul,
      congruence_factorizedCalP_eq_matrixDelta (hM_symm j ω) (hL_symm j ω) (hEF j ω)
        (hM_unit j ω) (hF_unit j ω)]
  have h21 : (modeBlockDiag (fun j => matrixTheta (L j ω) (M j ω) (F j ω)))ᵀ * modeBlockCol (fun j
      => Real.sqrt (sys.P i j) • (calP_fam j ω * augRuleXi sys ctrl i ħ υ)) * matrixTheta (L i υ) (M
      i υ) (F i υ) = modeBlockCol (fun j => Real.sqrt (sys.P i j) • matrixGamma (sys.tildePi ctrl.K
      i ħ υ) (sys.B i ħ) (L i υ) (M i υ) (X i υ) (Y i j υ ω)) := by
    rw [modeBlockDiag_transpose, modeBlockDiag_mul_modeBlockCol, modeBlockCol_mul]
    refine congr_arg modeBlockCol (funext fun j => ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul]; refine congr_arg (Real.sqrt (sys.P i j) • ·) ?_
    rw [← Matrix.mul_assoc, augRuleXi, hX i υ, hY i j υ ω]
    exact congruence_augRuleXi_eq_matrixGamma (sys.tildePi ctrl.K i ħ υ) (sys.B i ħ) (ctrl.C i υ)
        (ctrl.A_eta i υ) (hM_symm j ω) (hL_symm j ω) (hEF j ω) (hM_unit j ω) (hF_unit j ω)
  have h12 : (matrixTheta (L i υ) (M i υ) (F i υ))ᵀ * (modeBlockCol (fun j => Real.sqrt (sys.P i j)
      • (calP_fam j ω * augRuleXi sys ctrl i ħ υ)))ᵀ * modeBlockDiag (fun j => matrixTheta (L j ω)
      (M j ω) (F j ω)) = (modeBlockCol (fun j => Real.sqrt (sys.P i j) • matrixGamma (sys.tildePi
      ctrl.K i ħ υ) (sys.B i ħ) (L i υ) (M i υ) (X i υ) (Y i j υ ω)))ᵀ := by
    rw [← h21, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [h11, h12, h21, h22]
/-- Schur complement step: negative definiteness of `eq47LMI` implies `ruleAttractingCond`. -/
theorem ruleAttractingCond_of_eq47LMI_posDef {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u} {ctrl :
    DPOController N v n_x n_u} {calP_fam : Fin N → Fin v → AugMat n_x} {i : Fin N} {ħ : Fin t} {υ ω
    : Fin v} (hP_symm : ∀ j υ', (calP_fam j υ').IsHermitian) (h47 : (-eq47LMI sys ctrl calP_fam i ħ
    υ ω).PosDef) : ruleAttractingCond sys ctrl calP_fam i ħ υ ω := by
  unfold ruleAttractingCond; let Q_rule : AugMat n_x := ∑ j : Fin N, sys.P i j • calP_fam j ω
  have hQ_herm : Q_rule.IsHermitian := by
    unfold Q_rule; rw [IsHermitian, conjTranspose_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [conjTranspose_smul, star_trivial, (hP_symm j ω).eq]
  have h_herm : (-((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule * augRuleXi sys ctrl i ħ υ - calP_fam i
      υ)).IsHermitian := by
    rw [neg_sub]; refine (hP_symm i υ).sub ?_
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul (augRuleXi
        sys ctrl i ħ υ) hQ_herm
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun ξ hξ => ?_⟩
  let y_fam : Fin N → AugVec n_x := fun j => Real.sqrt (sys.P i j) • (augRuleXi sys ctrl i ħ υ *ᵥ ξ)
  let y : ModeAugIdx N n_x → ℝ := fun p => y_fam p.1 p.2
  let v : (Fin n_x ⊕ Fin n_x) ⊕ (ModeAugIdx N n_x) → ℝ := Sum.elim ξ y
  have hv_ne : v ≠ 0 := fun hv => hξ (funext fun r => congr_fun hv (Sum.inl r))
  have h_v_pos : 0 < v ⬝ᵥ ((-eq47LMI sys ctrl calP_fam i ħ υ ω) *ᵥ v) := by
    simpa using (posDef_iff_dotProduct_mulVec.mp h47).2 hv_ne
  let B := modeBlockCol (fun j => Real.sqrt (sys.P i j) • (calP_fam j ω * augRuleXi sys ctrl i ħ υ))
  let D := modeBlockDiag (fun j => calP_fam j ω); have h_By : B *ᵥ ξ = D *ᵥ y := by
    ext p; rw [modeBlockCol_mulVec, modeBlockDiag_mulVec]
    simp [y_fam, smul_mulVec, mulVec_smul, mulVec_mulVec]
  have h_y_Dy : y ⬝ᵥ (D *ᵥ y) = ξ ⬝ᵥ (((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule * augRuleXi sys ctrl i ħ
      υ) *ᵥ ξ) := by
    change y ⬝ᵥ (D *ᵥ y) = augQuadNormSq ((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule * augRuleXi sys ctrl
        i ħ υ) ξ
    rw [dotProduct_modeBlockDiag_mulVec, ← augQuadNormSq_mulVec]
    dsimp [Q_rule]; rw [augQuadNormSq_sum_matrix]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [augQuadNormSq_smul_matrix]; dsimp [y_fam, augQuadNormSq]
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt (sys.entry_nonneg i j)]
  have h_BT_y : ξ ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (D *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h_By]
  have h_eval : v ⬝ᵥ ((-eq47LMI sys ctrl calP_fam i ħ υ ω) *ᵥ v) = ξ ⬝ᵥ ((-((augRuleXi sys ctrl i ħ
      υ)ᵀ * Q_rule * augRuleXi sys ctrl i ħ υ - calP_fam i υ)) *ᵥ ξ) := by
    have h_neg47 : -eq47LMI sys ctrl calP_fam i ħ υ ω = Matrix.fromBlocks (calP_fam i υ) (-Bᵀ) (-B)
        D := by
      simp [eq47LMI, B, D, fromBlocks_neg, modeBlockDiag_neg]
    rw [h_neg47]; dsimp [v]; rw [fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg,
        h_BT_y, h_By, h_y_Dy, neg_sub, sub_mulVec, dotProduct_sub]
    ring
  rw [h_eval] at h_v_pos; simpa using h_v_pos
theorem congruence_ruleInputLMI_eq_lemma3InputLMI {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x
    n_u) (M L E F : Fin N → Fin v → SqMat n_x) (X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (U_bold : SqMat n_u) (i : Fin N) (υ : Fin v) (hM_symm : (M i υ)ᵀ = M i υ) (hL_symm : (L i υ)ᵀ =
    L i υ) (hEF : E i υ * (F i υ)ᵀ = M i υ - L i υ) (hM_unit : IsUnit (M i υ).det) (hF_unit : IsUnit
    (F i υ).det) (hX : X i υ = ctrl.C i υ * (F i υ)ᵀ) :
    let calP_mat := factorizedCalP (M i υ) (L i υ) (E i υ) (F i υ);
    let T := Matrix.fromBlocks (1 : SqMat n_u) 0 0 (matrixTheta (L i υ) (M i υ) (F i υ));
    Tᵀ * Matrix.fromBlocks (-U_bold) (augControlGain ctrl i υ)
        (augControlGain ctrl i υ)ᵀ (-calP_mat) * T =
      lemma3InputLMI U_bold (ctrl.K i υ) (L i υ) (M i υ) (X i υ) := by
  intro calP_mat T; dsimp [T, lemma3InputLMI]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add]
  have h12 : augControlGain ctrl i υ * matrixTheta (L i υ) (M i υ) (F i υ) = rowBlocks (ctrl.K i υ *
      L i υ + X i υ) (ctrl.K i υ * M i υ) := by
    rw [augControlGain_mul_matrixTheta, hX]
  have h21 : (matrixTheta (L i υ) (M i υ) (F i υ))ᵀ * (augControlGain ctrl i υ)ᵀ = (rowBlocks
      (ctrl.K i υ * L i υ + X i υ) (ctrl.K i υ * M i υ))ᵀ := by
    rw [← transpose_mul, h12]
  have h22 : (matrixTheta (L i υ) (M i υ) (F i υ))ᵀ * (-calP_mat) * matrixTheta (L i υ) (M i υ) (F i
      υ) = -matrixDelta (L i υ) (M i υ) := by
    rw [Matrix.mul_neg, Matrix.neg_mul,
      congruence_factorizedCalP_eq_matrixDelta hM_symm hL_symm hEF hM_unit hF_unit]
  rw [h12, h21, h22]
theorem congruence_ruleStateLMI_eq_lemma3StateLMI {N v n_x : ℕ} (M L E F : Fin N → Fin v → SqMat
    n_x) (X_bold Φ : SqMat n_x) (i : Fin N) (υ : Fin v) (hM_symm : (M i υ)ᵀ = M i υ) (hL_symm : (L i
    υ)ᵀ = L i υ) (hEF : E i υ * (F i υ)ᵀ = M i υ - L i υ) (hM_unit : IsUnit (M i υ).det) (hF_unit :
    IsUnit (F i υ).det) :
    let calP_mat := factorizedCalP (M i υ) (L i υ) (E i υ) (F i υ);
    let T := Matrix.fromBlocks (1 : SqMat n_x) 0 0 (matrixTheta (L i υ) (M i υ) (F i υ));
    Tᵀ * Matrix.fromBlocks (-X_bold) (Φ * augStateProj)
        (Φ * augStateProj)ᵀ (-calP_mat) * T =
      lemma3StateLMI X_bold Φ (L i υ) (M i υ) := by
  intro calP_mat T; dsimp [T, lemma3StateLMI]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add]
  have h12 := mul_augStateProj_mul_matrixTheta Φ (L i υ) (M i υ) (F i υ)
  have h21 : (matrixTheta (L i υ) (M i υ) (F i υ))ᵀ * (Φ * augStateProj)ᵀ = (rowBlocks (Φ * L i υ)
      (Φ * M i υ))ᵀ := by rw [← transpose_mul, h12]
  have h22 : (matrixTheta (L i υ) (M i υ) (F i υ))ᵀ * (-calP_mat) * matrixTheta (L i υ) (M i υ) (F i
      υ) = -matrixDelta (L i υ) (M i υ) := by
    rw [Matrix.mul_neg, Matrix.neg_mul,
      congruence_factorizedCalP_eq_matrixDelta hM_symm hL_symm hEF hM_unit hF_unit]
  rw [h12, h21, h22]
/-- Quadratic form decomposition of $\Delta = \begin{bmatrix} L & M \\ M & M \end{bmatrix}$. -/
theorem augQuadNormSq_matrixDelta {n_x : ℕ} {L M : SqMat n_x} (hM_symm : Mᵀ = M) (x y : Fin n_x → ℝ)
    : augQuadNormSq (matrixDelta L M) (augState x y) = quadNormSq (L - M) x + quadNormSq M (x + y)
    := by
  have hM_comm : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := dotProduct_mulVec_symm hM_symm y x
  simp only [augQuadNormSq, matrixDelta, augState, fromBlocks_mulVec, dotProduct_block,
      Sum.elim_comp_inl, Sum.elim_comp_inr, quadNormSq_def, sub_mulVec, mulVec_add, dotProduct_sub,
      dotProduct_add, add_dotProduct, hM_comm]
  ring
/-- Positive definiteness of $\Delta$ when $M > 0$ and $L - M > 0$. -/
theorem matrixDelta_posDef {n_x : ℕ} {L M : SqMat n_x} (hM : M.PosDef) (hLM : (L - M).PosDef) :
    (matrixDelta L M).PosDef := by
  have hM_symm : Mᵀ = M := by
    have h := hM.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hL_symm : Lᵀ = L := by
    have h := (hLM.add hM).isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial, sub_add_cancel] at h; exact h
  have h_herm : (matrixDelta L M).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [matrixDelta, fromBlocks_transpose, hL_symm, hM_symm]
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun ξ hξ => ?_⟩
  let x : Fin n_x → ℝ := ξ ∘ Sum.inl; let y : Fin n_x → ℝ := ξ ∘ Sum.inr
  have hξ_eq : ξ = augState x y := by ext (i | i) <;> rfl
  change 0 < augQuadNormSq (matrixDelta L M) ξ; rw [hξ_eq, augQuadNormSq_matrixDelta hM_symm]
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => hξ (by rw [hξ_eq, hx, hy, augState_zero_zero])
    rw [hx, quadNormSq_zero, zero_add, zero_add]; exact quadNormSq_pos hM hy
  · exact add_pos_of_pos_of_nonneg (quadNormSq_pos hLM hx) (quadNormSq_nonneg hM.posSemidef (x + y))
/-- Positive definiteness of the factorized matrix $\mathcal{P}$ when $M > 0$ and $L - M > 0$. -/
theorem factorizedCalP_posDef {n_x : ℕ} {M L E F : SqMat n_x} (hM : M.PosDef) (hLM : (L - M).PosDef)
    (hEF : E * Fᵀ = M - L) (hF_unit : IsUnit F.det) : (factorizedCalP M L E F).PosDef := by
  have hM_symm : Mᵀ = M := by
    have h := hM.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hL_symm : Lᵀ = L := by
    have h := (hLM.add hM).isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial, sub_add_cancel] at h; exact h
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)
  have h_inv_left := matrixTheta_mul_matrixThetaInv L hM_unit hF_unit
  have hP_eq : factorizedCalP M L E F = (matrixThetaInv M L F)ᴴ * matrixDelta L M * matrixThetaInv M
      L F := by
    rw [conjTranspose_eq_transpose_of_trivial,
      congruence_matrixDelta_eq_factorizedCalP hM_symm hL_symm hEF hM_unit hF_unit]
  have h_inj : Function.Injective (matrixThetaInv M L F).mulVec := fun u w huw => by
    simpa [mulVec_mulVec, h_inv_left] using congr_arg (matrixTheta L M F).mulVec huw
  rw [hP_eq]; exact (matrixDelta_posDef hM hLM).conjTranspose_mul_mul_same h_inj
/-- The top-left block $\Delta_{\imath,\upsilon}$ of the strict dynamic LMI is positive definite. -/
theorem matrixDelta_posDef_of_lemma3DynLMI {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ} {L M : Fin N → Fin v → SqMat n_x}
    {X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x} {i : Fin N} {ħ : Fin t} {υ ω : Fin v}
    (h_dyn : (-lemma3DynLMI sys K L M X Y i ħ υ ω).PosDef) :
    (matrixDelta (L i υ) (M i υ)).PosDef := by
  have h_herm : (matrixDelta (L i υ) (M i υ)).IsHermitian := by
    ext r c
    have h1 := congr_fun (congr_fun h_dyn.isHermitian.eq (Sum.inl r)) (Sum.inl c)
    simpa [lemma3DynLMI, conjTranspose_apply, fromBlocks_neg, fromBlocks_apply₁₁] using h1
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun ξ hξ => ?_⟩
  let u : DynIdx N n_x → ℝ := Sum.elim ξ 0
  have hu : u ≠ 0 := fun h => hξ (funext fun r => congr_fun h (Sum.inl r))
  have hpos := (posDef_iff_dotProduct_mulVec.mp h_dyn).2 hu
  have h_eval :
      star u ⬝ᵥ ((-lemma3DynLMI sys K L M X Y i ħ υ ω) *ᵥ u) =
        star ξ ⬝ᵥ (matrixDelta (L i υ) (M i υ) *ᵥ ξ) := by
    simp [u, lemma3DynLMI, fromBlocks_neg, fromBlocks_mulVec, dotProduct_block]
  rwa [h_eval] at hpos
/-- Positive definiteness of $\Delta = \begin{bmatrix} L & M \\ M & M \end{bmatrix}$ implies
$L - M > 0$. -/
theorem sub_posDef_of_matrixDelta_posDef {n_x : ℕ} {L M : SqMat n_x}
    (hDelta : (matrixDelta L M).PosDef) : (L - M).PosDef := by
  have hL_herm : L.IsHermitian := by
    ext r c
    have h1 := congr_fun (congr_fun hDelta.isHermitian.eq (Sum.inl r)) (Sum.inl c)
    simpa [matrixDelta, conjTranspose_apply, fromBlocks_apply₁₁] using h1
  have hM_herm : M.IsHermitian := by
    ext r c
    have h1 := congr_fun (congr_fun hDelta.isHermitian.eq (Sum.inr r)) (Sum.inr c)
    simpa [matrixDelta, conjTranspose_apply, fromBlocks_apply₂₂] using h1
  have hM_symm : Mᵀ = M := by
    have h := hM_herm.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hL_herm.sub hM_herm, fun x hx => ?_⟩
  let ξ : AugVec n_x := augState x (-x)
  have hξ : ξ ≠ 0 := fun h => hx (funext fun r => congr_fun h (Sum.inl r))
  have hpos : 0 < augQuadNormSq (matrixDelta L M) ξ := by
    simpa [augQuadNormSq, star_trivial] using (posDef_iff_dotProduct_mulVec.mp hDelta).2 hξ
  rw [augQuadNormSq_matrixDelta hM_symm, add_neg_cancel, quadNormSq_zero, add_zero] at hpos
  simpa [quadNormSq_def, star_trivial] using hpos
/-- Any factorization $E F^T = M - L$ with $L - M > 0$ forces both $E$ and $F$ to be nonsingular. -/
theorem isUnit_det_of_factorization {n_x : ℕ} {M L E F : SqMat n_x}
    (hLM : (L - M).PosDef) (hEF : E * Fᵀ = M - L) :
    IsUnit E.det ∧ IsUnit F.det := by
  have h_det_ne : (E * Fᵀ).det ≠ 0 := by
    rw [hEF, show M - L = -(L - M) by abel, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hLM.det_pos)
  rw [Matrix.det_mul, Matrix.det_transpose] at h_det_ne
  exact ⟨isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h_det_ne),
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h_det_ne)⟩
/-- From $M_{\imath,\upsilon} > 0$, $E_{\imath,\upsilon} F_{\imath,\upsilon}^T = M_{\imath,\upsilon}
- L_{\imath,\upsilon}$, and the strict dynamic LMI, one automatically obtains
$L_{\imath,\upsilon} - M_{\imath,\upsilon} > 0$, invertibility of $E_{\imath,\upsilon}$ and
$F_{\imath,\upsilon}$, and positive definiteness of $\mathcal{P}_{\imath,\upsilon}$. -/
theorem factorizedCalP_posDef_of_lemma3DynLMI {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ} {M L E F : Fin N → Fin v → SqMat n_x}
    {X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x} {i : Fin N} {ħ : Fin t} {υ ω : Fin v}
    (hM : (M i υ).PosDef) (hEF : E i υ * (F i υ)ᵀ = M i υ - L i υ)
    (h_dyn : (-lemma3DynLMI sys K L M X Y i ħ υ ω).PosDef) :
    (L i υ - M i υ).PosDef ∧ IsUnit (E i υ).det ∧ IsUnit (F i υ).det ∧
      (factorizedCalP (M i υ) (L i υ) (E i υ) (F i υ)).PosDef := by
  have hDelta := matrixDelta_posDef_of_lemma3DynLMI h_dyn
  have hLM := sub_posDef_of_matrixDelta_posDef hDelta
  have ⟨hE_unit, hF_unit⟩ := isUnit_det_of_factorization hLM hEF
  exact ⟨hLM, hE_unit, hF_unit, factorizedCalP_posDef hM hLM hEF hF_unit⟩
/-- Perturbation variable design (Lemma 3) under the transformed strict dynamic and constraint
LMIs. Both nonsingularity of $E_{\imath,\upsilon}, F_{\imath,\upsilon}$ and positive definiteness
of $\mathcal{P}_{\imath,\upsilon}$ are derived automatically from the strict dynamic LMI. -/
theorem lemma3_perturbation_design {N t v n_x n_u : ℕ} [NeZero t] (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (M L E F : Fin N → Fin v → SqMat n_x)
    (X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x) (U_bold : SqMat n_u)
    (u_max : Fin n_u → ℝ) (X_bold Φ : SqMat n_x) (x_max : Fin n_x → ℝ)
    (hM : ∀ j υ, (M j υ).PosDef) (hL : ∀ j υ, (L j υ).PosDef)
    (hEF : ∀ j υ, E j υ * (F j υ)ᵀ = M j υ - L j υ)
    (hX : ∀ j υ, X j υ = ctrl.C j υ * (F j υ)ᵀ)
    (hY : ∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ)
    (h_dyn : ∀ i ħ υ ω, (-lemma3DynLMI sys ctrl.K L M X Y i ħ υ ω).PosDef)
    (h_in : ∀ i υ, (-lemma3InputLMI U_bold (ctrl.K i υ) (L i υ) (M i υ) (X i υ)).PosSemidef)
    (h_u_bound : ∀ e : Fin n_u, U_bold e e ≤ (u_max e) ^ 2)
    (h_st : ∀ i υ, (-lemma3StateLMI X_bold Φ (L i υ) (M i υ)).PosSemidef)
    (h_x_bound : ∀ f : Fin n_x, X_bold f f ≤ (x_max f) ^ 2) :
    let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ);
    (∀ j υ, (calP_fam j υ).PosDef) ∧
    (∀ i ħ υ ω, ruleAttractingCond sys ctrl calP_fam i ħ υ ω) ∧
    (∀ i υ, ruleInputLMICond ctrl calP_fam U_bold u_max i υ) ∧
    (∀ i υ, ruleStateLMICond calP_fam X_bold Φ x_max i υ) ∧
    (∀ i (θ : Fin t → ℝ) (ϑ ϑ_next : Fin v → ℝ),
      IsMembershipWeight θ → IsMembershipWeight ϑ → IsMembershipWeight ϑ_next →
      blendedAttractingCond sys ctrl calP_fam i θ ϑ ϑ_next ∧
      blendedInputLMICond ctrl calP_fam U_bold u_max i ϑ ∧
      blendedStateLMICond calP_fam X_bold Φ x_max i ϑ) := by
  intro calP_fam
  have hAuto : ∀ j υ, (L j υ - M j υ).PosDef ∧ IsUnit (E j υ).det ∧ IsUnit (F j υ).det ∧
      (calP_fam j υ).PosDef := fun j υ =>
    factorizedCalP_posDef_of_lemma3DynLMI (hM j υ) (hEF j υ) (h_dyn j 0 υ υ)
  have hF_unit : ∀ j υ, IsUnit (F j υ).det := fun j υ => (hAuto j υ).2.2.1
  have hP_posDef : ∀ j υ, (calP_fam j υ).PosDef := fun j υ => (hAuto j υ).2.2.2
  have hM_symm : ∀ j υ, (M j υ)ᵀ = M j υ := fun j υ => by
    have h := (hM j υ).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hL_symm : ∀ j υ, (L j υ)ᵀ = L j υ := fun j υ => by
    have h := (hL j υ).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hM_unit : ∀ j υ, IsUnit (M j υ).det := fun j υ =>
    isUnit_iff_ne_zero.mpr (ne_of_gt (hM j υ).det_pos)
  have h_rule_attr : ∀ i ħ υ ω, ruleAttractingCond sys ctrl calP_fam i ħ υ ω := by
    intro i ħ υ ω
    apply ruleAttractingCond_of_eq47LMI_posDef (fun j υ' => (hP_posDef j υ').isHermitian)
    let T := lemma3DynCongMatrix L M F i υ ω; let T_inv := lemma3DynCongMatrixInv M L F i υ ω
    have hT_mul : T * T_inv = 1 := lemma3DynCongMatrix_mul_inv hM_unit hF_unit i υ ω
    have hT_inv_inj : Function.Injective T_inv.mulVec := fun u w huw => by
      simpa [mulVec_mulVec, hT_mul] using congr_arg T.mulVec huw
    rw [neg_eq_conjTranspose_mul_of_congruence hT_mul (congruence_eq47LMI_eq_lemma3DynLMI sys ctrl M
        L E F X Y hM_symm hL_symm hEF hM_unit hF_unit hX hY i ħ υ ω)]
    exact (h_dyn i ħ υ ω).conjTranspose_mul_mul_same hT_inv_inj
  have h_rule_in : ∀ i υ, ruleInputLMICond ctrl calP_fam U_bold u_max i υ := by
    intro i υ; refine ⟨?_, h_u_bound⟩
    let T := Matrix.fromBlocks (1 : SqMat n_u) 0 0 (matrixTheta (L i υ) (M i υ) (F i υ))
    let T_inv := Matrix.fromBlocks (1 : SqMat n_u) 0 0 (matrixThetaInv (M i υ) (L i υ) (F i υ))
    have hT_mul : T * T_inv = 1 := by
      dsimp [T, T_inv]; rw [fromBlocks_multiply]
      simp [matrixTheta_mul_matrixThetaInv (L i υ) (hM_unit i υ) (hF_unit i υ), fromBlocks_one]
    rw [neg_eq_conjTranspose_mul_of_congruence hT_mul (congruence_ruleInputLMI_eq_lemma3InputLMI
        ctrl M L E F X U_bold i υ (hM_symm i υ) (hL_symm i υ) (hEF i υ) (hM_unit i υ) (hF_unit i υ)
        (hX i υ))]
    exact (h_in i υ).conjTranspose_mul_mul_same T_inv
  have h_rule_st : ∀ i υ, ruleStateLMICond calP_fam X_bold Φ x_max i υ := by
    intro i υ; refine ⟨?_, h_x_bound⟩
    let T := Matrix.fromBlocks (1 : SqMat n_x) 0 0 (matrixTheta (L i υ) (M i υ) (F i υ))
    let T_inv := Matrix.fromBlocks (1 : SqMat n_x) 0 0 (matrixThetaInv (M i υ) (L i υ) (F i υ))
    have hT_mul : T * T_inv = 1 := by
      dsimp [T, T_inv]; rw [fromBlocks_multiply]
      simp [matrixTheta_mul_matrixThetaInv (L i υ) (hM_unit i υ) (hF_unit i υ), fromBlocks_one]
    rw [neg_eq_conjTranspose_mul_of_congruence hT_mul (congruence_ruleStateLMI_eq_lemma3StateLMI M L
        E F X_bold Φ i υ (hM_symm i υ) (hL_symm i υ) (hEF i υ) (hM_unit i υ) (hF_unit i υ))]
    exact (h_st i υ).conjTranspose_mul_mul_same T_inv
  refine ⟨hP_posDef, h_rule_attr, h_rule_in, h_rule_st, fun i θ ϑ ϑ_next hθ hϑ hϑ_next =>
      ⟨rule_attracting_implies_blended_attracting hθ hϑ hϑ_next hP_posDef (h_rule_attr i),
      rule_input_lmi_implies_blended_input_lmi hϑ (h_rule_in i),
      rule_state_lmi_implies_blended_state_lmi hϑ (h_rule_st i)⟩⟩
private noncomputable def counterexFMJS : FMJS 1 1 1 1 where
  A := fun _ _ => (1 / 2 : ℝ) • (1 : SqMat 1)
  B := fun _ _ => (1 : SqMat 1)
  P := (1 : SqMat 1)
  isTransition := OneMemClass.one_mem _

private theorem counterex_lemma1_posDef (i ħ υ lam : Fin 1) :
    (-lemma1RepairedLMI counterexFMJS (fun _ _ => (1 : SqMat 1))
      ((1 / 2 : ℝ) • (1 : SqMat 1)) (1 : SqMat 1) 1 (fun _ _ => (1 : SqMat 1))
      (fun _ _ => (0 : SqMat 1)) i ħ υ lam).PosDef := by
  obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim ħ 0
  obtain rfl := Subsingleton.elim υ 0; obtain rfl := Subsingleton.elim lam 0
  let S : SqMat 1 := (1 / 2 : ℝ) • 1; let R : SqMat 1 := 1
  let W : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 1; let G : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 1
  let K_tilde : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 0
  have h_herm : (-lemma1RepairedLMI counterexFMJS W S R 1 G K_tilde 0 0 0 0).IsHermitian := by
    change (-Matrix.fromBlocks (-matrixG (G 0 0) (W 0 0))
      (lemma1RepairedBottomLeft counterexFMJS G K_tilde S R 0 0 0)ᵀ
      (lemma1RepairedBottomLeft counterexFMJS G K_tilde S R 0 0 0)
      (-terminalLMIDiagBlock W S R 1 0)).IsHermitian
    rw [fromBlocks_neg, neg_neg, neg_neg, isHermitian_fromBlocks_iff]
    refine ⟨?_, by simp [conjTranspose_eq_transpose_of_trivial],
      by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
    · have hG0 : matrixG (G 0 0) (W 0 0) = (1 : SqMat 1) := by
        ext r c; fin_cases r; fin_cases c; simp [matrixG_def, G, W]
      rw [hG0]; exact isHermitian_one
    · change (Matrix.fromBlocks (modeDiagBlock W 0) 0 0
        (Matrix.fromBlocks ((1 : ℝ) • S) 0 0 ((1 : ℝ) • R))).IsHermitian
      rw [isHermitian_fromBlocks_iff]
      refine ⟨?_, by simp, by simp, ?_⟩
      · ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
        fin_cases j₁; fin_cases j₂; fin_cases r₁; fin_cases r₂; rfl
      · rw [isHermitian_fromBlocks_iff]; exact ⟨by simp [S], by simp, by simp, by simp [R]⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun z hz => ?_⟩
  let z₀ := z (Sum.inl 0); let z₁ := z (Sum.inr (Sum.inl (0, 0)))
  let z₂ := z (Sum.inr (Sum.inr (Sum.inl 0))); let z₃ := z (Sum.inr (Sum.inr (Sum.inr 0)))
  have hz_ne : z₀ ≠ 0 ∨ z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0 := by
    by_contra h_all; push Not at h_all; apply hz
    ext (r | (⟨j, r⟩ | (r | e)))
    · fin_cases r; exact h_all.1
    · fin_cases j; fin_cases r; exact h_all.2.1
    · fin_cases r; exact h_all.2.2.1
    · fin_cases e; exact h_all.2.2.2
  let x : Fin 1 → ℝ := z ∘ Sum.inl; let y₁ : Fin 1 × Fin 1 → ℝ := z ∘ Sum.inr ∘ Sum.inl
  let y₂ : Fin 1 → ℝ := z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let y₃ : Fin 1 → ℝ := z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  let y : TerminalLMITailIdx 1 1 1 → ℝ := Sum.elim y₁ (Sum.elim y₂ y₃)
  have hz_eq : Sum.elim x y = z := by ext (r | (p | (r | e))) <;> rfl
  rw [star_trivial, ← hz_eq]
  change 0 < Sum.elim x y ⬝ᵥ
    ((-Matrix.fromBlocks (-matrixG (G 0 0) (W 0 0))
      (lemma1RepairedBottomLeft counterexFMJS G K_tilde S R 0 0 0)ᵀ
      (lemma1RepairedBottomLeft counterexFMJS G K_tilde S R 0 0 0)
      (-terminalLMIDiagBlock W S R 1 0)) *ᵥ Sum.elim x y)
  rw [dotProduct_neg_fromBlocks_mulVec]
  have hx_term : x ⬝ᵥ (matrixG (G 0 0) (W 0 0) *ᵥ x) = z₀ ^ 2 := by
    simp [x, z₀, matrixG_def, G, W, dotProduct, mulVec]; ring
  have hB_term : y ⬝ᵥ (lemma1RepairedBottomLeft counterexFMJS G K_tilde S R 0 0 0 *ᵥ x) =
      (1 / 2) * z₁ * z₀ + (1 / 2) * z₂ * z₀ := by
    have h_mv : lemma1RepairedBottomLeft counterexFMJS G K_tilde S R 0 0 0 *ᵥ x = Sum.elim
        (fun p : Fin 1 × Fin 1 =>
          ((Real.sqrt (counterexFMJS.P 0 p.1) • counterexFMJS.matrixPi G K_tilde 0 0 0) *ᵥ x) p.2)
        (Sum.elim ((S * G 0 0) *ᵥ x) ((R * K_tilde 0 0) *ᵥ x)) := by
      ext idx; rcases idx with ⟨j, r⟩ | (r | e) <;> rfl
    rw [h_mv, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
    simp [x, y₁, y₂, y₃, z₀, z₁, z₂, FMJS.matrixPi_def, counterexFMJS, G, K_tilde, S, R,
      dotProduct, mulVec, Fintype.sum_prod_type]; ring
  have hD_term : y ⬝ᵥ (terminalLMIDiagBlock W S R 1 0 *ᵥ y) =
      z₁ ^ 2 + (1 / 2) * z₂ ^ 2 + z₃ ^ 2 := by
    simp only [y]; rw [dotProduct_terminalLMIDiagBlock_mulVec]
    simp [y₁, y₂, y₃, z₁, z₂, z₃, W, S, R, dotProduct, mulVec]; ring
  rw [hx_term, hB_term, hD_term]
  have h_sq : z₀ ^ 2 - 2 * ((1 / 2) * z₁ * z₀ + (1 / 2) * z₂ * z₀) +
      (z₁ ^ 2 + (1 / 2) * z₂ ^ 2 + z₃ ^ 2) =
      (1 / 4) * z₀ ^ 2 + ((1 / 2) * z₀ - z₁) ^ 2 + (1 / 2) * (z₀ - z₂) ^ 2 + z₃ ^ 2 := by ring
  rw [h_sq]
  rcases hz_ne with h0 | h1 | h2 | h3
  · have : 0 < z₀ ^ 2 := sq_pos_of_ne_zero h0; positivity
  · by_cases h0 : z₀ = 0
    · have : 0 < ((1 / 2) * z₀ - z₁) ^ 2 := by
        rw [h0, mul_zero, zero_sub, neg_sq]; exact sq_pos_of_ne_zero h1
      positivity
    · have : 0 < z₀ ^ 2 := sq_pos_of_ne_zero h0; positivity
  · by_cases h0 : z₀ = 0
    · have : 0 < (z₀ - z₂) ^ 2 := by rw [h0, zero_sub, neg_sq]; exact sq_pos_of_ne_zero h2
      positivity
    · have : 0 < z₀ ^ 2 := sq_pos_of_ne_zero h0; positivity
  · have : 0 < z₃ ^ 2 := sq_pos_of_ne_zero h3; positivity

private theorem counterex_op2Feasible :
    OP2Feasible (v := 1) counterexFMJS ((1 / 2 : ℝ) • (1 : SqMat 1)) (1 : SqMat 1) (1 : SqMat 1)
      (fun _ => 1) (fun _ => 2) 1 (fun _ _ => (1 : SqMat 1)) (fun _ _ => (1 : SqMat 1))
      (fun _ _ => (0 : SqMat 1)) (1 : SqMat 1) (1 : SqMat 1) := by
  refine ⟨PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2), PosDef.one, zero_lt_one,
    fun _ _ => PosDef.one, fun _ _ => by simp, PosDef.one, PosDef.one,
    fun _ => zero_le_one, fun _ => by norm_num, counterex_lemma1_posDef,
    fun i ħ υ => ?_, fun e => by fin_cases e; norm_num,
    fun i ħ => ?_, fun f => by fin_cases f; norm_num⟩
  · have h_eq : -lemma2InputLMI (1 : SqMat 1) (0 : SqMat 1) (1 : SqMat 1) (1 : SqMat 1) = 1 := by
      change -Matrix.fromBlocks (-(1 : SqMat 1)) (0 : SqMat 1) (0 : SqMat 1)ᵀ
        (-matrixG (1 : SqMat 1) (1 : SqMat 1)) = 1
      ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [matrixG_def]
    rw [h_eq]; exact PosDef.one.posSemidef
  · have h_st_eq : -lemma2StateLMI (1 : SqMat 1) (1 : SqMat 1) (1 : SqMat 1) =
        -Matrix.fromBlocks (-(1 : SqMat 1)) (1 : SqMat 1) (1 : SqMat 1)ᵀ (-(1 : SqMat 1)) := by
      change -Matrix.fromBlocks (-(1 : SqMat 1)) ((1 : SqMat 1) * 1) ((1 : SqMat 1) * 1)ᵀ
        (-(1 : SqMat 1)) = _; simp
    have h_herm : (-lemma2StateLMI (1 : SqMat 1) (1 : SqMat 1) (1 : SqMat 1)).IsHermitian := by
      rw [h_st_eq, fromBlocks_neg, neg_neg, isHermitian_fromBlocks_iff]
      exact ⟨by simp, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], by simp⟩
    rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z => ?_⟩
    let z₀ : ℝ := z (Sum.inl 0); let z₁ : ℝ := z (Sum.inr 0)
    have h_sq : star z ⬝ᵥ ((-lemma2StateLMI (1 : SqMat 1) (1 : SqMat 1) (1 : SqMat 1)) *ᵥ z) =
        (z₀ - z₁) ^ 2 := by
      rw [h_st_eq]; simp [dotProduct, mulVec, Fintype.sum_sum_type, z₀, z₁]; ring
    rw [h_sq]; exact sq_nonneg _

private theorem counterex_dynLMI_posSemidef (i ħ υ ω : Fin 1) :
    (-lemma3DynLMI counterexFMJS (fun _ _ => (0 : SqMat 1))
      (fun _ _ => (2 : ℝ) • (1 : SqMat 1)) (fun _ _ => (1 : SqMat 1))
      (fun _ _ => (1 / 2 : ℝ) • (1 : SqMat 1)) (fun _ _ _ _ => (-1 : SqMat 1))
      i ħ υ ω).PosSemidef := by
  obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim ħ 0
  obtain rfl := Subsingleton.elim υ 0; obtain rfl := Subsingleton.elim ω 0
  let K : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 0
  let L : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => (2 : ℝ) • 1
  let M : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 1
  let X : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => (1 / 2 : ℝ) • 1
  let Y : Fin 1 → Fin 1 → Fin 1 → Fin 1 → SqMat 1 := fun _ _ _ _ => -1
  have h_herm : (-lemma3DynLMI counterexFMJS K L M X Y 0 0 0 0).IsHermitian := by
    rw [isHermitian_neg_iff, lemma3DynLMI, isHermitian_fromBlocks_iff]
    refine ⟨?_, by simp [conjTranspose_eq_transpose_of_trivial],
      by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
    · ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [matrixDelta, L, M]
    · ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩; fin_cases j₁; fin_cases j₂
      rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂ <;> fin_cases r₁ <;> fin_cases r₂ <;>
        simp [modeBlockDiag, matrixDelta, L, M]
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun v => ?_⟩
  let u₁ := v (Sum.inl (Sum.inl 0)); let u₂ := v (Sum.inl (Sum.inr 0))
  let w₁ := v (Sum.inr (0, Sum.inl 0)); let w₂ := v (Sum.inr (0, Sum.inr 0))
  have h_sq : star v ⬝ᵥ ((-lemma3DynLMI counterexFMJS K L M X Y 0 0 0 0) *ᵥ v) =
      (w₁ - u₁) ^ 2 + (w₁ + w₂ - (1 / 2) * u₁ - (1 / 2) * u₂) ^ 2 + (3 / 4) * (u₁ + u₂) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp [lemma3DynLMI, modeBlockCol_apply, modeBlockDiag_apply, matrixDelta, matrixGamma,
      FMJS.tildePi_def, counterexFMJS, K, L, M, X, Y, u₁, u₂, w₁, w₂]; ring
  rw [h_sq]; positivity

private theorem counterex_inputLMI_posSemidef :
    (-lemma3InputLMI (1 : SqMat 1) (0 : SqMat 1) ((2 : ℝ) • (1 : SqMat 1))
      (1 : SqMat 1) ((1 / 2 : ℝ) • (1 : SqMat 1))).PosSemidef := by
  have h_herm : (-lemma3InputLMI (1 : SqMat 1) (0 : SqMat 1) ((2 : ℝ) • (1 : SqMat 1))
      (1 : SqMat 1) ((1 / 2 : ℝ) • (1 : SqMat 1))).IsHermitian := by
    rw [isHermitian_neg_iff, lemma3InputLMI, isHermitian_fromBlocks_iff]
    refine ⟨by simp, by simp [conjTranspose_eq_transpose_of_trivial],
      by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [matrixDelta]
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z => ?_⟩
  let z₀ := z (Sum.inl 0); let z₁ := z (Sum.inr (Sum.inl 0)); let z₂ := z (Sum.inr (Sum.inr 0))
  have h_sq : star z ⬝ᵥ ((-lemma3InputLMI (1 : SqMat 1) (0 : SqMat 1) ((2 : ℝ) • (1 : SqMat 1))
      (1 : SqMat 1) ((1 / 2 : ℝ) • (1 : SqMat 1))) *ᵥ z) =
      (z₀ - (1 / 2) * z₁) ^ 2 + (3 / 4) * z₁ ^ 2 + (z₁ + z₂) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp [lemma3InputLMI, matrixDelta, z₀, z₁, z₂]; ring
  rw [h_sq]; positivity

private theorem counterex_stateLMI_posSemidef :
    (-lemma3StateLMI ((2 : ℝ) • (1 : SqMat 1)) (1 : SqMat 1) ((2 : ℝ) • (1 : SqMat 1))
      (1 : SqMat 1)).PosSemidef := by
  have h_herm : (-lemma3StateLMI ((2 : ℝ) • (1 : SqMat 1)) (1 : SqMat 1)
      ((2 : ℝ) • (1 : SqMat 1)) (1 : SqMat 1)).IsHermitian := by
    rw [isHermitian_neg_iff, lemma3StateLMI, isHermitian_fromBlocks_iff]
    refine ⟨by simp, by simp [conjTranspose_eq_transpose_of_trivial],
      by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [matrixDelta]
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z => ?_⟩
  let z₀ := z (Sum.inl 0); let z₁ := z (Sum.inr (Sum.inl 0)); let z₂ := z (Sum.inr (Sum.inr 0))
  have h_sq : star z ⬝ᵥ ((-lemma3StateLMI ((2 : ℝ) • (1 : SqMat 1)) (1 : SqMat 1)
      ((2 : ℝ) • (1 : SqMat 1)) (1 : SqMat 1)) *ᵥ z) = (z₀ - z₁) ^ 2 + (z₀ - z₁ - z₂) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp [lemma3StateLMI, matrixDelta, z₀, z₁, z₂]; ring
  rw [h_sq]; positivity

/-- Counterexample showing non-strict dynamic LMI does not imply strict contractivity, even when
all standing **OP2** feasibility, gain recovery, matrix factorization, and non-strict input/state
constraint LMI hypotheses of Lemma 3 are satisfied. -/
theorem lemma3_nonstrict_counterexample :
    ∃ (sys : FMJS 1 1 1 1) (S R Φ : SqMat 1) (u_max x_max : Fin 1 → ℝ)
      (W G K_tilde : Fin 1 → Fin 1 → SqMat 1) (U_mat X_mat : SqMat 1)
      (ctrl : DPOController 1 1 1 1) (M L E F : Fin 1 → Fin 1 → SqMat 1)
      (X : Fin 1 → Fin 1 → SqMat 1) (Y : Fin 1 → Fin 1 → Fin 1 → Fin 1 → SqMat 1)
      (U_bold X_bold : SqMat 1),
      OP2Feasible sys S R Φ u_max x_max 1 W G K_tilde U_mat X_mat ∧
      S.PosDef ∧ R.PosDef ∧
      ctrl.K = recoveredGain K_tilde G ∧
      (∀ i υ, (M i υ).PosDef) ∧
      (∀ i υ, (L i υ).PosDef) ∧
      U_bold.PosDef ∧
      X_bold.PosDef ∧
      (∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) ∧
      (∀ i υ, IsUnit (E i υ).det ∧ IsUnit (F i υ).det) ∧
      (∀ i υ, (factorizedCalP (M i υ) (L i υ) (E i υ) (F i υ)).PosDef) ∧
      (∀ i υ, X i υ = ctrl.C i υ * (F i υ)ᵀ) ∧
      (∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) ∧
      (∀ i ħ υ ω, (-lemma3DynLMI sys ctrl.K L M X Y i ħ υ ω).PosSemidef) ∧
      (∀ i υ, (-lemma3InputLMI U_bold (ctrl.K i υ) (L i υ) (M i υ) (X i υ)).PosSemidef) ∧
      (∀ e : Fin 1, U_bold e e ≤ (u_max e) ^ 2) ∧
      (∀ i υ, (-lemma3StateLMI X_bold Φ (L i υ) (M i υ)).PosSemidef) ∧
      (∀ f : Fin 1, X_bold f f ≤ (x_max f) ^ 2) ∧
      ¬ ruleAttractingCond sys ctrl
          (fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)) 0 0 0 0 := by
  let S : SqMat 1 := (1 / 2 : ℝ) • 1; let R : SqMat 1 := 1; let Φ : SqMat 1 := 1
  let u_max : Fin 1 → ℝ := fun _ => 1; let x_max : Fin 1 → ℝ := fun _ => 2
  let W : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 1; let G : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 1
  let K_tilde : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 0
  let U_mat : SqMat 1 := 1; let X_mat : SqMat 1 := 1
  let ctrl : DPOController 1 1 1 1 :=
    { K := fun _ _ => 0, C := fun _ _ => (1 / 2 : ℝ) • 1, A_eta := fun _ _ => 1 }
  let M : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 1
  let L : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => (2 : ℝ) • 1
  let E : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => -1; let F : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => 1
  let X : Fin 1 → Fin 1 → SqMat 1 := fun _ _ => (1 / 2 : ℝ) • 1
  let Y : Fin 1 → Fin 1 → Fin 1 → Fin 1 → SqMat 1 := fun _ _ _ _ => -1
  let U_bold : SqMat 1 := 1; let X_bold : SqMat 1 := (2 : ℝ) • 1
  have hM : ∀ i υ, (M i υ).PosDef := fun _ _ => PosDef.one
  have hLM : ∀ i υ, (L i υ - M i υ).PosDef := fun i υ => by
    have h_eq : L i υ - M i υ = 1 := by dsimp [L, M]; rw [two_smul, add_sub_cancel_right]
    rw [h_eq]; exact PosDef.one
  have hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ := fun i υ => by
    dsimp [E, F, M, L]; rw [transpose_one, Matrix.mul_one, two_smul, sub_add_cancel_left]
  have hF_unit : ∀ i υ, IsUnit (F i υ).det := fun _ _ => by dsimp [F]; simp
  refine ⟨counterexFMJS, S, R, Φ, u_max, x_max, W, G, K_tilde, U_mat, X_mat, ctrl, M, L, E, F,
    X, Y, U_bold, X_bold, counterex_op2Feasible, counterex_op2Feasible.hS, counterex_op2Feasible.hR,
    by ext i υ r c; simp [ctrl, recoveredGain_def, K_tilde],
    hM, fun _ _ => PosDef.one.smul (by norm_num : (0 : ℝ) < 2),
    PosDef.one, PosDef.one.smul (by norm_num : (0 : ℝ) < 2), hEF,
    fun i υ => ⟨by dsimp [E]; simp, hF_unit i υ⟩,
    fun i υ => factorizedCalP_posDef (hM i υ) (hLM i υ) (hEF i υ) (hF_unit i υ),
    fun _ _ => by simp [X, ctrl, F], fun _ _ _ _ => by simp [Y, E, ctrl, F],
    counterex_dynLMI_posSemidef, fun _ _ => counterex_inputLMI_posSemidef,
    fun e => by fin_cases e; norm_num [U_bold, u_max],
    fun _ _ => counterex_stateLMI_posSemidef,
    fun f => by fin_cases f; norm_num [X_bold, x_max], ?_⟩
  intro h_attr; unfold ruleAttractingCond at h_attr
  let ξ : AugVec 1 := augState (fun _ => 1) (fun _ => 1)
  have hξ_ne : ξ ≠ 0 := fun h0 => by have h1 := congr_fun h0 (Sum.inl 0); simp [ξ] at h1
  have hXi_ξ : augRuleXi counterexFMJS ctrl 0 0 0 *ᵥ ξ = ξ := by
    ext (r | r) <;> fin_cases r <;>
      simp [augRuleXi, FMJS.tildePi_def, counterexFMJS, ctrl, ξ, mulVec, dotProduct,
        Fintype.sum_sum_type]; norm_num
  let calP₀ : AugMat 1 := factorizedCalP (M 0 0) (L 0 0) (E 0 0) (F 0 0)
  have h_pos := (posDef_iff_dotProduct_mulVec.mp h_attr).2 hξ_ne
  have hP00 : counterexFMJS.P 0 0 = 1 := rfl
  have h_sum_calP : (∑ j : Fin 1,
      counterexFMJS.P 0 j • factorizedCalP (M j 0) (L j 0) (E j 0) (F j 0)) = calP₀ := by
    rw [Fin.sum_univ_one, hP00, one_smul]
  change 0 < star ξ ⬝ᵥ ((-((augRuleXi counterexFMJS ctrl 0 0 0)ᵀ *
    (∑ j : Fin 1, counterexFMJS.P 0 j • factorizedCalP (M j 0) (L j 0) (E j 0) (F j 0)) *
    augRuleXi counterexFMJS ctrl 0 0 0 - calP₀)) *ᵥ ξ) at h_pos
  rw [star_trivial, h_sum_calP] at h_pos
  have h_zero : ξ ⬝ᵥ ((-((augRuleXi counterexFMJS ctrl 0 0 0)ᵀ * calP₀ *
      augRuleXi counterexFMJS ctrl 0 0 0 - calP₀)) *ᵥ ξ) = 0 := by
    change augQuadNormSq (-((augRuleXi counterexFMJS ctrl 0 0 0)ᵀ * calP₀ *
      augRuleXi counterexFMJS ctrl 0 0 0 - calP₀)) ξ = 0
    rw [neg_sub, augQuadNormSq_sub_matrix, ← augQuadNormSq_mulVec, hXi_ξ, sub_self]
  linarith

end Papers.arxiv_2408_14759
