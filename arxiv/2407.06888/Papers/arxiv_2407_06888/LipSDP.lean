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
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import Papers.arxiv_2407_06888.IncrementalQCs

/-!
# LipSDP Lipschitz Bound for Feedforward ReLU Neural Networks (`arXiv:2407.06888v1`)

Formalizes semidefinite-programming global Euclidean Lipschitz bounds (LipSDP) for feedforward ReLU
multilayer perceptrons (`TauCeti.Neuromanifold.MLPSpec`) for Sahel Vahedi Noori, Bin Hu, Geir
Dullerud, and Peter Seiler, *"A Complete Set of Quadratic Constraints for Repeated ReLU and
Generalizations"* (`arXiv:2407.06888v1`), in `Papers.arxiv_2407_06888` under standard Lean
axioms.

## Main declarations

- **Canonical MLP specialization & stacked LMI**: `reluMLPSpec`, `stackedDim`, `stackedIdxEquiv`,
  `lipSdpA`, `lipSdpB`, `lipSdpC`, `lipSdpD`, and `lipSdpLMI` stated directly on
  `TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)` and `MLPSpec.Parameters`.
- **LipSDP Lipschitz bound theorems**: `mlpSpec_lipschitz_of_incQC`,
  `reluMLPSpec_lipschitz_of_incQC`, and `reluMLPSpec_lipschitz_of_mem_completeIncQCSet` bounding
  `‖A.realize θ x - A.realize θ x'‖₂ ≤ L_lip * ‖x - x'‖₂`.
- **Concrete two-hidden-layer witnesses**: `exists_reluMLPSpec_lipSdp_witness` (certifying a
  Lipschitz bound $L = 15$ via an explicit `incQcSet1` multiplier on the `[3, 2, 1, 2]` network)
  and `exists_reluMLPSpec_lipSdp_completeInc_witness` (certifying $L = 15$ via an explicit
  non-`incQcSet1` multiplier in `completeIncQCSet 3` combining `incQcSet1` and `incQcSet2`).

## Source correspondence

- Section 6.2 (`main.tex:1566–1626`): `reluMLPSpec`, `stackedDim`,
  `lipSdpA`, `lipSdpB`, `lipSdpC`, `lipSdpD`, `lipSdpLMI`, `mlpSpec_lipschitz_of_incQC`,
  `reluMLPSpec_lipschitz_of_incQC`, `reluMLPSpec_lipschitz_of_mem_completeIncQCSet`,
  `exists_reluMLPSpec_lipSdp_witness`, `exists_reluMLPSpec_lipSdp_completeInc_witness`.
-/

namespace Papers.arxiv_2407_06888

open Matrix TauCeti.Neuromanifold

public section

/-! ### Private Helpers -/

private lemma sumElim_dotProduct_sumElim {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct]

private lemma dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * B * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_self_eq_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-! ### Feedforward ReLU Multilayer Perceptrons and LipSDP LMI -/

/-- Multilayer perceptron specification with `L` hidden layers, layer widths
`dims : Fin (L + 2) → ℕ`, and `Real.relu` hidden activations. -/
def reluMLPSpec {L : ℕ} (dims : Fin (L + 2) → ℕ) : MLPSpec ℝ (L + 1) where
  width := dims
  activation := fun _ ↦ Real.relu

/-- Definitional equation for `reluMLPSpec`. -/
theorem reluMLPSpec_def {L : ℕ} (dims : Fin (L + 2) → ℕ) :
    reluMLPSpec dims = { width := dims, activation := fun _ ↦ Real.relu } := by
  rfl

@[simp]
theorem reluMLPSpec_width {L : ℕ} (dims : Fin (L + 2) → ℕ) :
    (reluMLPSpec dims).width = dims := by
  rfl

@[simp]
theorem reluMLPSpec_activation {L : ℕ} (dims : Fin (L + 2) → ℕ) (k : Fin L) :
    (reluMLPSpec dims).activation k = Real.relu := by
  rfl

/-- Sum of hidden-layer widths $\sum_{k=1}^L n_k$ for layer dimensions `dims : Fin (L + 2) → ℕ`. -/
def hiddenDimSum : {L : ℕ} → (Fin (L + 2) → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, dims => dims 1 + hiddenDimSum (fun k ↦ dims k.succ)

/-- Total stacked hidden activation dimension $m = \sum_{k=1}^L n_k$ of an MLP specification `A` of
depth `L + 1`. -/
def stackedDim {L : ℕ} (A : MLPSpec ℝ (L + 1)) : ℕ :=
  hiddenDimSum A.width

/-- Definitional equation for `stackedDim`. -/
theorem stackedDim_def {L : ℕ} (A : MLPSpec ℝ (L + 1)) :
    stackedDim A = hiddenDimSum A.width := by
  rfl

private lemma hiddenDimSum_eq_sum :
    ∀ {L : ℕ} (dims : Fin (L + 2) → ℕ), hiddenDimSum dims = ∑ k : Fin L, dims k.castSucc.succ
  | 0, _ => by simp [hiddenDimSum]
  | L + 1, dims => by
    rw [hiddenDimSum, Fin.sum_univ_succ, hiddenDimSum_eq_sum (fun k ↦ dims k.succ)]
    rfl

/-- Total stacked hidden activation dimension equals $\sum_{k=1}^L n_k$. -/
theorem stackedDim_eq_sum {L : ℕ} (A : MLPSpec ℝ (L + 1)) :
    stackedDim A = ∑ k : Fin L, A.width k.castSucc.succ :=
  hiddenDimSum_eq_sum A.width

/-- Equivalence indexing stacked hidden-layer neurons `(k, i)` into `Fin (hiddenDimSum dims)`. -/
def hiddenIdxEquiv :
    {L : ℕ} → (dims : Fin (L + 2) → ℕ) →
      ((k : Fin L) × Fin (dims k.castSucc.succ)) ≃ Fin (hiddenDimSum dims)
  | 0, _ =>
    { toFun := fun ⟨k, _⟩ ↦ k.elim0
      invFun := fun i ↦ Fin.elim0 i
      left_inv := fun ⟨k, _⟩ ↦ k.elim0
      right_inv := fun i ↦ Fin.elim0 i }
  | L + 1, dims =>
    let split : (k : Fin (L + 1)) × Fin (dims k.castSucc.succ) ≃
        Fin (dims 1) ⊕ ((k' : Fin L) × Fin (dims k'.succ.castSucc.succ)) :=
      { toFun := fun ⟨k, i⟩ ↦ Fin.cases (fun i ↦ Sum.inl i) (fun k' i ↦ Sum.inr ⟨k', i⟩) k i
        invFun := Sum.elim (fun i ↦ ⟨0, i⟩) (fun ⟨k', i⟩ ↦ ⟨k'.succ, i⟩)
        left_inv := fun ⟨k, i⟩ ↦ by cases k using Fin.cases <;> rfl
        right_inv := fun x ↦ by rcases x with i | ⟨k', i⟩ <;> rfl }
    split.trans ((Equiv.sumCongr (Equiv.refl _) (hiddenIdxEquiv (fun k ↦ dims k.succ))).trans
      finSumFinEquiv)

/-- Equivalence indexing stacked hidden-layer neurons `(k, i)` into `Fin (stackedDim A)`. -/
def stackedIdxEquiv {L : ℕ} (A : MLPSpec ℝ (L + 1)) :
    ((k : Fin L) × Fin (A.width k.castSucc.succ)) ≃ Fin (stackedDim A) :=
  (hiddenIdxEquiv A.width).trans (finCongr (stackedDim_def A).symm)

/-- Stacked hidden-layer pre-activation matrix $[\mathrm{blkdiag}(W^0, \dots, W^{L-1}), 0]$ for
affine MLP parameters `θ : A.Parameters`. -/
def lipSdpA {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters) :
    Matrix (Fin (stackedDim A)) (Fin (A.width 0) ⊕ Fin (stackedDim A)) ℝ :=
  match L, A, θ with
  | 0, A, _ =>
    Matrix.of fun p _ ↦ ((stackedIdxEquiv A).symm p).1.elim0
  | _ + 1, A, θ =>
    Matrix.of fun p q ↦
      let ⟨k, i⟩ := (stackedIdxEquiv A).symm p
      Fin.cases
        (motive := fun k ↦ Fin (A.width k.castSucc.succ) → ℝ)
        (fun i₀ ↦
          match q with
          | Sum.inl j => (θ 0).1 i₀ j
          | Sum.inr _ => 0)
        (fun km im ↦
          match q with
          | Sum.inl _ => 0
          | Sum.inr r =>
            let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
            if hk : km.castSucc = k' then
              (θ km.castSucc.succ).1 im (Fin.cast (by rw [hk]; rfl) j)
            else 0)
        k i

/-- Definitional equation for `lipSdpA` when `L = L' + 1`. -/
theorem lipSdpA_succ_def {L' : ℕ} (A : MLPSpec ℝ (L' + 1 + 1)) (θ : A.Parameters) :
    lipSdpA A θ = Matrix.of (fun p q ↦
      let ⟨k, i⟩ := (stackedIdxEquiv A).symm p
      Fin.cases
        (motive := fun k ↦ Fin (A.width k.castSucc.succ) → ℝ)
        (fun i₀ ↦
          match q with
          | Sum.inl j => (θ 0).1 i₀ j
          | Sum.inr _ => 0)
        (fun km im ↦
          match q with
          | Sum.inl _ => 0
          | Sum.inr r =>
            let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
            if hk : km.castSucc = k' then
              (θ km.castSucc.succ).1 im (Fin.cast (by rw [hk]; rfl) j)
            else 0)
        k i) := by
  rfl

/-- Stacked hidden-layer post-activation selector $[0_{m \times n_0}, I_m]$. -/
def lipSdpB {L : ℕ} (A : MLPSpec ℝ (L + 1)) :
    Matrix (Fin (stackedDim A)) (Fin (A.width 0) ⊕ Fin (stackedDim A)) ℝ :=
  Matrix.fromCols 0 1

/-- Definitional equation for `lipSdpB`. -/
theorem lipSdpB_def {L : ℕ} (A : MLPSpec ℝ (L + 1)) :
    lipSdpB A = Matrix.fromCols 0 1 := by
  rfl

/-- Stacked output weight selector $[0, W^L]$ for affine MLP parameters `θ : A.Parameters`. -/
def lipSdpC {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters) :
    Matrix (Fin (A.width (Fin.last (L + 1)))) (Fin (A.width 0) ⊕ Fin (stackedDim A)) ℝ :=
  match L, A, θ with
  | 0, _, θ => Matrix.fromCols (θ (Fin.last 0)).1 0
  | L' + 1, A, θ =>
    Matrix.fromCols 0 (Matrix.of fun i r ↦
      let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
      if hk : k' = Fin.last L' then
        have h1 : k'.castSucc.succ = (Fin.last (L' + 1)).castSucc := by
          rw [hk]
          exact Fin.ext (by simp)
        (θ (Fin.last (L' + 1))).1 i (Fin.cast (congrArg A.width h1) j)
      else 0)

/-- Definitional equation for `lipSdpC` when `L = 0`. -/
theorem lipSdpC_zero_def (A : MLPSpec ℝ 1) (θ : A.Parameters) :
    lipSdpC A θ = Matrix.fromCols (θ (Fin.last 0)).1 0 := by
  rfl

/-- Definitional equation for `lipSdpC` when `L = L' + 1`. -/
theorem lipSdpC_succ_def {L' : ℕ} (A : MLPSpec ℝ (L' + 1 + 1)) (θ : A.Parameters) :
    lipSdpC A θ = Matrix.fromCols 0 (Matrix.of fun i r ↦
      let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
      if hk : k' = Fin.last L' then
        have h1 : k'.castSucc.succ = (Fin.last (L' + 1)).castSucc := by
          rw [hk]
          exact Fin.ext (by simp)
        (θ (Fin.last (L' + 1))).1 i (Fin.cast (congrArg A.width h1) j)
      else 0) := by
  rfl

/-- Stacked input selector $[I_{n_0}, 0_{n_0 \times m}]$. -/
def lipSdpD {L : ℕ} (A : MLPSpec ℝ (L + 1)) :
    Matrix (Fin (A.width 0)) (Fin (A.width 0) ⊕ Fin (stackedDim A)) ℝ :=
  Matrix.fromCols 1 0

/-- Definitional equation for `lipSdpD`. -/
theorem lipSdpD_def {L : ℕ} (A : MLPSpec ℝ (L + 1)) :
    lipSdpD A = Matrix.fromCols 1 0 := by
  rfl

/-- LipSDP matrix inequality $\mathrm{LMI}_{\mathrm{Lip}}(M, L) := \begin{bmatrix} A_{\mathrm{sdp}}
\\ B_{\mathrm{sdp}} \end{bmatrix}^\top M \begin{bmatrix} A_{\mathrm{sdp}} \\ B_{\mathrm{sdp}}
\end{bmatrix} + C_{\mathrm{sdp}}^\top C_{\mathrm{sdp}} - L^2 D_{\mathrm{sdp}}^\top D_{\mathrm{sdp}}$
for affine MLP parameters `θ : A.Parameters`. -/
def lipSdpLMI {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (M : Matrix (Fin (stackedDim A) ⊕ Fin (stackedDim A))
      (Fin (stackedDim A) ⊕ Fin (stackedDim A)) ℝ) (L_lip : ℝ) :
    Matrix (Fin (A.width 0) ⊕ Fin (stackedDim A)) (Fin (A.width 0) ⊕ Fin (stackedDim A)) ℝ :=
  (Matrix.fromRows (lipSdpA A θ) (lipSdpB A))ᵀ * M *
      Matrix.fromRows (lipSdpA A θ) (lipSdpB A) +
    (lipSdpC A θ)ᵀ * lipSdpC A θ -
    (L_lip ^ 2) • ((lipSdpD A)ᵀ * lipSdpD A)

/-- Definitional equation for `lipSdpLMI`. -/
theorem lipSdpLMI_def {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (M : Matrix (Fin (stackedDim A) ⊕ Fin (stackedDim A))
      (Fin (stackedDim A) ⊕ Fin (stackedDim A)) ℝ) (L_lip : ℝ) :
    lipSdpLMI A θ M L_lip =
      (Matrix.fromRows (lipSdpA A θ) (lipSdpB A))ᵀ * M *
          Matrix.fromRows (lipSdpA A θ) (lipSdpB A) +
        (lipSdpC A θ)ᵀ * lipSdpC A θ -
        (L_lip ^ 2) • ((lipSdpD A)ᵀ * lipSdpD A) := by
  rfl

private def stackedHidden {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) : Fin (stackedDim A) → ℝ :=
  fun p ↦
    let ⟨k, i⟩ := (stackedIdxEquiv A).symm p
    A.evalPrefix θ x k.castSucc.succ i

private def stackedBiases {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters) :
    Fin (stackedDim A) → ℝ :=
  fun p ↦
    let ⟨k, i⟩ := (stackedIdxEquiv A).symm p
    (θ k.castSucc).2 i

private lemma lipSdpA_mulVec_stacked_zero {L' : ℕ} (A : MLPSpec ℝ (L' + 1 + 1))
    (θ : A.Parameters) (x₀ : Fin (A.width 0) → ℝ)
    (u : Fin (stackedDim A) → ℝ) (i₀ : Fin (A.width (0 : Fin (L' + 1)).castSucc.succ)) :
    (lipSdpA A θ *ᵥ Sum.elim x₀ u) (stackedIdxEquiv A ⟨0, i₀⟩) =
      ((θ 0).1 *ᵥ x₀) i₀ := by
  classical
  rw [lipSdpA_succ_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.of_apply]
  have h1 : (∑ j : Fin (A.width 0),
      (let ⟨k, i⟩ := (stackedIdxEquiv A).symm (stackedIdxEquiv A ⟨0, i₀⟩)
      Fin.cases (motive := fun k ↦ Fin (A.width k.castSucc.succ) → ℝ)
        (fun i₀' ↦ (θ 0).1 i₀' j) (fun _ _ ↦ 0) k i) * x₀ j) =
      ∑ j : Fin (A.width 0), (θ 0).1 i₀ j * x₀ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(stackedIdxEquiv A).symm_apply_apply]
    rfl
  have h2 : (∑ r : Fin (stackedDim A),
      (let ⟨k, i⟩ := (stackedIdxEquiv A).symm (stackedIdxEquiv A ⟨0, i₀⟩)
      Fin.cases (motive := fun k ↦ Fin (A.width k.castSucc.succ) → ℝ)
        (fun _ ↦ 0)
        (fun km im ↦
          let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
          if hk : km.castSucc = k' then
            (θ km.castSucc.succ).1 im (Fin.cast (by rw [hk]; rfl) j)
          else 0)
        k i) * u r) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [(stackedIdxEquiv A).symm_apply_apply]
    simp only [Fin.cases_zero, zero_mul]
  rw [h1, h2, add_zero]
  rfl

private lemma lipSdpA_mulVec_stacked_succ {L' : ℕ} (A : MLPSpec ℝ (L' + 1 + 1))
    (θ : A.Parameters) (x₀ : Fin (A.width 0) → ℝ)
    (u : Fin (stackedDim A) → ℝ) (km : Fin L')
    (im : Fin (A.width km.succ.castSucc.succ)) :
    (lipSdpA A θ *ᵥ Sum.elim x₀ u) (stackedIdxEquiv A ⟨km.succ, im⟩) =
      ((θ km.succ.castSucc).1 *ᵥ
        fun j ↦ u (stackedIdxEquiv A ⟨km.castSucc, j⟩)) im := by
  classical
  rw [lipSdpA_succ_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.of_apply]
  have h1 : (∑ j : Fin (A.width 0),
      (let ⟨k, i⟩ := (stackedIdxEquiv A).symm (stackedIdxEquiv A ⟨km.succ, im⟩)
      Fin.cases (motive := fun k ↦ Fin (A.width k.castSucc.succ) → ℝ)
        (fun i₀' ↦ (θ 0).1 i₀' j) (fun _ _ ↦ 0) k i) * x₀ j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(stackedIdxEquiv A).symm_apply_apply]
    simp only [Fin.cases_succ, zero_mul]
  have h2_step : (∑ r : Fin (stackedDim A),
      (let ⟨k, i⟩ := (stackedIdxEquiv A).symm (stackedIdxEquiv A ⟨km.succ, im⟩)
      Fin.cases (motive := fun k ↦ Fin (A.width k.castSucc.succ) → ℝ)
        (fun _ ↦ 0)
        (fun km' im' ↦
          let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
          if hk : km'.castSucc = k' then
            (θ km'.castSucc.succ).1 im' (Fin.cast (by rw [hk]; rfl) j)
          else 0)
        k i) * u r) =
      ∑ r : Fin (stackedDim A),
        (let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
        if hk : km.castSucc = k' then
          (θ km.castSucc.succ).1 im (Fin.cast (by rw [hk]; rfl) j)
        else 0) * u r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(stackedIdxEquiv A).symm_apply_apply]
    rfl
  rw [h1, zero_add, h2_step]
  have hcomp := (Equiv.sum_comp (stackedIdxEquiv A) fun r : Fin (stackedDim A) ↦
    (let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
    (if hk : km.castSucc = k' then
      (θ km.castSucc.succ).1 im (Fin.cast (by rw [hk]; rfl) j)
    else 0) * u r)).symm
  have hcongr : (∑ kr : (k' : Fin (L' + 1)) × Fin (A.width k'.castSucc.succ),
      (let ⟨k', j⟩ := (stackedIdxEquiv A).symm (stackedIdxEquiv A kr)
      (if hk : km.castSucc = k' then
        (θ km.castSucc.succ).1 im (Fin.cast (by rw [hk]; rfl) j)
      else 0) * u (stackedIdxEquiv A kr))) =
      ∑ kr : (k' : Fin (L' + 1)) × Fin (A.width k'.castSucc.succ),
        (if hk : km.castSucc = kr.1 then
          (θ km.castSucc.succ).1 im (Fin.cast (by rw [hk]; rfl) kr.2)
        else 0) * u (stackedIdxEquiv A kr) := by
    refine Finset.sum_congr rfl fun kr _ ↦ ?_
    rw [(stackedIdxEquiv A).symm_apply_apply]
  rw [hcomp.trans (hcongr.trans (Fintype.sum_sigma _)), Finset.sum_eq_single km.castSucc]
  · simp only [↓reduceDIte]
    rfl
  · intro k' _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [dite_eq_right_of_eq_false (eq_false hne.symm), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ km.castSucc) hmem

private lemma stackedHidden_eq_relu {L : ℕ} (A : MLPSpec ℝ (L + 1))
    (hact : ∀ k : Fin L, A.activation k = Real.relu) (θ : A.Parameters)
    (x₀ : Fin (A.width 0) → ℝ) :
    stackedHidden A θ x₀ =
      repeatedRelu (stackedDim A)
        (lipSdpA A θ *ᵥ Sum.elim x₀ (stackedHidden A θ x₀) + stackedBiases A θ) := by
  ext p
  obtain ⟨⟨k, i⟩, rfl⟩ := (stackedIdxEquiv A).surjective p
  cases L with
  | zero => exact k.elim0
  | succ L' =>
    simp only [repeatedRelu_apply, Pi.add_apply]
    have hL : stackedHidden A θ x₀ (stackedIdxEquiv A ⟨k, i⟩) =
        A.evalPrefix θ x₀ k.castSucc.succ i := by
      unfold stackedHidden
      rw [(stackedIdxEquiv A).symm_apply_apply]
    have hB : stackedBiases A θ (stackedIdxEquiv A ⟨k, i⟩) = (θ k.castSucc).2 i := by
      unfold stackedBiases
      rw [(stackedIdxEquiv A).symm_apply_apply]
    rw [hL, hB]
    induction k using Fin.cases with
    | zero =>
      rw [lipSdpA_mulVec_stacked_zero, A.evalPrefix_succ]
      change A.layerActivation (0 : Fin (L' + 1)).castSucc
        (((θ 0).1 *ᵥ A.evalPrefix θ x₀ 0) i + (θ 0).2 i) =
        Real.relu (((θ 0).1 *ᵥ x₀) i + (θ 0).2 i)
      rw [A.layerActivation_castSucc, hact 0, A.evalPrefix_zero]
    | succ km =>
      rw [lipSdpA_mulVec_stacked_succ, A.evalPrefix_succ, A.layerActivation_castSucc, hact km.succ]
      have hdot :
          ((θ km.succ.castSucc).1 *ᵥ A.evalPrefix θ x₀ km.succ.castSucc.castSucc) i =
            ((θ km.succ.castSucc).1 *ᵥ
              fun j ↦ stackedHidden A θ x₀ (stackedIdxEquiv A ⟨km.castSucc, j⟩)) i := by
        change (∑ j : Fin (A.width km.succ.castSucc.castSucc),
            (θ km.succ.castSucc).1 i j * A.evalPrefix θ x₀ km.succ.castSucc.castSucc j) =
          ∑ j : Fin (A.width km.succ.castSucc.castSucc),
            (θ km.succ.castSucc).1 i j *
              stackedHidden A θ x₀ (stackedIdxEquiv A ⟨km.castSucc, j⟩)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        unfold stackedHidden
        rw [(stackedIdxEquiv A).symm_apply_apply]
        rfl
      change Real.relu
          (((θ km.succ.castSucc).1 *ᵥ A.evalPrefix θ x₀ km.succ.castSucc.castSucc) i +
            (θ km.succ.castSucc).2 i) =
        Real.relu
          (((θ km.succ.castSucc).1 *ᵥ
              fun j ↦ stackedHidden A θ x₀ (stackedIdxEquiv A ⟨km.castSucc, j⟩)) i +
            (θ km.succ.castSucc).2 i)
      rw [hdot]

private lemma lipSdpC_mulVec_stacked {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (x₀ : Fin (A.width 0) → ℝ) :
    lipSdpC A θ *ᵥ Sum.elim x₀ (stackedHidden A θ x₀) =
      (θ (Fin.last L)).1 *ᵥ A.evalPrefix θ x₀ (Fin.last L).castSucc := by
  classical
  cases L with
  | zero =>
    rw [lipSdpC_zero_def, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero]
    change (θ 0).1 *ᵥ x₀ = (θ 0).1 *ᵥ A.evalPrefix θ x₀ 0
    rw [A.evalPrefix_zero]
  | succ L' =>
    rw [lipSdpC_succ_def, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hcomp := (Equiv.sum_comp (stackedIdxEquiv A) fun r : Fin (stackedDim A) ↦
      (let ⟨k', j⟩ := (stackedIdxEquiv A).symm r
      (if hk : k' = Fin.last L' then
        have h1 : k'.castSucc.succ = (Fin.last (L' + 1)).castSucc := by
          rw [hk]
          exact Fin.ext (by simp)
        (θ (Fin.last (L' + 1))).1 i (Fin.cast (congrArg A.width h1) j)
      else 0) * stackedHidden A θ x₀ r)).symm
    have hcongr : (∑ kr : (k' : Fin (L' + 1)) × Fin (A.width k'.castSucc.succ),
        (let ⟨k', j⟩ := (stackedIdxEquiv A).symm (stackedIdxEquiv A kr)
        (if hk : k' = Fin.last L' then
          have h1 : k'.castSucc.succ = (Fin.last (L' + 1)).castSucc := by
            rw [hk]
            exact Fin.ext (by simp)
          (θ (Fin.last (L' + 1))).1 i (Fin.cast (congrArg A.width h1) j)
        else 0) * stackedHidden A θ x₀ (stackedIdxEquiv A kr))) =
        ∑ kr : (k' : Fin (L' + 1)) × Fin (A.width k'.castSucc.succ),
          (if hk : kr.1 = Fin.last L' then
            have h1 : kr.1.castSucc.succ = (Fin.last (L' + 1)).castSucc := by
              rw [hk]
              exact Fin.ext (by simp)
            (θ (Fin.last (L' + 1))).1 i (Fin.cast (congrArg A.width h1) kr.2)
          else 0) * stackedHidden A θ x₀ (stackedIdxEquiv A kr) := by
      refine Finset.sum_congr rfl fun kr _ ↦ ?_
      rw [(stackedIdxEquiv A).symm_apply_apply]
    rw [hcomp.trans (hcongr.trans (Fintype.sum_sigma _)), Finset.sum_eq_single (Fin.last L')]
    · simp only [↓reduceDIte]
      let e_cast : Fin (A.width (Fin.last L').castSucc.succ) ≃
          Fin (A.width (Fin.last (L' + 1)).castSucc) :=
        finCongr (congrArg A.width (Fin.ext (by simp)))
      refine (Equiv.sum_comp e_cast.symm fun j ↦
        (θ (Fin.last (L' + 1))).1 i (e_cast j) *
          stackedHidden A θ x₀ (stackedIdxEquiv A ⟨Fin.last L', j⟩)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.apply_symm_apply]
      congr 1
      unfold stackedHidden
      rw [(stackedIdxEquiv A).symm_apply_apply]
      have hlast : (Fin.last L').castSucc.succ = (Fin.last (L' + 1)).castSucc :=
        Fin.ext (by simp)
      cases hlast
      rfl
    · intro k' _ hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [dite_eq_right_of_eq_false (eq_false hne), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last L')) hmem

/-- If every hidden layer of `A : MLPSpec ℝ (L + 1)` uses `Real.relu`, `M` defines a valid
incremental quadratic constraint for `repeatedRelu (stackedDim A)`, `0 ≤ L_lip`, and
`lipSdpLMI A θ M L_lip ⪯ 0`, then `L_lip` is a global Euclidean Lipschitz constant for
`A.realize θ`. -/
theorem mlpSpec_lipschitz_of_incQC {L : ℕ} (A : MLPSpec ℝ (L + 1))
    (hact : ∀ k : Fin L, A.activation k = Real.relu) (θ : A.Parameters)
    {M : Matrix (Fin (stackedDim A) ⊕ Fin (stackedDim A))
      (Fin (stackedDim A) ⊕ Fin (stackedDim A)) ℝ}
    (hM : SatisfiesIncQC M (repeatedRelu (stackedDim A)))
    {L_lip : ℝ} (hL : 0 ≤ L_lip) (hLMI : (-lipSdpLMI A θ M L_lip).PosSemidef)
    (x x' : Fin (A.width 0) → ℝ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm (A.realize θ x - A.realize θ x')‖ ≤
      L_lip * ‖(EuclideanSpace.equiv _ ℝ).symm (x - x')‖ := by
  let u := stackedHidden A θ x
  let u' := stackedHidden A θ x'
  let Δz : Fin (A.width 0) ⊕ Fin (stackedDim A) → ℝ := Sum.elim (x - x') (u - u')
  let v := lipSdpA A θ *ᵥ Sum.elim x u + stackedBiases A θ
  let v' := lipSdpA A θ *ᵥ Sum.elim x' u' + stackedBiases A θ
  have hΔz_eq : Δz = Sum.elim x u - Sum.elim x' u' := by
    ext z
    rcases z with i | i <;> rfl
  have hv_sub : v - v' = lipSdpA A θ *ᵥ Δz := by
    simp only [v, v', hΔz_eq, Matrix.mulVec_sub]
    ring
  have hw_sub : repeatedRelu (stackedDim A) v - repeatedRelu (stackedDim A) v' =
      lipSdpB A *ᵥ Δz := by
    have hu : u = repeatedRelu (stackedDim A) v := stackedHidden_eq_relu A hact θ x
    have hu' : u' = repeatedRelu (stackedDim A) v' := stackedHidden_eq_relu A hact θ x'
    rw [← hu, ← hu', lipSdpB_def, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
      Matrix.one_mulVec, zero_add]
  have he_sub : A.realize θ x - A.realize θ x' = lipSdpC A θ *ᵥ Δz := by
    rw [A.realize_succ, A.realize_succ,
      ← lipSdpC_mulVec_stacked A θ x, ← lipSdpC_mulVec_stacked A θ x', hΔz_eq,
      Matrix.mulVec_sub]
    ring
  have hx_sub : x - x' = lipSdpD A *ᵥ Δz := by
    rw [lipSdpD_def, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero]
  have hpsd := hLMI.dotProduct_mulVec_nonneg Δz
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] at hpsd
  have hquad : Δz ⬝ᵥ (lipSdpLMI A θ M L_lip *ᵥ Δz) =
      Sum.elim (v - v') (repeatedRelu (stackedDim A) v - repeatedRelu (stackedDim A) v') ⬝ᵥ
        (M *ᵥ Sum.elim (v - v')
          (repeatedRelu (stackedDim A) v - repeatedRelu (stackedDim A) v')) +
        (A.realize θ x - A.realize θ x') ⬝ᵥ (A.realize θ x - A.realize θ x') -
        L_lip ^ 2 * ((x - x') ⬝ᵥ (x - x')) := by
    rw [lipSdpLMI_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_self_mulVec,
      dotProduct_transpose_mul_self_mulVec, Matrix.fromRows_mulVec, hv_sub, hw_sub,
      ← he_sub, ← hx_sub]
  have hM_nonneg : 0 ≤ Sum.elim (v - v')
      (repeatedRelu (stackedDim A) v - repeatedRelu (stackedDim A) v') ⬝ᵥ
      (M *ᵥ Sum.elim (v - v')
        (repeatedRelu (stackedDim A) v - repeatedRelu (stackedDim A) v')) :=
    hM v v'
  have hsq : ‖(EuclideanSpace.equiv _ ℝ).symm (A.realize θ x - A.realize θ x')‖ ^ 2 ≤
      (L_lip * ‖(EuclideanSpace.equiv _ ℝ).symm (x - x')‖) ^ 2 := by
    rw [← dotProduct_self_eq_norm_sq, mul_pow, ← dotProduct_self_eq_norm_sq]
    linarith
  have hrhs_nonneg : 0 ≤ L_lip * ‖(EuclideanSpace.equiv _ ℝ).symm (x - x')‖ :=
    mul_nonneg hL (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq

/-- Global Euclidean Lipschitz bound for `(reluMLPSpec dims).realize θ` under any valid incremental
quadratic constraint `M` for `repeatedRelu (stackedDim (reluMLPSpec dims))`. -/
theorem reluMLPSpec_lipschitz_of_incQC {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (θ : (reluMLPSpec dims).Parameters)
    {M : Matrix (Fin (stackedDim (reluMLPSpec dims)) ⊕ Fin (stackedDim (reluMLPSpec dims)))
      (Fin (stackedDim (reluMLPSpec dims)) ⊕ Fin (stackedDim (reluMLPSpec dims))) ℝ}
    (hM : SatisfiesIncQC M (repeatedRelu (stackedDim (reluMLPSpec dims))))
    {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hLMI : (-lipSdpLMI (reluMLPSpec dims) θ M L_lip).PosSemidef)
    (x x' : Fin ((reluMLPSpec dims).width 0) → ℝ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm
        ((reluMLPSpec dims).realize θ x - (reluMLPSpec dims).realize θ x')‖ ≤
      L_lip * ‖(EuclideanSpace.equiv _ ℝ).symm (x - x')‖ :=
  mlpSpec_lipschitz_of_incQC (reluMLPSpec dims) (fun _ ↦ rfl) θ hM hL hLMI x x'

/-- Global Euclidean Lipschitz bound for `(reluMLPSpec dims).realize θ` when
$M \in \mathcal{M}_c^{\mathrm{inc}}$. -/
theorem reluMLPSpec_lipschitz_of_mem_completeIncQCSet {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (θ : (reluMLPSpec dims).Parameters)
    {M : Matrix (Fin (stackedDim (reluMLPSpec dims)) ⊕ Fin (stackedDim (reluMLPSpec dims)))
      (Fin (stackedDim (reluMLPSpec dims)) ⊕ Fin (stackedDim (reluMLPSpec dims))) ℝ}
    (hM : M ∈ completeIncQCSet (stackedDim (reluMLPSpec dims)))
    {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hLMI : (-lipSdpLMI (reluMLPSpec dims) θ M L_lip).PosSemidef)
    (x x' : Fin ((reluMLPSpec dims).width 0) → ℝ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm
        ((reluMLPSpec dims).realize θ x - (reluMLPSpec dims).realize θ x')‖ ≤
      L_lip * ‖(EuclideanSpace.equiv _ ℝ).symm (x - x')‖ :=
  reluMLPSpec_lipschitz_of_incQC θ
    ((relu_satisfiesIncQC_iff_mem_completeIncQCSet (mem_completeIncQCSet_iff.mp hM).1).mpr hM)
    hL hLMI x x'

/-! ### Concrete Two-Hidden-Layer Intended-Domain Witnesses -/

private abbrev sec62Dims : Fin 4 → ℕ := ![3, 2, 1, 2]

private abbrev sec62Spec : MLPSpec ℝ 3 := reluMLPSpec sec62Dims

private noncomputable def sec62W0 : Matrix (Fin 2) (Fin 3) ℝ :=
  ![![-575 / 1000, 420 / 1000, 50 / 1000], ![-730 / 1000, 200 / 1000, -1020 / 1000]]

private noncomputable def sec62W1 : Matrix (Fin 1) (Fin 2) ℝ :=
  ![![1120 / 1000, -630 / 1000]]

private noncomputable def sec62W2 : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![-700 / 1000], ![-1300 / 1000]]

private noncomputable def sec62Params : sec62Spec.Parameters :=
  fun k ↦ match k with
    | ⟨0, _⟩ => (sec62W0, ![1, -1])
    | ⟨1, _⟩ => (sec62W1, ![1 / 2])
    | ⟨2, _⟩ => (sec62W2, ![0, 1])

private lemma sec62_weights_ne_zero :
    (sec62Params 0).1 ≠ 0 ∧ (sec62Params 1).1 ≠ 0 ∧ (sec62Params 2).1 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 3)
    change sec62W0 0 0 = 0 at h00
    norm_num [sec62W0] at h00
  · have h00 := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 2)
    change sec62W1 0 0 = 0 at h00
    norm_num [sec62W1] at h00
  · have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 1)
    change sec62W2 0 0 = 0 at h00
    norm_num [sec62W2] at h00

private lemma isSymm_lipSdpLMI {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    {M : Matrix (Fin (stackedDim A) ⊕ Fin (stackedDim A))
      (Fin (stackedDim A) ⊕ Fin (stackedDim A)) ℝ}
    (hM : M.IsSymm) (L_lip : ℝ) :
    (lipSdpLMI A θ M L_lip).IsSymm := by
  rw [lipSdpLMI_def]
  have h1 : ((Matrix.fromRows (lipSdpA A θ) (lipSdpB A))ᵀ * M *
      Matrix.fromRows (lipSdpA A θ) (lipSdpB A)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]
  have h2 : ((lipSdpC A θ)ᵀ * lipSdpC A θ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h3 : ((L_lip ^ 2) • ((lipSdpD A)ᵀ * lipSdpD A)).IsSymm := by
    refine Matrix.IsSymm.smul ?_ _
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (h1.add h2).sub h3

private lemma sec62_stackedDim : stackedDim sec62Spec = 3 := by
  rw [stackedDim_def]
  rfl

private lemma sec62_lipSdpA_val (z : Fin (sec62Spec.width 0) ⊕ Fin (stackedDim sec62Spec) → ℝ) :
    let eS := stackedIdxEquiv sec62Spec
    let x₀ : Fin 3 → ℝ := z ∘ Sum.inl
    let u₀ : Fin 2 → ℝ := fun i ↦ z (Sum.inr (eS ⟨0, i⟩))
    ((lipSdpA sec62Spec sec62Params *ᵥ z) (eS ⟨0, (0 : Fin 2)⟩) = (sec62W0 *ᵥ x₀) 0) ∧
    ((lipSdpA sec62Spec sec62Params *ᵥ z) (eS ⟨0, (1 : Fin 2)⟩) = (sec62W0 *ᵥ x₀) 1) ∧
    ((lipSdpA sec62Spec sec62Params *ᵥ z) (eS ⟨1, (0 : Fin 1)⟩) = (sec62W1 *ᵥ u₀) 0) := by
  intro eS x₀ u₀
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext q
    rcases q with q | q <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · have h0 := lipSdpA_mulVec_stacked_zero sec62Spec sec62Params (z ∘ Sum.inl) (z ∘ Sum.inr)
      (0 : Fin 2)
    rw [← hz] at h0
    exact h0
  · have h1 := lipSdpA_mulVec_stacked_zero sec62Spec sec62Params (z ∘ Sum.inl) (z ∘ Sum.inr)
      (1 : Fin 2)
    rw [← hz] at h1
    exact h1
  · have h2 := lipSdpA_mulVec_stacked_succ sec62Spec sec62Params (z ∘ Sum.inl) (z ∘ Sum.inr)
      (0 : Fin 1) (0 : Fin 1)
    rw [← hz] at h2
    exact h2

private lemma sec62_lipSdpC_val (z : Fin (sec62Spec.width 0) ⊕ Fin (stackedDim sec62Spec) → ℝ) :
    let eS := stackedIdxEquiv sec62Spec
    let u₁ : Fin 1 → ℝ := fun i ↦ z (Sum.inr (eS ⟨1, i⟩))
    lipSdpC sec62Spec sec62Params *ᵥ z = sec62W2 *ᵥ u₁ := by
  classical
  intro eS u₁
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext q
    rcases q with q | q <;> rfl
  conv_lhs => rw [hz, lipSdpC_succ_def]
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  have hcomp := (Equiv.sum_comp eS fun r : Fin (stackedDim sec62Spec) ↦
    (let ⟨k', j⟩ := (stackedIdxEquiv sec62Spec).symm r
    (if hk : k' = Fin.last 1 then
      have h1 : k'.castSucc.succ = (Fin.last 2).castSucc := by
        rw [hk]
        exact Fin.ext (by simp)
      (sec62Params (Fin.last 2)).1 i (Fin.cast (congrArg sec62Spec.width h1) j)
    else 0) * z (Sum.inr r))).symm
  have hcongr : (∑ kr : (k' : Fin 2) × Fin (sec62Spec.width k'.castSucc.succ),
      (let ⟨k', j⟩ := (stackedIdxEquiv sec62Spec).symm (eS kr)
      (if hk : k' = Fin.last 1 then
        have h1 : k'.castSucc.succ = (Fin.last 2).castSucc := by
          rw [hk]
          exact Fin.ext (by simp)
        (sec62Params (Fin.last 2)).1 i (Fin.cast (congrArg sec62Spec.width h1) j)
      else 0) * z (Sum.inr (eS kr)))) =
      ∑ kr : (k' : Fin 2) × Fin (sec62Spec.width k'.castSucc.succ),
        (if hk : kr.1 = Fin.last 1 then
          have h1 : kr.1.castSucc.succ = (Fin.last 2).castSucc := by
            rw [hk]
            exact Fin.ext (by simp)
          (sec62Params (Fin.last 2)).1 i (Fin.cast (congrArg sec62Spec.width h1) kr.2)
        else 0) * z (Sum.inr (eS kr)) := by
    refine Finset.sum_congr rfl fun kr _ ↦ ?_
    rw [(stackedIdxEquiv sec62Spec).symm_apply_apply]
  have hstep := hcomp.trans (hcongr.trans (Fintype.sum_sigma _))
  refine hstep.trans ?_
  rw [Finset.sum_eq_single (Fin.last 1)]
  · simp only [↓reduceDIte]
    change (∑ x : Fin 1, sec62W2 i x * u₁ x) = ∑ x : Fin 1, sec62W2 i x * u₁ x
    rfl
  · intro k' _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [dite_eq_right_of_eq_false (eq_false hne), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.last 1)) hmem

private lemma sec62_lipSdpB_val (z : Fin (sec62Spec.width 0) ⊕ Fin (stackedDim sec62Spec) → ℝ) :
    let eS := stackedIdxEquiv sec62Spec
    let u₀ : Fin 2 → ℝ := fun i ↦ z (Sum.inr (eS ⟨0, i⟩))
    let u₁ : Fin 1 → ℝ := fun i ↦ z (Sum.inr (eS ⟨1, i⟩))
    ((lipSdpB sec62Spec *ᵥ z) (eS ⟨0, (0 : Fin 2)⟩) = u₀ 0) ∧
    ((lipSdpB sec62Spec *ᵥ z) (eS ⟨0, (1 : Fin 2)⟩) = u₀ 1) ∧
    ((lipSdpB sec62Spec *ᵥ z) (eS ⟨1, (0 : Fin 1)⟩) = u₁ 0) := by
  intro eS u₀ u₁
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext q
    rcases q with q | q <;> rfl
  have hB : lipSdpB sec62Spec *ᵥ z = z ∘ Sum.inr := by
    conv_lhs => rw [hz, lipSdpB_def]
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  rw [hB]
  exact ⟨rfl, rfl, rfl⟩

private lemma sec62_lipSdpD_val (z : Fin (sec62Spec.width 0) ⊕ Fin (stackedDim sec62Spec) → ℝ) :
    lipSdpD sec62Spec *ᵥ z = z ∘ Sum.inl := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext q
    rcases q with q | q <;> rfl
  conv_lhs => rw [hz, lipSdpD_def]
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

private lemma sec62_W2_norm (u₁ : Fin 1 → ℝ) :
    (sec62W2 *ᵥ u₁) ⬝ᵥ (sec62W2 *ᵥ u₁) = (218 / 100 : ℝ) * u₁ 0 ^ 2 := by
  change ∑ i : Fin 2,
      (∑ j : Fin 1, sec62W2 i j * u₁ j) * (∑ j : Fin 1, sec62W2 i j * u₁ j) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [sec62W2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma sec62_W0_0 (x₀ : Fin 3 → ℝ) :
    (sec62W0 *ᵥ x₀) 0 = -(575 / 1000) * x₀ 0 + (420 / 1000) * x₀ 1 + (50 / 1000) * x₀ 2 := by
  change ∑ j : Fin 3, sec62W0 0 j * x₀ j = _
  rw [Fin.sum_univ_three]
  simp only [sec62W0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma sec62_W0_1 (x₀ : Fin 3 → ℝ) :
    (sec62W0 *ᵥ x₀) 1 = -(730 / 1000) * x₀ 0 + (200 / 1000) * x₀ 1 - (1020 / 1000) * x₀ 2 := by
  change ∑ j : Fin 3, sec62W0 1 j * x₀ j = _
  rw [Fin.sum_univ_three]
  simp only [sec62W0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma sec62_W1_0 (u₀ : Fin 2 → ℝ) :
    (sec62W1 *ᵥ u₀) 0 = (1120 / 1000) * u₀ 0 - (630 / 1000) * u₀ 1 := by
  change ∑ j : Fin 2, sec62W1 0 j * u₀ j = _
  rw [Fin.sum_univ_two]
  simp only [sec62W1, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma sec62_inc1_quad_ge (x0 x1 x2 u00 u01 u10 : ℝ) :
    15 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + 15 * u00 ^ 2 + 15 * u01 ^ 2 + 6 * u10 ^ 2 ≤
      15 ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) - (218 / 100 : ℝ) * u10 ^ 2 -
        2 * (16 * (u00 * (-(575 / 1000) * x0 + (420 / 1000) * x1 + (50 / 1000) * x2 - u00)) +
          200 * (u01 * (-(730 / 1000) * x0 + (200 / 1000) * x1 - (1020 / 1000) * x2 - u01)) +
          12 * (u10 * ((1120 / 1000) * u00 - (630 / 1000) * u01 - u10))) := by
  have h_sos :
      15 ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) - (218 / 100 : ℝ) * u10 ^ 2 -
        2 * (16 * (u00 * (-(575 / 1000) * x0 + (420 / 1000) * x1 + (50 / 1000) * x2 - u00)) +
          200 * (u01 * (-(730 / 1000) * x0 + (200 / 1000) * x1 - (1020 / 1000) * x2 - u01)) +
          12 * (u10 * ((1120 / 1000) * u00 - (630 / 1000) * u01 - u10))) -
        (15 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + 15 * u00 ^ 2 + 15 * u01 ^ 2 + 6 * u10 ^ 2) =
      210 * (x0 + (23 / 525) * u00 + (73 / 105) * u01) ^ 2 +
        210 * (x1 - (4 / 125) * u00 - (4 / 21) * u01) ^ 2 +
        210 * (x2 - (2 / 525) * u00 + (34 / 35) * u01) ^ 2 +
        (1074863 / 65625) * (u00 - (452750 / 1074863) * u01 - (882000 / 1074863) * u10) ^ 2 +
        (2813945039 / 37620205) * (u01 + (357175749 / 14069725195) * u10) ^ 2 +
        (3336873740123 / 703486259750) * u10 ^ 2 := by
    ring
  have h_nonneg : 0 ≤
      210 * (x0 + (23 / 525) * u00 + (73 / 105) * u01) ^ 2 +
        210 * (x1 - (4 / 125) * u00 - (4 / 21) * u01) ^ 2 +
        210 * (x2 - (2 / 525) * u00 + (34 / 35) * u01) ^ 2 +
        (1074863 / 65625) * (u00 - (452750 / 1074863) * u01 - (882000 / 1074863) * u10) ^ 2 +
        (2813945039 / 37620205) * (u01 + (357175749 / 14069725195) * u10) ^ 2 +
        (3336873740123 / 703486259750) * u10 ^ 2 := by
    positivity
  linarith

private lemma sec62_inc2_quad_le (x0 x1 x2 u00 u01 u10 : ℝ) :
    let a0 := -(575 / 1000) * x0 + (420 / 1000) * x1 + (50 / 1000) * x2
    let a1 := -(730 / 1000) * x0 + (200 / 1000) * x1 - (1020 / 1000) * x2
    let a2 := (1120 / 1000) * u00 - (630 / 1000) * u01
    (2 * a0 ^ 2 + 3 * a1 ^ 2 + 3 * a2 ^ 2 - 2 * (a0 * a1) - 2 * (a0 * a2) - 4 * (a1 * a2)) +
      (2 * (u00 * u01) + 2 * (u00 * u10) + 4 * (u01 * u10)) ≤
      15 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + 15 * u00 ^ 2 + 15 * u01 ^ 2 + 6 * u10 ^ 2 := by
  intro a0 a1 a2
  have hT_le :
      2 * a0 ^ 2 + 3 * a1 ^ 2 + 3 * a2 ^ 2 - 2 * (a0 * a1) - 2 * (a0 * a2) - 4 * (a1 * a2) ≤
        4 * a0 ^ 2 + 6 * a1 ^ 2 + 6 * a2 ^ 2 := by
    have hdiff :
        4 * a0 ^ 2 + 6 * a1 ^ 2 + 6 * a2 ^ 2 -
          (2 * a0 ^ 2 + 3 * a1 ^ 2 + 3 * a2 ^ 2 -
            2 * (a0 * a1) - 2 * (a0 * a2) - 4 * (a1 * a2)) =
          (a0 + a1) ^ 2 + (a0 + a2) ^ 2 + 2 * (a1 + a2) ^ 2 := by
      ring
    nlinarith [sq_nonneg (a0 + a1), sq_nonneg (a0 + a2), sq_nonneg (a1 + a2)]
  have hx_le : 4 * a0 ^ 2 + 6 * a1 ^ 2 ≤ 15 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
    have h_sos : 15 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) - (4 * a0 ^ 2 + 6 * a1 ^ 2) =
        (104801 / 10000) * (x0 + (18420 / 104801) * x1 - (43526 / 104801) * x2) ^ 2 +
          (899365959 / 65500625) * (x1 + (41593340 / 299788653) * x2) ^ 2 +
          (667086655 / 99929551) * x2 ^ 2 := by
      dsimp [a0, a1]
      ring
    have h_pos : 0 ≤
        (104801 / 10000) * (x0 + (18420 / 104801) * x1 - (43526 / 104801) * x2) ^ 2 +
          (899365959 / 65500625) * (x1 + (41593340 / 299788653) * x2) ^ 2 +
          (667086655 / 99929551) * x2 ^ 2 := by
      positivity
    linarith
  have hu_le : 6 * a2 ^ 2 + (2 * (u00 * u01) + 2 * (u00 * u10) + 4 * (u01 * u10)) ≤
      15 * u00 ^ 2 + 15 * u01 ^ 2 + 6 * u10 ^ 2 := by
    have h_sos : 15 * u00 ^ 2 + 15 * u01 ^ 2 + 6 * u10 ^ 2 -
          (6 * a2 ^ 2 + (2 * (u00 * u01) + 2 * (u00 * u10) + 4 * (u01 * u10))) =
        (4671 / 625) * (u00 + (2021 / 4671) * u01 - (625 / 4671) * u10) ^ 2 +
          (419251 / 37368) * (u01 - (58568 / 419251) * u10) ^ 2 +
          (2367613 / 419251) * u10 ^ 2 := by
      dsimp [a2]
      ring
    have h_pos : 0 ≤
        (4671 / 625) * (u00 + (2021 / 4671) * u01 - (625 / 4671) * u10) ^ 2 +
          (419251 / 37368) * (u01 - (58568 / 419251) * u10) ^ 2 +
          (2367613 / 419251) * u10 ^ 2 := by
      positivity
    linarith
  linarith

private noncomputable def sec62TLayer :
    ((k : Fin 2) × Fin (sec62Spec.width k.castSucc.succ)) → ℝ :=
  fun ⟨k, i⟩ ↦
    match k with
    | ⟨0, _⟩ => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 200
    | ⟨1, _⟩ => 12

private noncomputable def sec62DiagVec : Fin (stackedDim sec62Spec) → ℝ :=
  fun p ↦ sec62TLayer ((stackedIdxEquiv sec62Spec).symm p)

private noncomputable def sec62M1 :
    Matrix (Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec))
      (Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec)) ℝ :=
  let T₁ := Matrix.diagonal sec62DiagVec
  Matrix.fromBlocks 0 T₁ T₁ (-(2 : ℝ) • T₁)

private lemma sec62M1_mem_incQcSet1 : sec62M1 ∈ incQcSet1 (stackedDim sec62Spec) := by
  let T₁ := Matrix.diagonal sec62DiagVec
  have ht_nonneg : ∀ p : Fin (stackedDim sec62Spec), 0 ≤ sec62DiagVec p := fun p ↦ by
    dsimp [sec62DiagVec]
    obtain ⟨k, i⟩ := (stackedIdxEquiv sec62Spec).symm p
    rcases k with ⟨kv, hkv⟩
    have hkv2 : kv = 0 ∨ kv = 1 := by omega
    rcases hkv2 with rfl | rfl
    · rcases i with ⟨iv, hiv⟩
      have hiv2 : iv = 0 ∨ iv = 1 := by
        change iv < 2 at hiv
        omega
      rcases hiv2 with rfl | rfl <;> norm_num [sec62TLayer]
    · norm_num [sec62TLayer]
  have hT₁_diag : T₁.IsDiag := Matrix.isDiag_diagonal sec62DiagVec
  have hT₁_psd : T₁.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      hT₁_diag.isSymm) fun w ↦ ?_
    simp only [star_trivial, dotProduct, T₁, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have h1 : 0 ≤ sec62DiagVec p := ht_nonneg p
    have h2 : 0 ≤ w p * w p := mul_self_nonneg (w p)
    nlinarith
  exact mem_incQcSet1_iff.mpr ⟨T₁, hT₁_diag, hT₁_psd, rfl⟩

private lemma sec62M1_quad_eval (z : Fin (sec62Spec.width 0) ⊕ Fin (stackedDim sec62Spec) → ℝ) :
    let eS := stackedIdxEquiv sec62Spec
    let x₀ : Fin 3 → ℝ := z ∘ Sum.inl
    let u₀ : Fin 2 → ℝ := fun i ↦ z (Sum.inr (eS ⟨0, i⟩))
    let u₁ : Fin 1 → ℝ := fun i ↦ z (Sum.inr (eS ⟨1, i⟩))
    Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z) ⬝ᵥ
      (sec62M1 *ᵥ Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z)) =
      2 * (16 * (u₀ 0 * ((sec62W0 *ᵥ x₀) 0 - u₀ 0)) +
        200 * (u₀ 1 * ((sec62W0 *ᵥ x₀) 1 - u₀ 1)) +
        12 * (u₁ 0 * ((sec62W1 *ᵥ u₀) 0 - u₁ 0))) := by
  intro eS x₀ u₀ u₁
  have hM_quad : Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z) ⬝ᵥ
      (sec62M1 *ᵥ Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z)) =
      2 * ∑ p : Fin (stackedDim sec62Spec), sec62DiagVec p * ((lipSdpB sec62Spec *ᵥ z) p *
        ((lipSdpA sec62Spec sec62Params *ᵥ z) p - (lipSdpB sec62Spec *ᵥ z) p)) := by
    dsimp only [sec62M1]
    rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Matrix.zero_mulVec, zero_add, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hsum_split : (∑ p : Fin (stackedDim sec62Spec), sec62DiagVec p *
        ((lipSdpB sec62Spec *ᵥ z) p *
          ((lipSdpA sec62Spec sec62Params *ᵥ z) p - (lipSdpB sec62Spec *ᵥ z) p))) =
      16 * (u₀ 0 * ((sec62W0 *ᵥ x₀) 0 - u₀ 0)) +
        200 * (u₀ 1 * ((sec62W0 *ᵥ x₀) 1 - u₀ 1)) +
        12 * (u₁ 0 * ((sec62W1 *ᵥ u₀) 0 - u₁ 0)) := by
    have hcomp := (Equiv.sum_comp eS fun p : Fin (stackedDim sec62Spec) ↦
      sec62DiagVec p * ((lipSdpB sec62Spec *ᵥ z) p *
        ((lipSdpA sec62Spec sec62Params *ᵥ z) p - (lipSdpB sec62Spec *ᵥ z) p))).symm
    rw [hcomp, Fintype.sum_sigma, Fin.sum_univ_two]
    have heq_t : ∀ kr, sec62DiagVec (eS kr) = sec62TLayer kr :=
      fun kr ↦ by simp [sec62DiagVec, eS]
    simp_rw [heq_t]
    change (∑ x : Fin 2, sec62TLayer ⟨0, x⟩ *
          ((lipSdpB sec62Spec *ᵥ z) (eS ⟨0, x⟩) *
            ((lipSdpA sec62Spec sec62Params *ᵥ z) (eS ⟨0, x⟩) -
              (lipSdpB sec62Spec *ᵥ z) (eS ⟨0, x⟩)))) +
        (∑ x : Fin 1, sec62TLayer ⟨1, x⟩ *
          ((lipSdpB sec62Spec *ᵥ z) (eS ⟨1, x⟩) *
            ((lipSdpA sec62Spec sec62Params *ᵥ z) (eS ⟨1, x⟩) -
              (lipSdpB sec62Spec *ᵥ z) (eS ⟨1, x⟩)))) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    have ⟨ha00, ha01, ha10⟩ := sec62_lipSdpA_val z
    have ⟨hb00, hb01, hb10⟩ := sec62_lipSdpB_val z
    dsimp only at ha00 ha01 ha10 hb00 hb01 hb10
    rw [ha00, ha01, ha10, hb00, hb01, hb10]
    change 16 * (u₀ 0 * ((sec62W0 *ᵥ x₀) 0 - u₀ 0)) +
        200 * (u₀ 1 * ((sec62W0 *ᵥ x₀) 1 - u₀ 1)) +
        12 * (u₁ 0 * ((sec62W1 *ᵥ u₀) 0 - u₁ 0)) = _
    rfl
  rw [hM_quad, hsum_split]

/-- Concrete nontrivial two-hidden-layer `[3, 2, 1, 2]` intended-domain witness for LipSDP on
`reluMLPSpec ![3, 2, 1, 2]` with an explicit diagonal incremental QC in
$\mathcal{M}_1^{\mathrm{inc}}$. -/
theorem exists_reluMLPSpec_lipSdp_witness :
    ∃ (θ : (reluMLPSpec ![3, 2, 1, 2]).Parameters)
      (M : Matrix (Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2])) ⊕
          Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2])))
        (Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2])) ⊕
          Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2]))) ℝ) (L_lip : ℝ),
      stackedDim (reluMLPSpec ![3, 2, 1, 2]) = 3 ∧
      (θ 0).1 ≠ 0 ∧ (θ 1).1 ≠ 0 ∧ (θ 2).1 ≠ 0 ∧
      0 < L_lip ∧ M ∈ incQcSet1 (stackedDim (reluMLPSpec ![3, 2, 1, 2])) ∧
      SatisfiesIncQC M (repeatedRelu (stackedDim (reluMLPSpec ![3, 2, 1, 2]))) ∧
      (-lipSdpLMI (reluMLPSpec ![3, 2, 1, 2]) θ M L_lip).PosSemidef ∧
      (∀ x x' : Fin ((reluMLPSpec ![3, 2, 1, 2]).width 0) → ℝ,
        ‖(EuclideanSpace.equiv _ ℝ).symm
            ((reluMLPSpec ![3, 2, 1, 2]).realize θ x -
              (reluMLPSpec ![3, 2, 1, 2]).realize θ x')‖ ≤
          L_lip * ‖(EuclideanSpace.equiv _ ℝ).symm (x - x')‖) := by
  have hM_inc : sec62M1 ∈ incQcSet1 (stackedDim sec62Spec) := sec62M1_mem_incQcSet1
  have hM_sat : SatisfiesIncQC sec62M1 (repeatedRelu (stackedDim sec62Spec)) :=
    relu_satisfiesIncQC_of_mem_incQcSet1 hM_inc
  have hLMI_psd : (-lipSdpLMI sec62Spec sec62Params sec62M1 15).PosSemidef := by
    have hsymm : (-lipSdpLMI sec62Spec sec62Params sec62M1 15).IsSymm :=
      (isSymm_lipSdpLMI sec62Spec sec62Params (isSymm_of_mem_incQcSet1 hM_inc) 15).neg
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsymm)
      fun z ↦ ?_
    let eS := stackedIdxEquiv sec62Spec
    let x₀ : Fin 3 → ℝ := z ∘ Sum.inl
    let u₀ : Fin 2 → ℝ := fun i ↦ z (Sum.inr (eS ⟨0, i⟩))
    let u₁ : Fin 1 → ℝ := fun i ↦ z (Sum.inr (eS ⟨1, i⟩))
    have hC_val : lipSdpC sec62Spec sec62Params *ᵥ z = sec62W2 *ᵥ u₁ :=
      sec62_lipSdpC_val z
    have hD_val : lipSdpD sec62Spec *ᵥ z = z ∘ Sum.inl := sec62_lipSdpD_val z
    have hM1_val : Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z) ⬝ᵥ
        (sec62M1 *ᵥ Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z)) =
        2 * (16 * (u₀ 0 * ((sec62W0 *ᵥ x₀) 0 - u₀ 0)) +
          200 * (u₀ 1 * ((sec62W0 *ᵥ x₀) 1 - u₀ 1)) +
          12 * (u₁ 0 * ((sec62W1 *ᵥ u₀) 0 - u₁ 0))) :=
      sec62M1_quad_eval z
    have hquad : star z ⬝ᵥ ((-lipSdpLMI sec62Spec sec62Params sec62M1 15) *ᵥ z) =
        15 ^ 2 * (x₀ ⬝ᵥ x₀) - (sec62W2 *ᵥ u₁) ⬝ᵥ (sec62W2 *ᵥ u₁) -
          2 * (16 * (u₀ 0 * ((sec62W0 *ᵥ x₀) 0 - u₀ 0)) +
            200 * (u₀ 1 * ((sec62W0 *ᵥ x₀) 1 - u₀ 1)) +
            12 * (u₁ 0 * ((sec62W1 *ᵥ u₀) 0 - u₁ 0))) := by
      rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, lipSdpLMI_def]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_self_mulVec,
        dotProduct_transpose_mul_self_mulVec, Matrix.fromRows_mulVec, hC_val, hD_val]
      have hDx : (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) = x₀ ⬝ᵥ x₀ := rfl
      rw [hDx, hM1_val]
      have hring : ∀ A B C : ℝ, -(A + B - 15 ^ 2 * C) = 15 ^ 2 * C - B - A := by
        intro A B C; ring
      exact hring _ _ _
    rw [hquad]
    have hx_norm : x₀ ⬝ᵥ x₀ = x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2 := by
      change ∑ j : Fin 3, x₀ j * x₀ j = _
      rw [Fin.sum_univ_three]
      ring
    rw [hx_norm, sec62_W2_norm u₁, sec62_W0_0 x₀, sec62_W0_1 x₀, sec62_W1_0 u₀]
    have hlow := sec62_inc1_quad_ge (x₀ 0) (x₀ 1) (x₀ 2) (u₀ 0) (u₀ 1) (u₁ 0)
    have hnorm_pos : 0 ≤
        15 * (x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2) +
          15 * u₀ 0 ^ 2 + 15 * u₀ 1 ^ 2 + 6 * u₁ 0 ^ 2 := by
      positivity
    exact hnorm_pos.trans hlow
  exact ⟨sec62Params, sec62M1, 15, sec62_stackedDim, sec62_weights_ne_zero.1,
    sec62_weights_ne_zero.2.1, sec62_weights_ne_zero.2.2, by norm_num, hM_inc, hM_sat, hLMI_psd,
    reluMLPSpec_lipschitz_of_incQC sec62Params hM_sat (by norm_num) hLMI_psd⟩

private lemma submatrix_quadForm_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (g : α → ℝ) :
    g ⬝ᵥ (M.submatrix e e *ᵥ g) = (g ∘ e.symm) ⬝ᵥ (M *ᵥ (g ∘ e.symm)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  refine (Equiv.sum_comp e.symm fun w : α ↦
    g w * ∑ r : α, M (e w) (e r) * g r).symm.trans ?_
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  refine (Equiv.sum_comp e.symm fun r : α ↦
    M (e (e.symm w)) (e r) * g r).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Concrete nontrivial two-hidden-layer `[3, 2, 1, 2]` intended-domain witness for LipSDP on
`reluMLPSpec ![3, 2, 1, 2]` using a complete incremental QC
$M \in \mathcal{M}_c^{\mathrm{inc}} \setminus \mathcal{M}_1^{\mathrm{inc}}$ combining
$\mathcal{M}_1^{\mathrm{inc}}$ and $\mathcal{M}_2^{\mathrm{inc}}$. -/
theorem exists_reluMLPSpec_lipSdp_completeInc_witness :
    ∃ (θ : (reluMLPSpec ![3, 2, 1, 2]).Parameters)
      (M : Matrix (Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2])) ⊕
          Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2])))
        (Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2])) ⊕
          Fin (stackedDim (reluMLPSpec ![3, 2, 1, 2]))) ℝ) (L_lip : ℝ),
      stackedDim (reluMLPSpec ![3, 2, 1, 2]) = 3 ∧
      M ∈ completeIncQCSet (stackedDim (reluMLPSpec ![3, 2, 1, 2])) ∧
      M ∉ incQcSet1 (stackedDim (reluMLPSpec ![3, 2, 1, 2])) ∧ 0 < L_lip ∧
      (-lipSdpLMI (reluMLPSpec ![3, 2, 1, 2]) θ M L_lip).PosSemidef ∧
      (∀ x x' : Fin ((reluMLPSpec ![3, 2, 1, 2]).width 0) → ℝ,
        ‖(EuclideanSpace.equiv _ ℝ).symm
            ((reluMLPSpec ![3, 2, 1, 2]).realize θ x -
              (reluMLPSpec ![3, 2, 1, 2]).realize θ x')‖ ≤
          L_lip * ‖(EuclideanSpace.equiv _ ℝ).symm (x - x')‖) := by
  let eS := stackedIdxEquiv sec62Spec
  let T₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, -1], ![-1, 3, -2], ![-1, -2, 3]]
  let S₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 3]
  let M₂ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks T₂ 0 0 (S₂ - T₂)
  have hT₂_symm : T₂.IsSymm := by
    rw [Matrix.IsSymm]
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [T₂]
  have hT₂_row : ∀ i : Fin 3, ∑ k : Fin 3, T₂ i k = 0 := fun i ↦ by
    fin_cases i <;> simp [T₂, Fin.sum_univ_three] <;> norm_num
  have hT₂_dh : IsDoublyHyperdominant T₂ := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ (hT₂_row i).ge, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [T₂] at hij ⊢
    · fin_cases j <;> simp [T₂, Fin.sum_univ_three] <;> norm_num
  have hS₂_diag : S₂.IsDiag := Matrix.isDiag_diagonal _
  have hS₂_eq : ∀ i : Fin 3, S₂ i i = T₂ i i := fun i ↦ by
    fin_cases i <;> simp [S₂, T₂]
  have hM₂_inc2 : M₂ ∈ incQcSet2 3 :=
    mem_incQcSet2_iff.mpr ⟨T₂, S₂, hT₂_symm, hT₂_dh, hS₂_diag, hS₂_eq, hT₂_row, rfl⟩
  have hM₂_comp : M₂ ∈ completeIncQCSet 3 := incQcSet2_subset_completeIncQCSet 3 hM₂_inc2
  have hM₂_symm : M₂.IsSymm := isSymm_of_mem_incQcSet2 hM₂_inc2
  have hM₂_inc_qc : SatisfiesIncQC M₂ (repeatedRelu 3) :=
    (relu_satisfiesIncQC_iff_mem_completeIncQCSet hM₂_symm).mpr hM₂_comp
  let eIdx : Fin (stackedDim sec62Spec) ≃ Fin 3 := finCongr sec62_stackedDim
  let eSum : Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec) ≃ Fin 3 ⊕ Fin 3 :=
    Equiv.sumCongr eIdx eIdx
  let M₂' : Matrix (Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec))
      (Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec)) ℝ :=
    M₂.submatrix eSum eSum
  have hM₂'_symm : M₂'.IsSymm := by
    rw [Matrix.IsSymm]
    ext a b
    simp only [M₂', Matrix.transpose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hM₂_symm _) _
  have hM₂'_inc : SatisfiesIncQC M₂' (repeatedRelu (stackedDim sec62Spec)) := by
    intro v₁ v₂
    have hq := hM₂_inc_qc (v₁ ∘ eIdx.symm) (v₂ ∘ eIdx.symm)
    let f : Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec) → ℝ :=
      Sum.elim (v₁ - v₂) (repeatedRelu (stackedDim sec62Spec) v₁ -
        repeatedRelu (stackedDim sec62Spec) v₂)
    have hvec : Sum.elim (v₁ ∘ eIdx.symm - v₂ ∘ eIdx.symm)
          (repeatedRelu 3 (v₁ ∘ eIdx.symm) - repeatedRelu 3 (v₂ ∘ eIdx.symm)) =
        f ∘ eSum.symm := by
      ext z
      rcases z with i | i <;> simp [f, eSum, repeatedRelu_apply]
    have hquad_sub := submatrix_quadForm_eq eSum M₂ f
    rw [hvec] at hq
    exact hquad_sub.symm ▸ hq
  let Mmix : Matrix (Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec))
      (Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec)) ℝ :=
    sec62M1 + M₂'
  have hM1_inc1 : sec62M1 ∈ incQcSet1 (stackedDim sec62Spec) := sec62M1_mem_incQcSet1
  have hMmix_symm : Mmix.IsSymm := (isSymm_of_mem_incQcSet1 hM1_inc1).add hM₂'_symm
  have hMmix_inc : SatisfiesIncQC Mmix (repeatedRelu (stackedDim sec62Spec)) := by
    intro v₁ v₂
    have h1 := relu_satisfiesIncQC_of_mem_incQcSet1 hM1_inc1 v₁ v₂
    have h2 := hM₂'_inc v₁ v₂
    change 0 ≤ _ at h1 h2 ⊢
    simp only [Mmix, Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg h1 h2
  have hMmix_comp : Mmix ∈ completeIncQCSet (stackedDim sec62Spec) :=
    (relu_satisfiesIncQC_iff_mem_completeIncQCSet hMmix_symm).mp hMmix_inc
  have hLMI_psd' : (-lipSdpLMI sec62Spec sec62Params Mmix 15).PosSemidef := by
    have hsymm : (-lipSdpLMI sec62Spec sec62Params Mmix 15).IsSymm :=
      (isSymm_lipSdpLMI sec62Spec sec62Params hMmix_symm 15).neg
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsymm)
      fun z ↦ ?_
    let x₀ : Fin 3 → ℝ := z ∘ Sum.inl
    let u₀ : Fin 2 → ℝ := fun i ↦ z (Sum.inr (eS ⟨0, i⟩))
    let u₁ : Fin 1 → ℝ := fun i ↦ z (Sum.inr (eS ⟨1, i⟩))
    have ⟨ha00, ha01, ha10⟩ := sec62_lipSdpA_val z
    have ⟨hb00, hb01, hb10⟩ := sec62_lipSdpB_val z
    dsimp only at ha00 ha01 ha10 hb00 hb01 hb10
    have hC_val : lipSdpC sec62Spec sec62Params *ᵥ z = sec62W2 *ᵥ u₁ :=
      sec62_lipSdpC_val z
    have hD_val : lipSdpD sec62Spec *ᵥ z = z ∘ Sum.inl := sec62_lipSdpD_val z
    have hid0 : eIdx.symm 0 = eS ⟨0, (0 : Fin 2)⟩ := by
      apply Fin.ext
      change 0 = (hiddenIdxEquiv sec62Spec.width ⟨0, (0 : Fin 2)⟩).val
      rfl
    have hid1 : eIdx.symm 1 = eS ⟨0, (1 : Fin 2)⟩ := by
      apply Fin.ext
      change 1 = (hiddenIdxEquiv sec62Spec.width ⟨0, (1 : Fin 2)⟩).val
      rfl
    have hid2 : eIdx.symm 2 = eS ⟨1, (0 : Fin 1)⟩ := by
      apply Fin.ext
      change 2 = (hiddenIdxEquiv sec62Spec.width ⟨1, (0 : Fin 1)⟩).val
      rfl
    have ha0 : (lipSdpA sec62Spec sec62Params *ᵥ z) (eIdx.symm 0) = (sec62W0 *ᵥ x₀) 0 := by
      rw [hid0]; exact ha00
    have ha1 : (lipSdpA sec62Spec sec62Params *ᵥ z) (eIdx.symm 1) = (sec62W0 *ᵥ x₀) 1 := by
      rw [hid1]; exact ha01
    have ha2 : (lipSdpA sec62Spec sec62Params *ᵥ z) (eIdx.symm 2) = (sec62W1 *ᵥ u₀) 0 := by
      rw [hid2]; exact ha10
    have hb0 : (lipSdpB sec62Spec *ᵥ z) (eIdx.symm 0) = u₀ 0 := by
      rw [hid0]; exact hb00
    have hb1 : (lipSdpB sec62Spec *ᵥ z) (eIdx.symm 1) = u₀ 1 := by
      rw [hid1]; exact hb01
    have hb2 : (lipSdpB sec62Spec *ᵥ z) (eIdx.symm 2) = u₁ 0 := by
      rw [hid2]; exact hb10
    let a3 : Fin 3 → ℝ := (lipSdpA sec62Spec sec62Params *ᵥ z) ∘ eIdx.symm
    let b3 : Fin 3 → ℝ := (lipSdpB sec62Spec *ᵥ z) ∘ eIdx.symm
    have hM2_quad : Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z) ⬝ᵥ
        (M₂' *ᵥ Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z)) =
        a3 ⬝ᵥ (T₂ *ᵥ a3) + b3 ⬝ᵥ ((S₂ - T₂) *ᵥ b3) := by
      let g : Fin (stackedDim sec62Spec) ⊕ Fin (stackedDim sec62Spec) → ℝ :=
        Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z)
      have hcomp_vec : g ∘ eSum.symm = Sum.elim a3 b3 := by
        ext w; rcases w with i | i <;> rfl
      have hquad1 := submatrix_quadForm_eq eSum M₂ g
      change g ⬝ᵥ (M₂' *ᵥ g) = _
      rw [hquad1, hcomp_vec]
      simp only [M₂, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    have hM1_val : Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z) ⬝ᵥ
        (sec62M1 *ᵥ Sum.elim (lipSdpA sec62Spec sec62Params *ᵥ z) (lipSdpB sec62Spec *ᵥ z)) =
        2 * (16 * (u₀ 0 * ((sec62W0 *ᵥ x₀) 0 - u₀ 0)) +
          200 * (u₀ 1 * ((sec62W0 *ᵥ x₀) 1 - u₀ 1)) +
          12 * (u₁ 0 * ((sec62W1 *ᵥ u₀) 0 - u₁ 0))) :=
      sec62M1_quad_eval z
    have hquad : star z ⬝ᵥ ((-lipSdpLMI sec62Spec sec62Params Mmix 15) *ᵥ z) =
        (15 ^ 2 * (x₀ ⬝ᵥ x₀) - (sec62W2 *ᵥ u₁) ⬝ᵥ (sec62W2 *ᵥ u₁) -
          2 * (16 * (u₀ 0 * ((sec62W0 *ᵥ x₀) 0 - u₀ 0)) +
            200 * (u₀ 1 * ((sec62W0 *ᵥ x₀) 1 - u₀ 1)) +
            12 * (u₁ 0 * ((sec62W1 *ᵥ u₀) 0 - u₁ 0)))) -
          (a3 ⬝ᵥ (T₂ *ᵥ a3) + b3 ⬝ᵥ ((S₂ - T₂) *ᵥ b3)) := by
      rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, lipSdpLMI_def]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_self_mulVec,
        dotProduct_transpose_mul_self_mulVec, Matrix.fromRows_mulVec, hC_val, hD_val]
      simp only [Mmix, Matrix.add_mulVec, dotProduct_add]
      have hDx : (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) = x₀ ⬝ᵥ x₀ := rfl
      rw [hDx, hM1_val, hM2_quad]
      simp only [Matrix.sub_mulVec, dotProduct_sub]
      have hring : ∀ A B C₁ C₂ D E : ℝ,
          -(A + (B + (C₁ - C₂)) + D - 15 ^ 2 * E) =
            (15 ^ 2 * E - D - A) - (B + (C₁ - C₂)) := by
        intro A B C₁ C₂ D E; ring
      exact hring _ _ _ _ _ _
    rw [hquad]
    have hT₂_form : a3 ⬝ᵥ (T₂ *ᵥ a3) =
        2 * (a3 0 ^ 2) + 3 * (a3 1 ^ 2) + 3 * (a3 2 ^ 2) -
          2 * (a3 0 * a3 1) - 2 * (a3 0 * a3 2) - 4 * (a3 1 * a3 2) := by
      simp [T₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    have hS₂_form : b3 ⬝ᵥ ((S₂ - T₂) *ᵥ b3) =
        2 * (b3 0 * b3 1) + 2 * (b3 0 * b3 2) + 4 * (b3 1 * b3 2) := by
      simp [T₂, S₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hT₂_form, hS₂_form]
    have ha3_0 : a3 0 = (sec62W0 *ᵥ x₀) 0 := ha0
    have ha3_1 : a3 1 = (sec62W0 *ᵥ x₀) 1 := ha1
    have ha3_2 : a3 2 = (sec62W1 *ᵥ u₀) 0 := ha2
    have hb3_0 : b3 0 = u₀ 0 := hb0
    have hb3_1 : b3 1 = u₀ 1 := hb1
    have hb3_2 : b3 2 = u₁ 0 := hb2
    rw [ha3_0, ha3_1, ha3_2, hb3_0, hb3_1, hb3_2]
    have hx_norm : x₀ ⬝ᵥ x₀ = x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2 := by
      change ∑ j : Fin 3, x₀ j * x₀ j = _
      rw [Fin.sum_univ_three]
      ring
    rw [hx_norm, sec62_W2_norm u₁, sec62_W0_0 x₀, sec62_W0_1 x₀, sec62_W1_0 u₀]
    have hlow := sec62_inc1_quad_ge (x₀ 0) (x₀ 1) (x₀ 2) (u₀ 0) (u₀ 1) (u₁ 0)
    have hhigh := sec62_inc2_quad_le (x₀ 0) (x₀ 1) (x₀ 2) (u₀ 0) (u₀ 1) (u₁ 0)
    dsimp only at hhigh
    linarith
  have hMmix_not_inc1 : Mmix ∉ incQcSet1 (stackedDim sec62Spec) := by
    intro h1
    rcases mem_incQcSet1_iff.mp h1 with ⟨T₁, _, _, hEq⟩
    have hentry := congrFun (congrFun hEq (Sum.inl (eIdx.symm 0))) (Sum.inl (eIdx.symm 0))
    dsimp only [Mmix, sec62M1, M₂'] at hentry
    rw [Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₁] at hentry
    have hid_sum : eSum (Sum.inl (eIdx.symm 0)) = Sum.inl 0 := by simp [eSum]
    rw [hid_sum] at hentry
    have hM₂00 : M₂ (Sum.inl 0) (Sum.inl 0) = 2 := by
      change T₂ 0 0 = 2
      simp [T₂]
    rw [hM₂00] at hentry
    simp only [Matrix.zero_apply, zero_add] at hentry
    norm_num at hentry
  exact ⟨sec62Params, Mmix, 15, sec62_stackedDim, hMmix_comp, hMmix_not_inc1, by norm_num,
    hLMI_psd', reluMLPSpec_lipschitz_of_mem_completeIncQCSet sec62Params hMmix_comp
      (by norm_num) hLMI_psd'⟩

end

end Papers.arxiv_2407_06888
