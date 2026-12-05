module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Applications.LatticeGraph

import PaperLib.Analysis.Matrix.SubmatrixNorms

/-!
# Spatial Search on Regular Lattices and Unary Oracles (`append:spatial_search`)

Formalizes `H_search = -γ L - |v⟩⟨v|` (`eqn:spatial-search-original`), computational-basis
diagonal projector embeddings (`basisDiagProj`), `d`-fold tensor-product oracle embeddings
(`tensorProdQubit`) with exact Pauli-weight closure (`hasMaxPauliWeight_kronQubit`), and unary
1D and `d`-D regular-lattice spatial search embeddings (with spectral gap `4` for the `d`-fold
shifted unary penalty).

## Main declarations

- `Papers.arxiv_2401_08550.markedProj`, `spatialSearchHam`, `basisDiagProj`, `tensorProdQubit`,
  `kronCodePow`.
- `Papers.arxiv_2401_08550.unaryVertexOracle`, `unaryLatticeOracle`,
  `unaryVertexOracle_isEmbeddingWith`, `unaryHpenShift_tensorSum_data`,
  `spatialSearch_unary_regLattice_isEmbedding`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`, `appendix.tex:1162-1211, 1289-1292`:
- `appendix.tex:1175-1211`: `markedProj`, `spatialSearchHam`, `unaryVertexOracle`,
  `unaryLatticeOracle`.
- `appendix.tex:1289-1292`: `unaryHpenShift_tensorSum_data`,
  `spatialSearch_unary_regLattice_isEmbedding`.

## Formalization notes

In `appendix.tex:1193`, the text writes `H_{v_1}` as a typo for `H_{v_N} = \hat{n}_{N-1}`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

private lemma isHermitian_smul_real {m : Type*} {M : Matrix m m ℂ} (hM : M.IsHermitian)
    (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]

/-! ### 1. Marked-Vertex Projectors, Search Hamiltonians, and Diagonal Embeddings -/

/-- Marked-vertex rank-1 projector `|v⟩⟨v|` (`appendix.tex:1180`). -/
def markedProj {ι : Type*} [DecidableEq ι] (v : ι) : TargetOp ι :=
  Matrix.of fun x y ↦ if x = v ∧ y = v then 1 else 0

theorem markedProj_def {ι : Type*} [DecidableEq ι] (v : ι) :
    markedProj v = Matrix.of fun x y ↦ if x = v ∧ y = v then 1 else 0 := by
  unfold markedProj; rfl

@[simp, grind =] theorem markedProj_apply {ι : Type*} [DecidableEq ι] (v x y : ι) :
    markedProj v x y = if x = v ∧ y = v then 1 else 0 := by
  unfold markedProj; rfl

theorem isHermitian_markedProj {ι : Type*} [DecidableEq ι] (v : ι) :
    (markedProj v).IsHermitian := by
  ext x y; simp [Matrix.conjTranspose_apply, and_comm]

theorem markedProj_prod {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (v₁ : ι₁) (v₂ : ι₂) :
    markedProj (v₁, v₂) = markedProj v₁ ⊗ₖ markedProj v₂ := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [markedProj_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  by_cases h1 : x₁ = v₁ ∧ y₁ = v₁ <;> by_cases h2 : x₂ = v₂ ∧ y₂ = v₂ <;> simp [h1, h2]; tauto

theorem markedProj_snoc {d : ℕ} {ι : Type*} [DecidableEq ι] (v : Fin (d + 1) → ι) :
    (markedProj v).submatrix (finFunSnocEquiv d ι).symm (finFunSnocEquiv d ι).symm =
      markedProj (Fin.init v) ⊗ₖ markedProj (v (Fin.last d)) := by
  rw [← markedProj_prod]
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.submatrix_apply, markedProj_apply]
  have hiff : ∀ a b, (finFunSnocEquiv d ι).symm (a, b) = v ↔
      a = Fin.init v ∧ b = v (Fin.last d) := fun a b ↦ by
    constructor
    · intro h
      have h' := congrArg (finFunSnocEquiv d ι) h
      rw [Equiv.apply_symm_apply] at h'
      exact Prod.ext_iff.mp h'
    · rintro ⟨rfl, rfl⟩
      exact Equiv.symm_apply_apply (finFunSnocEquiv d ι) v
  simp [hiff, and_assoc]

/-- Spatial-search Hamiltonian `H_search = -γ L - |v⟩⟨v|` (`eqn:spatial-search-original`,
`appendix.tex:1176`), where `L = graphNegLaplacian G`. -/
def spatialSearchHam {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (γ : ℝ) (v : ι) : TargetOp ι :=
  -(γ : ℂ) • graphNegLaplacian G - markedProj v

theorem spatialSearchHam_def {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (γ : ℝ) (v : ι) :
    spatialSearchHam G γ v = -(γ : ℂ) • graphNegLaplacian G - markedProj v := by
  unfold spatialSearchHam; rfl

theorem isHermitian_spatialSearchHam {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (γ : ℝ) (v : ι) : (spatialSearchHam G γ v).IsHermitian := by
  rw [spatialSearchHam_def, ← Complex.ofReal_neg]
  exact Matrix.IsHermitian.sub (isHermitian_smul_real (isHermitian_graphNegLaplacian G) (-γ))
    (isHermitian_markedProj v)

/-- Computational-basis diagonal projector onto states satisfying predicate `p`. -/
def basisDiagProj {q : ℕ} (p : QubitBasis q → Prop) [DecidablePred p] : QubitOp q :=
  Matrix.diagonal fun σ ↦ if p σ then 1 else 0

@[simp] theorem basisDiagProj_apply {q : ℕ} (p : QubitBasis q → Prop) [DecidablePred p]
    (σ τ : QubitBasis q) :
    basisDiagProj p σ τ = if σ = τ ∧ p σ then 1 else 0 := by
  unfold basisDiagProj
  rw [Matrix.diagonal_apply]
  by_cases hst : σ = τ <;> by_cases hp : p σ <;> simp [hst, hp]

theorem isHermitian_basisDiagProj {q : ℕ} (p : QubitBasis q → Prop) [DecidablePred p] :
    (basisDiagProj p).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, basisDiagProj_apply]
  by_cases hst : σ = τ
  · subst hst; split_ifs <;> simp
  · simp [hst, Ne.symm hst]

theorem basisDiagProj_mul {q : ℕ} (p₁ p₂ : QubitBasis q → Prop) [DecidablePred p₁]
    [DecidablePred p₂] :
    basisDiagProj p₁ * basisDiagProj p₂ = basisDiagProj (fun σ ↦ p₁ σ ∧ p₂ σ) := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single σ
    (fun ρ _ hρ ↦ by rw [basisDiagProj_apply]; simp [hρ.symm])
    (fun h ↦ absurd (Finset.mem_univ σ) h),
    basisDiagProj_apply, basisDiagProj_apply, basisDiagProj_apply]
  by_cases hst : σ = τ
  · subst hst; by_cases h1 : p₁ σ <;> by_cases h2 : p₂ σ <;> simp [h1, h2]
  · simp [hst]

theorem numberOpAt_eq_basisDiagProj {q : ℕ} (j : Fin q) :
    numberOpAt j = basisDiagProj (fun σ : QubitBasis q ↦ σ j = 1) := by
  ext σ τ; rw [numberOpAt_apply, basisDiagProj_apply]
  by_cases hst : σ = τ <;> by_cases h1 : σ j = 1 <;> simp [hst, h1]

theorem one_sub_numberOpAt_eq_basisDiagProj {q : ℕ} (j : Fin q) :
    1 - numberOpAt j = basisDiagProj (fun σ : QubitBasis q ↦ σ j = 0) := by
  ext σ τ
  rw [Matrix.sub_apply, Matrix.one_apply, numberOpAt_apply, basisDiagProj_apply]
  have h01 : σ j = 0 ∨ σ j = 1 :=
    match σ j with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  by_cases hst : σ = τ
  · subst hst; rcases h01 with h | h <;> simp [h]
  · simp [hst]

theorem isBlockDiag_basisDiagProj_of_basisLift {q : ℕ} {ι : Type*} [Fintype ι]
    {code : ι → QubitBasis q} (hinj : Function.Injective code) (p : QubitBasis q → Prop)
    [DecidablePred p] :
    IsBlockDiag (basisLift code * (basisLift code)ᴴ) (basisDiagProj p) := by
  classical
  have hP : basisLift code * (basisLift code)ᴴ =
      basisDiagProj (fun σ ↦ σ ∈ Set.range code) := by
    ext σ τ; rw [basisLift_proj_apply hinj, basisDiagProj_apply]
  rw [hP]
  refine isBlockDiag_of_isHermitian (isHermitian_basisDiagProj _) (isHermitian_basisDiagProj p) ?_
  have h1P : (1 : QubitOp q) - basisDiagProj (fun σ ↦ σ ∈ Set.range code) =
      basisDiagProj (fun σ ↦ σ ∉ Set.range code) := by
    ext σ τ; rw [Matrix.sub_apply, Matrix.one_apply, basisDiagProj_apply, basisDiagProj_apply]
    by_cases hst : σ = τ
    · subst hst; by_cases hmem : σ ∈ Set.range code <;> simp [hmem]
    · simp [hst]
  rw [h1P, basisDiagProj_mul, basisDiagProj_mul]
  ext σ τ
  rw [basisDiagProj_apply]
  by_cases hm : σ ∈ Set.range code <;> simp [hm]

theorem basisDiagProj_isEmbeddingWith {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {code : ι → QubitBasis q} (hinj : Function.Injective code) (p : QubitBasis q → Prop)
    [DecidablePred p] (v : ι) (hp : ∀ i : ι, p (code i) ↔ i = v) :
    IsEmbeddingWith q 0 0 (basisDiagProj p) (markedProj v) (basisLift code) 1 := by
  refine isEmbeddingWith_exact (isIsometry_basisLift hinj)
    (isBlockDiag_basisDiagProj_of_basisLift hinj p) ?_
  ext i j
  rw [basisLift_conjTranspose_mul_mul, basisDiagProj_apply, markedProj_apply]
  by_cases hij : i = j
  · subst hij; simp [hp i]
  · simp only [hinj.ne hij, false_and, ↓reduceIte]
    split_ifs <;> simp_all

/-! ### 2. Tensor-Product Oracles and Pauli-Weight Bounds -/

/-- `d`-fold Kronecker product of vertex-wise qubit operators `H : Fin d → QubitOp q`. -/
def tensorProdQubit {q : ℕ} : (d : ℕ) → (Fin d → QubitOp q) → QubitOp (q * d)
  | 0, _ => 1
  | d + 1, H => kronQubit (tensorProdQubit d (Fin.init H)) (H (Fin.last d))

theorem tensorProdQubit_zero {q : ℕ} (H : Fin 0 → QubitOp q) : tensorProdQubit 0 H = 1 := by rfl

theorem tensorProdQubit_succ {q d : ℕ} (H : Fin (d + 1) → QubitOp q) :
    tensorProdQubit (d + 1) H = kronQubit (tensorProdQubit d (Fin.init H)) (H (Fin.last d)) := by
  rfl

theorem kronQubitPow_one (q d : ℕ) : kronQubitPow d (1 : QubitOp q) = 1 := by
  induction d with
  | zero => rw [kronQubitPow_zero]
  | succ k ih => rw [kronQubitPow_succ, ih, kronQubit_one_one]

private lemma pauliHermOp_kron {q₁ q₂ : ℕ} (a₁ b₁ : QubitBasis q₁) (a₂ b₂ : QubitBasis q₂) :
    kronQubit (Matrix.pauliHermOp a₁ b₁) (Matrix.pauliHermOp a₂ b₂) =
      Matrix.pauliHermOp ((finSplitEquiv q₁ q₂).symm (a₁, a₂))
        ((finSplitEquiv q₁ q₂).symm (b₁, b₂)) := by
  ext σ τ
  rw [kronQubit_apply, Matrix.pauliHermOp_def, Matrix.pauliHermOp_def, Matrix.pauliHermOp_def,
    Matrix.piKronecker_apply, Matrix.piKronecker_apply, Matrix.piKronecker_apply, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · have ha : (finSplitEquiv q₁ q₂).symm (a₁, a₂) (Fin.castAdd q₂ i) = a₁ i := by
      rw [← finSplitEquiv_fst ((finSplitEquiv q₁ q₂).symm (a₁, a₂)) i, Equiv.apply_symm_apply]
    have hb : (finSplitEquiv q₁ q₂).symm (b₁, b₂) (Fin.castAdd q₂ i) = b₁ i := by
      rw [← finSplitEquiv_fst ((finSplitEquiv q₁ q₂).symm (b₁, b₂)) i, Equiv.apply_symm_apply]
    rw [ha, hb, finSplitEquiv_fst σ i, finSplitEquiv_fst τ i]
  · have ha : (finSplitEquiv q₁ q₂).symm (a₁, a₂) (Fin.natAdd q₁ i) = a₂ i := by
      rw [← finSplitEquiv_snd ((finSplitEquiv q₁ q₂).symm (a₁, a₂)) i, Equiv.apply_symm_apply]
    have hb : (finSplitEquiv q₁ q₂).symm (b₁, b₂) (Fin.natAdd q₁ i) = b₂ i := by
      rw [← finSplitEquiv_snd ((finSplitEquiv q₁ q₂).symm (b₁, b₂)) i, Equiv.apply_symm_apply]
    rw [ha, hb, finSplitEquiv_snd σ i, finSplitEquiv_snd τ i]

private lemma weight_split_symm {q₁ q₂ : ℕ} (a₁ b₁ : QubitBasis q₁) (a₂ b₂ : QubitBasis q₂) :
    QuantumCode.pauliSymplecticWeight ((finSplitEquiv q₁ q₂).symm (a₁, a₂))
        ((finSplitEquiv q₁ q₂).symm (b₁, b₂)) =
      QuantumCode.pauliSymplecticWeight a₁ b₁ + QuantumCode.pauliSymplecticWeight a₂ b₂ := by
  rw [QuantumCode.pauliSymplecticWeight_def, QuantumCode.pauliSymplecticWeight_def,
    QuantumCode.pauliSymplecticWeight_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · have ha : (finSplitEquiv q₁ q₂).symm (a₁, a₂) (Fin.castAdd q₂ i) = a₁ i := by
      rw [← finSplitEquiv_fst ((finSplitEquiv q₁ q₂).symm (a₁, a₂)) i, Equiv.apply_symm_apply]
    have hb : (finSplitEquiv q₁ q₂).symm (b₁, b₂) (Fin.castAdd q₂ i) = b₁ i := by
      rw [← finSplitEquiv_fst ((finSplitEquiv q₁ q₂).symm (b₁, b₂)) i, Equiv.apply_symm_apply]
    simp [ha, hb]
  · have ha : (finSplitEquiv q₁ q₂).symm (a₁, a₂) (Fin.natAdd q₁ i) = a₂ i := by
      rw [← finSplitEquiv_snd ((finSplitEquiv q₁ q₂).symm (a₁, a₂)) i, Equiv.apply_symm_apply]
    have hb : (finSplitEquiv q₁ q₂).symm (b₁, b₂) (Fin.natAdd q₁ i) = b₂ i := by
      rw [← finSplitEquiv_snd ((finSplitEquiv q₁ q₂).symm (b₁, b₂)) i, Equiv.apply_symm_apply]
    simp [ha, hb]

/-- Tensor products preserve additive Pauli weight: `HasMaxPauliWeight (k₁ + k₂)`. -/
theorem hasMaxPauliWeight_kronQubit {q₁ q₂ k₁ k₂ : ℕ} {H₁ : QubitOp q₁} {H₂ : QubitOp q₂}
    (h₁ : HasMaxPauliWeight k₁ H₁) (h₂ : HasMaxPauliWeight k₂ H₂) :
    HasMaxPauliWeight (k₁ + k₂) (kronQubit H₁ H₂) := by
  rw [hasMaxPauliWeight_def] at h₁ h₂
  refine Submodule.span_induction (p := fun M₁ _ ↦ HasMaxPauliWeight (k₁ + k₂) (kronQubit M₁ H₂))
    ?_ (by rw [show kronQubit (0 : QubitOp q₁) H₂ = 0 from by ext σ τ; simp]
           exact hasMaxPauliWeight_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [kronQubit_add_left]; exact hasMaxPauliWeight_add hx hy)
    (fun r x _ hx ↦ by
      rw [show (r • x : QubitOp q₁) = (r : ℂ) • x from rfl, kronQubit_smul_left]
      exact hasMaxPauliWeight_smul r hx) h₁
  rintro M₁ ⟨a₁, b₁, hw₁, rfl⟩
  refine Submodule.span_induction
    (p := fun M₂ _ ↦ HasMaxPauliWeight (k₁ + k₂) (kronQubit (Matrix.pauliHermOp a₁ b₁) M₂)) ?_
    (by rw [show kronQubit (Matrix.pauliHermOp a₁ b₁) (0 : QubitOp q₂) = 0 from by ext σ τ; simp]
        exact hasMaxPauliWeight_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [kronQubit_add_right]; exact hasMaxPauliWeight_add hx hy)
    (fun r x _ hx ↦ by
      rw [show (r • x : QubitOp q₂) = (r : ℂ) • x from rfl, kronQubit_smul_right]
      exact hasMaxPauliWeight_smul r hx) h₂
  rintro M₂ ⟨a₂, b₂, hw₂, rfl⟩
  rw [hasMaxPauliWeight_def, pauliHermOp_kron]
  refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
  rw [weight_split_symm]
  exact Nat.add_le_add hw₁ hw₂

theorem hasMaxPauliWeight_tensorProdQubit {q d : ℕ} {w : Fin d → ℕ} {H : Fin d → QubitOp q}
    (hH : ∀ k : Fin d, HasMaxPauliWeight (w k) (H k)) :
    HasMaxPauliWeight (∑ k : Fin d, w k) (tensorProdQubit d H) := by
  induction d with
  | zero =>
    rw [tensorProdQubit]; simp [hasMaxPauliWeight_one]
  | succ k ih =>
    rw [tensorProdQubit, Fin.sum_univ_castSucc]
    exact hasMaxPauliWeight_kronQubit (ih fun i ↦ hH i.castSucc) (hH (Fin.last k))

private lemma submatrix_equiv_isEmbeddingWith {q : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {η ε : ℝ} {H : QubitOp q} {A : TargetOp ι}
    {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H A V U) (e : κ ≃ ι) :
    IsEmbeddingWith q η ε H (A.submatrix e e) (V.submatrix id e) U := by
  rw [isEmbeddingWith_def] at h ⊢
  obtain ⟨hV, hU, hbd, hη, hε⟩ := h
  have hV' : IsIsometry (V.submatrix id e) := by
    rw [isIsometry_def, Matrix.conjTranspose_submatrix]
    change Vᴴ.submatrix e (Equiv.refl _) * V.submatrix (Equiv.refl _) e = 1
    rw [Matrix.submatrix_mul_equiv Vᴴ V e (Equiv.refl _) e, hV.eq]
    ext i j; simp [Matrix.one_apply, e.apply_eq_iff_eq]
  have hP : (V.submatrix id e) * (V.submatrix id e)ᴴ = V * Vᴴ := by
    rw [Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv V Vᴴ (Equiv.refl _) e (Equiv.refl _)
  have hA : (V.submatrix id e)ᴴ * (Uᴴ * H * U) * (V.submatrix id e) - A.submatrix e e =
      (Vᴴ * (Uᴴ * H * U) * V - A).submatrix e e := by
    have hM : Uᴴ * H * U = (Uᴴ * H * U).submatrix (Equiv.refl _) (Equiv.refl _) := rfl
    rw [Matrix.conjTranspose_submatrix]
    change Vᴴ.submatrix e (Equiv.refl _) * (Uᴴ * H * U) * V.submatrix (Equiv.refl _) e -
      A.submatrix e e = _
    conv_lhs => lhs; lhs; rhs; rw [hM]
    rw [Matrix.submatrix_mul_equiv Vᴴ (Uᴴ * H * U) e (Equiv.refl _) (Equiv.refl _),
      Matrix.submatrix_mul_equiv (Vᴴ * (Uᴴ * H * U)) V e (Equiv.refl _) e]
    rfl
  refine ⟨hV', hU, by rwa [hP], hη, ?_⟩
  rw [hA, Matrix.l2_opNorm_submatrix_equiv]; exact hε

/-- Exact `d`-fold tensor-product oracle embedding (`appendix.tex:1199`). -/
theorem tensorProdQubit_isEmbeddingWith_markedProj {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} {H : Fin d → QubitOp q} {v : Fin d → ι}
    (h : ∀ k : Fin d, IsEmbeddingWith q 0 0 (H k) (markedProj (v k)) V 1) :
    IsEmbeddingWith (q * d) 0 0 (tensorProdQubit d H) (markedProj v)
      (kronIsometryPow d V) 1 := by
  induction d with
  | zero =>
    have : Subsingleton (QubitBasis (q * 0)) :=
      ⟨fun a b ↦ funext fun k ↦ Fin.elim0 (Fin.cast (Nat.mul_zero q) k)⟩
    have hV0 : ∀ σ u, kronIsometryPow 0 V σ u = 1 := fun σ u ↦ by
      rw [kronIsometryPow_zero, Matrix.of_apply]
    have hT0 : tensorProdQubit 0 H = 1 := rfl
    have hP0 : kronIsometryPow 0 V * (kronIsometryPow 0 V)ᴴ = 1 := by
      ext σ τ; rw [Subsingleton.elim σ τ, Matrix.one_apply_eq]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hV0]
    rw [isEmbeddingWith_def, isIsometry_def, isBlockDiag_def]
    refine ⟨?_, Matrix.mem_unitaryGroup_iff.mpr (by simp),
      ⟨by simp [hP0], by simp [hP0]⟩, by simp, ?_⟩
    · ext i j
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hV0]
    · suffices hEq : (kronIsometryPow 0 V)ᴴ * (1ᴴ * tensorProdQubit 0 H * 1) *
          kronIsometryPow 0 V - markedProj v = 0 by
        rw [hEq, norm_zero]
      ext i j
      rw [Subsingleton.elim i j]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hV0, hT0, markedProj_apply,
        Subsingleton.elim j v]
  | succ k ih =>
    have hcomp := embedding_tensorProduct_with (ih (fun i ↦ h i.castSucc)) (h (Fin.last k))
    have hsub := submatrix_equiv_isEmbeddingWith hcomp (finFunSnocEquiv k ι)
    have hmp : (markedProj (fun i : Fin k ↦ v i.castSucc) ⊗ₖ markedProj (v (Fin.last k))).submatrix
        (finFunSnocEquiv k ι) (finFunSnocEquiv k ι) = markedProj v := by
      rw [show (fun i : Fin k ↦ v i.castSucc) = Fin.init v from rfl, ← markedProj_snoc v]
      ext x y; simp
    rw [← kronIsometryPow_succ, hmp, kronQubit_one_one] at hsub
    rw [show (0 : ℝ) + 0 = 0 by ring,
      show ‖markedProj (fun i : Fin k ↦ v i.castSucc)‖ * (0 : ℝ) +
        ‖markedProj (v (Fin.last k))‖ * 0 + 0 * 0 = 0 by ring] at hsub
    exact hsub

/-! ### 3. Unary 1D and `d`-D Spatial Search Embeddings (`append:spatial_search_ebd`) -/

/-- Unary 1D vertex oracle (`appendix.tex:1192-1195`, 0-based `v : Fin N`). -/
def unaryVertexOracle (N : ℕ) (v : Fin N) : QubitOp (N - 1) :=
  if hN : N ≤ 1 then 1
  else if hv0 : v.1 = 0 then 1 - numberOpAt ⟨0, by omega⟩
  else if hvlast : v.1 = N - 1 then numberOpAt ⟨N - 2, by omega⟩
  else (1 - numberOpAt ⟨v.1, by have := v.2; omega⟩) * numberOpAt ⟨v.1 - 1, by have := v.2; omega⟩

theorem unaryVertexOracle_def (N : ℕ) (v : Fin N) :
    unaryVertexOracle N v =
      if hN : N ≤ 1 then 1
      else if hv0 : v.1 = 0 then 1 - numberOpAt ⟨0, by omega⟩
      else if hvlast : v.1 = N - 1 then numberOpAt ⟨N - 2, by omega⟩
      else (1 - numberOpAt ⟨v.1, by have := v.2; omega⟩) *
        numberOpAt ⟨v.1 - 1, by have := v.2; omega⟩ := by
  unfold unaryVertexOracle; rfl

private lemma unaryVertexOracle_eq_basisDiagProj (N : ℕ) (v : Fin N) :
    ∃ (p : QubitBasis (N - 1) → Prop) (_ : DecidablePred p),
      unaryVertexOracle N v = basisDiagProj p ∧
        (∀ i : Fin N, p (unaryCode N i) ↔ i = v) := by
  have hv2 := v.2
  unfold unaryVertexOracle
  split_ifs with hN h0 hlast
  · refine ⟨fun _ ↦ True, inferInstance, ?_, fun i ↦
      ⟨fun _ ↦ Fin.ext (by have := i.2; omega), fun _ ↦ trivial⟩⟩
    ext σ τ; simp [basisDiagProj_apply, Matrix.one_apply]
  · refine ⟨fun σ ↦ σ ⟨0, by omega⟩ = 0, inferInstance,
      one_sub_numberOpAt_eq_basisDiagProj _, fun i ↦ ?_⟩
    simp only [unaryCode_apply]
    split_ifs with hi
    · exact ⟨fun h ↦ absurd h (by decide), fun he ↦ by simp [he, h0] at hi⟩
    · exact ⟨fun _ ↦ Fin.ext (by omega), fun _ ↦ rfl⟩
  · refine ⟨fun σ ↦ σ ⟨N - 2, by omega⟩ = 1, inferInstance,
      numberOpAt_eq_basisDiagProj _, fun i ↦ ?_⟩
    have hi2 := i.2
    simp only [unaryCode_apply]
    split_ifs with h
    · exact ⟨fun _ ↦ Fin.ext (by omega), fun _ ↦ rfl⟩
    · exact ⟨fun h1 ↦ absurd h1 (by decide), fun he ↦ absurd he (by simp [Fin.ext_iff]; omega)⟩
  · refine ⟨fun σ ↦ σ ⟨v.1, by omega⟩ = 0 ∧ σ ⟨v.1 - 1, by omega⟩ = 1, inferInstance, ?_,
      fun i ↦ ?_⟩
    · rw [one_sub_numberOpAt_eq_basisDiagProj, numberOpAt_eq_basisDiagProj, basisDiagProj_mul]
    · simp only [unaryCode_apply]
      split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

theorem unaryVertexOracle_isEmbeddingWith (N : ℕ) (v : Fin N) :
    IsEmbeddingWith (N - 1) 0 0 (unaryVertexOracle N v) (markedProj v) (unaryIsometry N) 1 := by
  obtain ⟨p, inst, hEq, hp⟩ := unaryVertexOracle_eq_basisDiagProj N v
  rw [hEq, unaryIsometry_def]
  exact basisDiagProj_isEmbeddingWith (unaryCode_injective N) p v hp

theorem hasMaxPauliWeight_unaryVertexOracle (N : ℕ) (v : Fin N) :
    HasMaxPauliWeight 2 (unaryVertexOracle N v) := by
  have hv2 := v.2
  unfold unaryVertexOracle
  split_ifs with hN h0 hlast
  · exact hasMaxPauliWeight_one 2
  · exact hasMaxPauliWeight_mono (by omega)
      (hasMaxPauliWeight_sub (hasMaxPauliWeight_one 1) (hasMaxPauliWeight_numberOpAt _))
  · exact hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_numberOpAt _)
  · rw [numberOpAt_def, numberOpAt_def,
      show (1 : QubitOp (N - 1)) - ((2 : ℂ)⁻¹) • (1 - pauliZAt ⟨v.1, by omega⟩) =
        ((2⁻¹ : ℝ) : ℂ) • (1 + pauliZAt ⟨v.1, by omega⟩) by
      rw [smul_sub]; simp only [Complex.ofReal_inv, Complex.ofReal_ofNat]
      module,
      show ((2 : ℂ)⁻¹) • (1 - pauliZAt ⟨v.1 - 1, by omega⟩) =
        ((2⁻¹ : ℝ) : ℂ) • (1 - pauliZAt ⟨v.1 - 1, by omega⟩) by norm_num]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Complex.ofReal_mul]
    refine hasMaxPauliWeight_smul _ ?_
    rw [mul_sub, add_mul, add_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    exact hasMaxPauliWeight_sub
      (hasMaxPauliWeight_add (hasMaxPauliWeight_one 2)
        (hasMaxPauliWeight_mono (Nat.le_succ 1) (hasMaxPauliWeight_pauliZAt _)))
      (hasMaxPauliWeight_add
        (hasMaxPauliWeight_mono (Nat.le_succ 1) (hasMaxPauliWeight_pauliZAt _))
        (hasMaxPauliWeight_pauliZAt_mul _ _))

theorem hasMaxPauliWeight_unaryVertexOracle_endpoint {N : ℕ} {v : Fin N}
    (hv : v.1 = 0 ∨ v.1 = N - 1) :
    HasMaxPauliWeight 1 (unaryVertexOracle N v) := by
  unfold unaryVertexOracle
  split_ifs with hN h0 hlast
  · exact hasMaxPauliWeight_one 1
  · exact hasMaxPauliWeight_sub (hasMaxPauliWeight_one 1) (hasMaxPauliWeight_numberOpAt _)
  · exact hasMaxPauliWeight_numberOpAt _
  · exfalso; rcases hv with h | h <;> contradiction

/-- `d`-dimensional regular-lattice unary oracle `H^ebd_x` (`appendix.tex:1199`). -/
def unaryLatticeOracle (d N : ℕ) (v : Fin d → Fin N) : QubitOp ((N - 1) * d) :=
  tensorProdQubit d (fun k ↦ unaryVertexOracle N (v k))

theorem unaryLatticeOracle_def (d N : ℕ) (v : Fin d → Fin N) :
    unaryLatticeOracle d N v = tensorProdQubit d (fun k ↦ unaryVertexOracle N (v k)) := by
  unfold unaryLatticeOracle; rfl

/-- `d`-fold computational-basis code product lifting `basisLift` across `kronIsometryPow`. -/
def kronCodePow {q : ℕ} {ι : Type*} :
    (d : ℕ) → (ι → QubitBasis q) → (Fin d → ι) → QubitBasis (q * d)
  | 0, _, _ => fun _ ↦ 0
  | d + 1, code, v =>
      (finSplitEquiv (q * d) q).symm (kronCodePow d code (Fin.init v), code (v (Fin.last d)))

theorem kronCodePow_zero {q : ℕ} {ι : Type*} (code : ι → QubitBasis q) (v : Fin 0 → ι) :
    kronCodePow 0 code v = fun _ ↦ 0 := by rfl

theorem kronCodePow_succ {q : ℕ} {ι : Type*} (d : ℕ) (code : ι → QubitBasis q)
    (v : Fin (d + 1) → ι) :
    kronCodePow (d + 1) code v =
      (finSplitEquiv (q * d) q).symm (kronCodePow d code (Fin.init v), code (v (Fin.last d))) := by
  rfl

theorem kronCodePow_injective {q : ℕ} {ι : Type*} {code : ι → QubitBasis q}
    (hinj : Function.Injective code) (d : ℕ) :
    Function.Injective (kronCodePow d code) := by
  induction d with
  | zero => intro u v _; ext k; exact Fin.elim0 k
  | succ k ih =>
    intro u v huv
    have hp := Prod.ext_iff.mp ((finSplitEquiv (q * k) q).symm.injective huv)
    have hinit := ih hp.1
    have hlast := hinj hp.2
    exact funext (Fin.lastCases hlast (fun i ↦ congrFun hinit i))

theorem kronIsometryPow_basisLift {q : ℕ} {ι : Type*} (code : ι → QubitBasis q) (d : ℕ) :
    kronIsometryPow d (basisLift code) = basisLift (kronCodePow d code) := by
  induction d with
  | zero =>
    ext σ v
    rw [basisLift_apply, kronIsometryPow_zero, Matrix.of_apply]
    have : Subsingleton (QubitBasis (q * 0)) :=
      ⟨fun a b ↦ funext fun k ↦ Fin.elim0 (Fin.cast (Nat.mul_zero q) k)⟩
    simp [Subsingleton.elim σ (kronCodePow 0 code v)]
  | succ k ih =>
    ext σ v
    rw [kronIsometryPow_succ, Matrix.submatrix_apply, id_eq, ih, kronIsometry_def,
      Matrix.submatrix_apply, Equiv.refl_apply, Matrix.kroneckerMap_apply, basisLift_apply,
      basisLift_apply, basisLift_apply, kronCodePow]
    change (if (finSplitEquiv (q * k) q σ).1 = kronCodePow k code (Fin.init v) then (1 : ℂ)
      else 0) * (if (finSplitEquiv (q * k) q σ).2 = code (v (Fin.last k)) then 1 else 0) =
      if σ = (finSplitEquiv (q * k) q).symm (kronCodePow k code (Fin.init v), code (v (Fin.last k)))
      then 1 else 0
    have hiff : σ = (finSplitEquiv (q * k) q).symm
        (kronCodePow k code (Fin.init v), code (v (Fin.last k))) ↔
        (finSplitEquiv (q * k) q σ).1 = kronCodePow k code (Fin.init v) ∧
        (finSplitEquiv (q * k) q σ).2 = code (v (Fin.last k)) := by
      rw [← (finSplitEquiv (q * k) q).apply_eq_iff_eq, Equiv.apply_symm_apply, Prod.ext_iff]
    by_cases h1 : (finSplitEquiv (q * k) q σ).1 = kronCodePow k code (Fin.init v) <;>
      by_cases h2 : (finSplitEquiv (q * k) q σ).2 = code (v (Fin.last k)) <;>
      simp [hiff, h1, h2]

theorem kronCodePow_two_apply {q : ℕ} {ι : Type*} (code : ι → QubitBasis q) (v : Fin 2 → ι)
    (k : Fin (q * 2)) :
    kronCodePow 2 code v k =
      if h : k.1 < q then code (v 0) ⟨k.1, h⟩ else code (v 1) ⟨k.1 - q, by omega⟩ := by
  by_cases h : k.1 < q
  · simp only [h, ↓reduceDIte]
    let k₁ : Fin (q * 1) := ⟨k.1, by omega⟩
    let k₂ : Fin q := ⟨k.1, h⟩
    have hk1 : k = Fin.castAdd q k₁ := Fin.ext (by simp [k₁])
    have hk2 : k₁ = Fin.natAdd (q * 0) k₂ := Fin.ext (by dsimp [Fin.natAdd, k₁, k₂]; omega)
    calc kronCodePow 2 code v k
        = kronCodePow 2 code v (Fin.castAdd q k₁) := congrArg _ hk1
      _ = (finSplitEquiv (q * 1) q (kronCodePow 2 code v)).1 k₁ :=
          (finSplitEquiv_fst (kronCodePow 2 code v) k₁).symm
      _ = kronCodePow 1 code (Fin.init v) k₁ := by rw [kronCodePow, Equiv.apply_symm_apply]
      _ = kronCodePow 1 code (Fin.init v) (Fin.natAdd (q * 0) k₂) := congrArg _ hk2
      _ = (finSplitEquiv (q * 0) q (kronCodePow 1 code (Fin.init v))).2 k₂ :=
          (finSplitEquiv_snd (kronCodePow 1 code (Fin.init v)) k₂).symm
      _ = code (v 0) k₂ := by rw [kronCodePow, Equiv.apply_symm_apply]; rfl
  · simp only [h, ↓reduceDIte]
    let k₂ : Fin q := ⟨k.1 - q, by omega⟩
    have hk : k = Fin.natAdd (q * 1) k₂ := Fin.ext (by dsimp [Fin.natAdd, k₂]; omega)
    calc kronCodePow 2 code v k
        = kronCodePow 2 code v (Fin.natAdd (q * 1) k₂) := congrArg _ hk
      _ = (finSplitEquiv (q * 1) q (kronCodePow 2 code v)).2 k₂ :=
          (finSplitEquiv_snd (kronCodePow 2 code v) k₂).symm
      _ = code (v 1) k₂ := by rw [kronCodePow, Equiv.apply_symm_apply]; rfl

private lemma kronQubit_diag_entry {q₁ q₂ : ℕ} (A : QubitOp q₁) (B : QubitOp q₂)
    (hA : ∀ σ τ, σ ≠ τ → A σ τ = 0) (hB : ∀ σ τ, σ ≠ τ → B σ τ = 0)
    (σ τ : QubitBasis (q₁ + q₂)) :
    kronQubit A B σ τ =
      if σ = τ then A (finSplitEquiv q₁ q₂ σ).1 (finSplitEquiv q₁ q₂ σ).1 *
        B (finSplitEquiv q₁ q₂ σ).2 (finSplitEquiv q₁ q₂ σ).2 else 0 := by
  rw [kronQubit_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · simp only [hst, ↓reduceIte]
    have hne : (finSplitEquiv q₁ q₂ σ).1 ≠ (finSplitEquiv q₁ q₂ τ).1 ∨
        (finSplitEquiv q₁ q₂ σ).2 ≠ (finSplitEquiv q₁ q₂ τ).2 := by
      by_contra h; push Not at h
      exact hst ((finSplitEquiv q₁ q₂).injective (Prod.ext h.1 h.2))
    rcases hne with h1 | h2
    · simp [hA _ _ h1]
    · simp [hB _ _ h2]

private lemma tensorSumQubit_diag_props {q : ℕ} {ι : Type*} [Nonempty ι]
    {code : ι → QubitBasis q} (Hpen : QubitOp q)
    (hdiag : ∀ σ τ, σ ≠ τ → Hpen σ τ = 0)
    (hreal : ∀ σ, (Hpen σ σ).im = 0)
    (hzero : ∀ i, Hpen (code i) (code i) = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) (hgap : ∀ σ ∉ Set.range code, lam ≤ (Hpen σ σ).re) (d : ℕ) :
    (∀ σ τ, σ ≠ τ → tensorSumQubit d Hpen σ τ = 0) ∧
    (∀ σ, (tensorSumQubit d Hpen σ σ).im = 0) ∧
    (∀ v, tensorSumQubit d Hpen (kronCodePow d code v) (kronCodePow d code v) = 0) ∧
    (∀ σ, 0 ≤ (tensorSumQubit d Hpen σ σ).re) ∧
    (∀ σ ∉ Set.range (kronCodePow d code), lam ≤ (tensorSumQubit d Hpen σ σ).re) := by
  have hnn0 : ∀ σ, 0 ≤ (Hpen σ σ).re := fun σ ↦ by
    by_cases hm : σ ∈ Set.range code
    · rcases hm with ⟨i, rfl⟩; simp [hzero i]
    · exact hlam.trans (hgap σ hm)
  induction d with
  | zero =>
    have : Subsingleton (QubitBasis (q * 0)) :=
      ⟨fun a b ↦ funext fun k ↦ Fin.elim0 (Fin.cast (Nat.mul_zero q) k)⟩
    refine ⟨fun σ τ h ↦ absurd (Subsingleton.elim σ τ) h,
      fun _ ↦ by rw [tensorSumQubit_zero]; simp,
      fun _ ↦ by rw [tensorSumQubit_zero]; simp,
      fun _ ↦ by rw [tensorSumQubit_zero]; simp,
      fun σ hm ↦ ?_⟩
    exfalso; obtain ⟨i⟩ := ‹Nonempty ι›
    exact hm ⟨fun _ ↦ i, Subsingleton.elim _ _⟩
  | succ k ih =>
    rcases ih with ⟨ihd, ihr, ihz, ihnn, ihg⟩
    have h1d : ∀ σ τ : QubitBasis q, σ ≠ τ → (1 : QubitOp q) σ τ = 0 := fun σ τ h ↦ by
      simp [h]
    have h1d' : ∀ σ τ : QubitBasis (q * k), σ ≠ τ → (1 : QubitOp (q * k)) σ τ = 0 :=
      fun σ τ h ↦ by simp [h]
    have hsum_apply : ∀ σ τ, tensorSumQubit (k + 1) Hpen σ τ =
        if σ = τ then tensorSumQubit k Hpen (finSplitEquiv (q * k) q σ).1
          (finSplitEquiv (q * k) q σ).1 + Hpen (finSplitEquiv (q * k) q σ).2
          (finSplitEquiv (q * k) q σ).2 else 0 := fun σ τ ↦ by
      rw [tensorSumQubit_succ, Matrix.add_apply,
        kronQubit_diag_entry _ _ ihd h1d σ τ, kronQubit_diag_entry _ _ h1d' hdiag σ τ]
      split_ifs <;> simp
    refine ⟨fun σ τ h ↦ by rw [hsum_apply]; simp [h],
      fun σ ↦ by rw [hsum_apply]; simp [ihr _, hreal _],
      fun v ↦ ?_,
      fun σ ↦ by rw [hsum_apply]; simp [add_nonneg (ihnn _) (hnn0 _)],
      fun σ hm ↦ ?_⟩
    · rw [hsum_apply]
      simp only [↓reduceIte, kronCodePow, Equiv.apply_symm_apply, ihz _, hzero _, add_zero]
    · rw [hsum_apply]; simp only [↓reduceIte, Complex.add_re]
      by_cases h1 : (finSplitEquiv (q * k) q σ).1 ∈ Set.range (kronCodePow k code)
      · by_cases h2 : (finSplitEquiv (q * k) q σ).2 ∈ Set.range code
        · exfalso
          rcases h1 with ⟨v1, hv1⟩; rcases h2 with ⟨v2, hv2⟩
          refine hm ⟨Fin.snoc v1 v2, ?_⟩
          rw [kronCodePow, Fin.init_snoc, Fin.snoc_last, hv1, hv2, Prod.mk.eta,
            Equiv.symm_apply_apply]
        · linarith [ihnn (finSplitEquiv (q * k) q σ).1, hgap _ h2]
      · linarith [ihg _ h1, hnn0 (finSplitEquiv (q * k) q σ).2]

/-- Spectral gap `4` for the `d`-fold Kronecker sum of shifted unary penalty (`appendix.tex:1292`).
-/
theorem unaryHpenShift_tensorSum_data {N : ℕ} (hN : 2 ≤ N) (d : ℕ) :
    let Vd := kronIsometryPow d (unaryIsometry N)
    let Hpen := tensorSumQubit d (unaryHpenShift N)
    Hpen.IsHermitian ∧ (Vd * Vdᴴ) * Hpen = 0 ∧
      ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) Vd))ᗮ,
        4 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ := by
  intro Vd Hpen
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hexc : ∀ σ : QubitBasis (N - 1), σ ∉ Set.range (unaryCode N) →
      -(N - 2 : ℝ) + 4 ≤ (unaryHpen N σ σ).re ∧ (unaryHpen N σ σ).im = 0 :=
    fun _ hσ ↦ unaryHpen_excited_energy_ge hN hσ
  have hp := tensorSumQubit_diag_props (code := unaryCode N) (unaryHpenShift N)
    (fun σ τ h ↦ by simp [unaryHpenShift_def, hN, unaryHpen_apply hN, h])
    (fun σ ↦ by
      by_cases hm : σ ∈ Set.range (unaryCode N)
      · rcases hm with ⟨i, rfl⟩; simp [unaryHpenShift_def, hN, unaryHpen_ground_energy hN i]
      · simp [unaryHpenShift_def, hN, (hexc σ hm).2])
    (fun i ↦ by simp [unaryHpenShift_def, hN, unaryHpen_ground_energy hN i])
    (show (0 : ℝ) ≤ 4 by norm_num)
    (fun σ hm ↦ by
      simp only [unaryHpenShift_def, hN, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
      linarith [(hexc σ hm).1]) d
  have hV : Vd = basisLift (kronCodePow d (unaryCode N)) := by
    dsimp only [Vd]; rw [unaryIsometry_def, kronIsometryPow_basisLift]
  have hd := diagonal_penalty_data_of_basisLift (kronCodePow_injective (unaryCode_injective N) d)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2
  rw [← hV] at hd
  exact hd

private lemma isIsometry_kronIsometryPow {q : ℕ} {ι : Type*} [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) (d : ℕ) :
    IsIsometry (kronIsometryPow d V) := by
  induction d with
  | zero =>
    rw [isIsometry_def, kronIsometryPow_zero]
    ext i j; rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    have : IsEmpty (Fin (q * 0)) := ⟨fun k ↦ Fin.elim0 (Fin.cast (Nat.mul_zero q) k)⟩
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  | succ k ih =>
    rw [isIsometry_def, kronIsometryPow_succ, Matrix.conjTranspose_submatrix]
    change (kronIsometry (kronIsometryPow k V) V)ᴴ.submatrix (finFunSnocEquiv k ι) (Equiv.refl _) *
      (kronIsometry (kronIsometryPow k V) V).submatrix (Equiv.refl _) (finFunSnocEquiv k ι) = 1
    rw [Matrix.submatrix_mul_equiv, (kronIsometry_isIsometry ih hV).eq]
    ext i j; simp [Matrix.one_apply]

private lemma tensorSumQubit_compress_eq_regLattice {q N : ℕ}
    {V : Matrix (QubitBasis q) (Fin N) ℂ} (hV : IsIsometry V) {H : QubitOp q}
    (hcomp : Vᴴ * H * V = graphNegLaplacian (SimpleGraph.pathGraph N)) (d : ℕ) :
    (kronIsometryPow d V)ᴴ * tensorSumQubit d H * kronIsometryPow d V =
      graphNegLaplacian (regLatticeGraph d N) := by
  induction d with
  | zero =>
    rw [tensorSumQubit_zero, Matrix.mul_zero, Matrix.zero_mul]
    ext u v
    rw [graphNegLaplacian_apply, Subsingleton.elim u v]
    simp only [↓reduceIte, SimpleGraph.degree_eq_sum_if_adj]
    have h0 : ∀ w : Fin 0 → Fin N, ¬ (regLatticeGraph 0 N).Adj v w := fun w h ↦
      (regLatticeGraph 0 N).loopless.irrefl v (Subsingleton.elim v w ▸ h)
    simp [h0]
  | succ k ih =>
    rw [tensorSumQubit_succ, kronIsometryPow_succ]
    let e := finFunSnocEquiv k (Fin N)
    let Vk := kronIsometryPow k V
    have hVk : IsIsometry Vk := isIsometry_kronIsometryPow hV k
    have hsub : ∀ M : QubitOp (q * k + q),
        ((kronIsometry Vk V).submatrix id e)ᴴ * M * ((kronIsometry Vk V).submatrix id e) =
          ((kronIsometry Vk V)ᴴ * M * kronIsometry Vk V).submatrix e e := fun M ↦ by
      rw [Matrix.conjTranspose_submatrix]
      change (kronIsometry Vk V)ᴴ.submatrix e (Equiv.refl _) *
          (M.submatrix (Equiv.refl _) (Equiv.refl _)) *
          (kronIsometry Vk V).submatrix (Equiv.refl _) e = _
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [Matrix.mul_add, Matrix.add_mul, hsub, hsub,
      kronIsometry_conjTranspose_mul_kronQubit_mul,
      kronIsometry_conjTranspose_mul_kronQubit_mul, Matrix.mul_one, Matrix.mul_one,
      ih, hcomp, hVk.eq, hV.eq]
    ext u v
    have hrow := congr_fun₂ (graphNegLaplacian_regLattice_succ k N) (e u) (e v)
    simp only [Matrix.submatrix_apply, Matrix.add_apply] at hrow
    have heu : (finFunSnocEquiv k (Fin N)).symm (e u) = u := Equiv.symm_apply_apply _ u
    have hev : (finFunSnocEquiv k (Fin N)).symm (e v) = v := Equiv.symm_apply_apply _ v
    rw [heu, hev] at hrow
    exact hrow.symm

/-- Perturbative unary embedding of spatial search on `regLatticeGraph d N` (`appendix.tex:1184,
1210, 1289-1292`). -/
theorem spatialSearch_unary_regLattice_isEmbedding {N : ℕ} (hN : 2 ≤ N) (d : ℕ) (γ : ℝ)
    (v : Fin d → Fin N) :
    let L1 := graphNegLaplacian (SimpleGraph.pathGraph N)
    let Q := -(γ : ℂ) • tensorSumQubit d (unaryQ L1) - unaryLatticeOracle d N v
    let Hpen := tensorSumQubit d (unaryHpenShift N)
    let Vd := kronIsometryPow d (unaryIsometry N)
    HasMaxPauliWeight (max (2 * d) 2) ((1 : ℂ) • Hpen + Q) ∧
    Vdᴴ * Q * Vd = spatialSearchHam (regLatticeGraph d N) γ v ∧
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
      η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - Vd * Vdᴴ) * Q * (Vd * Vdᴴ)‖ / g' ∧
      IsEmbeddingWith ((N - 1) * d) η ε ((g' : ℂ) • Hpen + Q)
        (spatialSearchHam (regLatticeGraph d N) γ v) Vd U := by
  intro L1 Q Hpen Vd
  have hQ_wt : HasMaxPauliWeight (2 * d) (unaryLatticeOracle d N v) := by
    have hsum : (∑ _ : Fin d, 2) = 2 * d := by simp [mul_comm]
    rw [← hsum]
    exact hasMaxPauliWeight_tensorProdQubit fun k ↦ hasMaxPauliWeight_unaryVertexOracle N (v k)
  have hL_wt : HasMaxPauliWeight 2 (tensorSumQubit d (unaryQ L1)) :=
    hasMaxPauliWeight_tensorSumQubit d
      (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_unaryQ_of_bound (chainNegLaplacian_isBandMatrix_one N)))
  have hHpen_wt : HasMaxPauliWeight 2 Hpen :=
    hasMaxPauliWeight_tensorSumQubit d (by
      rw [unaryHpenShift_def]; simp only [hN, ↓reduceIte]
      exact hasMaxPauliWeight_add (hasMaxPauliWeight_unaryHpen N)
        (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2)))
  have hTot_wt : HasMaxPauliWeight (max (2 * d) 2) ((1 : ℂ) • Hpen + Q) := by
    refine hasMaxPauliWeight_add (hasMaxPauliWeight_mono (le_max_right _ _)
      (by simpa using hHpen_wt)) ?_
    rw [show Q = ((-γ : ℝ) : ℂ) • tensorSumQubit d (unaryQ L1) - unaryLatticeOracle d N v by
      simp [Q]]
    exact hasMaxPauliWeight_sub
      (hasMaxPauliWeight_mono (le_max_right _ _) (hasMaxPauliWeight_smul _ hL_wt))
      (hasMaxPauliWeight_mono (le_max_left _ _) hQ_wt)
  have hL_comp : Vdᴴ * tensorSumQubit d (unaryQ L1) * Vd =
      graphNegLaplacian (regLatticeGraph d N) :=
    tensorSumQubit_compress_eq_regLattice (isIsometry_unaryIsometry N)
      ((chainNegLaplacian_unary hN one_ne_zero).2.1) d
  have hO_emb : IsEmbeddingWith ((N - 1) * d) 0 0 (unaryLatticeOracle d N v)
      (markedProj v) Vd 1 :=
    tensorProdQubit_isEmbeddingWith_markedProj fun k ↦ unaryVertexOracle_isEmbeddingWith N (v k)
  have hV_comp : Vdᴴ * Q * Vd = spatialSearchHam (regLatticeGraph d N) γ v := by
    have h2 : Vdᴴ * unaryLatticeOracle d N v * Vd = markedProj v :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hO_emb.2.2.2.2))
    simp only [Q, spatialSearchHam_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, hL_comp, h2]
  have hQ_herm : Q.IsHermitian := by
    have hLu := isHermitian_unaryQ L1
    have hO_h : (unaryLatticeOracle d N v).IsHermitian := by
      have h_ind : ∀ (m : ℕ) (f : Fin m → QubitOp (N - 1)),
          (∀ k, (f k).IsHermitian) → (tensorProdQubit m f).IsHermitian := fun m f hf ↦ by
        induction m with
        | zero => exact Matrix.isHermitian_one
        | succ k ih => exact isHermitian_kronQubit (ih _ fun i ↦ hf i.castSucc) (hf _)
      exact h_ind d _ fun k ↦ by
        obtain ⟨p, _, hpEq, _⟩ := unaryVertexOracle_eq_basisDiagProj N (v k)
        rw [hpEq]; exact isHermitian_basisDiagProj p
    have hL_h : (tensorSumQubit d (unaryQ L1)).IsHermitian := by
      have h_ind : ∀ m : ℕ, (tensorSumQubit m (unaryQ L1)).IsHermitian := fun m ↦ by
        induction m with
        | zero => rw [tensorSumQubit_zero]; exact Matrix.isHermitian_zero
        | succ k ih =>
          rw [tensorSumQubit_succ]
          exact Matrix.IsHermitian.add (isHermitian_kronQubit ih Matrix.isHermitian_one)
            (isHermitian_kronQubit Matrix.isHermitian_one hLu)
      exact h_ind d
    rw [show Q = ((-γ : ℝ) : ℂ) • tensorSumQubit d (unaryQ L1) - unaryLatticeOracle d N v by
      simp [Q]]
    exact Matrix.IsHermitian.sub (isHermitian_smul_real hL_h (-γ)) hO_h
  have hV_iso : IsIsometry Vd := by
    rw [show Vd = basisLift (kronCodePow d (unaryCode N)) by
      dsimp only [Vd]; rw [unaryIsometry_def, kronIsometryPow_basisLift]]
    exact isIsometry_basisLift (kronCodePow_injective (unaryCode_injective N) d)
  obtain ⟨hHp, hPH, hgap⟩ := unaryHpenShift_tensorSum_data hN d
  exact ⟨hTot_wt, hV_comp, pert_asymp_exists hV_iso hQ_herm hHp hPH hV_comp (by norm_num) hgap⟩

end

end Papers.arxiv_2401_08550
