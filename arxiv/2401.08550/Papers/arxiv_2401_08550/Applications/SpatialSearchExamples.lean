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

public import Papers.arxiv_2401_08550.Applications.SpatialSearch

/-!
# Spatial Search Examples: One-Hot, Experimental Corner, 3D, Periodic, and 4×4 Remark Erratum

Formalizes concrete and non-unary spatial-search constructions (`append:spatial_search`):

1. **One-hot vertex and `d`-D regular-lattice search (`appendix.tex:1188, 1285, 1296-1302`)**:
   exact `(N * d, 0, 0)`-embedding of `spatialSearchHam (regLatticeGraph d N) γ v` via the
   penalty-free one-hot scheme (`oneHotLatticeOracle`, `spatialSearch_oneHotPenFree_regLattice`).
2. **Experimental IonQ and 3D setups (`appendix.tex:1284-1308, 1344-1346`)**:
   `4 × 4` corner `(4, 1)` unary embedding (`6` qubits, `HasMaxPauliWeight 2`), `5 × 5` corner
   `(5, 1)` penalty-free one-hot embedding (`10` qubits, `HasMaxPauliWeight 2`), and 3D corner
   `(N, N, N)` 3-local unary/one-hot oracles.
3. **4×4 interior/edge remark erratum (`appendix.tex:1213`)**: refutes the printed `H'` for
   `v = (2, 4)` (`trace = 2` on the code subspace) and `v = (3, 3)` (`trace = 4`), proving the
   repaired 3-local and 4-local projectors (`spatialSearch_4by4_remark_erratum`).
4. **Periodic lattice & 6-cycle table (`appendix.tex:1217-1229`)**: 2-local 1D and 4-local 2D
   circulant-unary oracles (`circUnaryVertexOracle`, `spatialSearch_circUnary_prdLattice_2d`),
   6-node cycle code equivalence up to bit reversal and gauge shift (`cycle6TableCode_eq_shift`),
   and the `4`-node caption erratum (`cycle6TableCode_caption_erratum`).

## Main declarations

- `Papers.arxiv_2401_08550.oneHotVertexOracle`, `oneHotLatticeOracle`,
  `spatialSearch_oneHotPenFree_regLattice`.
- `Papers.arxiv_2401_08550.spatialSearch_4by4_unary_corner`,
  `spatialSearch_5by5_oneHotPenFree_corner`, `spatialSearch_3D_corner_oracle`,
  `spatialSearch_4by4_remark_erratum`.
- `Papers.arxiv_2401_08550.circUnaryVertexOracle`, `circUnaryLatticeOracle`,
  `spatialSearch_circUnary_prdLattice_2d`, `cycle6TableCode`, `cycle6TableCode_eq_shift`,
  `cycle6TableCode_twoBit_distinguishing`, `cycle6TableCode_caption_erratum`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`, `appendix.tex:1188, 1212-1229, 1284-1308, 1344-1346`.

## Formalization notes

1. In `appendix.tex:1213`, the `4 × 4` lattice remark prints `n̂₁ n̂₂ n̂₆` for `v = (2, 4)` and
   `(I - n̂₂)(I - n̂₃)(I - n̂₅)(I - n̂₆)` for `v = (3, 3)`; both miss the target vertex and have
   subspace traces `2` and `4` (`spatialSearch_4by4_remark_erratum`).
2. In `appendix.tex:1227`, the caption of the 6-row table calls it the `4`-node cycle graph
   (`cycle6TableCode_caption_erratum`).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

private lemma isHermitian_smul_real' {m : Type*} {M : Matrix m m ℂ} (hM : M.IsHermitian)
    (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]

/-! ### 1. Pure-`Z` Pauli-Weight and Register Embedding Helpers -/

private def HasZWeight {q : ℕ} (k : ℕ) (H : QubitOp q) : Prop :=
  H ∈ Submodule.span ℝ {M : QubitOp q | ∃ b : QubitBasis q,
    QuantumCode.pauliSymplecticWeight (0 : QubitBasis q) b ≤ k ∧ M = Matrix.pauliHermOp 0 b}

private lemma hasZWeight_to_maxPauliWeight {q k : ℕ} {H : QubitOp q} (h : HasZWeight k H) :
    HasMaxPauliWeight k H := by
  rw [hasMaxPauliWeight_def]
  refine Submodule.span_mono (fun M hM ↦ ?_) h
  rcases hM with ⟨b, hw, rfl⟩
  exact ⟨0, b, hw, rfl⟩

private lemma hasZWeight_add {q k : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : HasZWeight k H₁) (h₂ : HasZWeight k H₂) : HasZWeight k (H₁ + H₂) :=
  Submodule.add_mem _ h₁ h₂

private lemma hasZWeight_sub {q k : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : HasZWeight k H₁) (h₂ : HasZWeight k H₂) : HasZWeight k (H₁ - H₂) :=
  Submodule.sub_mem _ h₁ h₂

private lemma hasZWeight_smul {q k : ℕ} (c : ℝ) {H : QubitOp q} (h : HasZWeight k H) :
    HasZWeight k ((c : ℂ) • H) := by
  change c • H ∈ _
  exact Submodule.smul_mem _ c h

private lemma hasZWeight_one {q : ℕ} (k : ℕ) : HasZWeight k (1 : QubitOp q) := by
  refine Submodule.subset_span ⟨0, by simp, ?_⟩
  simp [Matrix.pauliHermOp_eq_smul_pauliOp]

private lemma hasZWeight_numberOpAt {q : ℕ} (j : Fin q) : HasZWeight 1 (numberOpAt j) := by
  rw [numberOpAt_def, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  refine hasZWeight_smul _ (hasZWeight_sub (hasZWeight_one 1) ?_)
  refine Submodule.subset_span ⟨Pi.single j 1, ?_, pauliZAt_def j⟩
  rw [QuantumCode.pauliSymplecticWeight_def]
  have hsub : (Finset.univ.filter fun i : Fin q ↦
      (0 : QubitBasis q) i ≠ 0 ∨ (Pi.single j (1 : ZMod 2) : QubitBasis q) i ≠ 0) ⊆ {j} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, Pi.zero_apply, ne_eq, not_true_eq_false,
      false_or, true_and, Finset.mem_singleton] at hi ⊢
    by_contra hij
    simp [Pi.single_eq_of_ne hij] at hi
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma hasZWeight_one_sub_numberOpAt {q : ℕ} (j : Fin q) :
    HasZWeight 1 (1 - numberOpAt j) :=
  hasZWeight_sub (hasZWeight_one 1) (hasZWeight_numberOpAt j)

private lemma hasZWeight_mul {q k₁ k₂ : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : HasZWeight k₁ H₁) (h₂ : HasZWeight k₂ H₂) : HasZWeight (k₁ + k₂) (H₁ * H₂) := by
  refine Submodule.span_induction (p := fun M₁ _ ↦ HasZWeight (k₁ + k₂) (M₁ * H₂)) ?_
    (by rw [Matrix.zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [Matrix.add_mul]; exact hasZWeight_add hx hy)
    (fun r x _ hx ↦ by
      rw [show (r • x : QubitOp q) = (r : ℂ) • x from rfl, Matrix.smul_mul]
      exact hasZWeight_smul r hx) h₁
  rintro M₁ ⟨b₁, hw₁, rfl⟩
  refine Submodule.span_induction
    (p := fun M₂ _ ↦ HasZWeight (k₁ + k₂) (Matrix.pauliHermOp 0 b₁ * M₂)) ?_
    (by rw [Matrix.mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [Matrix.mul_add]; exact hasZWeight_add hx hy)
    (fun r x _ hx ↦ by
      rw [show (r • x : QubitOp q) = (r : ℂ) • x from rfl, Matrix.mul_smul]
      exact hasZWeight_smul r hx) h₂
  rintro M₂ ⟨b₂, hw₂, rfl⟩
  have hmul : Matrix.pauliHermOp (0 : QubitBasis q) b₁ * Matrix.pauliHermOp 0 b₂ =
      Matrix.pauliHermOp 0 (b₁ + b₂) := by
    simp only [Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, zero_mul, ZMod.val_zero,
      Finset.sum_const_zero, pow_zero, one_smul, Matrix.pauliOp_mul, dotProduct_zero, zero_add]
  rw [hmul]
  refine Submodule.subset_span ⟨b₁ + b₂, ?_, rfl⟩
  rw [QuantumCode.pauliSymplecticWeight_def] at hw₁ hw₂ ⊢
  let S₁ := Finset.univ.filter fun i : Fin q ↦ (0 : QubitBasis q) i ≠ 0 ∨ b₁ i ≠ 0
  let S₂ := Finset.univ.filter fun i : Fin q ↦ (0 : QubitBasis q) i ≠ 0 ∨ b₂ i ≠ 0
  have hsub : (Finset.univ.filter fun i : Fin q ↦
      (0 : QubitBasis q) i ≠ 0 ∨ (b₁ + b₂) i ≠ 0) ⊆ S₁ ∪ S₂ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, Pi.zero_apply, ne_eq, not_true_eq_false,
      false_or, true_and] at hi
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, Pi.zero_apply,
      ne_eq, not_true_eq_false, false_or, true_and]
    by_contra hnot
    push Not at hnot
    exact hi (by simp [hnot.1, hnot.2])
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hw₁ hw₂))

private lemma hasZWeight_mul_one {q k : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : HasZWeight k H₁) (h₂ : HasZWeight 1 H₂) : HasZWeight (k + 1) (H₁ * H₂) :=
  hasZWeight_mul h₁ h₂

private lemma numberOpAt_kron_one {q₁ q₂ : ℕ} (j : Fin q₁) :
    kronQubit (numberOpAt j) (1 : QubitOp q₂) = numberOpAt (Fin.castAdd q₂ j) := by
  ext σ τ
  rw [kronQubit_apply, numberOpAt_apply, Matrix.one_apply, numberOpAt_apply]
  by_cases hst : σ = τ
  · subst hst; simp [finSplitEquiv_fst]
  · simp only [hst]
    by_cases h1 : (finSplitEquiv q₁ q₂ σ).1 = (finSplitEquiv q₁ q₂ τ).1
    · have h2 : (finSplitEquiv q₁ q₂ σ).2 ≠ (finSplitEquiv q₁ q₂ τ).2 := fun he ↦
        hst ((finSplitEquiv q₁ q₂).injective (Prod.ext h1 he))
      simp [h1, h2]
    · simp [h1]

private lemma one_kron_numberOpAt {q₁ q₂ : ℕ} (j : Fin q₂) :
    kronQubit (1 : QubitOp q₁) (numberOpAt j) = numberOpAt (Fin.natAdd q₁ j) := by
  ext σ τ
  rw [kronQubit_apply, Matrix.one_apply, numberOpAt_apply, numberOpAt_apply]
  by_cases hst : σ = τ
  · subst hst; simp [finSplitEquiv_snd]
  · simp only [hst]
    by_cases h1 : (finSplitEquiv q₁ q₂ σ).1 = (finSplitEquiv q₁ q₂ τ).1
    · have h2 : (finSplitEquiv q₁ q₂ σ).2 ≠ (finSplitEquiv q₁ q₂ τ).2 := fun he ↦
        hst ((finSplitEquiv q₁ q₂).injective (Prod.ext h1 he))
      simp [h1, h2]
    · simp [h1]

/-! ### 2. One-Hot Spatial Search Embedding (`appendix.tex:1188, 1285, 1296-1302`) -/

/-- One-hot 1D vertex oracle `n̂_v` (`appendix.tex:1188, 1285`). -/
def oneHotVertexOracle {N : ℕ} (v : Fin N) : QubitOp N := numberOpAt v

theorem oneHotVertexOracle_def {N : ℕ} (v : Fin N) : oneHotVertexOracle v = numberOpAt v := by
  unfold oneHotVertexOracle; rfl

theorem oneHotVertexOracle_isEmbeddingWith (N : ℕ) (v : Fin N) :
    IsEmbeddingWith N 0 0 (oneHotVertexOracle v) (markedProj v) (oneHotIsometry N) 1 := by
  rw [oneHotVertexOracle_def, numberOpAt_eq_basisDiagProj, oneHotIsometry_def]
  refine basisDiagProj_isEmbeddingWith (oneHotCode_injective N) _ v fun i ↦ ?_
  rw [oneHotCode_apply]
  by_cases hiv : i = v
  · subst hiv; simp
  · simp [hiv, Ne.symm hiv, show (0 : ZMod 2) ≠ 1 by decide]

theorem hasMaxPauliWeight_oneHotVertexOracle {N : ℕ} (v : Fin N) :
    HasMaxPauliWeight 1 (oneHotVertexOracle v) := by
  rw [oneHotVertexOracle_def]; exact hasMaxPauliWeight_numberOpAt v

/-- `d`-dimensional regular-lattice one-hot oracle (`appendix.tex:1188, 1199`). -/
def oneHotLatticeOracle (d N : ℕ) (v : Fin d → Fin N) : QubitOp (N * d) :=
  tensorProdQubit d (fun k ↦ oneHotVertexOracle (v k))

theorem oneHotLatticeOracle_def (d N : ℕ) (v : Fin d → Fin N) :
    oneHotLatticeOracle d N v = tensorProdQubit d (fun k ↦ oneHotVertexOracle (v k)) := by
  unfold oneHotLatticeOracle; rfl

theorem hasMaxPauliWeight_oneHotLatticeOracle (d N : ℕ) (v : Fin d → Fin N) :
    HasMaxPauliWeight d (oneHotLatticeOracle d N v) := by
  rw [oneHotLatticeOracle_def]
  simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] using
    hasMaxPauliWeight_tensorProdQubit (w := fun _ ↦ 1) fun k ↦
      hasMaxPauliWeight_oneHotVertexOracle (v k)

/-- Exact penalty-free one-hot embedding of spatial search on `regLatticeGraph d N`
(`appendix.tex:1296-1302`): zero block-diagonal leakage, zero compression error, and Pauli weight
`max d 2`. -/
theorem spatialSearch_oneHotPenFree_regLattice (N d : ℕ) (γ : ℝ) (v : Fin d → Fin N) :
    let L1 := graphNegLaplacian (SimpleGraph.pathGraph N)
    let H := -(γ : ℂ) • tensorSumQubit d (oneHotPenFreeH L1) - oneHotLatticeOracle d N v
    let Vd := kronIsometryPow d (oneHotIsometry N)
    IsBlockDiag (Vd * Vdᴴ) H ∧
    IsEmbeddingWith (N * d) 0 0 H (spatialSearchHam (regLatticeGraph d N) γ v) Vd 1 ∧
    HasMaxPauliWeight (max d 2) H := by
  intro L1 H Vd
  have hL_emb : IsEmbeddingWith (N * d) 0 0 (tensorSumQubit d (oneHotPenFreeH L1))
      (graphNegLaplacian (regLatticeGraph d N)) Vd 1 := by
    have h := tensorSumQubit_isEmbeddingWith_regLattice
      (oneHotPenFreeH_isEmbeddingWith (isHermitian_graphNegLaplacian (SimpleGraph.pathGraph N))) d
    rw [kronQubitPow_one] at h
    simpa only [mul_zero] using h
  have hO_emb : IsEmbeddingWith (N * d) 0 0 (oneHotLatticeOracle d N v)
      (markedProj v) Vd 1 :=
    tensorProdQubit_isEmbeddingWith_markedProj fun k ↦ oneHotVertexOracle_isEmbeddingWith N (v k)
  have hEmb : IsEmbeddingWith (N * d) 0 0 H (spatialSearchHam (regLatticeGraph d N) γ v) Vd 1 := by
    have h1 := embedding_multiplication_with hL_emb (-γ)
    have h2 := embedding_multiplication_with hO_emb (-1)
    have h3 := embedding_addition_with h1 h2
    have hsub1 : ((-γ : ℝ) : ℂ) • tensorSumQubit d (oneHotPenFreeH L1) +
        ((-1 : ℝ) : ℂ) • oneHotLatticeOracle d N v = H := by
      simp only [H, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg]
    have hsub2 : ((-γ : ℝ) : ℂ) • graphNegLaplacian (regLatticeGraph d N) +
        ((-1 : ℝ) : ℂ) • markedProj v = spatialSearchHam (regLatticeGraph d N) γ v := by
      rw [spatialSearchHam_def, sub_eq_add_neg]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    simp only [mul_zero, add_zero] at h3
    rw [hsub1, hsub2] at h3
    exact h3
  have hbd : IsBlockDiag (Vd * Vdᴴ) H := by
    have h := hEmb.2.2.1
    simpa [Matrix.one_mul, Matrix.mul_one] using h
  have hwt : HasMaxPauliWeight (max d 2) H := by
    refine hasMaxPauliWeight_sub ?_
      (hasMaxPauliWeight_mono (le_max_left _ _) (hasMaxPauliWeight_oneHotLatticeOracle d N v))
    rw [show -(γ : ℂ) • tensorSumQubit d (oneHotPenFreeH L1) =
        ((-γ : ℝ) : ℂ) • tensorSumQubit d (oneHotPenFreeH L1) by simp]
    exact hasMaxPauliWeight_mono (le_max_right _ _)
      (hasMaxPauliWeight_smul (-γ)
        (hasMaxPauliWeight_tensorSumQubit d (hasMaxPauliWeight_oneHotPenFreeH L1)))
  exact ⟨hbd, hEmb, hwt⟩

/-! ### 3. Experimental Corner Setups and 3D Corner Oracles -/

/-- `4 × 4` IonQ unary spatial search with marked corner `(4, 1)` (`![3, 0]` in 0-based indexing,
`appendix.tex:1284-1294`): uses `(4 - 1) * 2 = 6` qubits and has Pauli weight at most `2` even
including the corner oracle `n̂₂ ⊗ (I - n̂₀)`. -/
theorem spatialSearch_4by4_unary_corner (γ : ℝ) :
    let v : Fin 2 → Fin 4 := ![3, 0]
    let L1 := graphNegLaplacian (SimpleGraph.pathGraph 4)
    let Q := -(γ : ℂ) • tensorSumQubit 2 (unaryQ L1) - unaryLatticeOracle 2 4 v
    let Hpen := tensorSumQubit 2 (unaryHpenShift 4)
    let Vd := kronIsometryPow 2 (unaryIsometry 4)
    (4 - 1) * 2 = 6 ∧
    unaryVertexOracle 4 (v 0) = numberOpAt 2 ∧
    unaryVertexOracle 4 (v 1) = 1 - numberOpAt 0 ∧
    HasMaxPauliWeight 2 (unaryLatticeOracle 2 4 v) ∧
    HasMaxPauliWeight 2 ((2 : ℂ) • Hpen + Q) ∧
    Vdᴴ * Q * Vd = spatialSearchHam (regLatticeGraph 2 4) γ v ∧
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
      η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - Vd * Vdᴴ) * Q * (Vd * Vdᴴ)‖ / g' ∧
      IsEmbeddingWith 6 η ε ((g' : ℂ) • Hpen + Q)
        (spatialSearchHam (regLatticeGraph 2 4) γ v) Vd U := by
  intro v L1 Q Hpen Vd
  have hmain := spatialSearch_unary_regLattice_isEmbedding (N := 4) (by omega) 2 γ v
  have hv0 : unaryVertexOracle 4 (v 0) = numberOpAt 2 := by
    rw [unaryVertexOracle_def]; simp [v]
  have hv1 : unaryVertexOracle 4 (v 1) = 1 - numberOpAt 0 := by
    rw [unaryVertexOracle_def]; simp [v]
  have hO_wt : HasMaxPauliWeight 2 (unaryLatticeOracle 2 4 v) := by
    rw [unaryLatticeOracle_def]
    simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] using
      hasMaxPauliWeight_tensorProdQubit (w := fun _ ↦ 1) fun k ↦
        hasMaxPauliWeight_unaryVertexOracle_endpoint (by fin_cases k <;> simp [v])
  have hQ_wt : HasMaxPauliWeight 2 ((2 : ℂ) • Hpen + Q) := by
    have hL_wt : HasMaxPauliWeight 2 (tensorSumQubit 2 (unaryQ L1)) :=
      hasMaxPauliWeight_tensorSumQubit 2
        (hasMaxPauliWeight_mono (by omega)
          (hasMaxPauliWeight_unaryQ_of_bound (chainNegLaplacian_isBandMatrix_one 4)))
    have hHp_wt : HasMaxPauliWeight 2 Hpen :=
      hasMaxPauliWeight_tensorSumQubit 2 (by
        rw [unaryHpenShift_def]; simp only [show 2 ≤ 4 by omega, ↓reduceIte]
        exact hasMaxPauliWeight_add (hasMaxPauliWeight_unaryHpen 4)
          (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2)))
    refine hasMaxPauliWeight_add (hasMaxPauliWeight_smul 2 hHp_wt) ?_
    rw [show Q = ((-γ : ℝ) : ℂ) • tensorSumQubit 2 (unaryQ L1) - unaryLatticeOracle 2 4 v by
      simp [Q]]
    exact hasMaxPauliWeight_sub (hasMaxPauliWeight_smul (-γ) hL_wt) hO_wt
  exact ⟨by decide, hv0, hv1, hO_wt, hQ_wt, hmain.2.1, hmain.2.2⟩

/-- `5 × 5` IonQ penalty-free one-hot spatial search with marked corner `(5, 1)` (`![4, 0]`,
`appendix.tex:1284-1302`): uses `5 * 2 = 10` qubits, has Pauli weight `≤ 2`, and gives an exact
`(10, 0, 0)`-embedding. -/
theorem spatialSearch_5by5_oneHotPenFree_corner (γ : ℝ) :
    let v : Fin 2 → Fin 5 := ![4, 0]
    let L1 := graphNegLaplacian (SimpleGraph.pathGraph 5)
    let H := -(γ : ℂ) • tensorSumQubit 2 (oneHotPenFreeH L1) - oneHotLatticeOracle 2 5 v
    let Vd := kronIsometryPow 2 (oneHotIsometry 5)
    5 * 2 = 10 ∧
    IsIonQModelOp (tensorSumQubit 2 (oneHotPenFreeH L1)) ∧
    HasMaxPauliWeight 2 H ∧
    IsEmbeddingWith 10 0 0 H (spatialSearchHam (regLatticeGraph 2 5) γ v) Vd 1 := by
  intro v L1 H Vd
  have hmain := spatialSearch_oneHotPenFree_regLattice 5 2 γ v
  simp only [max_self] at hmain
  exact ⟨rfl, isIonQModelOp_tensorSumQubit 2 (isIonQModelOp_oneHotPenFreeH _),
    hmain.2.2, hmain.2.1⟩

/-- 3D corner oracle for `(N, N, N)` (`appendix.tex:1344-1346`): both unary (`(N - 1) * 3` qubits,
`n̂_{N-1} ⊗ n̂_{N-1} ⊗ n̂_{N-1}`) and one-hot (`N * 3` qubits) are 3-local exact oracle embeddings.
-/
theorem spatialSearch_3D_corner_oracle {N : ℕ} (hN : 2 ≤ N) :
    let v : Fin 3 → Fin N := fun _ ↦ ⟨N - 1, by omega⟩
    (∀ k : Fin 3, unaryVertexOracle N (v k) = numberOpAt ⟨N - 2, by omega⟩) ∧
    HasMaxPauliWeight 3 (unaryLatticeOracle 3 N v) ∧
    IsEmbeddingWith ((N - 1) * 3) 0 0 (unaryLatticeOracle 3 N v) (markedProj v)
      (kronIsometryPow 3 (unaryIsometry N)) 1 ∧
    HasMaxPauliWeight 3 (oneHotLatticeOracle 3 N v) ∧
    IsEmbeddingWith (N * 3) 0 0 (oneHotLatticeOracle 3 N v) (markedProj v)
      (kronIsometryPow 3 (oneHotIsometry N)) 1 := by
  intro v
  have h1d : ∀ k : Fin 3, unaryVertexOracle N (v k) = numberOpAt ⟨N - 2, by omega⟩ := fun k ↦ by
    change unaryVertexOracle N ⟨N - 1, by omega⟩ = numberOpAt ⟨N - 2, by omega⟩
    rw [unaryVertexOracle_def]
    simp only [show ¬ N ≤ 1 by omega, ↓reduceDIte, show N - 1 ≠ 0 by omega]
  have hun_wt : HasMaxPauliWeight 3 (unaryLatticeOracle 3 N v) := by
    rw [unaryLatticeOracle_def]
    simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] using
      hasMaxPauliWeight_tensorProdQubit (w := fun _ ↦ 1) fun _ ↦
        hasMaxPauliWeight_unaryVertexOracle_endpoint (Or.inr rfl)
  have hun_emb : IsEmbeddingWith ((N - 1) * 3) 0 0 (unaryLatticeOracle 3 N v) (markedProj v)
      (kronIsometryPow 3 (unaryIsometry N)) 1 := by
    rw [unaryLatticeOracle_def]
    exact tensorProdQubit_isEmbeddingWith_markedProj fun k ↦
      unaryVertexOracle_isEmbeddingWith N (v k)
  have hoh_emb : IsEmbeddingWith (N * 3) 0 0 (oneHotLatticeOracle 3 N v) (markedProj v)
      (kronIsometryPow 3 (oneHotIsometry N)) 1 := by
    rw [oneHotLatticeOracle_def]
    exact tensorProdQubit_isEmbeddingWith_markedProj fun k ↦
      oneHotVertexOracle_isEmbeddingWith N (v k)
  exact ⟨h1d, hun_wt, hun_emb, hasMaxPauliWeight_oneHotLatticeOracle 3 N v, hoh_emb⟩

/-! ### 4. `4 × 4` Remark Erratum (`appendix.tex:1213`) -/

private lemma numberOpAt_kronCodePow_two {q N : ℕ} {code : Fin N → QubitBasis q}
    (v : Fin 2 → Fin N) (k : Fin (q * 2)) :
    (numberOpAt k) (kronCodePow 2 code v) (kronCodePow 2 code v) =
      if (if h : k.1 < q then code (v 0) ⟨k.1, h⟩
        else code (v 1) ⟨k.1 - q, by omega⟩) = 1 then 1 else 0 := by
  rw [numberOpAt_apply, kronCodePow_two_apply]
  simp only [true_and]

private lemma one_sub_numberOpAt_kronCodePow_two {q N : ℕ} {code : Fin N → QubitBasis q}
    (v : Fin 2 → Fin N) (k : Fin (q * 2)) :
    (1 - numberOpAt k) (kronCodePow 2 code v) (kronCodePow 2 code v) =
      if (if h : k.1 < q then code (v 0) ⟨k.1, h⟩
        else code (v 1) ⟨k.1 - q, by omega⟩) = 0 then 1 else 0 := by
  rw [one_sub_numberOpAt_eq_basisDiagProj, basisDiagProj_apply, kronCodePow_two_apply]
  simp only [true_and]

private lemma numberOpAt_diag_mul_apply {q : ℕ} (M₁ M₂ : QubitOp q)
    (h1 : ∀ σ τ, σ ≠ τ → M₁ σ τ = 0) (σ : QubitBasis q) :
    (M₁ * M₂) σ σ = M₁ σ σ * M₂ σ σ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [h1 σ ρ hρ.symm])
    (fun hm ↦ absurd (Finset.mem_univ σ) hm)]

private lemma numberOpAt_diag_off {q : ℕ} (j : Fin q) (σ τ : QubitBasis q) (h : σ ≠ τ) :
    (numberOpAt j) σ τ = 0 := by
  rw [numberOpAt_apply]; simp [h]

private lemma one_sub_numberOpAt_diag_off {q : ℕ} (j : Fin q) (σ τ : QubitBasis q) (h : σ ≠ τ) :
    (1 - numberOpAt j) σ τ = 0 := by
  rw [one_sub_numberOpAt_eq_basisDiagProj, basisDiagProj_apply]; simp [h]

private lemma diag_prod_off {q : ℕ} (M₁ M₂ : QubitOp q)
    (h1 : ∀ σ τ, σ ≠ τ → M₁ σ τ = 0) (h2 : ∀ σ τ, σ ≠ τ → M₂ σ τ = 0)
    (σ τ : QubitBasis q) (h : σ ≠ τ) : (M₁ * M₂) σ τ = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  by_cases hs : σ = ρ
  · subst hs; simp [h2 σ τ h]
  · simp [h1 σ ρ hs]

/-- Erratum witness and repair for `appendix.tex:1213`:
1. On the `4 × 4` lattice (`6` qubits), the printed operator `H₁' = n̂₀ n̂₁ n̂₅` for `v = (2, 4)`
   (`![1, 3]` in 0-based `Fin 4`) misses `(2, 4)` and instead marks both `(3, 4)` (`![2, 3]`) and
   `(4, 4)` (`![3, 3]`), giving subspace trace `2 ≠ 1`; the repaired 3-local operator
   `(1 - n̂₁) n̂₀ n̂₅` (`unaryLatticeOracle 2 4 ![1, 3]`) embeds `markedProj ![1, 3]` exactly.
2. The printed operator `H₂' = (I - n̂₁)(I - n̂₂)(I - n̂₄)(I - n̂₅)` for `v = (3, 3)` (`![2, 2]`)
   misses `(3, 3)` and marks all `4` vertices `{0, 1} × {0, 1}`, giving subspace trace `4 ≠ 1`;
   the repaired 4-local operator `(1 - n̂₂) n̂₁ (1 - n̂₅) n̂₄` (`unaryLatticeOracle 2 4 ![2, 2]`)
   embeds `markedProj ![2, 2]` exactly. -/
theorem spatialSearch_4by4_remark_erratum :
    let V := kronIsometryPow 2 (unaryIsometry 4)
    let H₁_print : QubitOp 6 := numberOpAt 0 * numberOpAt 1 * numberOpAt 5
    let H₂_print : QubitOp 6 :=
      (1 - numberOpAt 1) * (1 - numberOpAt 2) * (1 - numberOpAt 4) * (1 - numberOpAt 5)
    let H₁_rep : QubitOp 6 := (1 - numberOpAt 1) * numberOpAt 0 * numberOpAt 5
    let H₂_rep : QubitOp 6 := (1 - numberOpAt 2) * numberOpAt 1 * (1 - numberOpAt 5) * numberOpAt 4
    ((Vᴴ * H₁_print * V).trace = 2 ∧
      (Vᴴ * H₁_print * V) ![1, 3] ![1, 3] = 0 ∧
      (Vᴴ * H₁_print * V) ![2, 3] ![2, 3] = 1 ∧
      (Vᴴ * H₁_print * V) ![3, 3] ![3, 3] = 1 ∧
      Vᴴ * H₁_print * V ≠ markedProj ![1, 3]) ∧
    ((Vᴴ * H₂_print * V).trace = 4 ∧
      (Vᴴ * H₂_print * V) ![2, 2] ![2, 2] = 0 ∧
      (Vᴴ * H₂_print * V) ![0, 0] ![0, 0] = 1 ∧
      Vᴴ * H₂_print * V ≠ markedProj ![2, 2]) ∧
    (H₁_rep = unaryLatticeOracle 2 4 ![1, 3] ∧
      IsEmbeddingWith 6 0 0 H₁_rep (markedProj ![1, 3]) V 1 ∧
      HasMaxPauliWeight 3 H₁_rep) ∧
    (H₂_rep = unaryLatticeOracle 2 4 ![2, 2] ∧
      IsEmbeddingWith 6 0 0 H₂_rep (markedProj ![2, 2]) V 1 ∧
      HasMaxPauliWeight 4 H₂_rep) := by
  intro V H₁_print H₂_print H₁_rep H₂_rep
  have hV : V = basisLift (kronCodePow 2 (unaryCode 4)) := by
    dsimp only [V]; rw [unaryIsometry_def, kronIsometryPow_basisLift]
  have hP1 : ∀ v : Fin 2 → Fin 4, (Vᴴ * H₁_print * V) v v =
      (if unaryCode 4 (v 0) 0 = 1 then 1 else 0) *
      (if unaryCode 4 (v 0) 1 = 1 then 1 else 0) *
      (if unaryCode 4 (v 1) 2 = 1 then 1 else 0) := fun v ↦ by
    rw [hV, basisLift_conjTranspose_mul_mul]
    simp only [H₁_print]
    rw [numberOpAt_diag_mul_apply _ _ (diag_prod_off _ _ (numberOpAt_diag_off 0)
        (numberOpAt_diag_off 1)),
      numberOpAt_diag_mul_apply _ _ (numberOpAt_diag_off 0),
      numberOpAt_kronCodePow_two (q := 3) v 0, numberOpAt_kronCodePow_two (q := 3) v 1,
      numberOpAt_kronCodePow_two (q := 3) v 5]
    simp
  have hP2 : ∀ v : Fin 2 → Fin 4, (Vᴴ * H₂_print * V) v v =
      (if unaryCode 4 (v 0) 1 = 0 then 1 else 0) *
      (if unaryCode 4 (v 0) 2 = 0 then 1 else 0) *
      (if unaryCode 4 (v 1) 1 = 0 then 1 else 0) *
      (if unaryCode 4 (v 1) 2 = 0 then 1 else 0) := fun v ↦ by
    rw [hV, basisLift_conjTranspose_mul_mul]
    simp only [H₂_print]
    rw [numberOpAt_diag_mul_apply _ _ (diag_prod_off _ _ (diag_prod_off _ _
        (one_sub_numberOpAt_diag_off 1) (one_sub_numberOpAt_diag_off 2))
        (one_sub_numberOpAt_diag_off 4)),
      numberOpAt_diag_mul_apply _ _ (diag_prod_off _ _ (one_sub_numberOpAt_diag_off 1)
        (one_sub_numberOpAt_diag_off 2)),
      numberOpAt_diag_mul_apply _ _ (one_sub_numberOpAt_diag_off 1),
      one_sub_numberOpAt_kronCodePow_two (q := 3) v 1,
      one_sub_numberOpAt_kronCodePow_two (q := 3) v 2,
      one_sub_numberOpAt_kronCodePow_two (q := 3) v 4,
      one_sub_numberOpAt_kronCodePow_two (q := 3) v 5]
    simp
  let e24 : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ Prod.ext rfl rfl }
  have hf_eta : ∀ f : Fin 2 → Fin 4, f = ![f 0, f 1] := fun f ↦
    funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have htr1 : (Vᴴ * H₁_print * V).trace = 2 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_equiv e24 _ (fun p ↦ (Vᴴ * H₁_print * V) ![p.1, p.2] ![p.1, p.2])
      (fun f ↦ by
        rw [show (e24 f).1 = f 0 from rfl, show (e24 f).2 = f 1 from rfl]
        conv_lhs => rw [hf_eta f])]
    rw [Fintype.sum_prod_type]
    simp only [hP1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_four, unaryCode_apply]
    norm_num
  have htr2 : (Vᴴ * H₂_print * V).trace = 4 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_equiv e24 _ (fun p ↦ (Vᴴ * H₂_print * V) ![p.1, p.2] ![p.1, p.2])
      (fun f ↦ by
        rw [show (e24 f).1 = f 0 from rfl, show (e24 f).2 = f 1 from rfl]
        conv_lhs => rw [hf_eta f])]
    rw [Fintype.sum_prod_type]
    simp only [hP2, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_four, unaryCode_apply]
    norm_num
  have hv13 : (Vᴴ * H₁_print * V) ![1, 3] ![1, 3] = 0 := by
    rw [hP1]; simp [unaryCode_apply]
  have hv23 : (Vᴴ * H₁_print * V) ![2, 3] ![2, 3] = 1 := by
    rw [hP1]; simp [unaryCode_apply]
  have hv33 : (Vᴴ * H₁_print * V) ![3, 3] ![3, 3] = 1 := by
    rw [hP1]; simp [unaryCode_apply]
  have hne1 : Vᴴ * H₁_print * V ≠ markedProj ![1, 3] := fun h ↦ by
    have h0 := congr_fun₂ h ![1, 3] ![1, 3]
    rw [hv13, markedProj_apply] at h0; simp at h0
  have hv22 : (Vᴴ * H₂_print * V) ![2, 2] ![2, 2] = 0 := by
    rw [hP2]; simp [unaryCode_apply]
  have hv00 : (Vᴴ * H₂_print * V) ![0, 0] ![0, 0] = 1 := by
    rw [hP2]; simp [unaryCode_apply]
  have hne2 : Vᴴ * H₂_print * V ≠ markedProj ![2, 2] := fun h ↦ by
    have h0 := congr_fun₂ h ![2, 2] ![2, 2]
    rw [hv22, markedProj_apply] at h0; simp at h0
  have h1k : ∀ M : QubitOp 3, kronQubit (1 : QubitOp 0) M = M := fun M ↦ by
    ext σ τ
    rw [kronQubit_apply]
    have hs : (finSplitEquiv 0 3 σ).1 = (finSplitEquiv 0 3 τ).1 := Subsingleton.elim _ _
    rw [hs, Matrix.one_apply_eq, one_mul]
    congr 1 <;> ext i <;> rw [finSplitEquiv_snd] <;> exact congrArg _ (Fin.ext (Nat.zero_add i.1))
  have h1eq : H₁_rep = unaryLatticeOracle 2 4 ![1, 3] := by
    rw [unaryLatticeOracle_def, tensorProdQubit_succ, tensorProdQubit_succ, tensorProdQubit_zero,
      h1k]
    change H₁_rep = kronQubit (unaryVertexOracle 4 1) (unaryVertexOracle 4 3)
    have ha0 : unaryVertexOracle 4 1 = (1 - numberOpAt (1 : Fin 3)) * numberOpAt 0 := by
      rw [unaryVertexOracle_def]; simp
    have ha1 : unaryVertexOracle 4 3 = numberOpAt (2 : Fin 3) := by
      rw [unaryVertexOracle_def]; simp
    rw [ha0, ha1]
    calc H₁_rep
        = (kronQubit (1 - numberOpAt (1 : Fin 3)) (1 : QubitOp 3) *
              kronQubit (numberOpAt (0 : Fin 3)) (1 : QubitOp 3)) *
            kronQubit (1 : QubitOp 3) (numberOpAt (2 : Fin 3)) := by
          rw [kronQubit_sub_left, kronQubit_one_one, numberOpAt_kron_one, numberOpAt_kron_one,
            one_kron_numberOpAt]; rfl
      _ = kronQubit ((1 - numberOpAt (1 : Fin 3)) * numberOpAt 0) (numberOpAt (2 : Fin 3)) := by
          rw [kronQubit_mul, Matrix.mul_one, kronQubit_mul, Matrix.mul_one, Matrix.one_mul]
  have h2eq : H₂_rep = unaryLatticeOracle 2 4 ![2, 2] := by
    rw [unaryLatticeOracle_def, tensorProdQubit_succ, tensorProdQubit_succ, tensorProdQubit_zero,
      h1k]
    change H₂_rep = kronQubit (unaryVertexOracle 4 2) (unaryVertexOracle 4 2)
    have ha0 : unaryVertexOracle 4 2 = (1 - numberOpAt (2 : Fin 3)) * numberOpAt 1 := by
      rw [unaryVertexOracle_def]; simp
    rw [ha0]
    calc H₂_rep
        = (kronQubit (1 - numberOpAt (2 : Fin 3)) (1 : QubitOp 3) *
              kronQubit (numberOpAt (1 : Fin 3)) (1 : QubitOp 3)) *
            (kronQubit (1 : QubitOp 3) (1 - numberOpAt (2 : Fin 3)) *
              kronQubit (1 : QubitOp 3) (numberOpAt (1 : Fin 3))) := by
          rw [kronQubit_sub_left, kronQubit_sub_right, kronQubit_one_one,
            numberOpAt_kron_one, numberOpAt_kron_one, one_kron_numberOpAt, one_kron_numberOpAt]
          dsimp only [H₂_rep]; rw [Matrix.mul_assoc]; rfl
      _ = kronQubit ((1 - numberOpAt (2 : Fin 3)) * numberOpAt 1)
            ((1 - numberOpAt (2 : Fin 3)) * numberOpAt 1) := by
          rw [kronQubit_mul, Matrix.mul_one]
          conv_lhs => arg 2; rw [kronQubit_mul, Matrix.one_mul]
          rw [kronQubit_mul, Matrix.mul_one, Matrix.one_mul]
  have hwt1 : HasMaxPauliWeight 3 H₁_rep :=
    hasZWeight_to_maxPauliWeight (hasZWeight_mul_one (hasZWeight_mul_one
      (hasZWeight_one_sub_numberOpAt (1 : Fin 6)) (hasZWeight_numberOpAt (0 : Fin 6)))
      (hasZWeight_numberOpAt (5 : Fin 6)))
  have hwt2 : HasMaxPauliWeight 4 H₂_rep :=
    hasZWeight_to_maxPauliWeight (hasZWeight_mul_one (hasZWeight_mul_one (hasZWeight_mul_one
      (hasZWeight_one_sub_numberOpAt (2 : Fin 6)) (hasZWeight_numberOpAt (1 : Fin 6)))
      (hasZWeight_one_sub_numberOpAt (5 : Fin 6))) (hasZWeight_numberOpAt (4 : Fin 6)))
  have hemb1 : IsEmbeddingWith 6 0 0 H₁_rep (markedProj ![1, 3]) V 1 := by
    rw [h1eq, unaryLatticeOracle_def]
    exact tensorProdQubit_isEmbeddingWith_markedProj fun k ↦
      unaryVertexOracle_isEmbeddingWith 4 (![1, 3] k)
  have hemb2 : IsEmbeddingWith 6 0 0 H₂_rep (markedProj ![2, 2]) V 1 := by
    rw [h2eq, unaryLatticeOracle_def]
    exact tensorProdQubit_isEmbeddingWith_markedProj fun k ↦
      unaryVertexOracle_isEmbeddingWith 4 (![2, 2] k)
  exact ⟨⟨htr1, hv13, hv23, hv33, hne1⟩, ⟨htr2, hv22, hv00, hne2⟩,
    ⟨h1eq, hemb1, hwt1⟩, ⟨h2eq, hemb2, hwt2⟩⟩

/-! ### 5. Periodic-Lattice Circulant Unary Oracles and 6-Cycle Table (`appendix.tex:1217-1229`) -/

/-- 1D circulant-unary vertex oracle (`appendix.tex:1229`) on `m ≥ 2` qubits for `v : Fin (2 * m)`:
each codeword is uniquely identified by two adjacent (or boundary) qubits. -/
def circUnaryVertexOracle {m : ℕ} (hm : 2 ≤ m) (v : Fin (2 * m)) : QubitOp m :=
  if hv0 : v.1 = 0 then (1 - numberOpAt ⟨0, by omega⟩) * (1 - numberOpAt ⟨m - 1, by omega⟩)
  else if hvm : v.1 < m then
    numberOpAt ⟨v.1 - 1, by omega⟩ * (1 - numberOpAt ⟨v.1, by omega⟩)
  else if hvh : v.1 = m then
    numberOpAt ⟨0, by omega⟩ * numberOpAt ⟨m - 1, by omega⟩
  else (1 - numberOpAt ⟨v.1 - m - 1, by omega⟩) * numberOpAt ⟨v.1 - m, by omega⟩

private lemma circUnaryVertexOracle_eq_basisDiagProj {m : ℕ} (hm : 2 ≤ m) (v : Fin (2 * m)) :
    ∃ (p : QubitBasis m → Prop) (_ : DecidablePred p),
      circUnaryVertexOracle hm v = basisDiagProj p ∧
        (∀ i : Fin (2 * m), p (circUnaryCode m i) ↔ i = v) := by
  have hv2 := v.2
  unfold circUnaryVertexOracle
  split_ifs with hv0 hvm hvh
  · refine ⟨fun σ ↦ σ ⟨0, by omega⟩ = 0 ∧ σ ⟨m - 1, by omega⟩ = 0, inferInstance, ?_, fun i ↦ ?_⟩
    · rw [one_sub_numberOpAt_eq_basisDiagProj, one_sub_numberOpAt_eq_basisDiagProj,
        basisDiagProj_mul]
    · have hi2 := i.2
      simp only [circUnaryCode_apply]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
  · refine ⟨fun σ ↦ σ ⟨v.1 - 1, by omega⟩ = 1 ∧ σ ⟨v.1, by omega⟩ = 0, inferInstance, ?_,
        fun i ↦ ?_⟩
    · rw [numberOpAt_eq_basisDiagProj, one_sub_numberOpAt_eq_basisDiagProj, basisDiagProj_mul]
    · have hi2 := i.2
      simp only [circUnaryCode_apply]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
  · refine ⟨fun σ ↦ σ ⟨0, by omega⟩ = 1 ∧ σ ⟨m - 1, by omega⟩ = 1, inferInstance, ?_, fun i ↦ ?_⟩
    · rw [numberOpAt_eq_basisDiagProj, numberOpAt_eq_basisDiagProj, basisDiagProj_mul]
    · have hi2 := i.2
      simp only [circUnaryCode_apply]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
  · refine ⟨fun σ ↦ σ ⟨v.1 - m - 1, by omega⟩ = 0 ∧ σ ⟨v.1 - m, by omega⟩ = 1, inferInstance, ?_,
        fun i ↦ ?_⟩
    · rw [one_sub_numberOpAt_eq_basisDiagProj, numberOpAt_eq_basisDiagProj, basisDiagProj_mul]
    · have hi2 := i.2
      simp only [circUnaryCode_apply]
      split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem circUnaryVertexOracle_isEmbeddingWith {m : ℕ} (hm : 2 ≤ m) (v : Fin (2 * m)) :
    IsEmbeddingWith m 0 0 (circUnaryVertexOracle hm v) (markedProj v) (circUnaryIsometry m) 1 := by
  obtain ⟨p, inst, hEq, hp⟩ := circUnaryVertexOracle_eq_basisDiagProj hm v
  rw [hEq, circUnaryIsometry_def]
  exact @basisDiagProj_isEmbeddingWith m (Fin (2 * m)) _ _ (circUnaryCode m)
    (circUnaryCode_injective m) p inst v hp

theorem hasMaxPauliWeight_circUnaryVertexOracle {m : ℕ} (hm : 2 ≤ m) (v : Fin (2 * m)) :
    HasMaxPauliWeight 2 (circUnaryVertexOracle hm v) := by
  have hv2 := v.2
  unfold circUnaryVertexOracle
  split_ifs with hv0 hvm hvh
  · exact hasZWeight_to_maxPauliWeight
      (hasZWeight_mul_one (hasZWeight_one_sub_numberOpAt (⟨0, by omega⟩ : Fin m))
        (hasZWeight_one_sub_numberOpAt (⟨m - 1, by omega⟩ : Fin m)))
  · exact hasZWeight_to_maxPauliWeight
      (hasZWeight_mul_one (hasZWeight_numberOpAt (⟨v.1 - 1, by omega⟩ : Fin m))
        (hasZWeight_one_sub_numberOpAt (⟨v.1, by omega⟩ : Fin m)))
  · exact hasZWeight_to_maxPauliWeight
      (hasZWeight_mul_one (hasZWeight_numberOpAt (⟨0, by omega⟩ : Fin m))
        (hasZWeight_numberOpAt (⟨m - 1, by omega⟩ : Fin m)))
  · exact hasZWeight_to_maxPauliWeight
      (hasZWeight_mul_one (hasZWeight_one_sub_numberOpAt (⟨v.1 - m - 1, by omega⟩ : Fin m))
        (hasZWeight_numberOpAt (⟨v.1 - m, by omega⟩ : Fin m)))

/-- `d`-dimensional periodic-lattice circulant-unary oracle (`appendix.tex:1229`). -/
def circUnaryLatticeOracle {m : ℕ} (hm : 2 ≤ m) (d : ℕ) (v : Fin d → Fin (2 * m)) :
    QubitOp (m * d) :=
  tensorProdQubit d (fun k ↦ circUnaryVertexOracle hm (v k))

theorem hasMaxPauliWeight_circUnaryLatticeOracle {m : ℕ} (hm : 2 ≤ m) (d : ℕ)
    (v : Fin d → Fin (2 * m)) :
    HasMaxPauliWeight (2 * d) (circUnaryLatticeOracle hm d v) := by
  have hsum : (∑ _ : Fin d, 2) = 2 * d := by simp [mul_comm]
  rw [circUnaryLatticeOracle, ← hsum]
  exact hasMaxPauliWeight_tensorProdQubit fun k ↦ hasMaxPauliWeight_circUnaryVertexOracle hm (v k)

private lemma tensorSumQubit_diag_gap {q : ℕ} {ι : Type*} [Nonempty ι]
    {code : ι → QubitBasis q} (Hpen : QubitOp q) (hdiag : ∀ σ τ, σ ≠ τ → Hpen σ τ = 0)
    (hreal : ∀ σ, (Hpen σ σ).im = 0) (hzero : ∀ i, Hpen (code i) (code i) = 0)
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
  have kd : ∀ {q₁ q₂ : ℕ} (A : QubitOp q₁) (B : QubitOp q₂),
      (∀ σ τ, σ ≠ τ → A σ τ = 0) → (∀ σ τ, σ ≠ τ → B σ τ = 0) → ∀ σ τ, kronQubit A B σ τ =
        if σ = τ then A (finSplitEquiv q₁ q₂ σ).1 (finSplitEquiv q₁ q₂ σ).1 *
          B (finSplitEquiv q₁ q₂ σ).2 (finSplitEquiv q₁ q₂ σ).2 else 0 :=
    fun A B hA hB σ τ ↦ by
      rw [kronQubit_apply]
      by_cases hst : σ = τ
      · subst hst; simp
      · simp only [hst, ↓reduceIte]
        by_cases h1 : (finSplitEquiv _ _ σ).1 = (finSplitEquiv _ _ τ).1
        · have h2 : (finSplitEquiv _ _ σ).2 ≠ (finSplitEquiv _ _ τ).2 := fun he ↦
            hst ((finSplitEquiv _ _).injective (Prod.ext h1 he))
          simp [hB _ _ h2]
        · simp [hA _ _ h1]
  induction d with
  | zero =>
    have : Subsingleton (QubitBasis (q * 0)) :=
      ⟨fun a b ↦ funext fun k ↦ Fin.elim0 (Fin.cast (Nat.mul_zero q) k)⟩
    refine ⟨fun σ τ h ↦ absurd (Subsingleton.elim σ τ) h,
      fun _ ↦ by rw [tensorSumQubit_zero]; simp, fun _ ↦ by rw [tensorSumQubit_zero]; simp,
      fun _ ↦ by rw [tensorSumQubit_zero]; simp, fun σ hm ↦ ?_⟩
    exfalso; obtain ⟨i⟩ := ‹Nonempty ι›; exact hm ⟨fun _ ↦ i, Subsingleton.elim _ _⟩
  | succ k ih =>
    rcases ih with ⟨ihd, ihr, ihz, ihnn, ihg⟩
    have hsum : ∀ σ τ, tensorSumQubit (k + 1) Hpen σ τ =
        if σ = τ then tensorSumQubit k Hpen (finSplitEquiv (q * k) q σ).1
          (finSplitEquiv (q * k) q σ).1 + Hpen (finSplitEquiv (q * k) q σ).2
          (finSplitEquiv (q * k) q σ).2 else 0 := fun σ τ ↦ by
      rw [tensorSumQubit_succ, Matrix.add_apply,
        kd _ _ ihd (fun _ _ h ↦ by simp [h]), kd _ _ (fun _ _ h ↦ by simp [h]) hdiag]
      split_ifs <;> simp
    refine ⟨fun σ τ h ↦ by rw [hsum]; simp [h], fun σ ↦ by rw [hsum]; simp [ihr _, hreal _],
      fun v ↦ ?_, fun σ ↦ by rw [hsum]; simp [add_nonneg (ihnn _) (hnn0 _)], fun σ hm ↦ ?_⟩
    · rw [hsum]; simp only [↓reduceIte]
      rw [kronCodePow_succ, Equiv.apply_symm_apply, ihz _, hzero _, add_zero]
    · rw [hsum]; simp only [↓reduceIte, Complex.add_re]
      by_cases h1 : (finSplitEquiv (q * k) q σ).1 ∈ Set.range (kronCodePow k code)
      · by_cases h2 : (finSplitEquiv (q * k) q σ).2 ∈ Set.range code
        · exfalso; rcases h1 with ⟨v1, hv1⟩; rcases h2 with ⟨v2, hv2⟩
          refine hm ⟨Fin.snoc v1 v2, ?_⟩
          rw [kronCodePow_succ, Fin.init_snoc, Fin.snoc_last, hv1, hv2, Prod.mk.eta,
            Equiv.symm_apply_apply]
        · linarith [ihnn (finSplitEquiv (q * k) q σ).1, hgap _ h2]
      · linarith [ihg _ h1, hnn0 (finSplitEquiv (q * k) q σ).2]

private lemma isIsometry_kronIsometryPow' {q : ℕ} {ι : Type*} [DecidableEq ι]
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

private lemma tensorSumQubit_compress_eq_prdLattice_adj {q N : ℕ}
    {V : Matrix (QubitBasis q) (Fin N) ℂ} (hV : IsIsometry V) {H : QubitOp q}
    (hcomp : Vᴴ * H * V = (SimpleGraph.cycleGraph N).adjMatrix ℂ) (d : ℕ) :
    (kronIsometryPow d V)ᴴ * tensorSumQubit d H * kronIsometryPow d V =
      (prdLatticeGraph d N).adjMatrix ℂ := by
  induction d with
  | zero =>
    rw [tensorSumQubit_zero, Matrix.mul_zero, Matrix.zero_mul]
    ext u v
    rw [SimpleGraph.adjMatrix_apply, Subsingleton.elim u v]
    simp
  | succ k ih =>
    rw [tensorSumQubit_succ, kronIsometryPow_succ]
    let e := finFunSnocEquiv k (Fin N)
    let Vk := kronIsometryPow k V
    have hVk : IsIsometry Vk := isIsometry_kronIsometryPow' hV k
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
    have hrow := congr_fun₂ (adjMatrix_prdLattice_succ k N) (e u) (e v)
    simp only [Matrix.submatrix_apply, Matrix.add_apply] at hrow
    have heu : (finFunSnocEquiv k (Fin N)).symm (e u) = u := Equiv.symm_apply_apply _ u
    have hev : (finFunSnocEquiv k (Fin N)).symm (e v) = v := Equiv.symm_apply_apply _ v
    rw [heu, hev] at hrow
    exact hrow.symm

/-- Perturbative 2D periodic-lattice spatial search using the 4-local circulant-unary oracle
(`appendix.tex:1229`, `m ≥ 3`): `Q` has Pauli weight `≤ 4` (cannot be realized on QuEra). -/
theorem spatialSearch_circUnary_prdLattice_2d {m : ℕ} (hm : 3 ≤ m) (γ : ℝ)
    (v : Fin 2 → Fin (2 * m)) :
    let hm2 : 2 ≤ m := by omega
    let Hpen := tensorSumQubit 2 (circUnaryHpenShift m)
    let Q := -(γ : ℂ) • (tensorSumQubit 2 (circUnaryQ m) - (4 : ℂ) • 1) -
      circUnaryLatticeOracle hm2 2 v
    let Vd := kronIsometryPow 2 (circUnaryIsometry m)
    HasMaxPauliWeight 4 ((1 : ℂ) • Hpen + Q) ∧
    Vdᴴ * Q * Vd = spatialSearchHam (prdLatticeGraph 2 (2 * m)) γ v ∧
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
      η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - Vd * Vdᴴ) * Q * (Vd * Vdᴴ)‖ / g' ∧
      IsEmbeddingWith (m * 2) η ε ((g' : ℂ) • Hpen + Q)
        (spatialSearchHam (prdLatticeGraph 2 (2 * m)) γ v) Vd U := by
  intro hm2 Hpen Q Vd
  have hQ_wt : HasMaxPauliWeight 4 (circUnaryLatticeOracle hm2 2 v) :=
    hasMaxPauliWeight_circUnaryLatticeOracle hm2 2 v
  have hAdj_wt : HasMaxPauliWeight 1 (tensorSumQubit 2 (circUnaryQ m)) :=
    hasMaxPauliWeight_tensorSumQubit 2 (hasMaxPauliWeight_circUnaryQ m)
  have hHp_wt : HasMaxPauliWeight 2 Hpen :=
    hasMaxPauliWeight_tensorSumQubit 2 (by
      rw [circUnaryHpenShift_def]; simp only [hm, ↓reduceIte]
      exact hasMaxPauliWeight_add (hasMaxPauliWeight_circUnaryHpen m)
        (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2)))
  have hTot_wt : HasMaxPauliWeight 4 ((1 : ℂ) • Hpen + Q) := by
    refine hasMaxPauliWeight_add
      (hasMaxPauliWeight_mono (show 2 ≤ 4 by decide) (by simpa using hHp_wt)) ?_
    rw [show Q = ((-γ : ℝ) : ℂ) • (tensorSumQubit 2 (circUnaryQ m) - (4 : ℂ) • 1) -
        circUnaryLatticeOracle hm2 2 v by simp [Q]]
    exact hasMaxPauliWeight_sub (hasMaxPauliWeight_mono (show 1 ≤ 4 by decide)
      (hasMaxPauliWeight_smul (-γ) (hasMaxPauliWeight_sub hAdj_wt
        (hasMaxPauliWeight_smul 4 (hasMaxPauliWeight_one 1))))) hQ_wt
  have hV_iso : IsIsometry Vd := by
    rw [show Vd = basisLift (kronCodePow 2 (circUnaryCode m)) by
      dsimp only [Vd]; rw [circUnaryIsometry_def, kronIsometryPow_basisLift]]
    exact isIsometry_basisLift (kronCodePow_injective (circUnaryCode_injective m) 2)
  have hAdj_comp : Vdᴴ * tensorSumQubit 2 (circUnaryQ m) * Vd =
      (prdLatticeGraph 2 (2 * m)).adjMatrix ℂ :=
    tensorSumQubit_compress_eq_prdLattice_adj (isIsometry_circUnaryIsometry m)
      (circUnaryQ_compress_eq hm2) 2
  have hO_emb : IsEmbeddingWith (m * 2) 0 0 (circUnaryLatticeOracle hm2 2 v) (markedProj v) Vd 1 :=
    tensorProdQubit_isEmbeddingWith_markedProj fun k ↦
      circUnaryVertexOracle_isEmbeddingWith hm2 (v k)
  have hO_comp : Vdᴴ * circUnaryLatticeOracle hm2 2 v * Vd = markedProj v :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hO_emb.2.2.2.2))
  have hV_comp : Vdᴴ * Q * Vd = spatialSearchHam (prdLatticeGraph 2 (2 * m)) γ v := by
    rw [show Q = -(γ : ℂ) • (tensorSumQubit 2 (circUnaryQ m) - (4 : ℂ) • 1) -
        circUnaryLatticeOracle hm2 2 v from rfl]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hV_iso.eq, hAdj_comp, hO_comp]
    rw [spatialSearchHam_def, prdLattice_graphNegLaplacian_eq_adjMatrix_sub (d := 2) (by omega)]
    simp only [Nat.cast_ofNat, smul_sub, smul_smul]; norm_num
  have hQ_herm : Q.IsHermitian := by
    have hAdj_h : (tensorSumQubit 2 (circUnaryQ m)).IsHermitian := by
      have h_ind : ∀ d : ℕ, (tensorSumQubit d (circUnaryQ m)).IsHermitian := fun d ↦ by
        induction d with
        | zero => rw [tensorSumQubit_zero]; exact Matrix.isHermitian_zero
        | succ k ih =>
          rw [tensorSumQubit_succ]
          exact Matrix.IsHermitian.add (isHermitian_kronQubit ih Matrix.isHermitian_one)
            (isHermitian_kronQubit Matrix.isHermitian_one (isHermitian_circUnaryQ m))
      exact h_ind 2
    have hO_h : (circUnaryLatticeOracle hm2 2 v).IsHermitian := by
      have h_ind : ∀ (d : ℕ) (f : Fin d → QubitOp m),
          (∀ k, (f k).IsHermitian) → (tensorProdQubit d f).IsHermitian := fun d f hf ↦ by
        induction d with
        | zero => rw [tensorProdQubit_zero]; exact Matrix.isHermitian_one
        | succ k ih =>
          rw [tensorProdQubit_succ]
          exact isHermitian_kronQubit (ih _ fun i ↦ hf i.castSucc) (hf _)
      exact h_ind 2 _ fun k ↦ by
        obtain ⟨p, _, hpEq, _⟩ := circUnaryVertexOracle_eq_basisDiagProj hm2 (v k)
        rw [hpEq]; exact isHermitian_basisDiagProj p
    have hSub_h : (tensorSumQubit 2 (circUnaryQ m) - (4 : ℂ) • 1).IsHermitian :=
      Matrix.IsHermitian.sub hAdj_h (isHermitian_smul_real' Matrix.isHermitian_one 4)
    rw [show Q = ((-γ : ℝ) : ℂ) • (tensorSumQubit 2 (circUnaryQ m) - (4 : ℂ) • 1) -
        circUnaryLatticeOracle hm2 2 v by simp [Q]]
    exact Matrix.IsHermitian.sub (isHermitian_smul_real' hSub_h (-γ)) hO_h
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hexc : ∀ σ : QubitBasis m, σ ∉ Set.range (circUnaryCode m) →
      -(m - 2 : ℝ) + 4 ≤ (circUnaryHpen m σ σ).re ∧ (circUnaryHpen m σ σ).im = 0 :=
    fun _ hσ ↦ circUnaryHpen_excited_energy_ge hm2 hσ
  have hp := tensorSumQubit_diag_gap (code := circUnaryCode m) (circUnaryHpenShift m)
    (fun σ τ h ↦ by simp [circUnaryHpenShift_def, hm, circUnaryHpen_apply hm2, h])
    (fun σ ↦ by
      by_cases hmσ : σ ∈ Set.range (circUnaryCode m)
      · rcases hmσ with ⟨i, rfl⟩
        simp [circUnaryHpenShift_def, hm, circUnaryHpen_ground_energy hm2 i]
      · simp [circUnaryHpenShift_def, hm, (hexc σ hmσ).2])
    (fun i ↦ by simp [circUnaryHpenShift_def, hm, circUnaryHpen_ground_energy hm2 i])
    (show (0 : ℝ) ≤ 4 by norm_num)
    (fun σ hmσ ↦ by
      simp only [circUnaryHpenShift_def, hm, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
      linarith [(hexc σ hmσ).1]) 2
  have hV_eq : Vd = basisLift (kronCodePow 2 (circUnaryCode m)) := by
    dsimp only [Vd]; rw [circUnaryIsometry_def, kronIsometryPow_basisLift]
  have hd := diagonal_penalty_data_of_basisLift
    (kronCodePow_injective (circUnaryCode_injective m) 2)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2
  rw [← hV_eq] at hd
  exact ⟨hTot_wt, hV_comp,
    pert_asymp_exists hV_iso hQ_herm hd.1 hd.2.1 hV_comp (by norm_num) hd.2.2⟩

/-! ### 6. Six-Node Cycle Table and Caption Erratum (`appendix.tex:1218-1228`) -/

/-- Six 3-bit codewords printed in the cycle-graph table (`appendix.tex:1224`):
`g₁ = 010, g₂ = 110, g₃ = 100, g₄ = 101, g₅ = 001, g₆ = 011` (MSB-to-LSB bit ordering). -/
def cycle6TableCode : Fin 6 → QubitBasis 3 :=
  ![codeBits 3 0b010, codeBits 3 0b110, codeBits 3 0b100,
    codeBits 3 0b101, codeBits 3 0b001, codeBits 3 0b011]

theorem cycle6TableCode_def :
    cycle6TableCode = ![codeBits 3 0b010, codeBits 3 0b110, codeBits 3 0b100,
      codeBits 3 0b101, codeBits 3 0b001, codeBits 3 0b011] := by
  unfold cycle6TableCode; rfl

private lemma cycle6TableCode_eval (j : Fin 6) (i : Fin 3) :
    cycle6TableCode j i =
      (![![0, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 1], ![1, 0, 0], ![1, 1, 0]] :
        Fin 6 → QubitBasis 3) j i := by
  rw [cycle6TableCode_def]
  fin_cases j <;> fin_cases i <;> dsimp <;> rw [codeBits_apply] <;> decide

/-- Exact equivalence between `cycle6TableCode` and the bit-reversed `circUnaryCode 3` shifted by
the gauge mask `010` (`appendix.tex:1224`). -/
theorem cycle6TableCode_eq_shift (j : Fin 6) :
    cycle6TableCode j = (fun i ↦ circUnaryCode 3 j i.rev) + codeBits 3 0b010 := by
  ext i
  rw [cycle6TableCode_eval, Pi.add_apply, circUnaryCode_apply, codeBits_apply]
  fin_cases j <;> fin_cases i <;> decide

theorem cycle6TableCode_injective : Function.Injective cycle6TableCode := by
  intro j k h
  have h' : ∀ i : Fin 3, cycle6TableCode j i = cycle6TableCode k i := congrFun h
  clear h
  simp only [cycle6TableCode_eval] at h'
  revert j k h'
  decide

/-- Every vertex of the 6-cycle table (`appendix.tex:1229`) is uniquely distinguished by 2 bits. -/
theorem cycle6TableCode_twoBit_distinguishing :
    ∀ v : Fin 6, ∃ (i₁ i₂ : Fin 3) (b₁ b₂ : ZMod 2), i₁ ≠ i₂ ∧
      ∀ j : Fin 6, (cycle6TableCode j i₁ = b₁ ∧ cycle6TableCode j i₂ = b₂) ↔ j = v := by
  intro v
  fin_cases v
  · exact ⟨2, 0, 0, 0, by decide, fun j ↦ by
      simp only [cycle6TableCode_eval]; revert j; decide⟩
  · exact ⟨2, 1, 1, 1, by decide, fun j ↦ by
      simp only [cycle6TableCode_eval]; revert j; decide⟩
  · exact ⟨1, 0, 0, 0, by decide, fun j ↦ by
      simp only [cycle6TableCode_eval]; revert j; decide⟩
  · exact ⟨2, 0, 1, 1, by decide, fun j ↦ by
      simp only [cycle6TableCode_eval]; revert j; decide⟩
  · exact ⟨2, 1, 0, 0, by decide, fun j ↦ by
      simp only [cycle6TableCode_eval]; revert j; decide⟩
  · exact ⟨1, 0, 1, 1, by decide, fun j ↦ by
      simp only [cycle6TableCode_eval]; revert j; decide⟩

/-- Erratum witness for `appendix.tex:1227`: the table lists `6` distinct 3-bit codewords
representing the `6`-node cycle graph, whereas the caption misprints "`4`-node cycle graph". -/
theorem cycle6TableCode_caption_erratum :
    Fintype.card (Fin 6) = 6 ∧ (6 : ℕ) ≠ 4 ∧ Function.Injective cycle6TableCode :=
  ⟨Fintype.card_fin 6, by omega, cycle6TableCode_injective⟩

end

end Papers.arxiv_2401_08550
