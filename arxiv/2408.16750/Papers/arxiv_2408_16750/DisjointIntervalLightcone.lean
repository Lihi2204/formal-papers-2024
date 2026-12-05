module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v1), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16750.SingleIntervalLightcone

/-!
# Early/Late Disjoint-Interval Lightcones and Wire-Grid Circuit Reduction

This module establishes the exact dual-unitary entanglement entropy and reduced density matrix for
two disjoint intervals in the early-time (`2 * t ≤ x`) and late-time (`2 * l + x ≤ 2 * t`)
regimes of `arXiv:2408.16750v1`, and constructs the `(u, v)`-wire representation of
`triangleUnitary`, `coreState`, and `pyramidIter` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.entanglementEntropy_early`: exact early-time entropy
  $S_A(t) = 4 \min(2t, \ell) \log d$ for $2t \le x$ (Eq. (13)).
* `Papers.arxiv_2408_16750.reducedDensityMatrix_late`,
  `Papers.arxiv_2408_16750.entanglementEntropy_late`: exact late-time thermalization
  $\rho_A(t) = d^{-4\ell} \mathbf{1}$ and $S_A(t) = 4\ell \log d$ for $2\ell + x \le 2t$
  (Eqs. (14)–(15)).
* `Papers.arxiv_2408_16750.WireConfig`, `Papers.arxiv_2408_16750.wireGate`,
  `Papers.arxiv_2408_16750.wireProd`, `Papers.arxiv_2408_16750.wireInputEquiv`,
  `Papers.arxiv_2408_16750.wireCoreState`: `(u, v)`-wire grid representation and soliton
  commutation algebra.
* `Papers.arxiv_2408_16750.triangleUnitary_submatrix_wire`,
  `Papers.arxiv_2408_16750.coreState_submatrix_wire`,
  `Papers.arxiv_2408_16750.pyramidIter_submatrix_wire`: exact equivalence between the brickwork
  pyramid decomposition and the wire-grid circuit.

## Source correspondence

* Early-time and late-time disjoint-interval regimes: `\label{sec:entanglementdisjoint}`, Eqs.
  (13)–(15).
* Wire-grid representation of intermediate-time lightcone diagrams: `\label{fig:rhoA2}`,
  `\label{eq:solitoncondition}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped Kronecker Matrix ComplexOrder

/-! ### 1. Early-Time Disjoint-Interval Factoring and Exact Entropy -/

private def splitBlocksIdxEquiv (n₁ g n₂ : ℕ) :
    (Fin n₁ ⊕ Fin n₂) ⊕ Fin g ≃ Fin (n₁ + g + n₂) where
  toFun := Sum.elim
    (Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨n₁ + g + j.1, by omega⟩))
    (fun m ↦ ⟨n₁ + m.1, by omega⟩)
  invFun k :=
    if h1 : k.1 < n₁ then Sum.inl (Sum.inl ⟨k.1, h1⟩)
    else if h2 : k.1 < n₁ + g then Sum.inr ⟨k.1 - n₁, by omega⟩
    else Sum.inl (Sum.inr ⟨k.1 - (n₁ + g), by omega⟩)
  left_inv s := by
    rcases s with (i | j) | m <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · simp [i.2]
    · have hj := j.2
      simp only [show ¬ n₁ + g + j.1 < n₁ by omega, show ¬ n₁ + g + j.1 < n₁ + g by omega,
        ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by simp))
    · have hm := m.2
      simp only [show ¬ n₁ + m.1 < n₁ by omega, show n₁ + m.1 < n₁ + g by omega, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv k := by
    dsimp only; split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      exact Fin.ext (by simp only; omega)

private def splitBlocksEquiv (n₁ g n₂ : ℕ) (α : Type*) :
    ((Fin n₁ → α) × (Fin n₂ → α)) × (Fin g → α) ≃ (Fin (n₁ + g + n₂) → α) where
  toFun := fun ⟨⟨σ₁, σ₂⟩, μ⟩ k ↦
    if h1 : k.1 < n₁ then σ₁ ⟨k.1, h1⟩
    else if h2 : k.1 < n₁ + g then μ ⟨k.1 - n₁, by omega⟩
    else σ₂ ⟨k.1 - (n₁ + g), by omega⟩
  invFun σ :=
    ((fun i ↦ σ ⟨i.1, by omega⟩, fun j ↦ σ ⟨n₁ + g + j.1, by omega⟩),
     fun m ↦ σ ⟨n₁ + m.1, by omega⟩)
  left_inv := by
    rintro ⟨⟨σ₁, σ₂⟩, μ⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> funext i <;> dsimp only <;> split_ifs <;>
      first | exfalso; omega | rfl | exact congrArg _ (Fin.ext (by dsimp only; omega))
  right_inv σ := by
    funext k; dsimp only; split_ifs <;>
      first | rfl | exact congrArg σ (Fin.ext (by dsimp only; omega))

private noncomputable def gapTrace {d : ℕ} (n₁ g n₂ : ℕ)
    (X : Matrix (CellConfig (n₁ + g + n₂) d) (CellConfig (n₁ + g + n₂) d) ℂ) :
    Matrix (CellConfig n₁ d × CellConfig n₂ d) (CellConfig n₁ d × CellConfig n₂ d) ℂ :=
  Matrix.partialTraceRight
    (X.submatrix (splitBlocksEquiv n₁ g n₂ (Fin d × Fin d))
      (splitBlocksEquiv n₁ g n₂ (Fin d × Fin d)))

private def splitDisjointEquiv {L l x : ℕ} (hL : 2 * l + x ≤ L) (α : Type*) :
    (disjointIntervalCells L l x → α) ≃
      (intervalCells L 0 l → α) × (intervalCells L (l + x) l → α) where
  toFun σ :=
    (fun m ↦ σ ⟨m.1, mem_disjointIntervalCells_iff.mpr <|
        Or.inl (by have := (mem_intervalCells_of_add_le (by omega) m.1).mp m.2; omega)⟩,
     fun m ↦ σ ⟨m.1, mem_disjointIntervalCells_iff.mpr <|
        Or.inr (by have := (mem_intervalCells_of_add_le (by omega) m.1).mp m.2; omega)⟩)
  invFun p m :=
    if _ : m.1.1 < l then
      p.1 ⟨m.1, (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m.1).mpr
        ⟨Nat.zero_le _, by omega⟩⟩
    else
      p.2 ⟨m.1, (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m.1).mpr <| by
        rcases mem_disjointIntervalCells_iff.mp m.2 with h1 | h2
        · exfalso; omega
        · omega⟩
  left_inv σ := by funext m; dsimp only; split_ifs <;> rfl
  right_inv := by
    rintro ⟨σ₁, σ₂⟩; ext m
    · have hm := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m.1).mp m.2
      dsimp only; split_ifs <;> first | exfalso; omega | rfl
    · have hm := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m.1).mp m.2
      dsimp only; split_ifs <;> first | exfalso; omega | rfl

private lemma prod_splitBlocksEquiv {α β : Type*} [CommMonoid β] (f : α → α → β)
    (n₁ g n₂ : ℕ) (σ₁ τ₁ : Fin n₁ → α) (σ₂ τ₂ : Fin n₂ → α) (μ ν : Fin g → α) :
    (∏ k : Fin (n₁ + g + n₂),
      f (splitBlocksEquiv n₁ g n₂ α ((σ₁, σ₂), μ) k)
        (splitBlocksEquiv n₁ g n₂ α ((τ₁, τ₂), ν) k)) =
      ((∏ i : Fin n₁, f (σ₁ i) (τ₁ i)) * (∏ j : Fin n₂, f (σ₂ j) (τ₂ j))) *
        ∏ m : Fin g, f (μ m) (ν m) := by
  rw [← (splitBlocksIdxEquiv n₁ g n₂).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  all_goals
    refine Finset.prod_congr rfl fun _ _ ↦ ?_
    dsimp only [splitBlocksIdxEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, splitBlocksEquiv]
    split_ifs <;> first | exfalso; omega | rfl |
      exact congrArg₂ f (congrArg _ (Fin.ext (by simp))) (congrArg _ (Fin.ext (by simp)))

private lemma splitBlocks_evenLayerMatrix {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n₁ g n₂ : ℕ) :
    (evenLayerMatrix U (n₁ + g + n₂)).submatrix
        (splitBlocksEquiv n₁ g n₂ (Fin d × Fin d))
        (splitBlocksEquiv n₁ g n₂ (Fin d × Fin d)) =
      (evenLayerMatrix U n₁ ⊗ₖ evenLayerMatrix U n₂) ⊗ₖ evenLayerMatrix U g := by
  ext ⟨⟨σ₁, σ₂⟩, μ⟩ ⟨⟨τ₁, τ₂⟩, ν⟩
  simp only [Matrix.submatrix_apply, evenLayerMatrix_apply, Matrix.kroneckerMap_apply]
  exact prod_splitBlocksEquiv (fun a b ↦ U a b) n₁ g n₂ σ₁ τ₁ σ₂ τ₂ μ ν

private lemma innerShift_splitBlocks_eq {d : ℕ} (n₁ g n₂ : ℕ)
    (h1 : (n₁ + 1) + g + (n₂ + 1) = n₁ + (g + 1) + n₂ + 1)
    (ρ₁ : CellConfig n₁ d) (ρ₂ : CellConfig n₂ d) (ν : CellConfig g d) (a x y b : Fin d) :
    (innerShiftEquiv (Fin d) (n₁ + (g + 1) + n₂)).symm
        (splitBlocksEquiv n₁ (g + 1) n₂ (Fin d × Fin d)
          ((ρ₁, ρ₂), (innerShiftEquiv (Fin d) g).symm (ν, (x, y))), (a, b)) =
      Equiv.arrowCongr (finCongr h1) (Equiv.refl (Fin d × Fin d))
        (splitBlocksEquiv (n₁ + 1) g (n₂ + 1) (Fin d × Fin d)
          (((innerShiftEquiv (Fin d) n₁).symm (ρ₁, (a, x)),
            (innerShiftEquiv (Fin d) n₂).symm (ρ₂, (y, b))), ν)) := by
  funext k
  have hk := k.2
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast, splitBlocksEquiv, Equiv.coe_fn_mk, innerShiftEquiv_symm_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;>
    first
    | exfalso; omega
    | rfl
    | exact congrArg Prod.fst (congrArg _ (Fin.ext (by dsimp only; omega)))
    | exact congrArg Prod.snd (congrArg _ (Fin.ext (by dsimp only; omega)))

private noncomputable def traceOuterPair {d : ℕ} (n₁ n₂ : ℕ)
    (Z : Matrix (CellConfig (n₁ + 1) d × CellConfig (n₂ + 1) d)
      (CellConfig (n₁ + 1) d × CellConfig (n₂ + 1) d) ℂ) :
    Matrix (CellConfig n₁ d × CellConfig n₂ d) (CellConfig n₁ d × CellConfig n₂ d) ℂ :=
  let e := (Equiv.prodProdProdComm (CellConfig n₁ d) (CellConfig n₂ d)
      (Fin d × Fin d) (Fin d × Fin d)).trans
    (Equiv.prodCongr (innerShiftEquiv (Fin d) n₁).symm (innerShiftEquiv (Fin d) n₂).symm)
  Matrix.partialTraceRight (Z.submatrix e e)

private lemma traceOuterPair_kronecker {d : ℕ} (n₁ n₂ : ℕ)
    (Y₁ : Matrix (CellConfig (n₁ + 1) d) (CellConfig (n₁ + 1) d) ℂ)
    (Y₂ : Matrix (CellConfig (n₂ + 1) d) (CellConfig (n₂ + 1) d) ℂ) :
    traceOuterPair n₁ n₂ (Y₁ ⊗ₖ Y₂) = traceOuter n₁ Y₁ ⊗ₖ traceOuter n₂ Y₂ := by
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  simp only [traceOuterPair, Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
    Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Matrix.kroneckerMap_apply, traceOuter_def]
  rw [Fintype.sum_prod_type (α₁ := Fin d × Fin d) (α₂ := Fin d × Fin d), Finset.sum_mul]
  refine Finset.sum_congr rfl fun ax _ ↦ ?_
  rw [Finset.mul_sum]

private lemma gapTrace_halfPyramidStep {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (n₁ g n₂ : ℕ)
    (X : Matrix (CellConfig (n₁ + (g + 1) + n₂ + 1) d)
      (CellConfig (n₁ + (g + 1) + n₂ + 1) d) ℂ) :
    let h1 : (n₁ + 1) + g + (n₂ + 1) = n₁ + (g + 1) + n₂ + 1 := by omega
    let e1 := Equiv.arrowCongr (finCongr h1) (Equiv.refl (Fin d × Fin d))
    gapTrace n₁ (g + 1) n₂ (halfPyramidStep U (n₁ + (g + 1) + n₂) X) =
      (evenLayerMatrix U n₁ ⊗ₖ evenLayerMatrix U n₂) *
        traceOuterPair n₁ n₂ (gapTrace (n₁ + 1) g (n₂ + 1) (X.submatrix e1 e1)) *
        (evenLayerMatrix U n₁ ⊗ₖ evenLayerMatrix U n₂)ᴴ := by
  intro h1 e1
  set eqB := splitBlocksEquiv n₁ (g + 1) n₂ (Fin d × Fin d)
  have hct : ((evenLayerMatrix U (n₁ + (g + 1) + n₂))ᴴ).submatrix eqB eqB =
      ((evenLayerMatrix U (n₁ + (g + 1) + n₂)).submatrix eqB eqB)ᴴ := by ext; simp
  rw [gapTrace, halfPyramidStep_def,
    ← Matrix.submatrix_mul_equiv (evenLayerMatrix U (n₁ + (g + 1) + n₂) * _) _ eqB eqB eqB,
    ← Matrix.submatrix_mul_equiv (evenLayerMatrix U (n₁ + (g + 1) + n₂)) _ eqB eqB eqB, hct,
    splitBlocks_evenLayerMatrix]
  rw [partialTraceRight_kronecker_conj_unitary
    (evenLayerMatrix_def U (g + 1) ▸ Matrix.piKronecker_mem_unitaryGroup fun _ ↦ hU)]
  congr 1; congr 1
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, traceOuter_def, traceOuterPair,
    gapTrace, Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Fintype.sum_prod_type]
  dsimp only [eqB]
  rw [← (innerShiftEquiv (Fin d) g).symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; arg 2; ext y; arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [innerShift_splitBlocks_eq n₁ g n₂ h1 σ₁ σ₂ ν a x y b,
    innerShift_splitBlocks_eq n₁ g n₂ h1 τ₁ τ₂ ν a x y b]

private lemma pyramidIter_submatrix_finCongr {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) {m n : ℕ} (h : m = n) (r : ℕ) :
    (pyramidIter U n r).submatrix (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin d × Fin d)))
        (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin d × Fin d))) =
      pyramidIter U m r := by
  subst h; simp

private lemma gapTrace_pyramidIter_of_le {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    ∀ (r n₁ g n₂ : ℕ), r ≤ g →
      gapTrace n₁ g n₂ (pyramidIter U (n₁ + g + n₂) r) =
        pyramidIter U n₁ r ⊗ₖ pyramidIter U n₂ r
  | 0, n₁, g, n₂, _ => by
      ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
      simp only [gapTrace, pyramidIter_zero, Matrix.partialTraceRight_apply,
        Matrix.submatrix_apply, Matrix.piKronecker_apply, Matrix.kroneckerMap_apply]
      have hfac : ∀ μ : CellConfig g d,
          (∏ k : Fin (n₁ + g + n₂),
            bellPairState d (splitBlocksEquiv n₁ g n₂ (Fin d × Fin d) ((σ₁, σ₂), μ) k)
              (splitBlocksEquiv n₁ g n₂ (Fin d × Fin d) ((τ₁, τ₂), μ) k)) =
          ((∏ i : Fin n₁, bellPairState d (σ₁ i) (τ₁ i)) *
            (∏ j : Fin n₂, bellPairState d (σ₂ j) (τ₂ j))) *
            ∏ m : Fin g, bellPairState d (μ m) (μ m) := fun μ ↦
        prod_splitBlocksEquiv (bellPairState d) n₁ g n₂ σ₁ τ₁ σ₂ τ₂ μ μ
      simp_rw [hfac, ← Finset.mul_sum]
      have hbell : ∑ p : Fin d × Fin d, bellPairState d p p = 1 :=
        (isDensityMatrix_bellPairState hd).trace
      have hsum : (∑ μ : CellConfig g d, ∏ m : Fin g, bellPairState d (μ m) (μ m)) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin g) (p : Fin d × Fin d) ↦ bellPairState d p p),
          Finset.prod_const, Finset.card_fin, hbell, one_pow]
      rw [hsum, mul_one]
  | r + 1, n₁, 0, n₂, hr => by omega
  | r + 1, n₁, g + 1, n₂, hr => by
      have h1 : (n₁ + 1) + g + (n₂ + 1) = n₁ + (g + 1) + n₂ + 1 := by omega
      rw [pyramidIter_succ, gapTrace_halfPyramidStep hU n₁ g n₂,
        pyramidIter_submatrix_finCongr U h1 r,
        gapTrace_pyramidIter_of_le hd hU r (n₁ + 1) g (n₂ + 1) (by omega),
        traceOuterPair_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← halfPyramidStep_def, ← halfPyramidStep_def,
        ← pyramidIter_succ, ← pyramidIter_succ]

private lemma reducedDensityMatrix_eq_gapTrace {d L : ℕ} [NeZero L]
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (l x t : ℕ) (hL : 2 * l + x ≤ L) :
    let eL := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : l ≤ L)) (Equiv.refl _)
    let eR := Equiv.arrowCongr (intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L))
      (Equiv.refl _)
    let eAll := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : 2 * l + x ≤ L))
      (Equiv.refl _)
    let hlen : l + x + l = 2 * l + x := by omega
    ((reducedDensityMatrix U L l x t).submatrix
        (splitDisjointEquiv hL (Fin d × Fin d)).symm
        (splitDisjointEquiv hL (Fin d × Fin d)).symm).submatrix
      (Equiv.prodCongr eL eR) (Equiv.prodCongr eL eR) =
    gapTrace l x l
      (((intervalReducedDensity U L 0 (2 * l + x) t).submatrix eAll eAll).submatrix
        (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _))
        (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _))) := by
  intro eL eR eAll hlen
  rw [reducedDensityMatrix_def,
    ← TauCeti.QuantumSpin.partialTrace_partialTrace
      (disjointIntervalCells_subset_intervalCells hL)
      (Finset.subset_univ (intervalCells L 0 (2 * l + x)))]
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, gapTrace,
    TauCeti.QuantumSpin.partialTrace_apply, Matrix.partialTraceRight_apply,
    intervalReducedDensity_def]
  let S_A := disjointIntervalCells L l x
  let S_M := intervalCells L 0 (2 * l + x)
  have hmem : ∀ j : {i : ↥S_M // (i : Fin L) ∉ S_A}, l ≤ j.1.1.1 ∧ j.1.1.1 < l + x := fun j ↦ by
    have hmM := (mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega) j.1.1).mp j.1.2
    have hmA : ¬ ((j.1.1.1 < l) ∨ (l + x ≤ j.1.1.1 ∧ j.1.1.1 < 2 * l + x)) := fun h ↦
      j.2 (mem_disjointIntervalCells_iff.mpr h)
    omega
  let gapEq : CellConfig x d ≃ ({i : ↥S_M // (i : Fin L) ∉ S_A} → Fin d × Fin d) :=
    { toFun := fun μ j ↦ μ ⟨j.1.1.1 - l, by have := hmem j; omega⟩
      invFun := fun ζ k ↦ ζ ⟨⟨⟨l + k.1, by have := k.2; omega⟩,
        (mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega) _).mpr
          ⟨Nat.zero_le _, by change l + k.1 < 0 + (2 * l + x); have := k.2; omega⟩⟩,
        fun h ↦ by
          have hk := k.2
          rcases mem_disjointIntervalCells_iff.mp h with h1 | h2
          · change l + k.1 < l at h1; omega
          · change l + x ≤ l + k.1 ∧ l + k.1 < 2 * l + x at h2; omega⟩
      left_inv := fun μ ↦ funext fun k ↦ congrArg μ (Fin.ext (by dsimp; omega))
      right_inv := fun ζ ↦ funext fun j ↦
        congrArg ζ <| Subtype.ext <| Subtype.ext <| Fin.ext (by have := hmem j; dsimp; omega) }
  rw [← gapEq.sum_comp]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcfg : ∀ ρ₁ ρ₂ : CellConfig l d,
      (TauCeti.QuantumSpin.configurationEquiv
        (disjointIntervalCells_subset_intervalCells hL)).symm
        ((splitDisjointEquiv hL (Fin d × Fin d)).symm (eL ρ₁, eR ρ₂), gapEq μ) =
      eAll (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _)
        (splitBlocksEquiv l x l (Fin d × Fin d) ((ρ₁, ρ₂), μ))) := fun ρ₁ ρ₂ ↦ by
    funext m
    have hmM := (mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega) m.1).mp m.2
    have hidx : (m.1.1 + L - 0 % L) % L = m.1.1 := by
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt m.1.2]
    by_cases hmA : m.1 ∈ S_A
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hmA]
      simp only [splitDisjointEquiv, Equiv.coe_fn_symm_mk]
      rcases mem_disjointIntervalCells_iff.mp hmA with h1 | h2
      · split_ifs
        simp only [eL, eAll, splitBlocksEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_apply, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, Fin.val_cast,
          intervalFinEquiv_symm_apply, hidx, h1, ↓reduceDIte]
        congr 1; exact Fin.ext (by simpa using Nat.mod_eq_of_lt m.1.2)
      · split_ifs
        · exfalso; omega
        · have h1 : ¬ m.1.1 < l := by omega
          have h2' : ¬ m.1.1 < l + x := by omega
          simp only [eR, eAll, splitBlocksEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
            Equiv.refl_apply, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, Fin.val_cast,
            intervalFinEquiv_symm_apply, hidx, h1, h2', ↓reduceDIte]
          congr 1; apply Fin.ext; simp only [intervalFinEquiv_symm_apply]
          rw [Nat.mod_eq_of_lt (by omega : l + x < L),
            show m.1.1 + L - (l + x) = (m.1.1 - (l + x)) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.1.1 - (l + x) < L)]
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hmA]
      have hmA' : ¬ ((m.1.1 < l) ∨ (l + x ≤ m.1.1 ∧ m.1.1 < 2 * l + x)) := fun h ↦
        hmA (mem_disjointIntervalCells_iff.mpr h)
      simp only [gapEq, eAll, splitBlocksEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
        Equiv.refl_apply, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, Fin.val_cast,
        intervalFinEquiv_symm_apply, hidx]
      split_ifs <;> first | exfalso; omega | rfl
  rw [hcfg σ₁ σ₂, hcfg τ₁ τ₂]

/-- **Early-time disjoint-interval entanglement entropy (Eq. (13))**: whenever the two intervals
remain causally disconnected (`2 * t ≤ x` and `2 * l + x + 2 * t ≤ L`), the entanglement entropy
equals twice the single-interval value `4 * min (2 * t) l * log d`. -/
theorem entanglementEntropy_early {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (L : ℕ) [NeZero L] (l x t : ℕ) (htx : 2 * t ≤ x) (hL : 2 * l + x + 2 * t ≤ L) :
    entanglementEntropy U L l x t = 4 * (min (2 * t) l : ℝ) * Real.log d := by
  have hLx : 2 * l + x ≤ L := by omega
  let eL := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : l ≤ L))
    (Equiv.refl (Fin d × Fin d))
  let eR := Equiv.arrowCongr (intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L))
    (Equiv.refl (Fin d × Fin d))
  let hlen : l + x + l = 2 * l + x := by omega
  let eTot := (Equiv.prodCongr eL eR).trans (splitDisjointEquiv hLx (Fin d × Fin d)).symm
  have hsub : (reducedDensityMatrix U L l x t).submatrix eTot eTot =
      pyramidIter U l (2 * t) ⊗ₖ pyramidIter U l (2 * t) := by
    change ((reducedDensityMatrix U L l x t).submatrix
        (splitDisjointEquiv hLx (Fin d × Fin d)).symm
        (splitDisjointEquiv hLx (Fin d × Fin d)).symm).submatrix
      (Equiv.prodCongr eL eR) (Equiv.prodCongr eL eR) = _
    rw [reducedDensityMatrix_eq_gapTrace U l x t hLx,
      intervalReducedDensity_eq_pyramidIter hd hU.mem_unitaryGroup 0 (2 * l + x) t hL,
      pyramidIter_submatrix_finCongr U hlen (2 * t),
      gapTrace_pyramidIter_of_le hd hU.mem_unitaryGroup (2 * t) l x l htx]
  have hsingle : (intervalReducedDensity U L 0 l t).submatrix eL eL = pyramidIter U l (2 * t) :=
    intervalReducedDensity_eq_pyramidIter hd hU.mem_unitaryGroup 0 l t (by omega)
  have hdm : (pyramidIter U l (2 * t)).IsDensityMatrix := by
    rw [← hsingle]
    exact (Matrix.isDensityMatrix_submatrix_equiv eL).mpr
      (isDensityMatrix_intervalReducedDensity hd hU.mem_unitaryGroup L 0 l t)
  have hent1 : (pyramidIter U l (2 * t)).vonNeumannEntropy =
      2 * (min (2 * t) l : ℝ) * Real.log d := by
    rw [← hsingle, Matrix.vonNeumannEntropy_submatrix_equiv]
    exact vonNeumannEntropy_intervalReducedDensity hd hU L 0 l t (by omega)
  rw [entanglementEntropy_def, ← Matrix.vonNeumannEntropy_submatrix_equiv eTot, hsub,
    vonNeumannEntropy_kronecker_of_isDensityMatrix hdm hdm, hent1]
  ring

/-! ### 2. Late-Time Disjoint-Interval Thermalization -/

private lemma submatrix_smul_one_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (c : ℝ) :
    ((c • (1 : Matrix β β ℂ)).submatrix e e) = c • (1 : Matrix α α ℂ) := by
  ext i j; simp [Matrix.one_apply]

/-- **Late-time disjoint-interval thermalization (Eq. (14))**: for `2 * l + x ≤ 2 * t` and
`2 * l + x + 2 * t ≤ L`, the disjoint-interval reduced density matrix relaxes to the maximally
mixed state `((d : ℝ) ^ (4 * l))⁻¹ • 1`. -/
theorem reducedDensityMatrix_late {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (L : ℕ) [NeZero L] (l x t : ℕ) (hnt : 2 * l + x ≤ 2 * t) (hL : 2 * l + x + 2 * t ≤ L) :
    reducedDensityMatrix U L l x t = ((d : ℝ) ^ (4 * l))⁻¹ • 1 := by
  have hLx : 2 * l + x ≤ L := by omega
  have hfull := reducedDensityMatrix_eq_traceGap U l x t hLx
  rw [intervalReducedDensity_of_le_two_mul hd hU L 0 (2 * l + x) t hnt hL] at hfull
  let eL := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : l ≤ L))
    (Equiv.refl (Fin d × Fin d))
  let eR := Equiv.arrowCongr (intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L))
    (Equiv.refl (Fin d × Fin d))
  let eAll := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hLx) (Equiv.refl (Fin d × Fin d))
  let eLen := Equiv.arrowCongr (finCongr (by omega : l + x + l = 2 * l + x))
    (Equiv.refl (Fin d × Fin d))
  have hrhs : traceGap l x l
      ((((((d : ℝ) ^ (2 * (2 * l + x)))⁻¹ •
          (1 : Matrix (intervalCells L 0 (2 * l + x) → Fin d × Fin d) _ ℂ)).submatrix
            eAll eAll).submatrix eLen eLen)) = ((d : ℝ) ^ (4 * l))⁻¹ • 1 := by
    rw [submatrix_smul_one_equiv eAll, submatrix_smul_one_equiv eLen, traceGap_def,
      submatrix_smul_one_equiv, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_one,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext p q
    simp only [Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, mul_one, mul_pow]
      rw [← pow_add, show x + x = 2 * x by omega,
        show 2 * (2 * l + x) = 4 * l + 2 * x by omega, pow_add]
      push_cast; rw [mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd0), mul_one]
    · simp [hpq]
  let eTot := (Equiv.prodCongr eL eR).trans (disjointIntervalSplitEquiv hLx (Fin d × Fin d)).symm
  have hfull' : (reducedDensityMatrix U L l x t).submatrix eTot eTot =
      ((d : ℝ) ^ (4 * l))⁻¹ • 1 := by
    rw [Equiv.coe_trans, ← Matrix.submatrix_submatrix]; exact hfull.trans hrhs
  have hback := congrArg (fun M : Matrix _ _ ℂ ↦ M.submatrix eTot.symm eTot.symm) hfull'
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
    submatrix_smul_one_equiv] at hback
  exact hback

/-- **Late-time disjoint-interval entanglement entropy (Eq. (15))**: for `2 * l + x ≤ 2 * t` and
`2 * l + x + 2 * t ≤ L`, the entanglement entropy saturates at `4 * l * log d`. -/
theorem entanglementEntropy_late {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (L : ℕ) [NeZero L] (l x t : ℕ) (hnt : 2 * l + x ≤ 2 * t) (hL : 2 * l + x + 2 * t ≤ L) :
    entanglementEntropy U L l x t = 4 * (l : ℝ) * Real.log d := by
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hcard : Fintype.card (disjointIntervalCells L l x → Fin d × Fin d) = d ^ (4 * l) := by
    rw [Fintype.card_fun, Fintype.card_coe, card_disjointIntervalCells (by omega),
      Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_mul, mul_comm 2 (2 * l),
      show 2 * l * 2 = 4 * l by omega]
  have hcardR : (Fintype.card (disjointIntervalCells L l x → Fin d × Fin d) : ℝ) =
      (d : ℝ) ^ (4 * l) := by
    rw [hcard]; push_cast; rfl
  rw [entanglementEntropy_def, reducedDensityMatrix_late hd hU L l x t hnt hL, ← hcardR,
    Matrix.vonNeumannEntropy_inv_card_smul_one, hcardR, Real.log_pow]
  push_cast; ring

/-! ### 3. Left/Right Wire Representation and Soliton Commutation Algebra -/

/-- Left-moving and right-moving wire configuration `(L, R)` for `n` unit cells of dimension `d`. -/
abbrev WireConfig (n d : ℕ) : Type := (Fin n → Fin d) × (Fin n → Fin d)

/-- Canonical equivalence separating cell configurations `Fin n → Fin d × Fin d` into left-moving
and right-moving wire configurations `(Fin n → Fin d) × (Fin n → Fin d)`. -/
def cellToWireEquiv (n d : ℕ) : CellConfig n d ≃ WireConfig n d where
  toFun σ := (fun u ↦ (σ u).1, fun v ↦ (σ v).2)
  invFun p u := (p.1 u, p.2 u)
  left_inv _ := funext fun _ ↦ Prod.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
@[simp] theorem cellToWireEquiv_apply (n d : ℕ) (σ : CellConfig n d) :
    cellToWireEquiv n d σ = (fun u ↦ (σ u).1, fun v ↦ (σ v).2) := by rfl
@[simp] theorem cellToWireEquiv_symm_apply (n d : ℕ) (p : WireConfig n d) (u : Fin n) :
    (cellToWireEquiv n d).symm p u = (p.1 u, p.2 u) := by rfl

/-- Single-qudit operator `A` acting on left wire `u : Fin n` and trivially on all other wires. -/
def singleWireLeft {d : ℕ} (n : ℕ) (u : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (WireConfig n d) (WireConfig n d) ℂ :=
  Matrix.of fun p q ↦
    if (∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u') ∧ p.2 = q.2 then A (p.1 u) (q.1 u) else 0
theorem singleWireLeft_def {d : ℕ} (n : ℕ) (u : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    singleWireLeft n u A = Matrix.of fun p q ↦
      if (∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u') ∧ p.2 = q.2 then
        A (p.1 u) (q.1 u) else 0 := by rfl
@[simp] theorem singleWireLeft_apply {d : ℕ} (n : ℕ) (u : Fin n)
    (A : Matrix (Fin d) (Fin d) ℂ) (p q : WireConfig n d) :
    singleWireLeft n u A p q =
      if (∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u') ∧ p.2 = q.2 then
        A (p.1 u) (q.1 u) else 0 := by rfl

/-- Single-qudit operator `B` acting on right wire `v : Fin n` and trivially on all other wires. -/
def singleWireRight {d : ℕ} (n : ℕ) (v : Fin n) (B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (WireConfig n d) (WireConfig n d) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 ∧ (∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v') then B (p.2 v) (q.2 v) else 0
theorem singleWireRight_def {d : ℕ} (n : ℕ) (v : Fin n) (B : Matrix (Fin d) (Fin d) ℂ) :
    singleWireRight n v B = Matrix.of fun p q ↦
      if p.1 = q.1 ∧ (∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v') then
        B (p.2 v) (q.2 v) else 0 := by rfl
@[simp] theorem singleWireRight_apply {d : ℕ} (n : ℕ) (v : Fin n)
    (B : Matrix (Fin d) (Fin d) ℂ) (p q : WireConfig n d) :
    singleWireRight n v B p q =
      if p.1 = q.1 ∧ (∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v') then
        B (p.2 v) (q.2 v) else 0 := by rfl

private lemma prod_one_apply_eq_ite {d n : ℕ} (u v : Fin n → Fin d) :
    (∏ i : Fin n, (1 : Matrix (Fin d) (Fin d) ℂ) (u i) (v i)) = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma prod_update_one_apply {d n : ℕ} (idx : Fin n) (M : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin n → Fin d) :
    (∏ i : Fin n, Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) idx M i
      (u i) (v i)) =
    if ∀ i : Fin n, i ≠ idx → u i = v i then M (u idx) (v idx) else 0 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
  by_cases h : ∀ i : Fin n, i ≠ idx → u i = v i
  · have hprod : (∏ i ∈ Finset.univ.erase idx,
        Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) idx M i
          (u i) (v i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hne := (Finset.mem_erase.mp hi).1; simp [Function.update_of_ne hne, h i hne]
    rw [hprod, mul_one, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
  · have hex : ∃ i : Fin n, i ≠ idx ∧ u i ≠ v i := by
      by_contra hall; apply h; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
    rcases hex with ⟨i, hi, hne⟩
    have hprod : (∏ j ∈ Finset.univ.erase idx,
        Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) idx M j
          (u j) (v j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        (by simp [Function.update_of_ne hi, hne])
    rw [hprod, mul_zero, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma singleWireLeft_eq_piKronecker {d : ℕ} (n : ℕ) (u : Fin n)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    singleWireLeft n u A =
      Matrix.piKronecker (Function.update (fun _ : Fin n ↦ 1) u A) ⊗ₖ
        Matrix.piKronecker (fun _ : Fin n ↦ 1) := by
  ext p q
  simp only [singleWireLeft_apply, Matrix.kroneckerMap_apply, Matrix.piKronecker_apply,
    prod_update_one_apply, prod_one_apply_eq_ite]
  by_cases h1 : ∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u' <;>
    by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

private lemma singleWireRight_eq_piKronecker {d : ℕ} (n : ℕ) (v : Fin n)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    singleWireRight n v B =
      Matrix.piKronecker (fun _ : Fin n ↦ 1) ⊗ₖ
        Matrix.piKronecker (Function.update (fun _ : Fin n ↦ 1) v B) := by
  ext p q
  simp only [singleWireRight_apply, Matrix.kroneckerMap_apply, Matrix.piKronecker_apply,
    prod_update_one_apply, prod_one_apply_eq_ite]
  by_cases h1 : p.1 = q.1 <;>
    by_cases h2 : ∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v' <;> simp [h1, h2]

/-- Conjugate transpose of `singleWireLeft`. -/
theorem singleWireLeft_conjTranspose {d : ℕ} (n : ℕ) (u : Fin n)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (singleWireLeft n u A)ᴴ = singleWireLeft n u Aᴴ := by
  ext p q; simp only [Matrix.conjTranspose_apply, singleWireLeft_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

/-- Conjugate transpose of `singleWireRight`. -/
theorem singleWireRight_conjTranspose {d : ℕ} (n : ℕ) (v : Fin n)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    (singleWireRight n v B)ᴴ = singleWireRight n v Bᴴ := by
  ext p q; simp only [Matrix.conjTranspose_apply, singleWireRight_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

/-- Two-qudit gate `U * swapGate d` acting on left wire `u` and right wire `v`, leaving all other
wires unchanged. -/
def wireGate {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) (u v : Fin n) :
    Matrix (WireConfig n d) (WireConfig n d) ℂ :=
  Matrix.of fun p q ↦
    if (∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u') ∧ (∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v')
    then U (p.1 u, p.2 v) (q.2 v, q.1 u) else 0
theorem wireGate_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (u v : Fin n) : wireGate U n u v = Matrix.of fun p q ↦
      if (∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u') ∧ (∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v')
      then U (p.1 u, p.2 v) (q.2 v, q.1 u) else 0 := by rfl
@[simp] theorem wireGate_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (u v : Fin n) (p q : WireConfig n d) :
    wireGate U n u v p q =
      if (∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u') ∧ (∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v')
      then U (p.1 u, p.2 v) (q.2 v, q.1 u) else 0 := by rfl

private lemma sum_fun_update {n d : ℕ} (g : Fin n → Fin d) (u : Fin n)
    (f : (Fin n → Fin d) → ℂ)
    (hf : ∀ r : Fin n → Fin d, (∃ u' : Fin n, u' ≠ u ∧ g u' ≠ r u') → f r = 0) :
    (∑ r : Fin n → Fin d, f r) = ∑ a : Fin d, f (Function.update g u a) := by
  let e : Fin d × ({u' : Fin n // u' ≠ u} → Fin d) ≃ (Fin n → Fin d) :=
    { toFun := fun (a, h) u' ↦ if hu : u' = u then a else h ⟨u', hu⟩
      invFun := fun r ↦ (r u, fun u' ↦ r u'.1)
      left_inv := fun (a, h) ↦ Prod.ext (by simp) (funext fun ⟨u', hu⟩ ↦ by simp [hu])
      right_inv := fun r ↦ funext fun u' ↦ by by_cases hu : u' = u <;> simp [hu] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (fun u' : {u' : Fin n // u' ≠ u} ↦ g u'.1)]
  · congr 1; funext u'; by_cases hu : u' = u <;> simp [e, hu]
  · intro h _ hne; obtain ⟨⟨u', hu'⟩, hneq⟩ := Function.ne_iff.mp hne.symm
    exact hf _ ⟨u', hu', by simpa [e, hu'] using hneq⟩
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma sum_wire_pair {n d : ℕ} (p : WireConfig n d) (u v : Fin n)
    (f : WireConfig n d → ℂ)
    (hf : ∀ r : WireConfig n d,
      ¬ ((∀ u' : Fin n, u' ≠ u → p.1 u' = r.1 u') ∧
         (∀ v' : Fin n, v' ≠ v → p.2 v' = r.2 v')) → f r = 0) :
    (∑ r : WireConfig n d, f r) =
      ∑ a : Fin d, ∑ b : Fin d, f (Function.update p.1 u a, Function.update p.2 v b) := by
  rw [Fintype.sum_prod_type]
  rw [sum_fun_update p.1 u (fun r₁ ↦ ∑ r₂, f (r₁, r₂)) fun r₁ ⟨u', hu', hne⟩ ↦
    Finset.sum_eq_zero fun r₂ _ ↦ hf (r₁, r₂) fun ⟨h, _⟩ ↦ hne (h u' hu')]
  exact Finset.sum_congr rfl fun a _ ↦
    sum_fun_update p.2 v (fun r₂ ↦ f (Function.update p.1 u a, r₂)) fun r₂ ⟨v', hv', hne⟩ ↦
      hf _ fun ⟨_, h⟩ ↦ hne (h v' hv')

/-- `wireGate U n u v` is unitary whenever `U` is unitary. -/
theorem wireGate_mem_unitaryGroup {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (n : ℕ) (u v : Fin n) :
    wireGate U n u v ∈ Matrix.unitaryGroup (WireConfig n d) ℂ := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q; rw [Matrix.mul_apply]
  rw [sum_wire_pair p u v _ fun r hr ↦ by simp [wireGate_apply, hr]]
  by_cases hpq : (∀ u' : Fin n, u' ≠ u → p.1 u' = q.1 u') ∧
      (∀ v' : Fin n, v' ≠ v → p.2 v' = q.2 v')
  · have hsum : (∑ a : Fin d, ∑ b : Fin d,
        wireGate U n u v p (Function.update p.1 u a, Function.update p.2 v b) *
          (wireGate U n u v)ᴴ (Function.update p.1 u a, Function.update p.2 v b) q) =
        (U * Uᴴ) (p.1 u, p.2 v) (q.1 u, q.2 v) := by
      conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hp12 : (∀ u', u' ≠ u → p.1 u' = Function.update p.1 u a u') ∧
          (∀ v', v' ≠ v → p.2 v' = Function.update p.2 v b v') :=
        ⟨fun _ h ↦ (Function.update_of_ne h _ _).symm,
         fun _ h ↦ (Function.update_of_ne h _ _).symm⟩
      have hq12 : (∀ u', u' ≠ u → q.1 u' = Function.update p.1 u a u') ∧
          (∀ v', v' ≠ v → q.2 v' = Function.update p.2 v b v') :=
        ⟨fun u' h ↦ (hpq.1 u' h).symm.trans (Function.update_of_ne h _ _).symm,
         fun v' h ↦ (hpq.2 v' h).symm.trans (Function.update_of_ne h _ _).symm⟩
      rw [wireGate_apply, ite_eq_left_iff.mpr fun h' ↦ absurd hp12 h',
        Matrix.conjTranspose_apply, wireGate_apply,
        ite_eq_left_iff.mpr fun h' ↦ absurd hq12 h']
      simp [Function.update_self]
    rw [hsum, hUU]
    by_cases hpq_eq : p = q
    · subst hpq_eq; simp
    · have hne : (p.1 u, p.2 v) ≠ (q.1 u, q.2 v) := fun h ↦ hpq_eq <| Prod.ext
        (funext fun u' ↦ if hu : u' = u then hu ▸ (Prod.mk.inj h).1 else hpq.1 u' hu)
        (funext fun v' ↦ if hv : v' = v then hv ▸ (Prod.mk.inj h).2 else hpq.2 v' hv)
      simp [Matrix.one_apply_ne hpq_eq, Matrix.one_apply_ne hne]
  · rw [Matrix.one_apply_ne fun h ↦ hpq (by subst h; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hnot : ¬ ((∀ u', u' ≠ u → q.1 u' = Function.update p.1 u a u') ∧
        (∀ v', v' ≠ v → q.2 v' = Function.update p.2 v b v')) := fun ⟨h1, h2⟩ ↦
      hpq ⟨fun u' hu' ↦ by simpa [Function.update_of_ne hu'] using (h1 u' hu').symm,
           fun v' hv' ↦ by simpa [Function.update_of_ne hv'] using (h2 v' hv').symm⟩
    simp [wireGate_apply, Matrix.conjTranspose_apply, hnot]

/-- Conjugate transpose of `wireGate U n u v`. -/
theorem wireGate_conjTranspose {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) (u v : Fin n) :
    (wireGate U n u v)ᴴ = wireGate (swapGate d * Uᴴ * swapGate d) n u v := by
  ext p q
  simp only [Matrix.conjTranspose_apply, wireGate_apply, mul_swapGate_apply, swapGate_mul_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

private lemma wireGate_mul_wireGate_of_ne {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) {u₁ u₂ v₁ v₂ : Fin n}
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) (p q : WireConfig n d) :
    (wireGate U n u₁ v₁ * wireGate U n u₂ v₂) p q =
      if (∀ u' : Fin n, u' ≠ u₁ → u' ≠ u₂ → p.1 u' = q.1 u') ∧
          (∀ v' : Fin n, v' ≠ v₁ → v' ≠ v₂ → p.2 v' = q.2 v')
      then U (p.1 u₁, p.2 v₁) (q.2 v₁, q.1 u₁) * U (p.1 u₂, p.2 v₂) (q.2 v₂, q.1 u₂) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : (∀ u' : Fin n, u' ≠ u₁ → u' ≠ u₂ → p.1 u' = q.1 u') ∧
      (∀ v' : Fin n, v' ≠ v₁ → v' ≠ v₂ → p.2 v' = q.2 v')
  · let r₁ : WireConfig n d := (Function.update p.1 u₁ (q.1 u₁), Function.update p.2 v₁ (q.2 v₁))
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', Finset.sum_eq_single r₁]
    · have h1 : (∀ u', u' ≠ u₁ → p.1 u' = r₁.1 u') ∧ (∀ v', v' ≠ v₁ → p.2 v' = r₁.2 v') :=
        ⟨fun _ hu' ↦ by simp [r₁, Function.update_of_ne hu'],
         fun _ hv' ↦ by simp [r₁, Function.update_of_ne hv']⟩
      have h2 : (∀ u', u' ≠ u₂ → r₁.1 u' = q.1 u') ∧ (∀ v', v' ≠ v₂ → r₁.2 v' = q.2 v') :=
        ⟨fun u' hu' ↦ if h1' : u' = u₁ then by simp [r₁, h1'] else by
          simp [r₁, Function.update_of_ne h1', h.1 u' h1' hu'],
         fun v' hv' ↦ if h1' : v' = v₁ then by simp [r₁, h1'] else by
          simp [r₁, Function.update_of_ne h1', h.2 v' h1' hv']⟩
      rw [wireGate_apply, ite_eq_left_iff.mpr fun h' ↦ absurd h1 h',
        wireGate_apply, ite_eq_left_iff.mpr fun h' ↦ absurd h2 h']
      simp [r₁, Function.update_of_ne hu.symm, Function.update_of_ne hv.symm]
    · intro r _ hr
      by_cases h1 : (∀ u', u' ≠ u₁ → p.1 u' = r.1 u') ∧ (∀ v', v' ≠ v₁ → p.2 v' = r.2 v')
      · by_cases h2 : (∀ u', u' ≠ u₂ → r.1 u' = q.1 u') ∧ (∀ v', v' ≠ v₂ → r.2 v' = q.2 v')
        · exfalso; apply hr; refine Prod.ext (funext fun u' ↦ ?_) (funext fun v' ↦ ?_)
          · by_cases h' : u' = u₁
            · rw [h']; simp [r₁, h2.1 u₁ hu]
            · simp [r₁, Function.update_of_ne h', (h1.1 u' h').symm]
          · by_cases h' : v' = v₁
            · rw [h']; simp [r₁, h2.2 v₁ hv]
            · simp [r₁, Function.update_of_ne h', (h1.2 v' h').symm]
        · simp [wireGate_apply, h2]
      · simp [wireGate_apply, h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : (∀ u', u' ≠ u₁ → p.1 u' = r.1 u') ∧ (∀ v', v' ≠ v₁ → p.2 v' = r.2 v')
    · by_cases h2 : (∀ u', u' ≠ u₂ → r.1 u' = q.1 u') ∧ (∀ v', v' ≠ v₂ → r.2 v' = q.2 v')
      · exact absurd ⟨fun u' h1' h2' ↦ (h1.1 u' h1').trans (h2.1 u' h2'),
          fun v' h1' h2' ↦ (h1.2 v' h1').trans (h2.2 v' h2')⟩ h
      · simp [wireGate_apply, h2]
    · simp [wireGate_apply, h1]

/-- Gates acting on disjoint left and right wires commute. -/
theorem wireGate_comm {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) :
    wireGate U n u₁ v₁ * wireGate U n u₂ v₂ = wireGate U n u₂ v₂ * wireGate U n u₁ v₁ := by
  ext p q
  rw [wireGate_mul_wireGate_of_ne U n hu hv, wireGate_mul_wireGate_of_ne U n hu.symm hv.symm]
  by_cases h : (∀ u' : Fin n, u' ≠ u₁ → u' ≠ u₂ → p.1 u' = q.1 u') ∧
      (∀ v' : Fin n, v' ≠ v₁ → v' ≠ v₂ → p.2 v' = q.2 v')
  · have h' : (∀ u' : Fin n, u' ≠ u₂ → u' ≠ u₁ → p.1 u' = q.1 u') ∧
        (∀ v' : Fin n, v' ≠ v₂ → v' ≠ v₁ → p.2 v' = q.2 v') :=
      ⟨fun u' h2 h1 ↦ h.1 u' h1 h2, fun v' h2 h1 ↦ h.2 v' h1 h2⟩
    rw [ite_eq_left_iff.mpr fun x ↦ absurd h x, ite_eq_left_iff.mpr fun x ↦ absurd h' x, mul_comm]
  · have h' : ¬ ((∀ u' : Fin n, u' ≠ u₂ → u' ≠ u₁ → p.1 u' = q.1 u') ∧
        (∀ v' : Fin n, v' ≠ v₂ → v' ≠ v₁ → p.2 v' = q.2 v')) := fun h2 ↦
      h ⟨fun u' h1' h2' ↦ h2.1 u' h2' h1', fun v' h1' h2' ↦ h2.2 v' h2' h1'⟩
    rw [ite_eq_right_iff.mpr fun x ↦ absurd x h, ite_eq_right_iff.mpr fun x ↦ absurd x h']

/-- General tensor-factor commutation criterion for `wireGate U n u v`. -/
theorem wireGate_comm_piKronecker {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {n : ℕ} {u v : Fin n}
    {A B : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (h : U * (B v ⊗ₖ A u) = (A u ⊗ₖ B v) * U) :
    wireGate U n u v * (Matrix.piKronecker A ⊗ₖ Matrix.piKronecker B) =
      (Matrix.piKronecker A ⊗ₖ Matrix.piKronecker B) * wireGate U n u v := by
  ext p q; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∀ r : WireConfig n d,
      ¬ ((∀ u', u' ≠ u → p.1 u' = r.1 u') ∧ (∀ v', v' ≠ v → p.2 v' = r.2 v')) →
      wireGate U n u v p r * (Matrix.piKronecker A ⊗ₖ Matrix.piKronecker B) r q = 0 :=
    fun r hr ↦ by simp [wireGate_apply, hr]
  have hR : ∀ r : WireConfig n d,
      ¬ ((∀ u', u' ≠ u → q.1 u' = r.1 u') ∧ (∀ v', v' ≠ v → q.2 v' = r.2 v')) →
      (Matrix.piKronecker A ⊗ₖ Matrix.piKronecker B) p r * wireGate U n u v r q = 0 :=
    fun r hr ↦ by
      have hr' : ¬ ((∀ u', u' ≠ u → r.1 u' = q.1 u') ∧ (∀ v', v' ≠ v → r.2 v' = q.2 v')) :=
        fun ⟨h1, h2⟩ ↦ hr ⟨fun u' hu' ↦ (h1 u' hu').symm, fun v' hv' ↦ (h2 v' hv').symm⟩
      simp [wireGate_apply, hr']
  rw [sum_wire_pair p u v _ hL, sum_wire_pair q u v _ hR]
  let rest := (∏ u' ∈ Finset.univ.erase u, A u' (p.1 u') (q.1 u')) *
    (∏ v' ∈ Finset.univ.erase v, B v' (p.2 v') (q.2 v'))
  have hupdL : ∀ (f : Fin n → Matrix (Fin d) (Fin d) ℂ) (idx : Fin n) (x y : Fin n → Fin d)
      (c : Fin d), (∏ i : Fin n, f i (Function.update x idx c i) (y i)) =
        f idx c (y idx) * ∏ i ∈ Finset.univ.erase idx, f i (x i) (y i) := fun f idx x y c ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hupdR : ∀ (f : Fin n → Matrix (Fin d) (Fin d) ℂ) (idx : Fin n) (x y : Fin n → Fin d)
      (c : Fin d), (∏ i : Fin n, f i (x i) (Function.update y idx c i)) =
        f idx (x idx) c * ∏ i ∈ Finset.univ.erase idx, f i (x i) (y i) := fun f idx x y c ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hL_term : ∀ a b : Fin d,
      wireGate U n u v p (Function.update p.1 u a, Function.update p.2 v b) *
        (Matrix.piKronecker A ⊗ₖ Matrix.piKronecker B)
          (Function.update p.1 u a, Function.update p.2 v b) q =
      (U (p.1 u, p.2 v) (b, a) * (A u a (q.1 u) * B v b (q.2 v))) * rest := fun a b ↦ by
    have hp12 : (∀ u', u' ≠ u → p.1 u' = Function.update p.1 u a u') ∧
        (∀ v', v' ≠ v → p.2 v' = Function.update p.2 v b v') :=
      ⟨fun _ h ↦ (Function.update_of_ne h _ _).symm,
       fun _ h ↦ (Function.update_of_ne h _ _).symm⟩
    rw [wireGate_apply, ite_eq_left_iff.mpr fun h' ↦ absurd hp12 h',
      Matrix.kroneckerMap_apply, Matrix.piKronecker_apply, Matrix.piKronecker_apply]
    dsimp only; rw [Function.update_self, Function.update_self, hupdL, hupdL]
    simp only [rest]; ring
  have hR_term : ∀ a b : Fin d,
      (Matrix.piKronecker A ⊗ₖ Matrix.piKronecker B)
        p (Function.update q.1 u a, Function.update q.2 v b) *
        wireGate U n u v (Function.update q.1 u a, Function.update q.2 v b) q =
      ((A u (p.1 u) a * B v (p.2 v) b) * U (a, b) (q.2 v, q.1 u)) * rest := fun a b ↦ by
    have hq12 : (∀ u', u' ≠ u → Function.update q.1 u a u' = q.1 u') ∧
        (∀ v', v' ≠ v → Function.update q.2 v b v' = q.2 v') :=
      ⟨fun _ h ↦ Function.update_of_ne h _ _, fun _ h ↦ Function.update_of_ne h _ _⟩
    rw [wireGate_apply, ite_eq_left_iff.mpr fun h' ↦ absurd hq12 h',
      Matrix.kroneckerMap_apply, Matrix.piKronecker_apply, Matrix.piKronecker_apply]
    dsimp only; rw [Function.update_self, Function.update_self, hupdR, hupdR]
    simp only [rest]; ring
  simp_rw [hL_term, hR_term, ← Finset.sum_mul]; congr 1
  have hmul : (∑ a : Fin d, ∑ b : Fin d, U (p.1 u, p.2 v) (b, a) *
      (A u a (q.1 u) * B v b (q.2 v))) =
      (U * (B v ⊗ₖ A u)) (p.1 u, p.2 v) (q.2 v, q.1 u) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.kroneckerMap_apply, mul_comm, mul_left_comm]
  have hmul' : (∑ a : Fin d, ∑ b : Fin d, (A u (p.1 u) a * B v (p.2 v) b) *
      U (a, b) (q.2 v, q.1 u)) =
      ((A u ⊗ₖ B v) * U) (p.1 u, p.2 v) (q.2 v, q.1 u) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.kroneckerMap_apply]
  rw [hmul, hmul', h]

/-- Ballistic soliton commutation of `wireGate U n u v` with diagonal products of `PL` and `PR`. -/
theorem wireGate_soliton_comm {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (n : ℕ) (u v : Fin n)
    (β : Fin n → Fin mL) (α : Fin n → Fin mR) :
    wireGate U n u v *
        (Matrix.piKronecker (fun i ↦ PL (β i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (α j))) =
      (Matrix.piKronecker (fun i ↦ PL (β i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (α j))) *
        wireGate U n u v :=
  wireGate_comm_piKronecker (hC.soliton_comm (α v) (β u))

/-- Any `wireGate U n u' v` with `u' ≠ u` commutes with `singleWireLeft n u A`. -/
theorem wireGate_singleWireLeft_comm_of_ne {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) {u' u v : Fin n} (hne : u' ≠ u)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    wireGate U n u' v * singleWireLeft n u A = singleWireLeft n u A * wireGate U n u' v := by
  rw [singleWireLeft_eq_piKronecker]
  exact wireGate_comm_piKronecker (by simp [Function.update_of_ne hne])

/-- Any `wireGate U n u v'` with `v' ≠ v` commutes with `singleWireRight n v B`. -/
theorem wireGate_singleWireRight_comm_of_ne {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) {u v' v : Fin n} (hne : v' ≠ v)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    wireGate U n u v' * singleWireRight n v B = singleWireRight n v B * wireGate U n u v' := by
  rw [singleWireRight_eq_piKronecker]
  exact wireGate_comm_piKronecker (by simp [Function.update_of_ne hne])

/-- For a charged dual-unitary gate `U`, every `wireGate U n u' v` commutes with any left-wire
soliton projector `singleWireLeft n u (PL β)`. -/
theorem wireGate_singleWireLeft_comm {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (n : ℕ) (u' v u : Fin n) (β : Fin mL) :
    wireGate U n u' v * singleWireLeft n u (PL β) =
      singleWireLeft n u (PL β) * wireGate U n u' v := by
  by_cases h : u' = u
  · subst h; rw [singleWireLeft_eq_piKronecker]
    exact wireGate_comm_piKronecker (by simpa using hC.mul_one_kronecker_projLeft β)
  · exact wireGate_singleWireLeft_comm_of_ne U n h (PL β)

/-- For a charged dual-unitary gate `U`, every `wireGate U n u v'` commutes with any right-wire
soliton projector `singleWireRight n v (PR α)`. -/
theorem wireGate_singleWireRight_comm {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (n : ℕ) (u v' v : Fin n) (α : Fin mR) :
    wireGate U n u v' * singleWireRight n v (PR α) =
      singleWireRight n v (PR α) * wireGate U n u v' := by
  by_cases h : v' = v
  · subst h; rw [singleWireRight_eq_piKronecker]
    exact wireGate_comm_piKronecker (by simpa using hC.mul_projRight_kronecker_one α)
  · exact wireGate_singleWireRight_comm_of_ne U n h (PR α)

/-- Ordered product of wire gates along a list `L : List (Fin n × Fin n)`. -/
noncomputable def wireProd {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (L : List (Fin n × Fin n)) : Matrix (WireConfig n d) (WireConfig n d) ℂ :=
  (L.map fun uv ↦ wireGate U n uv.1 uv.2).prod
theorem wireProd_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (L : List (Fin n × Fin n)) :
    wireProd U n L = (L.map fun uv ↦ wireGate U n uv.1 uv.2).prod := by rfl
@[simp] theorem wireProd_nil {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) :
    wireProd U n [] = 1 := by simp [wireProd_def]
@[simp] theorem wireProd_cons {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (uv : Fin n × Fin n) (L : List (Fin n × Fin n)) :
    wireProd U n (uv :: L) = wireGate U n uv.1 uv.2 * wireProd U n L := by
  simp [wireProd_def]
theorem wireProd_append {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (L₁ L₂ : List (Fin n × Fin n)) :
    wireProd U n (L₁ ++ L₂) = wireProd U n L₁ * wireProd U n L₂ := by
  simp [wireProd_def, List.map_append, List.prod_append]

/-- Any `wireProd U n L` is unitary when `U` is unitary. -/
theorem wireProd_mem_unitaryGroup {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (n : ℕ)
    (L : List (Fin n × Fin n)) :
    wireProd U n L ∈ Matrix.unitaryGroup (WireConfig n d) ℂ := by
  induction L with
  | nil => rw [wireProd_nil]; exact one_mem _
  | cons uv L ih =>
    rw [wireProd_cons]; exact mul_mem (wireGate_mem_unitaryGroup hU n uv.1 uv.2) ih

private theorem wireProd_comm_of_forall {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (L : List (Fin n × Fin n)) (X : Matrix (WireConfig n d) (WireConfig n d) ℂ)
    (hX : ∀ uv ∈ L, wireGate U n uv.1 uv.2 * X = X * wireGate U n uv.1 uv.2) :
    wireProd U n L * X = X * wireProd U n L := by
  induction L with
  | nil => simp
  | cons uv L ih =>
    rw [wireProd_cons, Matrix.mul_assoc,
      ih fun w hw ↦ hX w (List.mem_cons_of_mem uv hw), ← Matrix.mul_assoc,
      hX uv (List.mem_cons_self ..), Matrix.mul_assoc]

/-- Commutation of `wireProd` with a diagonal soliton-projector tensor product. -/
theorem wireProd_soliton_comm {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (n : ℕ) (L : List (Fin n × Fin n))
    (β : Fin n → Fin mL) (α : Fin n → Fin mR) :
    wireProd U n L *
        (Matrix.piKronecker (fun i ↦ PL (β i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (α j))) =
      (Matrix.piKronecker (fun i ↦ PL (β i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (α j))) *
        wireProd U n L :=
  wireProd_comm_of_forall U n L _ fun uv _ ↦ wireGate_soliton_comm hC n uv.1 uv.2 β α

/-- Every `wireProd U n L` of a charged dual-unitary gate commutes with
`singleWireLeft n u (PL β)`. -/
theorem wireProd_singleWireLeft_comm {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (n : ℕ) (L : List (Fin n × Fin n))
    (u : Fin n) (β : Fin mL) :
    wireProd U n L * singleWireLeft n u (PL β) =
      singleWireLeft n u (PL β) * wireProd U n L :=
  wireProd_comm_of_forall U n L _ fun uv _ ↦ wireGate_singleWireLeft_comm hC n uv.1 uv.2 u β

/-- Every `wireProd U n L` of a charged dual-unitary gate commutes with
`singleWireRight n v (PR α)`. -/
theorem wireProd_singleWireRight_comm {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (n : ℕ) (L : List (Fin n × Fin n))
    (v : Fin n) (α : Fin mR) :
    wireProd U n L * singleWireRight n v (PR α) =
      singleWireRight n v (PR α) * wireProd U n L :=
  wireProd_comm_of_forall U n L _ fun uv _ ↦ wireGate_singleWireRight_comm hC n uv.1 uv.2 v α

/-- Diagonal list of all `(u, v) : Fin n × Fin n` satisfying `v.1 = u.1 + k`. -/
def diagList (n k : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun u ↦ if h : u.1 + k < n then some (u, ⟨u.1 + k, h⟩) else none
theorem diagList_def (n k : ℕ) :
    diagList n k = (List.finRange n).filterMap fun u ↦
      if h : u.1 + k < n then some (u, ⟨u.1 + k, h⟩) else none := by rfl

/-- Membership characterization for `diagList n k`. -/
@[simp] theorem mem_diagList_iff (n k : ℕ) (uv : Fin n × Fin n) :
    uv ∈ diagList n k ↔ uv.2.1 = uv.1.1 + k := by
  simp only [diagList_def, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩; split_ifs at hu with h; cases hu; rfl
  · intro huv; refine ⟨uv.1, ?_⟩
    simp only [show uv.1.1 + k < n by omega, ↓reduceDIte, Option.some.injEq]
    exact Prod.ext rfl (Fin.ext huv.symm)

/-- The `k = 0` diagonal list pairs every left wire `u` with its matching right wire `u`. -/
theorem diagList_zero (n : ℕ) : diagList n 0 = (List.finRange n).map fun u ↦ (u, u) := by
  simp only [diagList_def, Nat.add_zero]
  induction List.finRange n with
  | nil => rfl
  | cons u l ih =>
    have hu : u.1 < n := u.2
    simp only [List.filterMap_cons, List.map_cons, hu, ↓reduceDIte, ih]

private lemma finRange_succ_eq_append_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simp [hi])]; simp
  · have : i = n := by simp at h1; omega
    subst this; rw [List.getElem_append_right (by simp)]; simp [Fin.ext_iff]

/-- Shifting diagonal index `k + 1` in size `n + 1` lifts `diagList n k` by `(castSucc, succ)`. -/
theorem diagList_succ_succ (n k : ℕ) :
    diagList (n + 1) (k + 1) = (diagList n k).map (Prod.map Fin.castSucc Fin.succ) := by
  simp only [diagList_def, finRange_succ_eq_append_last, List.filterMap_append]
  have hlast : (([Fin.last n] : List (Fin (n + 1))).filterMap fun u ↦
      if h : u.1 + (k + 1) < n + 1 then
        some (u, (⟨u.1 + (k + 1), h⟩ : Fin (n + 1))) else none) = [] := by
    simp [Fin.val_last]
  rw [hlast, List.append_nil, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun u _ ↦ ?_
  dsimp only [Function.comp_apply, Fin.val_castSucc]
  by_cases h : u.1 + k < n
  · have h' : u.1 + (k + 1) < n + 1 := by omega
    simp only [h, h', ↓reduceDIte, Option.map_some, Prod.map_apply, Fin.succ_mk]
    exact congrArg (some ∘ Prod.mk u.castSucc) (Fin.ext (Nat.add_assoc u.1 k 1).symm)
  · have h' : ¬ u.1 + (k + 1) < n + 1 := by omega
    simp only [h, h', ↓reduceDIte, Option.map_none]

/-- List of `(u, v)` wire gates realizing `triangleUnitary U n r` in left/right wire coordinates. -/
def pyramidGateList (n r : ℕ) : List (Fin n × Fin n) :=
  (List.range r).flatMap (diagList n)
theorem pyramidGateList_def (n r : ℕ) :
    pyramidGateList n r = (List.range r).flatMap (diagList n) := by rfl
@[simp] theorem pyramidGateList_zero (n : ℕ) : pyramidGateList n 0 = [] := by
  simp [pyramidGateList_def]
theorem pyramidGateList_succ (n r : ℕ) :
    pyramidGateList n (r + 1) = pyramidGateList n r ++ diagList n r := by
  simp [pyramidGateList_def, List.range_succ]
theorem pyramidGateList_succ_succ (m r : ℕ) :
    pyramidGateList (m + 1) (r + 1) =
      diagList (m + 1) 0 ++ (pyramidGateList m r).map (Prod.map Fin.castSucc Fin.succ) := by
  simp only [pyramidGateList_def, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    List.map_flatMap, diagList_succ_succ]

/-- Membership characterization for `pyramidGateList n r`. -/
@[simp] theorem mem_pyramidGateList_iff (n r : ℕ) (uv : Fin n × Fin n) :
    uv ∈ pyramidGateList n r ↔ uv.1.1 ≤ uv.2.1 ∧ uv.2.1 < uv.1.1 + r := by
  simp only [pyramidGateList_def, List.mem_flatMap, List.mem_range, mem_diagList_iff]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨hle, hlt⟩ ↦ ⟨uv.2.1 - uv.1.1, by omega, by omega⟩⟩

/-! ### 4. Wire-Grid Equivalence of `triangleUnitary`, `coreState`, and `pyramidIter` -/

/-- Exact wire-index permutation matching the `2 * n` input legs of `coreState d n r` (and
bottom of `triangleUnitary U n r`) to left/right wires `Fin n ⊕ Fin n` (`hr : r ≤ n`). -/
def wireInputIdxEquiv (n r : ℕ) (hr : r ≤ n) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun q :=
    if h1 : q.1 < r then Sum.inr ⟨q.1, by omega⟩
    else if h2 : q.1 < 2 * n - r then
      if (q.1 - r) % 2 = 0 then Sum.inl ⟨(q.1 - r) / 2, by omega⟩
      else Sum.inr ⟨(q.1 - r) / 2 + r, by omega⟩
    else Sum.inl ⟨q.1 - n, by omega⟩
  invFun := Sum.elim
    (fun u ↦ if h : u.1 < n - r then ⟨r + 2 * u.1, by omega⟩ else ⟨n + u.1, by omega⟩)
    (fun v ↦ if h : v.1 < r then ⟨v.1, by omega⟩ else ⟨2 * v.1 - r + 1, by omega⟩)
  left_inv q := by
    have hq := q.2; dsimp only
    by_cases h1 : q.1 < r
    · simp only [h1, ↓reduceDIte, Sum.elim_inr]
    · by_cases h2 : q.1 < 2 * n - r
      · by_cases hpar : (q.1 - r) % 2 = 0
        · simp only [h1, h2, hpar, ↓reduceDIte, ↓reduceIte, Sum.elim_inl,
            show (q.1 - r) / 2 < n - r by omega]
          exact Fin.ext (by dsimp; omega)
        · simp only [h1, h2, hpar, ↓reduceDIte, ↓reduceIte, Sum.elim_inr,
            show ¬ ((q.1 - r) / 2 + r < r) by omega]
          exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, ↓reduceDIte, Sum.elim_inl, show ¬ (q.1 - n < n - r) by omega]
        exact Fin.ext (by dsimp; omega)
  right_inv s := by
    rcases s with u | v <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · have hu := u.2; by_cases hlt : u.1 < n - r
      · simp only [hlt, ↓reduceDIte, show ¬ (r + 2 * u.1 < r) by omega,
          show r + 2 * u.1 < 2 * n - r by omega, show (r + 2 * u.1 - r) % 2 = 0 by omega,
          ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · simp only [hlt, ↓reduceDIte, show ¬ (n + u.1 < r) by omega,
          show ¬ (n + u.1 < 2 * n - r) by omega]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hv := v.2; by_cases hlt : v.1 < r
      · simp only [hlt, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte, show ¬ (2 * v.1 - r + 1 < r) by omega,
          show 2 * v.1 - r + 1 < 2 * n - r by omega,
          show (2 * v.1 - r + 1 - r) % 2 ≠ 0 by omega, ↓reduceIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

theorem wireInputIdxEquiv_apply (n r : ℕ) (hr : r ≤ n) (q : Fin (2 * n)) :
    wireInputIdxEquiv n r hr q =
      if h1 : q.1 < r then Sum.inr ⟨q.1, by omega⟩
      else if h2 : q.1 < 2 * n - r then
        if (q.1 - r) % 2 = 0 then Sum.inl ⟨(q.1 - r) / 2, by omega⟩
        else Sum.inr ⟨(q.1 - r) / 2 + r, by omega⟩
      else Sum.inl ⟨q.1 - n, by omega⟩ := by rfl

theorem wireInputIdxEquiv_symm_apply (n r : ℕ) (hr : r ≤ n) (s : Fin n ⊕ Fin n) :
    (wireInputIdxEquiv n r hr).symm s = Sum.elim
      (fun u ↦ if h : u.1 < n - r then ⟨r + 2 * u.1, by omega⟩ else ⟨n + u.1, by omega⟩)
      (fun v ↦ if h : v.1 < r then ⟨v.1, by omega⟩ else ⟨2 * v.1 - r + 1, by omega⟩) s := by rfl

private def cellPairAt {n d : ℕ} (σ : CellConfig n d) (q : Fin (2 * n)) : Fin d :=
  if q.1 % 2 = 0 then (σ ⟨q.1 / 2, by omega⟩).1 else (σ ⟨q.1 / 2, by omega⟩).2

/-- Wire-input equivalence `CellConfig n d ≃ WireConfig n d` matching the lower boundary of
`triangleUnitary U n r` and the state `coreState d n r` (`hr : r ≤ n`). -/
def wireInputEquiv (n r : ℕ) (hr : r ≤ n) (d : ℕ) : CellConfig n d ≃ WireConfig n d where
  toFun σ :=
    (fun u ↦ cellPairAt σ ((wireInputIdxEquiv n r hr).symm (Sum.inl u)),
     fun v ↦ cellPairAt σ ((wireInputIdxEquiv n r hr).symm (Sum.inr v)))
  invFun p c :=
    (Sum.elim p.1 p.2 (wireInputIdxEquiv n r hr ⟨2 * c.1, by omega⟩),
     Sum.elim p.1 p.2 (wireInputIdxEquiv n r hr ⟨2 * c.1 + 1, by omega⟩))
  left_inv σ := by
    funext c
    have hel : ∀ s : Fin n ⊕ Fin n,
        Sum.elim (fun u ↦ cellPairAt σ ((wireInputIdxEquiv n r hr).symm (Sum.inl u)))
          (fun v ↦ cellPairAt σ ((wireInputIdxEquiv n r hr).symm (Sum.inr v))) s =
        cellPairAt σ ((wireInputIdxEquiv n r hr).symm s) := fun s ↦ by
      rcases s with u | v <;> rfl
    dsimp only
    rw [hel, hel, (wireInputIdxEquiv n r hr).symm_apply_apply,
      (wireInputIdxEquiv n r hr).symm_apply_apply]
    simp [cellPairAt, show (2 * c.1 + 1) / 2 = c.1 by omega]
  right_inv p := by
    have hel : ∀ q : Fin (2 * n),
        cellPairAt (fun c : Fin n ↦
          (Sum.elim p.1 p.2 (wireInputIdxEquiv n r hr ⟨2 * c.1, by omega⟩),
           Sum.elim p.1 p.2 (wireInputIdxEquiv n r hr ⟨2 * c.1 + 1, by omega⟩))) q =
        Sum.elim p.1 p.2 (wireInputIdxEquiv n r hr q) := fun q ↦ by
      dsimp only [cellPairAt]; split_ifs with hp <;>
        exact congrArg (Sum.elim p.1 p.2) (congrArg (wireInputIdxEquiv n r hr)
          (Fin.ext (by dsimp only; omega)))
    refine Prod.ext (funext fun u ↦ ?_) (funext fun v ↦ ?_) <;> dsimp only <;>
      rw [hel, (wireInputIdxEquiv n r hr).apply_symm_apply] <;> rfl

@[simp] theorem wireInputEquiv_symm_apply (n r : ℕ) (hr : r ≤ n) (d : ℕ)
    (p : WireConfig n d) (c : Fin n) :
    (wireInputEquiv n r hr d).symm p c =
      (Sum.elim p.1 p.2 (wireInputIdxEquiv n r hr ⟨2 * c.1, by omega⟩),
       Sum.elim p.1 p.2 (wireInputIdxEquiv n r hr ⟨2 * c.1 + 1, by omega⟩)) := by rfl

/-- At depth `r = 0`, `wireInputEquiv` reduces to `cellToWireEquiv`. -/
@[simp] theorem wireInputEquiv_zero (n d : ℕ) :
    wireInputEquiv n 0 (Nat.zero_le n) d = cellToWireEquiv n d := by
  apply Equiv.symm_bijective.injective; ext p c : 2
  have h1 : wireInputIdxEquiv n 0 (Nat.zero_le n) ⟨2 * c.1, by omega⟩ = Sum.inl c := by
    rw [wireInputIdxEquiv_apply]
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, show 2 * c.1 < 2 * n by omega,
      Nat.mul_mod_right, ↓reduceIte]
    exact congrArg Sum.inl (Fin.ext (by simp))
  have h2 : wireInputIdxEquiv n 0 (Nat.zero_le n) ⟨2 * c.1 + 1, by omega⟩ = Sum.inr c := by
    rw [wireInputIdxEquiv_apply]
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, show 2 * c.1 + 1 < 2 * n by omega,
      show (2 * c.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    exact congrArg Sum.inr (Fin.ext (by simp; omega))
  simp [h1, h2]

/-- Core reduced state `coreState d n r` expressed directly in `(L, R)` wire coordinates
(`hr : r ≤ n`). -/
noncomputable def wireCoreState (d n r : ℕ) (hr : r ≤ n) :
    Matrix (WireConfig n d) (WireConfig n d) ℂ :=
  Matrix.of fun p q ↦
    (∏ v : Fin n, if v.1 < r then (if p.2 v = q.2 v then (d : ℂ)⁻¹ else 0) else 1) *
    (∏ u : Fin n, if n - r ≤ u.1 then (if p.1 u = q.1 u then (d : ℂ)⁻¹ else 0) else 1) *
    (∏ u : Fin (n - r),
      bellPairState d (p.1 ⟨u.1, by omega⟩, p.2 ⟨u.1 + r, by omega⟩)
        (q.1 ⟨u.1, by omega⟩, q.2 ⟨u.1 + r, by omega⟩))
theorem wireCoreState_def (d n r : ℕ) (hr : r ≤ n) :
    wireCoreState d n r hr = Matrix.of fun p q ↦
      (∏ v : Fin n, if v.1 < r then (if p.2 v = q.2 v then (d : ℂ)⁻¹ else 0) else 1) *
      (∏ u : Fin n, if n - r ≤ u.1 then (if p.1 u = q.1 u then (d : ℂ)⁻¹ else 0) else 1) *
      (∏ u : Fin (n - r),
        bellPairState d (p.1 ⟨u.1, by omega⟩, p.2 ⟨u.1 + r, by omega⟩)
          (q.1 ⟨u.1, by omega⟩, q.2 ⟨u.1 + r, by omega⟩)) := by rfl
@[simp] theorem wireCoreState_apply (d n r : ℕ) (hr : r ≤ n) (p q : WireConfig n d) :
    wireCoreState d n r hr p q =
      (∏ v : Fin n, if v.1 < r then (if p.2 v = q.2 v then (d : ℂ)⁻¹ else 0) else 1) *
      (∏ u : Fin n, if n - r ≤ u.1 then (if p.1 u = q.1 u then (d : ℂ)⁻¹ else 0) else 1) *
      (∏ u : Fin (n - r),
        bellPairState d (p.1 ⟨u.1, by omega⟩, p.2 ⟨u.1 + r, by omega⟩)
          (q.1 ⟨u.1, by omega⟩, q.2 ⟨u.1 + r, by omega⟩)) := by rfl

private def shiftWireEquiv (m d : ℕ) :
    (WireConfig m d × (Fin d × Fin d)) ≃ WireConfig (m + 1) d where
  toFun := fun ⟨⟨w₁, w₂⟩, (a, b)⟩ ↦ (Fin.snoc w₁ b, Fin.cons a w₂)
  invFun z := ((fun i : Fin m ↦ z.1 i.castSucc, fun i : Fin m ↦ z.2 i.succ),
    (z.2 0, z.1 (Fin.last m)))
  left_inv := fun ⟨⟨w₁, w₂⟩, (a, b)⟩ ↦ by
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) (Prod.ext ?_ ?_) <;> simp
  right_inv z := Prod.ext
    (funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i)
    (funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i)

private lemma wireProd_diag_aux {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) (L : List (Fin n)) (hL : L.Nodup) :
    ((L.map fun u ↦ wireGate U n u u).prod) =
      Matrix.of fun p q : WireConfig n d ↦
        if ∀ u : Fin n, u ∉ L → p.1 u = q.1 u ∧ p.2 u = q.2 u then
          ∏ u ∈ L.toFinset, U (p.1 u, p.2 u) (q.2 u, q.1 u)
        else 0 := by
  induction L with
  | nil =>
    ext p q
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, not_false_eq_true, forall_const,
      List.toFinset_nil, Finset.prod_empty, Matrix.of_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hnot : ¬ ∀ u : Fin n, p.1 u = q.1 u ∧ p.2 u = q.2 u := fun h ↦
        hpq (Prod.ext (funext fun u ↦ (h u).1) (funext fun u ↦ (h u).2))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
  | cons u L ih =>
    rcases List.nodup_cons.mp hL with ⟨huL, hL'⟩
    rw [List.map_cons, List.prod_cons, ih hL']
    ext p q; rw [Matrix.mul_apply, Matrix.of_apply]
    have hkill : ∀ r : WireConfig n d,
        ¬ ((∀ u', u' ≠ u → p.1 u' = r.1 u') ∧ (∀ v', v' ≠ u → p.2 v' = r.2 v')) →
        wireGate U n u u p r * (if ∀ w : Fin n, w ∉ L → r.1 w = q.1 w ∧ r.2 w = q.2 w then
          ∏ w ∈ L.toFinset, U (r.1 w, r.2 w) (q.2 w, q.1 w) else 0) = 0 := fun r hr ↦ by
      simp [wireGate_apply, hr]
    simp_rw [Matrix.of_apply]
    rw [sum_wire_pair p u u _ hkill, Finset.sum_eq_single (q.1 u)]
    · rw [Finset.sum_eq_single (q.2 u)]
      · set r0 : WireConfig n d := (Function.update p.1 u (q.1 u), Function.update p.2 u (q.2 u))
        have hrp : (∀ u', u' ≠ u → p.1 u' = r0.1 u') ∧ (∀ v', v' ≠ u → p.2 v' = r0.2 v') :=
          ⟨fun _ h ↦ by simp [r0, Function.update_of_ne h],
           fun _ h ↦ by simp [r0, Function.update_of_ne h]⟩
        have hcond : (∀ w, w ∉ L → r0.1 w = q.1 w ∧ r0.2 w = q.2 w) ↔
            (∀ w, w ∉ (u :: L) → p.1 w = q.1 w ∧ p.2 w = q.2 w) := by
          constructor
          · intro h w hw
            have hwu : w ≠ u := fun h' ↦ hw (by subst h'; simp)
            have hw' := h w (fun h' ↦ hw (List.mem_cons_of_mem u h'))
            dsimp only [r0] at hw'
            rwa [Function.update_of_ne hwu, Function.update_of_ne hwu] at hw'
          · intro h w hw
            by_cases hwu : w = u
            · subst hwu; simp [r0]
            · simpa [r0, Function.update_of_ne hwu] using h w (by simp [hwu, hw])
        rw [wireGate_apply, ite_eq_left_iff.mpr fun h' ↦ absurd hrp h']
        by_cases hc : ∀ w, w ∉ (u :: L) → p.1 w = q.1 w ∧ p.2 w = q.2 w
        · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hcond.mpr hc) h',
            ite_eq_left_iff.mpr fun h' ↦ absurd hc h', List.toFinset_cons,
            Finset.prod_insert (by simpa using huL)]
          simp only [r0, Function.update_self]; congr 1
          refine Finset.prod_congr rfl fun (w : Fin n) hw ↦ ?_
          have hwu : w ≠ u := fun h' ↦ huL (by simpa [h'] using hw)
          simp [Function.update_of_ne hwu]
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hcond.mp h') hc,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hc, mul_zero]
      · intro b _ hb
        have hnot : ¬ ∀ w : Fin n, w ∉ L → Function.update p.1 u (q.1 u) w = q.1 w ∧
            Function.update p.2 u b w = q.2 w := fun h ↦ hb (by simpa using (h u huL).2)
        simp [hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ ∀ w : Fin n, w ∉ L → Function.update p.1 u a w = q.1 w ∧
          Function.update p.2 u b w = q.2 w := fun h ↦ ha (by simpa using (h u huL).1)
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma wireProd_diagList_zero {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) :
    wireProd U n (diagList n 0) =
      (evenLayerMatrix U n).submatrix (cellToWireEquiv n d).symm
        ((Equiv.prodComm _ _).trans (cellToWireEquiv n d).symm) := by
  have heq : (diagList n 0).map (fun uv ↦ wireGate U n uv.1 uv.2) =
      (List.finRange n).map fun u ↦ wireGate U n u u := by
    rw [diagList_zero, List.map_map]; rfl
  rw [wireProd_def, heq, wireProd_diag_aux U n (List.finRange n) (List.nodup_finRange n)]
  ext p q; simp [List.mem_finRange, List.toFinset_finRange, evenLayerMatrix_apply]

private lemma wireGate_kronecker_one_submatrix {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (m : ℕ) (u v : Fin m) :
    (wireGate U m u v ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
        (shiftWireEquiv m d).symm (shiftWireEquiv m d).symm =
      wireGate U (m + 1) u.castSucc v.succ := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    wireGate_apply, shiftWireEquiv, Equiv.coe_fn_symm_mk]
  by_cases h : (∀ u' : Fin (m + 1), u' ≠ u.castSucc → p.1 u' = q.1 u') ∧
      (∀ v' : Fin (m + 1), v' ≠ v.succ → p.2 v' = q.2 v')
  · have hm : (∀ u' : Fin m, u' ≠ u → p.1 u'.castSucc = q.1 u'.castSucc) ∧
        (∀ v' : Fin m, v' ≠ v → p.2 v'.succ = q.2 v'.succ) :=
      ⟨fun u' hu' ↦ h.1 u'.castSucc (fun h' ↦ hu' (Fin.castSucc_injective m h')),
       fun v' hv' ↦ h.2 v'.succ (fun h' ↦ hv' (Fin.succ_injective m h'))⟩
    have ho : (p.2 0, p.1 (Fin.last m)) = (q.2 0, q.1 (Fin.last m)) :=
      Prod.ext (h.2 0 (Fin.succ_ne_zero v).symm) (h.1 (Fin.last m) (Fin.castSucc_ne_last u).symm)
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hm h', ite_eq_left_iff.mpr fun h' ↦ absurd ho h',
      ite_eq_left_iff.mpr fun h' ↦ absurd h h', mul_one]
  · have hnot : ¬ (((∀ u' : Fin m, u' ≠ u → p.1 u'.castSucc = q.1 u'.castSucc) ∧
        (∀ v' : Fin m, v' ≠ v → p.2 v'.succ = q.2 v'.succ)) ∧
        (p.2 0, p.1 (Fin.last m)) = (q.2 0, q.1 (Fin.last m))) := fun ⟨⟨h1, h2⟩, ho⟩ ↦
      h ⟨fun u' hu' ↦ Fin.lastCases (fun _ ↦ (Prod.mk.inj ho).2)
          (fun j hj ↦ h1 j fun h' ↦ hj (congrArg Fin.castSucc h')) u' hu',
        fun v' hv' ↦ Fin.cases (fun _ ↦ (Prod.mk.inj ho).1)
          (fun j hj ↦ h2 j fun h' ↦ hj (congrArg Fin.succ h')) v' hv'⟩
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    by_cases hm : (∀ u' : Fin m, u' ≠ u → p.1 u'.castSucc = q.1 u'.castSucc) ∧
        (∀ v' : Fin m, v' ≠ v → p.2 v'.succ = q.2 v'.succ)
    · have ho : (p.2 0, p.1 (Fin.last m)) ≠ (q.2 0, q.1 (Fin.last m)) := fun h' ↦ hnot ⟨hm, h'⟩
      simp [ho]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hm, zero_mul]

private lemma wireProd_map_castSucc_succ {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (m : ℕ) (L : List (Fin m × Fin m)) :
    (wireProd U m L ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
        (shiftWireEquiv m d).symm (shiftWireEquiv m d).symm =
      wireProd U (m + 1) (L.map (Prod.map Fin.castSucc Fin.succ)) := by
  induction L with
  | nil =>
    rw [wireProd_nil, List.map_nil, wireProd_nil, Matrix.one_kronecker_one]
    ext p q; simp [Matrix.one_apply]
  | cons uv L ih =>
    rw [wireProd_cons, List.map_cons, wireProd_cons,
      ← Matrix.mul_one (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ), Matrix.mul_kronecker_mul,
      ← Matrix.submatrix_mul_equiv (wireGate U m uv.1 uv.2 ⊗ₖ 1) (wireProd U m L ⊗ₖ 1)
        (shiftWireEquiv m d).symm (shiftWireEquiv m d).symm (shiftWireEquiv m d).symm,
      wireGate_kronecker_one_submatrix, ih]; rfl

private lemma innerShiftEquiv_cellToWire_swap (m d : ℕ) (q : WireConfig (m + 1) d) :
    innerShiftEquiv (Fin d) m
        (((Equiv.prodComm _ _).trans (cellToWireEquiv (m + 1) d).symm) q) =
      ((cellToWireEquiv m d).symm ((shiftWireEquiv m d).symm q).1,
       ((shiftWireEquiv m d).symm q).2) := by
  rw [innerShiftEquiv_apply]; rfl

private lemma wireInputIdxEquiv_shift {m r : ℕ} (hr : r + 1 ≤ m + 1) (q : Fin (2 * m)) :
    wireInputIdxEquiv (m + 1) (r + 1) hr ⟨q.1 + 1, by omega⟩ =
      Sum.map Fin.castSucc Fin.succ (wireInputIdxEquiv m r (by omega) q) := by
  have hq := q.2
  rw [wireInputIdxEquiv_apply, wireInputIdxEquiv_apply]
  by_cases h1 : q.1 < r
  · have h1' : q.1 + 1 < r + 1 := by omega
    simp [h1, h1']
  · by_cases h2 : q.1 < 2 * m - r
    · have h1' : ¬ q.1 + 1 < r + 1 := by omega
      have h2' : q.1 + 1 < 2 * (m + 1) - (r + 1) := by omega
      have heq : q.1 + 1 - (r + 1) = q.1 - r := by omega
      by_cases hpar : (q.1 - r) % 2 = 0
      · simp only [h1, h2, h1', h2', heq, hpar, ↓reduceDIte, ↓reduceIte, Sum.map_inl]
        exact congrArg Sum.inl (Fin.ext rfl)
      · simp only [h1, h2, h1', h2', heq, hpar, ↓reduceDIte, ↓reduceIte, Sum.map_inr]
        exact congrArg Sum.inr (Fin.ext (by simp; omega))
    · have h1' : ¬ q.1 + 1 < r + 1 := by omega
      have h2' : ¬ q.1 + 1 < 2 * (m + 1) - (r + 1) := by omega
      simp only [h1, h2, h1', h2', ↓reduceDIte, Sum.map_inl]
      exact congrArg Sum.inl (Fin.ext (by simp))

private lemma innerShiftEquiv_wireInputEquiv_symm {m r d : ℕ} (hr : r + 1 ≤ m + 1)
    (z : WireConfig (m + 1) d) :
    innerShiftEquiv (Fin d) m ((wireInputEquiv (m + 1) (r + 1) hr d).symm z) =
      ((wireInputEquiv m r (by omega) d).symm ((shiftWireEquiv m d).symm z).1,
       ((shiftWireEquiv m d).symm z).2) := by
  have hsum : ∀ s : Fin m ⊕ Fin m,
      Sum.elim z.1 z.2 (Sum.map Fin.castSucc Fin.succ s) =
        Sum.elim ((shiftWireEquiv m d).symm z).1.1 ((shiftWireEquiv m d).symm z).1.2 s :=
    fun s ↦ by rcases s with u | v <;> rfl
  refine Prod.ext (funext fun i ↦ Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    (rw [innerShiftEquiv_apply]; dsimp only)
  · rw [wireInputEquiv_symm_apply, wireInputEquiv_symm_apply]
    have hq : (⟨2 * i.castSucc.1 + 1, by omega⟩ : Fin (2 * (m + 1))) =
        ⟨(⟨2 * i.1, by omega⟩ : Fin (2 * m)).1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hq, wireInputIdxEquiv_shift hr ⟨2 * i.1, by omega⟩, hsum]
  · rw [wireInputEquiv_symm_apply, wireInputEquiv_symm_apply]
    have hq : (⟨2 * i.succ.1, by omega⟩ : Fin (2 * (m + 1))) =
        ⟨(⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)).1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hq, wireInputIdxEquiv_shift hr ⟨2 * i.1 + 1, by omega⟩, hsum]
  · rw [wireInputEquiv_symm_apply]
    have h0 : wireInputIdxEquiv (m + 1) (r + 1) hr ⟨2 * (0 : Fin (m + 1)).1, by omega⟩ =
        Sum.inr 0 := by rw [wireInputIdxEquiv_apply]; simp
    rw [h0]; rfl
  · rw [wireInputEquiv_symm_apply]
    have hlast : wireInputIdxEquiv (m + 1) (r + 1) hr ⟨2 * (Fin.last m).1 + 1, by omega⟩ =
        Sum.inl (Fin.last m) := by
      rw [wireInputIdxEquiv_apply]
      have h1 : ¬ (2 * (Fin.last m).1 + 1 < r + 1) := by simp; omega
      have h2 : ¬ (2 * (Fin.last m).1 + 1 < 2 * (m + 1) - (r + 1)) := by simp; omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by simp; omega))
    rw [hlast]; rfl

/-- **Exact wire-grid representation of `triangleUnitary`**: for `r ≤ n`, `triangleUnitary U n r`
between `wireInputEquiv n r hr d` and `cellToWireEquiv n d` equals
`wireProd U n (pyramidGateList n r)`. -/
theorem triangleUnitary_submatrix_wire {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (n r : ℕ) (hr : r ≤ n),
      (triangleUnitary U n r).submatrix (cellToWireEquiv n d).symm (wireInputEquiv n r hr d).symm =
        wireProd U n (pyramidGateList n r)
  | n, 0, _ => by
      simp only [triangleUnitary_zero_right, wireInputEquiv_zero, pyramidGateList_zero,
        wireProd_nil]
      ext p q; simp [Matrix.one_apply]
  | 0, _ + 1, hr => by omega
  | m + 1, r + 1, hr => by
      rw [triangleUnitary_succ, pyramidGateList_succ_succ, wireProd_append]
      let eMid := (Equiv.prodComm (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d)).trans
        (cellToWireEquiv (m + 1) d).symm
      rw [← Matrix.submatrix_mul_equiv (evenLayerMatrix U (m + 1)) _
        (cellToWireEquiv (m + 1) d).symm eMid (wireInputEquiv (m + 1) (r + 1) hr d).symm,
        ← wireProd_diagList_zero U (m + 1)]
      congr 1
      have hsub : ((triangleUnitary U m r ⊗ₖ
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
            (innerShiftEquiv (Fin d) m) (innerShiftEquiv (Fin d) m)).submatrix
          eMid (wireInputEquiv (m + 1) (r + 1) hr d).symm =
        (((triangleUnitary U m r).submatrix (cellToWireEquiv m d).symm
            (wireInputEquiv m r (by omega) d).symm) ⊗ₖ
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
            (shiftWireEquiv m d).symm (shiftWireEquiv m d).symm := by
        ext p q; simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
        rw [innerShiftEquiv_cellToWire_swap, innerShiftEquiv_wireInputEquiv_symm hr]
      rw [hsub, triangleUnitary_submatrix_wire U m r (by omega), wireProd_map_castSucc_succ]

/-- **Exact wire-grid representation of `coreState`**: for `r ≤ n`, `coreState d n r` in
`wireInputEquiv n r hr d` coordinates equals `wireCoreState d n r hr`. -/
theorem coreState_submatrix_wire (d : ℕ) :
    ∀ (n r : ℕ) (hr : r ≤ n),
      (coreState d n r).submatrix (wireInputEquiv n r hr d).symm (wireInputEquiv n r hr d).symm =
        wireCoreState d n r hr
  | n, 0, _ => by
      ext p q
      simp only [coreState_zero_right, wireInputEquiv_zero, Matrix.submatrix_apply,
        Matrix.piKronecker_apply, cellToWireEquiv_symm_apply, wireCoreState_apply,
        Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one, one_mul, Nat.sub_zero]
      have hge : ∀ u : Fin n, ¬ (n ≤ u.1) := fun u ↦ by omega
      simp only [hge, ↓reduceIte, Finset.prod_const_one, one_mul]
      exact (finCongr (Nat.sub_zero n)).symm.prod_comp fun u ↦
        bellPairState d (p.1 u, p.2 u) (q.1 u, q.2 u)
  | 0, _ + 1, hr => by omega
  | m + 1, r + 1, hr => by
      have hsub : (coreState d (m + 1) (r + 1)).submatrix
          (wireInputEquiv (m + 1) (r + 1) hr d).symm (wireInputEquiv (m + 1) (r + 1) hr d).symm =
        (((coreState d m r).submatrix (wireInputEquiv m r (by omega) d).symm
            (wireInputEquiv m r (by omega) d).symm) ⊗ₖ
          (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).submatrix
            (shiftWireEquiv m d).symm (shiftWireEquiv m d).symm := by
        ext p q; simp only [coreState_succ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
        rw [innerShiftEquiv_wireInputEquiv_symm hr, innerShiftEquiv_wireInputEquiv_symm hr]
      rw [hsub, coreState_submatrix_wire d m r (by omega)]
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        Matrix.one_apply, RCLike.real_smul_eq_coe_mul, wireCoreState_apply, shiftWireEquiv,
        Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have h0 : (0 : Fin (m + 1)).1 < r + 1 := Nat.succ_pos r
      have hl : (m + 1) - (r + 1) ≤ (Fin.last m).1 := by simp
      have h1 : (∏ v : Fin m, if v.succ.1 < r + 1 then
            if p.2 v.succ = q.2 v.succ then (d : ℂ)⁻¹ else 0 else 1) =
          ∏ v : Fin m, if v.1 < r then
            if p.2 v.succ = q.2 v.succ then (d : ℂ)⁻¹ else 0 else 1 :=
        Finset.prod_congr rfl fun v _ ↦ by simp [Fin.val_succ]
      have h2 : (∏ u : Fin m, if (m + 1) - (r + 1) ≤ u.castSucc.1 then
            if p.1 u.castSucc = q.1 u.castSucc then (d : ℂ)⁻¹ else 0 else 1) =
          ∏ u : Fin m, if m - r ≤ u.1 then
            if p.1 u.castSucc = q.1 u.castSucc then (d : ℂ)⁻¹ else 0 else 1 :=
        Finset.prod_congr rfl fun u _ ↦ by simp
      have hbell : (∏ u : Fin ((m + 1) - (r + 1)),
            bellPairState d (p.1 ⟨u.1, by omega⟩, p.2 ⟨u.1 + (r + 1), by omega⟩)
              (q.1 ⟨u.1, by omega⟩, q.2 ⟨u.1 + (r + 1), by omega⟩)) =
          ∏ u : Fin (m - r),
            bellPairState d (p.1 (⟨u.1, by omega⟩ : Fin m).castSucc,
                p.2 (⟨u.1 + r, by omega⟩ : Fin m).succ)
              (q.1 (⟨u.1, by omega⟩ : Fin m).castSucc,
                q.2 (⟨u.1 + r, by omega⟩ : Fin m).succ) := by
        rw [← (finCongr (by omega : (m + 1) - (r + 1) = m - r)).prod_comp]
        exact Finset.prod_congr rfl fun u _ ↦ rfl
      simp only [h0, hl, ↓reduceIte, h1, h2, hbell]
      by_cases h20 : p.2 0 = q.2 0 <;> by_cases h1l : p.1 (Fin.last m) = q.1 (Fin.last m)
      · simp only [h20, h1l, ↓reduceIte, mul_one]; push_cast; ring
      all_goals simp [h20, h1l, Prod.mk.injEq]

/-- **Wire-grid factorization of `pyramidIter`**: for `1 ≤ d`, dual-unitary `U`, and `r ≤ n`,
`(pyramidIter U n r).submatrix (cellToWireEquiv n d).symm (cellToWireEquiv n d).symm` equals
`wireProd U n (pyramidGateList n r) * wireCoreState d n r hr *
(wireProd U n (pyramidGateList n r))ᴴ`. -/
theorem pyramidIter_submatrix_wire {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (n r : ℕ) (hr : r ≤ n) :
    (pyramidIter U n r).submatrix (cellToWireEquiv n d).symm (cellToWireEquiv n d).symm =
      wireProd U n (pyramidGateList n r) * wireCoreState d n r hr *
        (wireProd U n (pyramidGateList n r))ᴴ := by
  rw [pyramidIter_eq_triangleUnitary_conj hd hU r n]
  have h1 := triangleUnitary_submatrix_wire (d := d) U n r hr
  have h2 := coreState_submatrix_wire d n r hr
  have hct : ((triangleUnitary U n r)ᴴ).submatrix
      (wireInputEquiv n r hr d).symm (cellToWireEquiv n d).symm =
      ((triangleUnitary U n r).submatrix
        (cellToWireEquiv n d).symm (wireInputEquiv n r hr d).symm)ᴴ := by
    ext p q; simp [Matrix.conjTranspose_apply]
  rw [← Matrix.submatrix_mul_equiv (triangleUnitary U n r * coreState d n r) _
      (cellToWireEquiv n d).symm (wireInputEquiv n r hr d).symm (cellToWireEquiv n d).symm,
    ← Matrix.submatrix_mul_equiv (triangleUnitary U n r) (coreState d n r)
      (cellToWireEquiv n d).symm (wireInputEquiv n r hr d).symm (wireInputEquiv n r hr d).symm,
    hct, h1, h2]

end Papers.arxiv_2408_16750
